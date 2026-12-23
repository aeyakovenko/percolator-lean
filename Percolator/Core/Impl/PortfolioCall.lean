import Percolator.Core.Impl.Portfolio
import Percolator.Core.Kernels
import LeanSVM.Verify.DslGenericEntry

/-!
# Refresh (`[10]`) and closing broke positions (`[12, 0]`), for a whole portfolio

Accounts: dex, portfolio, then all markets of the portfolio in ascending market number. Anybody may call.

1. The first walk over the markets only reads. It checks every account and adds up the free money and the debts.
2. More debt than free money: something is broke. Then only the closing call may go on, otherwise only the refresh.
3. The second walk settles each position again, pays its debt, closes it if the free money was not enough, fills its
   lock from what no debt needs, and writes the position and its market.
4. The sums in the portfolio are added up again from its positions.

What happens to the numbers is defined in `Impl/Settle.lean` and `Impl/Portfolio.lean`. Here are only accounts.
-/
namespace Percolator.Core.Impl.PortfolioCall

open LeanSVM LeanSVM.Verify LeanSVM.Verify.Query LeanSVM.Verify.DslArith LeanSVM.Verify.DslGenericEntry
open Percolator Percolator.Core.Kernels Percolator.Core.Impl.Settle Percolator.Core.Impl.Portfolio

/-- What the steps of one call hand on to each other, on the stack. -/
svm_struct Run where
  free   : u64 @ 0    -- free money that is left
  debt   : u64 @ 8    -- sum of the debts
  spare  : u64 @ 16   -- free money that no debt needs; it fills the locks
  last   : u64 @ 24   -- number of the market before
  slot   : u64 @ 32
  pid    : u64 @ 40   -- where the program id stands
  dexKey : u64 @ 48   -- where the key of the dex stands

/-! ### The numbers of one position and its market -/

/-- In a market, every number of the short side stands 8 bytes behind the same number of the long side. -/
@[inline] def ownSide (m : Ptr) (side : UInt8) : Ptr := m + (if side == SIDE_LONG then 0 else 8)
@[inline] def otherSide (m : Ptr) (side : UInt8) : Ptr := m + (if side == SIDE_LONG then 8 else 0)

@[inline] def readPosition (m lp slot : UInt64) : SolanaM Position := do
  let side ← Leg.get_side lp
  let own := ownSide m side
  let other := otherSide m side
  let status ← Market.get_status m
  let entryK ← Leg.get_entryK lp
  let k ← Market.get_kLong own
  let last ← Market.get_lastOracleSlot m
  let maxAge ← Market.get_maxStaleness m
  return {
    terms := { mark := ← Market.get_markPrice m, imBps := ← Market.get_imBps m, mmBps := ← Market.get_mmBps m
               minMargin := ← Market.get_minMm m, lendBps := (← Market.get_maxFrontBps m).toUInt64
               active := status == STATUS_ACTIVE }
    side := { k := if side == SIDE_FLAT then entryK else k
              contracts := ← Market.get_oiLong own, units := ← Market.get_rawBasisLong own }
    pool := { cash := ← Market.get_realizedPool m, insurance := ← Market.get_insurance m
              owed := ← Market.get_totalPosPnl m, lent := ← Market.get_insFronted m
              lentEver := ← Market.get_cumFronted m, repaidEver := ← Market.get_cumRepaid m }
    rest := { contracts := ← Market.get_oiLong other, units := ← Market.get_rawBasisLong other
              buffer := ← Market.get_buffer m, bufferPaidEver := ← Market.get_cumBadDebtPaid m
              openPositions := ← Market.get_activeLegs m
              mayClose := status == STATUS_WINDDOWN || (status == STATUS_ACTIVE && excess slot last ≤ maxAge) }
    trader := { cash := ← Leg.get_lockedMm lp, units := ← Leg.get_rawBasis lp, entryK
                unpaid := ← Leg.get_posPnl lp, im := 0, mm := 0 }
    debt := 0 }

@[inline] def writePool (m : Ptr) (p : Pool) : SolanaM Unit := do
  Market.set_realizedPool m p.cash
  Market.set_insurance m p.insurance
  Market.set_totalPosPnl m p.owed
  Market.set_insFronted m p.lent
  Market.set_cumFronted m p.lentEver
  Market.set_cumRepaid m p.repaidEver

@[inline] def writeTrader (lp : Ptr) (x : Trader) : SolanaM Unit := do
  Leg.set_entryK lp x.entryK
  Leg.set_posPnl lp x.unpaid
  Leg.set_cachedMm lp x.mm
  Leg.set_cachedIm lp x.im
  Leg.set_lockedMm lp x.cash

/-! ### The pure steps

They return only the numbers that are written, because the compiler cannot hand on a whole `Position`. -/

@[inline] def addOne (w : Purse) (q : Position) : Scalar Purse := do
  let (w, _) ← settleOne w q
  return w
@[inline] def payOneOf (free spare : UInt64) (q : Position) : Scalar (Pool × Trader × UInt64 × UInt64 × UInt64) := do
  let (free, spare, q) ← settleAndPayOne free spare q
  return (q.pool, q.trader, q.debt, free, spare)
@[inline] def closeOneOf (q : Position) : Scalar (Pool × Side × Rest × Bool) := do
  let q ← close q
  return (q.pool, q.side, q.rest, q.terms.active)

@[inline] def runAdd (w : Purse) (q : Position) : SolanaM Purse :=
  unroll_entry_flat [addOne, settleOne, settle, payGains, setMargins, marginFor, contractsOf, shareOfValue, shareUp,
    shareDown, collect] ((addOne w q).run : SolanaM _)
@[inline] def runPay (free spare : UInt64) (q : Position) : SolanaM (Pool × Trader × UInt64 × UInt64 × UInt64) :=
  unroll_entry_flat [payOneOf, settleAndPayOne, payOne, settleOne, settle, payGains, setMargins, marginFor, contractsOf,
    shareOfValue, shareUp, shareDown, collect] ((payOneOf free spare q).run : SolanaM _)
@[inline] def runClose (q : Position) : SolanaM (Pool × Side × Rest × Bool) :=
  unroll_entry_flat [closeOneOf, close, collect, staysActive, cutTooFar] ((closeOneOf q).run : SolanaM _)
@[inline] def runIndex (contracts units : UInt64) : SolanaM UInt64 :=
  unroll_entry_flat [cutIndex] ((cutIndex contracts units).run : SolanaM _)

/-- First walk: what this position frees and what it owes. -/
@[noinline] def addUp (m f i run : UInt64) : SolanaM Unit := do
  let lp := legPtrAt f i
  let q ← readPosition m lp 0
  let w ← runAdd ⟨← Run.get_free run, ← Run.get_debt run⟩ q
  Run.set_free run w.free
  Run.set_debt run w.debt

/-- Second walk: settle, pay the debt, fill the lock. A place without units and gain is free again.
    Returns what is still unpaid. -/
@[noinline] def settleAndPay (m f i run : UInt64) : SolanaM UInt64 := do
  let lp := legPtrAt f i
  let q ← readPosition m lp 0
  let (pool, trader, debt, free, spare) ← runPay (← Run.get_free run) (← Run.get_spare run) q
  Run.set_free run free
  Run.set_spare run spare
  writePool m pool
  writeTrader lp trader
  freeLegIfEmpty f i
  return debt

/-- Second walk: close a position with an unpaid debt. -/
@[noinline] def closePosition (m f i run debt : UInt64) : SolanaM Unit := do
  let lp := legPtrAt f i
  let side ← Leg.get_side lp
  let q ← readPosition m lp (← Run.get_slot run)
  let (pool, own, rest, active) ← runClose { q with debt }
  writePool m pool
  Market.set_buffer m rest.buffer
  Market.set_cumBadDebtPaid m rest.bufferPaidEver
  Market.set_activeLegs m rest.openPositions
  Market.set_status m (if active then STATUS_ACTIVE else STATUS_WINDDOWN)
  Market.set_oiLong (ownSide m side) own.contracts
  Market.set_rawBasisLong (ownSide m side) own.units
  Market.set_adlLong (ownSide m side) (← runIndex own.contracts own.units)
  Market.set_oiLong (otherSide m side) rest.contracts
  Market.set_adlLong (otherSide m side) (← runIndex rest.contracts rest.units)
  zeroWordsLoop lp 0 (Leg.size >>> 3)

/-- The account is a market of this dex with a higher number than the one before, and the portfolio has a position in
    it. Returns that position's place. -/
@[noinline] def checkMarket (mkt f run : UInt64) : SolanaM UInt64 := do
  AccountView.requireNonDup mkt PErr.aliasedAccounts
  SolanaM.require ((← AccountView.lamports mkt) != 0) Err.accountNotRentExempt
  SolanaM.require (← AccountView.isWritable mkt) Err.invalidAccountData
  SolanaM.require (← pubkeyEq (AccountView.ownerPtr mkt) (← Run.get_pid run)) Err.illegalOwner
  SolanaM.require ((← AccountView.dataLen mkt) == Market.size) Err.invalidAccountData
  let m := AccountView.dataPtr mkt
  SolanaM.require ((← Market.get_magic m) == MAGIC_MARKET) PErr.invalidMagic
  SolanaM.require (← pubkeyEq (m + Market.dexOff) (← Run.get_dexKey run)) PErr.dexMismatch
  let number ← Market.get_marketId m
  SolanaM.require ((← Run.get_last run) < number) PErr.marketMismatch
  Run.set_last run number
  let i ← findLegLoop f number 0
  SolanaM.require (i < MAX_LEGS) PErr.legNotFound
  SolanaM.require (← pubkeyEq (legPtrAt f i + Leg.marketOff) (AccountView.keyPtr mkt)) PErr.marketMismatch
  return i

/-! ### The two walks -/

theorem next {n i : UInt64} (h : ¬ i ≥ n) : (n - (i + 1)).toNat < (n - i).toNat := by
  have hlt : i.toNat < n.toNat := Nat.lt_of_not_ge fun hge => h (UInt64.le_iff_toNat_le.mpr hge)
  have h1 : (1 : UInt64).toNat = 1 := rfl
  have hn := n.toNat_lt
  have hadd : (i + 1).toNat = i.toNat + 1 := by rw [UInt64.toNat_add, h1]; exact Nat.mod_eq_of_lt (by omega)
  rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by omega)),
      UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by omega)), hadd]
  omega

def firstWalk (mkt f run n i : UInt64) : SolanaM Unit := do
  if h : i ≥ n then return ()
  else
    AccountView.requireNonDup mkt PErr.aliasedAccounts
    let at_ ← checkMarket mkt f run
    addUp (AccountView.dataPtr mkt) f at_ run
    firstWalk (← AccountView.nextCursor mkt) f run n (i + 1)
termination_by (n - i).toNat
decreasing_by exact next h

def secondWalk (mkt f run n i : UInt64) : SolanaM Unit := do
  if h : i ≥ n then return ()
  else
    AccountView.requireNonDup mkt PErr.aliasedAccounts
    let at_ ← findLegLoop f (← Market.get_marketId (AccountView.dataPtr mkt)) 0
    SolanaM.require (at_ < MAX_LEGS) PErr.legNotFound
    let unpaid ← settleAndPay (AccountView.dataPtr mkt) f at_ run
    if unpaid != 0 then closePosition (AccountView.dataPtr mkt) f at_ run unpaid
    secondWalk (← AccountView.nextCursor mkt) f run n (i + 1)
termination_by (n - i).toNat
decreasing_by exact next h

/-- The program id stands behind the last account and the data. -/
def skip (cur n i : UInt64) : SolanaM UInt64 := do
  if h : i ≥ n then return cur else skip (← AccountView.nextCursor cur) n (i + 1)
termination_by (n - i).toNat
decreasing_by exact next h

/-- Sum of one number over all 8 places. An empty place holds zeros. -/
def sumLegs (f off i acc : UInt64) : SolanaM UInt64 := do
  if h : i ≥ 8 then return acc
  else sumLegs f off (i + 1) (← checkedAdd64 acc (← loadU64 (legPtrAt f i) off))
termination_by (8 - i).toNat
decreasing_by exact next h
def countLegs (f i acc : UInt64) : SolanaM UInt64 := do
  if h : i ≥ 8 then return acc
  else countLegs f (i + 1) (if (← Leg.get_active (legPtrAt f i)) != 0 then acc + 1 else acc)
termination_by (8 - i).toNat
decreasing_by exact next h

@[noinline] def checkHead (dex pfl pid : UInt64) : SolanaM Unit := do
  SolanaM.require ((← AccountView.lamports dex) != 0) Err.accountNotRentExempt
  SolanaM.require ((← AccountView.lamports pfl) != 0) Err.accountNotRentExempt
  SolanaM.require (← AccountView.isWritable pfl) Err.invalidAccountData
  SolanaM.require (← pubkeyEq (AccountView.ownerPtr dex) pid) Err.illegalOwner
  SolanaM.require (← pubkeyEq (AccountView.ownerPtr pfl) pid) Err.illegalOwner
  SolanaM.require ((← AccountView.dataLen dex) == Dex.size) Err.invalidAccountData
  SolanaM.require ((← AccountView.dataLen pfl) == PflOff.size) Err.invalidAccountData
  SolanaM.require ((← Dex.get_magic (AccountView.dataPtr dex)) == MAGIC_DEX) PErr.invalidMagic
  let f := AccountView.dataPtr pfl
  SolanaM.require ((← PortfolioHeader.get_magic f) == MAGIC_PORTFOLIO) PErr.invalidMagic
  SolanaM.require (← pubkeyEq (f + PortfolioHeader.dexOff) (AccountView.keyPtr dex)) PErr.dexMismatch

/-- Both calls. The data decide which one: `[10]` or `[12, 0]`. -/
def handle (input : Ptr) : SolanaM Unit := do
  let n ← Input.numAccounts input
  SolanaM.require (2 ≤ n && n ≤ 10) Err.notEnoughAccountKeys
  let dex := Input.firstAccount input
  AccountView.requireNonDup dex PErr.aliasedAccounts
  let pfl ← AccountView.nextCursor dex
  AccountView.requireNonDup pfl PErr.aliasedAccounts
  let first ← AccountView.nextCursor pfl
  let data ← skip first (n - 2) 0
  let len ← loadU64 data 0
  let op ← loadU8 data 8
  let forBroke := op == IxOp.liquidate
  if forBroke then
    SolanaM.require (len == 2) Err.invalidInstructionData
    SolanaM.require ((← loadU8 data 9) == 0) Err.invalidInstructionData
  else SolanaM.require (op == IxOp.refreshLeg && len == 1) Err.invalidInstructionData
  let pid := data + 8 + len
  checkHead dex pfl pid
  let f := AccountView.dataPtr pfl
  SolanaM.require ((← countLegs f 0 0) == n - 2) PErr.stalePortfolioLeg
  let run ← stackAlloc Run.size
  Run.set_free run (← PortfolioHeader.get_capital f)
  Run.set_debt run 0
  Run.set_last run 0
  Run.set_slot run (← Kernels.getClockSlot)
  Run.set_pid run pid
  Run.set_dexKey run (AccountView.keyPtr dex)
  firstWalk first f run (n - 2) 0
  let free ← Run.get_free run
  let debt ← Run.get_debt run
  if forBroke then SolanaM.require (free < debt) PErr.positionHealthy
  else SolanaM.require (debt ≤ free && debt != most) PErr.insufficientMargin
  Run.set_spare run (excess free debt)
  secondWalk first f run (n - 2) 0
  -- `spare` is 0 if something was broke: then all free money went into debts
  PortfolioHeader.set_capital f (← Run.get_spare run)
  PortfolioHeader.set_totalLockedMm f (← sumLegs f Leg.lockedMmOff 0 0)
  PortfolioHeader.set_totalMm f (← sumLegs f Leg.cachedMmOff 0 0)
  PortfolioHeader.set_totalIm f (← sumLegs f Leg.cachedImOff 0 0)

end Percolator.Core.Impl.PortfolioCall
