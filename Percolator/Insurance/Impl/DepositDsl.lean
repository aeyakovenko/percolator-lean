import LeanSVM.Svm.AccountsMacro
import LeanSVM.Verify.DslBoundCpiExt
import LeanSVM.Verify.DslWritesExt
import Percolator.Insurance.Impl.Queries

/-!
# Percolator.Insurance.Impl.DepositDsl

Op 1 `Deposit`, as one declared handler: `deposit` names the accounts and their checks, what is read
(`depositRead`), the share price (`depositPrice`), the fields written and the call into Core (`depositCpi`).
-/

namespace Percolator.InsuranceModule

open LeanSVM LeanSVM.Input LeanSVM.CPI Percolator
open LeanSVM.Verify (Query Pubkey splTokenProgId splToken2022ProgId)
open LeanSVM.Verify.VerifiedHandler LeanSVM.Verify.VerifiedCpiHandler LeanSVM.Verify.DslBoundCpiExt
open LeanSVM.Verify.DslPubkeyQuery

accounts Deposit := pool, receipt, owner, dex, mkt, src, mint, vault, token, core

/-- Everything Op 1 reads before it prices the deposit. -/
structure DepositRead where
  amount : UInt64
  minShares : UInt64
  /-- Liquid cash backing the pool: market `insurance`, or `buffer` for a buffer pool. -/
  nav : UInt64
  total : UInt64
  shares : UInt64
  oldMin : UInt64
  op : UInt8
  poolKey : Pubkey
  ownerKey : Pubkey

/-- What Op 1 commits. -/
structure DepositPlan where
  minted : UInt64
  newTotal : UInt64
  newShares : UInt64

open Deposit LeanSVM.Verify.Query in
@[inline] def depositRead : Query (Fin 10) 17 DepositRead := do
  check (!(← same (.account core) .program)) IErr.progMismatch
  check (← same (.account dex) (.field pool InsPoolOff.dex)) IErr.dexMismatch
  check (← same (.account mkt) (.field pool InsPoolOff.market)) IErr.mktMismatch
  check (← same (.account mint) (.field pool InsPoolOff.quoteMint)) IErr.mintMismatch
  check ((← word pool InsPoolOff.marketId) == (← word mkt MktOff.marketId)) PErr.marketMismatch
  check ((← byte mkt MktOff.status) == STATUS_ACTIVE) PErr.invalidStatus
  check ((← keyEqConst (.account token) splTokenProgId) ||
    (← keyEqConst (.account token) splToken2022ProgId)) PErr.invalidTokenProg
  let kind ← byte pool InsPoolOff.poolKind
  -- An insurance pool takes no deposit while its cash is fronted: new shares would be diluted (#252).
  check ((← word mkt MktOff.insFronted) == 0 || kind != 0) PErr.nonzeroState
  let nav ← word mkt (poolCashOff kind)
  check ((← size receipt) == InsRecOff.size) Err.invalidAccountData
  let shares ← word receipt InsRecOff.shares
  let magic ← tag receipt InsRecOff.magic
  branch (magic == 0)
    (do -- First use: the receipt signs, and every balance and exit field is still zero.
      check (← signer receipt) Err.missingRequiredSignature
      check ((shares ||| (← word receipt InsRecOff.pendingWithdrawShares) |||
        (← word receipt InsRecOff.withdrawUnlockSlot) ||| (← word receipt InsRecOff.withdrawRequestSlot) |||
        (← word receipt InsRecOff.exitCapPayout)) == 0) Err.invalidAccountData)
    (do
      check (magic == MAGIC_INS_RECPT) PErr.invalidMagic
      check (← same (.field receipt InsRecOff.pool) (.account pool)) IErr.poolMismatch
      check (← same (.field receipt InsRecOff.owner) (.account owner)) PErr.ownerMismatch)
  let amount ← arg 1
  check (amount > 0) PErr.invalidParams
  return { amount, nav, shares
           minShares := ← arg 9
           total := ← word pool InsPoolOff.totalShares
           oldMin := ← word receipt InsRecOff.minShares
           op := poolDepositOp kind
           poolKey := ← readKey pool
           ownerKey := ← readKey owner }

open LeanSVM.Verify.Query in
/-- The first deposit locks `DEAD_INS_SHARES`. Later ones mint `floor (amount * total / nav)`. -/
@[inline] def depositPrice (a : DepositRead) (_slot : UInt64) : Scalar DepositPlan := do
  let minted ← Scalar.ite (a.total == 0)
    (do
      Scalar.require (a.amount > DEAD_INS_SHARES) PErr.invalidParams
      return a.amount - DEAD_INS_SHARES)
    (do
      Scalar.require (a.nav > 0) IErr.poolWipedOut
      Scalar.mulDiv a.amount a.total a.nav)
  Scalar.require (minted > 0) PErr.invalidParams
  Scalar.require (minted >= a.minShares) IErr.minSharesNotMet
  let newTotal ← Scalar.ite (a.total == 0) (Scalar.add a.nav a.amount) (Scalar.add a.total minted)
  let newShares ← Scalar.add a.shares minted
  return { minted, newTotal, newShares }

open Deposit in
/-- Core `DepositInsurance(amount)` / `DepositBuffer(amount)`, forwarding the owner's signature. -/
@[inline] def depositCpi : BoundCpiSpecExt (Fin 10) DepositRead DepositPlan :=
  -- 544 bytes hold the instruction, metas and infos of seven accounts. The 9 data bytes get 72: the compiler
  -- refuses a stack size that equals another constant of the handler, such as 16.
  .unsigned (.field pool InsPoolOff.percolatorProg) core 544 72
    (fun a _ _ => .u8 a.op <| .u64 a.amount .nil)
    (fun _ _ _ =>
      .cons dex true false <| .cons mkt true false <| .cons owner false true <|
      .cons src true false <| .cons mint false false <| .cons vault true false <|
      .cons token false false .nil)
    IErr.progMismatch

open Deposit in
/-- Op 1 (`Deposit`): deposit `amount` quote tokens for at least `minShares` pool shares.
    Accounts: `pool (W), receipt (W), owner (S), dex (W), mkt (W), src (W), mint, vault (W), token, core`.
    Ix data: `[1, amount:u64, minShares:u64]`. An unused receipt also signs. More than ten accounts are refused. -/
@[inline] def deposit : VerifiedCpiHandler2 (Fin 10) 17 DepositRead DepositPlan where
  first := pool
  second := receipt
  specs := [
    (pool, { writable := true, owner := .program, minSize := InsPoolOff.size,
             tag := some (InsPoolOff.magic, MAGIC_INS_POOL), errTag := PErr.invalidMagic }),
    (receipt, { writable := true, owner := .program, minSize := InsRecOff.size }),
    (owner, { signer := true }),
    (dex, { writable := true }),
    (mkt, { writable := true, owner := .account core, minSize := MktOff.size,
            tag := some (MktOff.magic, MAGIC_MARKET), errTag := PErr.invalidMagic }),
    (src, { writable := true }),
    (vault, { writable := true })]
  distinct := [(pool, receipt)]
  read := depositRead
  compute := depositPrice
  fields₁ := fun _ _ b => .put InsPoolOff.totalShares b.newTotal .nil
  fields₂ := fun a slot b =>
    .put InsRecOff.magic MAGIC_INS_RECPT.toUInt64 <| .put InsRecOff.shares b.newShares <|
    .putPubkey InsRecOff.pool a.poolKey <| .putPubkey InsRecOff.owner a.ownerKey <|
    .put InsRecOff.lastDepositSlot slot <| .put InsRecOff.startSlot slot <|
    .put InsRecOff.minShares (if a.shares == 0 || a.oldMin > b.newShares then b.newShares else a.oldMin) .nil
  after := fun a slot b p => do
    depositCpi.toAfter a slot b p
    log64 EVT_INS_DEPOSIT a.amount b.minted b.newTotal a.nav

def handleDeposit (input : Ptr) : SolanaM Unit :=
  LeanSVM.Verify.CheckedDispatch.exactly Deposit.count (fun input =>
    unroll_entry [depositCpi, BoundCpiSpecExt.toAfter, BoundCpiSpecExt.unsigned, invokeBoundExt, requireProgTarget,
      keyPtrExt, IxBytes.u8, IxBytes.u64, IxBytes.nil, BoundEntries.cons, BoundEntries.nil, PdaSpecN.withOpt]
      (deposit.entry LeanSVM.getClockSlot PErr.aliasedAccounts input)) (input := input)

end Percolator.InsuranceModule
