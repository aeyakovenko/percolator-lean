import LeanSVM.Math
import LeanSVM.Verify.QueryCpiUpdate
import LeanSVM.Verify.Token2022Specs
import Percolator.Insurance.Impl.Helpers

/-!
# Percolator.Insurance.Impl.DepositDsl

Op 1 `Deposit` (`handleDepositK`): an imperative guard, pricing and receipt-init prefix (`depositPrefix`),
then the two-account `Query.CpiUpdate2` commit (`depositAction`) whose continuation makes the Core CPI.
-/

namespace Percolator.InsuranceModule

open LeanSVM
open LeanSVM.Input
open LeanSVM.Math
open LeanSVM.CPI
open Percolator

@[noinline] def depositNav (kind : UInt8) (mData : Ptr) : SolanaM UInt64 := do
  if kind == 0 then
    let ins     ← loadU64 mData MktOff.insurance
    let fronted ← loadU64 mData MktOff.insFronted
    -- Issue #252: block insurance-pool LP deposits while `insFronted > 0` so new LPs cannot suffer
    -- instant `I+F` vs `I` cash-out dilution AND cannot front-run senior repayments of `insFronted`.
    SolanaM.require (fronted == 0) PErr.nonzeroState
    pure ins
  else loadU64 mData MktOff.buffer

/-- Non-dilutive share mint for subsequent deposits (`totSh > 0`): `depositNav` enforces
    `mkt.insFronted == 0` for `kind == 0`, so `nav == I` (or `B` for `kind == 1`) fits in `UInt64`
    and `floor(amount * totSh / nav)` is exact with zero `insFronted` dilution (`#252`). -/
@[noinline] def depositMintShares (_kind : UInt8) (_mData : Ptr) (amount totSh nav : UInt64) : SolanaM UInt64 :=
  mulDiv64 amount totSh nav

inductive DepositPos where
  | pool | receipt | owner | dex | mkt | src | mint | vault | token | core

/-- What the guard stage of Op 1 hands to the commit. -/
structure DepositPlan where
  amount : UInt64
  minted : UInt64
  newTotSh : UInt64
  nav : UInt64
  oldRecSh : UInt64
  oldMin : UInt64
  newRecSh : UInt64

/-- Every guard of Op 1, the share pricing and the first-use receipt initialisation, in order. -/
@[inline] def depositPrefix (kind : UInt8) (cur : LeanSVM.Verify.Query.Cursor DepositPos) :
    SolanaM DepositPlan := do
  let pool := cur.slot .pool
  let receipt := cur.slot .receipt
  let owner := cur.slot .owner
  let dex := cur.slot .dex
  let mkt := cur.slot .mkt
  let srcTok := cur.slot .src
  let mint := cur.slot .mint
  let vaultPda := cur.slot .vault
  let tokProg := cur.slot .token
  let percProg := cur.slot .core
  let ix := cur.ix
  let progId := cur.pid
  SolanaM.require (← AccountView.isWritable pool) Err.invalidAccountData
  SolanaM.require (← AccountView.isWritable receipt) Err.invalidAccountData
  SolanaM.require (← AccountView.isSigner owner) Err.missingRequiredSignature
  SolanaM.require (← AccountView.isWritable dex) Err.invalidAccountData
  SolanaM.require (← AccountView.isWritable mkt) Err.invalidAccountData
  SolanaM.require (← AccountView.isWritable srcTok) Err.invalidAccountData
  SolanaM.require (← AccountView.isWritable vaultPda) Err.invalidAccountData
  checkInsPool pool progId
  LeanSVM.Token2022.checkTokenOr2022ProgWithErr tokProg PErr.invalidTokenProg

  let amount ← loadU64 ix.ptr 1
  SolanaM.require (amount > 0) PErr.invalidParams
  -- Optional slippage floor (`0` for the legacy 9-byte ix), only READ here and enforced after pricing.
  let minShares ← if ix.len >= 17 then loadU64 ix.ptr 9 else pure 0

  let pData := AccountView.dataPtr pool
  SolanaM.require (← pubkeyEq (AccountView.keyPtr percProg) (pData + InsPoolOff.percolatorProg)) IErr.progMismatch
  SolanaM.require (← pubkeyEq (AccountView.keyPtr dex)      (pData + InsPoolOff.dex))            IErr.dexMismatch
  SolanaM.require (← pubkeyEq (AccountView.keyPtr mkt)      (pData + InsPoolOff.market))         IErr.mktMismatch
  SolanaM.require (← pubkeyEq (AccountView.keyPtr mint)     (pData + InsPoolOff.quoteMint))      IErr.mintMismatch

  SolanaM.require (← pubkeyEq (AccountView.ownerPtr mkt) (AccountView.keyPtr percProg)) Err.illegalOwner
  SolanaM.require ((← AccountView.dataLen mkt) >= MktOff.size) Err.invalidAccountData
  let mData := AccountView.dataPtr mkt
  SolanaM.require ((← loadU32 mData MktOff.magic) == MAGIC_MARKET) PErr.invalidMagic
  requireMarketId pData mData
  SolanaM.require ((← loadU8 mData MktOff.status) == STATUS_ACTIVE) PErr.invalidStatus

  -- Read live NAV BEFORE CPI (`kind = 0` enforces `mkt.insFronted == 0` per Issue `#252`).
  let nav ← depositNav kind mData

  SolanaM.require (← pubkeyEq (AccountView.ownerPtr receipt) progId) Err.illegalOwner
  SolanaM.require ((← AccountView.dataLen receipt) == InsRecOff.size) Err.invalidAccountData
  let rData := AccountView.dataPtr receipt

  -- Mint shares at live liquid NAV (`I` with `F == 0`, or `B`), permanently locking `DEAD_INS_SHARES`
  -- pre-existing donated `nav`) on the first deposit! Computed (and slippage-checked) BEFORE any write.
  let totSh ← loadU64 pData InsPoolOff.totalShares
  let (minted, newTotSh) ←
    if totSh == 0 then do
      SolanaM.require (amount > DEAD_INS_SHARES) PErr.invalidParams
      let m := amount - DEAD_INS_SHARES
      let nTot ← checkedAdd64 nav amount
      pure (m, nTot)
    else do
      SolanaM.require (nav > 0) IErr.poolWipedOut
      let m ← depositMintShares kind mData amount totSh nav
      SolanaM.require (m > 0) PErr.invalidParams
      let nTot ← checkedAdd64 totSh m
      pure (m, nTot)
  SolanaM.require (minted >= minShares) IErr.minSharesNotMet

  -- Validate or fresh-initialize `InsReceipt` (zero-init on first use, dirty-buffer safe!)
  let rMagic ← loadU32 rData InsRecOff.magic
  if rMagic == 0 then
    SolanaM.require (← AccountView.isSigner receipt) Err.missingRequiredSignature
    zeroWords rData 0 (InsRecOff.size >>> 3)
    storeU32 rData InsRecOff.magic MAGIC_INS_RECPT
    pubkeyCopy (rData + InsRecOff.pool)  (AccountView.keyPtr pool)
    pubkeyCopy (rData + InsRecOff.owner) (AccountView.keyPtr owner)
  else
    SolanaM.require (rMagic == MAGIC_INS_RECPT) PErr.invalidMagic
    SolanaM.require (← pubkeyEq (rData + InsRecOff.pool)  (AccountView.keyPtr pool))  IErr.poolMismatch
    SolanaM.require (← pubkeyEq (rData + InsRecOff.owner) (AccountView.keyPtr owner)) PErr.ownerMismatch

  let oldRecSh ← loadU64 rData InsRecOff.shares
  let oldMin ← loadU64 rData InsRecOff.minShares
  let newRecSh ← checkedAdd64 oldRecSh minted
  return ⟨amount, minted, newTotSh, nav, oldRecSh, oldMin, newRecSh⟩

/-- Smallest share balance of the current risk period after this deposit. -/
@[inline] def depositNewMin (g : DepositPlan) : UInt64 :=
  if g.oldRecSh == 0 then g.newRecSh else if g.oldMin <= g.newRecSh then g.oldMin else g.newRecSh

@[inline] def depositPoolWrites (g : DepositPlan) : LeanSVM.Writes :=
  .put InsPoolOff.totalShares g.newTotSh .nil

/-- Latest start slot on every deposit, `minShares` tracks the smallest size of the risk period. -/
@[inline] def depositReceiptWrites (g : DepositPlan) (curSlot : UInt64) : LeanSVM.Writes :=
  .put InsRecOff.shares g.newRecSh <| .put InsRecOff.lastDepositSlot curSlot <|
  .put InsRecOff.startSlot curSlot <| .put InsRecOff.minShares (depositNewMin g) .nil

/-- Account metas, the CPI into Core `Op 8 DepositInsurance(amount)` (forwarding the `owner` signature)
    and the event. -/
@[inline] def depositCpiTail (kind : UInt8) (g : DepositPlan) (cur : LeanSVM.Verify.Query.Cursor DepositPos) :
    SolanaM Unit := do
  let accs7 ← stackAlloc 56
  storeU64 accs7 0  (cur.slot .dex)
  storeU64 accs7 8  (cur.slot .mkt)
  storeU64 accs7 16 (cur.slot .owner)
  storeU64 accs7 24 (cur.slot .src)
  storeU64 accs7 32 (cur.slot .mint)
  storeU64 accs7 40 (cur.slot .vault)
  storeU64 accs7 48 (cur.slot .token)
  cpiDepositInsurance (cur.slot .core) accs7 g.amount
    (poolDepositOp kind)
  log64 EVT_INS_DEPOSIT g.amount g.minted g.newTotSh g.nav

/-- The `u32` legacy bucket store, then the CPI tail. -/
@[inline] def depositAfter (kind : UInt8) (g : DepositPlan) (curSlot : UInt64)
    (cur : LeanSVM.Verify.Query.Cursor DepositPos) : SolanaM Unit := do
  let curBucket := (curSlot >>> 4) &&& 0xFFFFFFFF
  storeU32 (AccountView.dataPtr (cur.slot .receipt)) InsRecOff.lastDepositBucket curBucket.toUInt32
  depositCpiTail kind g cur

@[inline] def depositAction (kind : UInt8) (g : DepositPlan) :
    LeanSVM.Verify.Query.CpiUpdate2 DepositPos 0 Unit Unit where
  first := .pool
  second := .receipt
  read := Pure.pure ()
  compute := fun _ _ => ⟨Pure.pure (), .ok (), fun _ => rfl⟩
  fields₁ := fun _ _ _ => depositPoolWrites g
  fields₂ := fun _ curSlot _ => depositReceiptWrites g curSlot
  after := fun _ curSlot _ => depositAfter kind g curSlot

/-- Op 1 (`Deposit`): Permissionless LP deposit at liquid NAV (`I` for `kind = 0`, requiring
    `mkt.insFronted == 0` per Issue `#252`, or `B` for `kind = 1`).
    Accounts (10):
      `0. pool (W)`, `1. receipt (W)`, `2. owner (S)`, `3. dex (W)`, `4. mkt (W)`,
      `5. srcTok (W)`, `6. mint`, `7. vaultPda (W)`, `8. tokProg`, `9. percProg`.
    Ix data (9 bytes): `[1, amount:u64]`, optionally `[1, amount:u64, minShares:u64]` (≥ 17 bytes,
    the mint is checked against `minShares` BEFORE any state write or CPI). -/
def handleDepositK (kind : UInt8) (input : Ptr) : SolanaM Unit := do
  let (n, pool, ix, progId) ← parseIxOnly input
  SolanaM.require (n >= 10 && (ix.len == 9 || ix.len >= 17)) Err.invalidInstructionData
  let receipt  ← AccountView.nextCursor pool
  let owner    ← AccountView.nextCursor receipt
  let dex      ← AccountView.nextCursor owner
  let mkt      ← AccountView.nextCursor dex
  let srcTok   ← AccountView.nextCursor mkt
  let mint     ← AccountView.nextCursor srcTok
  let vaultPda ← AccountView.nextCursor mint
  let tokProg  ← AccountView.nextCursor vaultPda
  let percProg ← AccountView.nextCursor tokProg

  requireNonDup pool
  requireNonDup receipt
  requireNonDup owner
  requireNonDup dex
  requireNonDup mkt
  requireNonDup srcTok
  requireNonDup mint
  requireNonDup vaultPda
  requireNonDup tokProg
  requireNonDup percProg
  let slot (i : DepositPos) := match i with
    | .pool => pool
    | .receipt => receipt
    | .owner => owner
    | .dex => dex
    | .mkt => mkt
    | .src => srcTok
    | .mint => mint
    | .vault => vaultPda
    | .token => tokProg
    | .core => percProg
  let cur : LeanSVM.Verify.Query.Cursor DepositPos := ⟨slot, ix, progId⟩
  let g ← depositPrefix kind cur
  (depositAction kind g).run getClockSlot cur

end Percolator.InsuranceModule
