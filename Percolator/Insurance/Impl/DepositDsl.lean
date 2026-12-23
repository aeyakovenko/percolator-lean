import LeanSVM.Math
import LeanSVM.Verify.QueryCpiUpdate
import Percolator.Insurance.Impl.Queries

/-!
# Percolator.Insurance.Impl.DepositDsl

Op 1 `Deposit` (`handleDepositK`): `Query` guards and `Scalar` pricing (`depositPrefix`), then the two-account
`Query.CpiUpdate2` commit (`depositAction`). Hand-written: the first-use receipt stores in `depositPrefix`, the
`u32` bucket store and the Core CPI in `depositAfter`.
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

open DepositPos LeanSVM.Verify.Query in
/-- Declarative NAV read for Op 1 (`Deposit`), retaining `@[noinline] depositNav`. -/
@[inline] def depositNavQ (kind : UInt8) : LeanSVM.Verify.Query DepositPos 0 UInt64 :=
  specialize
    (branch (kind == 0)
      (do
        let ins ← word mkt MktOff.insurance
        let fronted ← word mkt MktOff.insFronted
        check (fronted == 0) PErr.nonzeroState
        Pure.pure ins)
      (word mkt MktOff.buffer))
    (fun p => depositNav kind (AccountView.dataPtr (p.slot mkt))) rfl

open DepositPos LeanSVM.Verify.Query in
/-- Pre-`minShares` guards and `amount` decode for Op 1 (`Deposit`). -/
@[inline] def depositPreMinQ : LeanSVM.Verify.Query DepositPos 0 UInt64 := do
  check (← writable pool) Err.invalidAccountData
  check (← writable receipt) Err.invalidAccountData
  check (← signer owner) Err.missingRequiredSignature
  check (← writable dex) Err.invalidAccountData
  check (← writable mkt) Err.invalidAccountData
  check (← writable src) Err.invalidAccountData
  check (← writable vault) Err.invalidAccountData
  specialize (do
    check (← same (.owner pool) .program) Err.illegalOwner
    check ((← size pool) >= InsPoolOff.size) Err.invalidAccountData
    check ((← tag pool InsPoolOff.magic) == MAGIC_INS_POOL) PErr.invalidMagic)
    (fun p => checkInsPool (p.slot pool) p.pid) rfl
  queryCheckTokenOr2022 token PErr.invalidTokenProg
  let amount ← argAt 1
  check (amount > 0) PErr.invalidParams
  return amount

open DepositPos LeanSVM.Verify.Query in
/-- Optional `minShares` slippage floor (`0` for the legacy 9-byte ix). -/
@[inline] def depositMinSharesQ : LeanSVM.Verify.Query DepositPos 0 UInt64 := do
  let ixL ← ixLen
  branch (ixL >= 17) (argAt 9) (Pure.pure 0)

open DepositPos LeanSVM.Verify.Query in
/-- Pool, market, NAV, and receipt-header guards for Op 1 (`Deposit`): returns `(nav, totSh)`. -/
@[inline] def depositPostMinQ (kind : UInt8) :
    LeanSVM.Verify.Query DepositPos 0 (UInt64 × UInt64) := do
  check (← same (.account core) (.field pool InsPoolOff.percolatorProg)) IErr.progMismatch
  check (← same (.account dex) (.field pool InsPoolOff.dex)) IErr.dexMismatch
  check (← same (.account mkt) (.field pool InsPoolOff.market)) IErr.mktMismatch
  check (← same (.account mint) (.field pool InsPoolOff.quoteMint)) IErr.mintMismatch
  check (← same (.owner mkt) (.account core)) Err.illegalOwner
  check ((← size mkt) >= MktOff.size) Err.invalidAccountData
  check ((← tag mkt MktOff.magic) == MAGIC_MARKET) PErr.invalidMagic
  specialize (do
    let pId ← word pool InsPoolOff.marketId
    let mId ← word mkt MktOff.marketId
    check (pId == mId) PErr.marketMismatch)
    (fun p => requireMarketId (AccountView.dataPtr (p.slot pool))
      (AccountView.dataPtr (p.slot mkt))) rfl
  check ((← byte mkt MktOff.status) == STATUS_ACTIVE) PErr.invalidStatus
  -- Live NAV before the CPI. `kind = 0` requires `mkt.insFronted == 0` (Issue #252).
  let nav ← depositNavQ kind
  check (← same (.owner receipt) .program) Err.illegalOwner
  check ((← size receipt) == InsRecOff.size) Err.invalidAccountData
  let totSh ← word pool InsPoolOff.totalShares
  return (nav, totSh)

/-- Minted share count and updated pool total from `depositMintS`. -/
structure DepositMintVals where
  minted   : UInt64
  newTotSh : UInt64

open LeanSVM.Verify.Query in
/-- Shares minted by Op 1 (`Deposit`), the new pool total and the slippage check. -/
@[inline] def depositMintSpec (kind : UInt8) (mData : Ptr) (totSh nav amount minShares : UInt64) :
    Scalar DepositMintVals := do
  let minted ← Scalar.ite (totSh == 0)
    (do
      Scalar.require (amount > DEAD_INS_SHARES) PErr.invalidParams
      return amount - DEAD_INS_SHARES)
    (do
      Scalar.require (nav > 0) IErr.poolWipedOut
      let m ← (Scalar.mulDiv amount totSh nav).specialize (depositMintShares kind mData amount totSh nav) rfl
      Scalar.require (m > 0) PErr.invalidParams
      return m)
  let newTotSh ← Scalar.ite (totSh == 0) (Scalar.add nav amount) (Scalar.add totSh minted)
  Scalar.require (minted >= minShares) IErr.minSharesNotMet
  return ⟨minted, newTotSh⟩

open LeanSVM.Verify.Query in
/-- `depositMintSpec`, compiled from its unrolled body. -/
@[inline] def depositMintS (kind : UInt8) (mData : Ptr) (totSh nav amount minShares : UInt64) :
    Scalar DepositMintVals :=
  ⟨unroll_entry_flat (depositMintSpec kind mData totSh nav amount minShares).run,
    (depositMintSpec kind mData totSh nav amount minShares).eval,
    fun s => (congrFun (LeanSVM.Verify.DslEvent.verifiedBody_eq _ _) s).trans
      ((depositMintSpec kind mData totSh nav amount minShares).valid s)⟩

open DepositPos LeanSVM.Verify.Query in
/-- Read `receipt.magic` to dispatch fresh-init vs existing-receipt validation. -/
@[inline] def depositReceiptMagicQ : LeanSVM.Verify.Query DepositPos 0 UInt32 :=
  tag receipt InsRecOff.magic

open DepositPos LeanSVM.Verify.Query in
/-- A fresh `InsReceipt` must sign its own first-use initialisation. -/
@[inline] def depositFreshReceiptQ : LeanSVM.Verify.Query DepositPos 0 Unit := do
  check (← signer receipt) Err.missingRequiredSignature

open DepositPos LeanSVM.Verify.Query in
/-- Existing `InsReceipt` magic, pool, and owner validation. -/
@[inline] def depositExistingReceiptQ (rMagic : UInt32) :
    LeanSVM.Verify.Query DepositPos 0 Unit := do
  check (rMagic == MAGIC_INS_RECPT) PErr.invalidMagic
  check (← same (.field receipt InsRecOff.pool) (.account pool)) IErr.poolMismatch
  check (← same (.field receipt InsRecOff.owner) (.account owner)) PErr.ownerMismatch

open DepositPos LeanSVM.Verify.Query in
/-- Read receipt share balance and `minShares` after init/check, and build `DepositPlan`. -/
@[inline] def depositPostReceiptQ (amount minted newTotSh nav : UInt64) :
    LeanSVM.Verify.Query DepositPos 0 DepositPlan := do
  let oldRecSh ← word receipt InsRecOff.shares
  let oldMin ← word receipt InsRecOff.minShares
  let newRecSh ← add oldRecSh minted
  return ⟨amount, minted, newTotSh, nav, oldRecSh, oldMin, newRecSh⟩

/-- Every guard of Op 1, the share pricing and the first-use receipt initialisation, in order. -/
@[inline] def depositPrefix (kind : UInt8) (cur : LeanSVM.Verify.Query.Cursor DepositPos) :
    SolanaM DepositPlan := do
  let amount ← depositPreMinQ.run cur
  let minShares ← depositMinSharesQ.run cur
  let (nav, totSh) ← (depositPostMinQ kind).run cur
  let mData := AccountView.dataPtr (cur.slot .mkt)
  let m ← (depositMintS kind mData totSh nav amount minShares).run
  let rData := AccountView.dataPtr (cur.slot .receipt)
  let rMagic ← depositReceiptMagicQ.run cur
  if rMagic == 0 then
    depositFreshReceiptQ.run cur
    zeroWords rData 0 (InsRecOff.size >>> 3)
    storeU32 rData InsRecOff.magic MAGIC_INS_RECPT
    pubkeyCopy (rData + InsRecOff.pool) (AccountView.keyPtr (cur.slot .pool))
    pubkeyCopy (rData + InsRecOff.owner) (AccountView.keyPtr (cur.slot .owner))
  else
    (depositExistingReceiptQ rMagic).run cur
  (depositPostReceiptQ amount m.minted m.newTotSh nav).run cur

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
  SolanaM.require (n >= 10) Err.invalidInstructionData
  SolanaM.require (ix.len == 9 || ix.len >= 17) Err.invalidInstructionData
  let (pool, receipt, owner, dex, mkt, srcTok, mint, vaultPda, tokProg, percProg) ←
    poolAccounts10 pool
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
  let cur : LeanSVM.Verify.Query.Cursor DepositPos := (LeanSVM.Verify.Query.Cursor.fixed slot ix progId)
  let g ← depositPrefix kind cur
  (depositAction kind g).run getClockSlot cur

end Percolator.InsuranceModule
