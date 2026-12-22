import LeanSVM.RecordAction
import LeanSVM.Verify.QueryClose
import LeanSVM.Verify.QueryCpiUpdate
import LeanSVM.Verify.Token2022Specs
import Percolator.Insurance.Impl.Helpers

/-!
# Percolator.Insurance.Impl.InsuranceDsl

Declarative `LeanSVM` specifications of the insurance pool instructions:
- Op 0 `InitPool` (guard/CPI prefix then `Query.Update`, `handleInitPool`)
- Op 2 `Withdraw` (`Query.CpiUpdate2`, `handleWithdrawK`)
- Op 3 `CloseReceipt` (`Query.Close`, `handleCloseReceipt`)
- Op 4 `RequestWithdraw` (`Query.Update`, `handleRequestWithdrawK`)
- Op 5 `CancelWithdraw` (`RecordAction`, `handleCancelWithdraw`)

Op 1 `Deposit` (`handleDepositK`) lives in `Percolator.Insurance.Impl.DepositDsl`.
-/

namespace Percolator.InsuranceModule

open LeanSVM
open LeanSVM.Input
open LeanSVM.Math
open LeanSVM.CPI
open Percolator

inductive WithdrawPos where
  | pool | receipt | owner | dex | mkt | dest | mint | vault | token | core

/-- Pure read bundle for Op 2 (`Withdraw`), collected entirely inside `withdrawQuery`. -/
structure WithdrawRead where
  burn : UInt64
  minPayout : UInt64
  curSh : UInt64
  totSh : UInt64
  cd : UInt64
  depSlot : UInt64
  delay : UInt64
  pendingSh : UInt64
  oldReqSlot : UInt64
  unlockSlot : UInt64
  exitCap : UInt64
  oldMin : UInt64
  ins : UInt64
  bump : UInt8
  wDex : Bool
  wMkt : Bool
  wDest : Bool
  wVault : Bool
  tokOk : Bool

/-- Pure post-clock plan for Op 2 (`Withdraw`), produced inside `withdrawCompute`. -/
structure WithdrawPlan where
  payout : UInt64
  capLimit : UInt64
  newTotSh : UInt64
  newRecSh : UInt64
  newMin : UInt64
  newPending : UInt64
  newReqSlot : UInt64
  newUnlock : UInt64
  newCap : UInt64

section WithdrawScalar
open LeanSVM.Verify.Query

@[inline] def queryIsTokenProg (i : WithdrawPos) : LeanSVM.Verify.Query WithdrawPos 9 Bool where
  run p := do
    let k := AccountView.keyPtr (p.slot i)
    let isSpl ← LeanSVM.Token2022.keyIsSplToken k
    let is2022 ← LeanSVM.Token2022.keyIsToken2022 k
    return isSpl || is2022
  eval x := .ok (decide (x.key i = LeanSVM.Verify.splTokenProgId ∨
    x.key i = LeanSVM.Verify.splToken2022ProgId))
  bounded _ := True
  valid h _ := by
    simp only [Bind.bind, SolanaM.bind, Pure.pure, SolanaM.pure, result]
    rw [(LeanSVM.Verify.Token2022Specs.keyIsSplToken_spec ..).mpr ⟨rfl, rfl⟩]
    dsimp only
    rw [(LeanSVM.Verify.Token2022Specs.keyIsToken2022_spec ..).mpr ⟨rfl, rfl⟩]
    have hk := h.key (.account i) trivial
    dsimp only [Key.ptr, Key.get] at hk
    rw [hk, Bool.decide_or]

@[inline] def mkWithdrawPlan (a : WithdrawRead) (capLimit livePayout : UInt64) : WithdrawPlan :=
  let payout := if livePayout <= capLimit then livePayout else capLimit
  let newRecSh := a.curSh - a.burn
  let newMin := if newRecSh == 0 then 0 else if a.oldMin <= newRecSh then a.oldMin else newRecSh
  let newTotSh := a.totSh - a.burn
  let newPending := if a.delay > 0 then a.pendingSh - a.burn else a.pendingSh
  let newReqSlot := if a.delay > 0 && newPending == 0 then 0 else a.oldReqSlot
  let newUnlock := if a.delay > 0 && newPending == 0 then 0 else a.unlockSlot
  let newCap := if a.delay > 0 then (if newPending == 0 then 0 else a.exitCap - capLimit) else a.exitCap
  ⟨payout, capLimit, newTotSh, newRecSh, newMin, newPending, newReqSlot, newUnlock, newCap⟩

@[inline] def withdrawComputeSpec (a : WithdrawRead) (slot : UInt64) : Scalar WithdrawPlan := do
  Scalar.when (a.cd > 0) do
    let cdUnlock ← Scalar.add a.depSlot a.cd
    Scalar.require (slot >= cdUnlock) IErr.cooldownActive
  let capLimit ← Scalar.ite (a.delay > 0)
    (do
      Scalar.require (a.pendingSh > 0) IErr.withdrawNotRequested
      Scalar.require (a.burn <= a.pendingSh) IErr.withdrawExceedsRequest
      Scalar.require (slot >= a.unlockSlot) IErr.withdrawTimerActive
      Scalar.mulDiv a.burn a.exitCap a.pendingSh)
    (Pure.pure 0xFFFFFFFFFFFFFFFF)
  let livePayout ← Scalar.mulDiv a.burn a.ins a.totSh
  let plan := mkWithdrawPlan a capLimit livePayout
  Scalar.require (plan.payout >= a.minPayout) IErr.minPayoutNotMet
  Scalar.when (plan.payout > 0) do
    Scalar.require a.wDex Err.invalidAccountData
    Scalar.require a.wMkt Err.invalidAccountData
    Scalar.require a.wDest Err.invalidAccountData
    Scalar.require a.wVault Err.invalidAccountData
    Scalar.require a.tokOk PErr.invalidTokenProg
  return plan

@[inline] def withdrawComputeRun (a : WithdrawRead) (slot : UInt64) : SolanaM WithdrawPlan := do
  let _ ← if a.cd > 0 then do
    let cdUnlock ← checkedAdd64 a.depSlot a.cd
    SolanaM.require (slot >= cdUnlock) IErr.cooldownActive
  else Pure.pure ()
  let capLimit ← if a.delay > 0 then do
    SolanaM.require (a.pendingSh > 0) IErr.withdrawNotRequested
    SolanaM.require (a.burn <= a.pendingSh) IErr.withdrawExceedsRequest
    SolanaM.require (slot >= a.unlockSlot) IErr.withdrawTimerActive
    mulDiv64 a.burn a.exitCap a.pendingSh
  else Pure.pure 0xFFFFFFFFFFFFFFFF
  let livePayout ← mulDiv64 a.burn a.ins a.totSh
  let plan := mkWithdrawPlan a capLimit livePayout
  SolanaM.require (plan.payout >= a.minPayout) IErr.minPayoutNotMet
  let _ ← if plan.payout > 0 then do
    SolanaM.require a.wDex Err.invalidAccountData
    SolanaM.require a.wMkt Err.invalidAccountData
    SolanaM.require a.wDest Err.invalidAccountData
    SolanaM.require a.wVault Err.invalidAccountData
    SolanaM.require a.tokOk PErr.invalidTokenProg
  else Pure.pure ()
  return plan

private theorem withdrawCompute_run_eq (a : WithdrawRead) (slot : UInt64) :
    (withdrawComputeSpec a slot).run = withdrawComputeRun a slot := by
  have hAssoc : ∀ {α β γ} (m : SolanaM α) (f : α → SolanaM β) (g : β → SolanaM γ),
      (m.bind f).bind g = m.bind (fun x => (f x).bind g) := by
    intro α β γ m f g
    funext s
    dsimp only [SolanaM.bind]
    cases m s
    all_goals rfl
  have hPure : ∀ {α β} (x : α) (f : α → SolanaM β), (SolanaM.pure x).bind f = f x :=
    fun _ _ => rfl
  have hIte : ∀ {α β} (p : Prop) [Decidable p] (t e : SolanaM α) (f : α → SolanaM β),
      (if p then t else e).bind f = if p then t.bind f else e.bind f := by
    intro α β p _ t e f
    split
    all_goals rfl
  simp only [withdrawComputeSpec, withdrawComputeRun, Scalar.when, Scalar.ite, Scalar.require,
    Scalar.add, Scalar.mulDiv, Scalar.bind, Scalar.pure, Bind.bind, Pure.pure, decide_eq_true_eq,
    hIte, hAssoc, hPure]

@[inline] def withdrawCompute (a : WithdrawRead) (slot : UInt64) : Scalar WithdrawPlan :=
  ⟨withdrawComputeRun a slot, (withdrawComputeSpec a slot).eval,
    fun s => withdrawCompute_run_eq a slot ▸ (withdrawComputeSpec a slot).valid s⟩

end WithdrawScalar

open WithdrawPos LeanSVM.Verify.Query in
@[inline] def withdrawQuery (kind : UInt8) : LeanSVM.Verify.Query WithdrawPos 9 WithdrawRead := do
  check (!(← same (.account pool) (.account receipt))) PErr.aliasedAccounts
  check (← writable pool) Err.invalidAccountData
  check (← writable receipt) Err.invalidAccountData
  check (← signer owner) Err.missingRequiredSignature
  specialize (do
    check (← same (.owner pool) .program) Err.illegalOwner
    check ((← size pool) >= InsPoolOff.size) Err.invalidAccountData
    check ((← tag pool InsPoolOff.magic) == MAGIC_INS_POOL) PErr.invalidMagic)
    (fun p => checkInsPool (p.slot pool) p.pid) rfl
  check (← same (.account core) (.field pool InsPoolOff.percolatorProg)) IErr.progMismatch
  check (← same (.account dex) (.field pool InsPoolOff.dex)) IErr.dexMismatch
  check (← same (.account mkt) (.field pool InsPoolOff.market)) IErr.mktMismatch
  check (← same (.account mint) (.field pool InsPoolOff.quoteMint)) IErr.mintMismatch
  check (← same (.owner receipt) .program) Err.illegalOwner
  check ((← size receipt) == InsRecOff.size) Err.invalidAccountData
  check ((← tag receipt InsRecOff.magic) == MAGIC_INS_RECPT) PErr.invalidMagic
  check (← same (.field receipt InsRecOff.pool) (.account pool)) IErr.poolMismatch
  check (← same (.field receipt InsRecOff.owner) (.account owner)) PErr.ownerMismatch
  let burn ← arg 1
  let ixL ← ixLen
  check (ixL == 9 || ixL >= 17) Err.invalidInstructionData
  let minPayout ← branch (ixL >= 17) (argAt 9) (Pure.pure 0)
  check (burn > 0) PErr.invalidParams
  let curSh ← word receipt InsRecOff.shares
  let totSh ← word pool InsPoolOff.totalShares
  check (curSh <= totSh) PErr.nonzeroState
  check (burn <= curSh) PErr.insufficientFunds
  check (totSh > 0) PErr.nonzeroState
  let cd ← word pool InsPoolOff.cooldownSlots
  let depSlot ← word receipt InsRecOff.lastDepositSlot
  let delay ← word pool InsPoolOff.withdrawDelaySlots
  let pendingSh ← word receipt InsRecOff.pendingWithdrawShares
  let oldReqSlot ← word receipt InsRecOff.withdrawRequestSlot
  let unlockSlot ← word receipt InsRecOff.withdrawUnlockSlot
  let exitCap ← word receipt InsRecOff.exitCapPayout
  let oldMin ← word receipt InsRecOff.minShares
  let bump ← byte pool InsPoolOff.bump
  let ins ← branch ((← same (.owner mkt) (.account core)) && (← size mkt) >= MktOff.size)
    (do
      branch ((← tag mkt MktOff.magic) == MAGIC_MARKET &&
          (← word mkt MktOff.marketId) == (← word pool InsPoolOff.marketId))
        (word mkt (poolCashOff kind))
        (Pure.pure 0))
    (Pure.pure 0)
  let wDex ← writable dex
  let wMkt ← writable mkt
  let wDest ← writable dest
  let wVault ← writable vault
  let tokOk ← queryIsTokenProg token
  return ⟨burn, minPayout, curSh, totSh, cd, depSlot, delay, pendingSh, oldReqSlot, unlockSlot, exitCap,
    oldMin, ins, bump, wDex, wMkt, wDest, wVault, tokOk⟩

@[inline] def withdrawPoolWrites (_a : WithdrawRead) (_slot : UInt64) (b : WithdrawPlan) :
    LeanSVM.Writes :=
  .put InsPoolOff.totalShares b.newTotSh .nil

@[inline] def withdrawReceiptWrites (_a : WithdrawRead) (_slot : UInt64) (b : WithdrawPlan) :
    LeanSVM.Writes :=
  .put InsRecOff.shares b.newRecSh <| .put InsRecOff.minShares b.newMin <|
  .put InsRecOff.pendingWithdrawShares b.newPending <| .put InsRecOff.withdrawRequestSlot b.newReqSlot <|
  .put InsRecOff.withdrawUnlockSlot b.newUnlock <| .put InsRecOff.exitCapPayout b.newCap .nil

@[inline] def withdrawAfter (kind : UInt8) (a : WithdrawRead) (_slot : UInt64) (b : WithdrawPlan)
    (p : LeanSVM.Verify.Query.Cursor WithdrawPos) : SolanaM Unit := do
  if b.payout > 0 then
    let accs7 ← stackAlloc 56
    storeU64 accs7 0  (p.slot .dex)
    storeU64 accs7 8  (p.slot .mkt)
    storeU64 accs7 16 (p.slot .pool)
    storeU64 accs7 24 (p.slot .dest)
    storeU64 accs7 32 (p.slot .mint)
    storeU64 accs7 40 (p.slot .vault)
    storeU64 accs7 48 (p.slot .token)
    cpiWithdrawInsurance (p.slot .core) accs7 b.payout (AccountView.keyPtr (p.slot .mkt))
      (AccountView.dataPtr (p.slot .pool) + InsPoolOff.cooldownSlots)
      (AccountView.dataPtr (p.slot .pool) + InsPoolOff.withdrawDelaySlots)
      a.bump (poolWithdrawOp kind) (poolTag kind)
  log64 EVT_INS_WITHDRAW a.burn b.payout b.newTotSh a.ins

@[inline] def withdrawAction (kind : UInt8) :
    LeanSVM.Verify.Query.CpiUpdate2 WithdrawPos 9 WithdrawRead WithdrawPlan where
  first := .pool
  second := .receipt
  read := withdrawQuery kind
  compute := withdrawCompute
  fields₁ := withdrawPoolWrites
  fields₂ := withdrawReceiptWrites
  after := withdrawAfter kind

/-- Op 2 (`Withdraw`): Permissionless LP share burn for cash-only pro-rata payout against live
    unencumbered `mkt.insurance` (`I`), working at ANY time — EVEN when `mkt.insFronted > 0`!
    Accounts (10):
      `0. pool (W)`, `1. receipt (W)`, `2. owner (S)`, `3. dex (W)`, `4. mkt (W)`,
      `5. destTok (W)`, `6. mint`, `7. vaultPda (W)`, `8. tokProg`, `9. percProg`.
    Ix data (9 bytes): `[2, burnShares:u64]`, optionally `[2, burnShares:u64, minPayout:u64]` (≥ 17 bytes).
    When `pool.withdrawDelaySlots > 0` the burn must be covered by a matured `RequestWithdraw`. -/
def handleWithdrawK (kind : UInt8) (input : Ptr) : SolanaM Unit := do
  let (n, pool, ix, progId) ← parseIxOnly input
  SolanaM.require (n >= 10) Err.invalidInstructionData
  let receipt  ← AccountView.nextCursor pool
  let owner    ← AccountView.nextCursor receipt
  let dex      ← AccountView.nextCursor owner
  let mkt      ← AccountView.nextCursor dex
  let destTok  ← AccountView.nextCursor mkt
  let mint     ← AccountView.nextCursor destTok
  let vaultPda ← AccountView.nextCursor mint
  let tokProg  ← AccountView.nextCursor vaultPda
  let percProg ← AccountView.nextCursor tokProg
  requireNonDup pool
  requireNonDup receipt
  requireNonDup owner
  requireNonDup dex
  requireNonDup mkt
  requireNonDup destTok
  requireNonDup mint
  requireNonDup vaultPda
  requireNonDup tokProg
  requireNonDup percProg
  let slot (i : WithdrawPos) := match i with
    | .pool => pool
    | .receipt => receipt
    | .owner => owner
    | .dex => dex
    | .mkt => mkt
    | .dest => destTok
    | .mint => mint
    | .vault => vaultPda
    | .token => tokProg
    | .core => percProg
  (withdrawAction kind).run getClockSlot ⟨slot, ix, progId⟩

inductive ClosePos where
  | receipt | owner

open ClosePos LeanSVM.Verify.Query in
@[inline] def closeQuery : LeanSVM.Verify.Query ClosePos 1 Unit := do
  check (!(← same (.account receipt) (.account owner))) PErr.aliasedAccounts
  check (← writable receipt) Err.invalidAccountData
  check (← writable owner) Err.invalidAccountData
  check (← signer owner) Err.missingRequiredSignature
  check (← same (.owner receipt) .program) Err.illegalOwner
  check ((← size receipt) == InsRecOff.size) Err.invalidAccountData
  check ((← tag receipt InsRecOff.magic) == MAGIC_INS_RECPT) PErr.invalidMagic
  check (← same (.field receipt InsRecOff.owner) (.account owner)) PErr.ownerMismatch
  check ((← word receipt InsRecOff.shares) == 0) IErr.sharesNonzero

@[inline] def closeWrites : LeanSVM.Writes :=
  .put 128 0 <| .put 120 0 <| .put 112 0 <| .put 104 0 <|
  .put 96 0 <| .put 88 0 <| .put 80 0 <| .put 72 0 <|
  .put 64 0 <| .put 56 0 <| .put 48 0 <| .put 40 0 <|
  .put 32 0 <| .put 24 0 <| .put 16 0 <| .put 8 0 <|
  .put 0 MAGIC_CLOSED.toUInt64 .nil

@[inline] def closeAction : LeanSVM.Verify.Query.Close ClosePos 1 Unit Unit where
  target := .receipt
  dest := .owner
  read := closeQuery
  compute := fun _ _ => ⟨Pure.pure (), .ok (), fun _ => rfl⟩
  fields := fun _ _ _ => closeWrites
  event := fun _ _ _ lam => ⟨EVT_INS_CLOSE, lam, 0, 0, 0⟩

/-- Op 3 (`CloseReceipt`): Permanently close an empty (`shares == 0`) `InsReceipt`,
    zeroing all bytes, stamping `MAGIC_CLOSED` ("DEAD"), and refunding 100% rent to `owner`.
    Accounts (2): `0. receipt (W)`, `1. owner (W, S)`.
    Ix data (1 byte): `[3]`. -/
def handleCloseReceipt (input : Ptr) : SolanaM Unit := do
  let (receipt, owner, ix, progId) ← parseStrict2 input PErr.aliasedAccounts
  let slot (i : ClosePos) := match i with
    | .receipt => receipt
    | .owner => owner
  closeAction.runNoClock ⟨slot, ix, progId⟩

inductive Pos where
  | pool | receipt | owner | mkt
open LeanSVM.Verify (Query)
open Pos LeanSVM.Verify.Query in
@[inline] def navQuote (kind : UInt8) : Query Pos 9 UInt64 :=
  branch (kind == 0)
    (do
      let ins ← word mkt MktOff.insurance
      let fronted ← word mkt MktOff.insFronted
      Pure.pure (satAdd64 ins fronted))
    (word mkt MktOff.buffer)

/-- Live cash NAV a queued exit is priced at: saturating `I + F` for an insurance pool, `B` for a buffer pool. -/
@[noinline] def requestNav (kind : UInt8) (mData : Ptr) : SolanaM UInt64 := do
  if kind == 0 then
    let ins ← loadU64 mData MktOff.insurance
    let fronted ← loadU64 mData MktOff.insFronted
    pure (satAdd64 ins fronted)
  else loadU64 mData MktOff.buffer

open Pos LeanSVM.Verify.Query in
@[inline] def quote (kind : UInt8) : Query Pos 9 (UInt64 × UInt64 × UInt64) := do
  check (← writable receipt) Err.invalidAccountData
  check (← signer owner) Err.missingRequiredSignature
  specialize (do
    check (← same (.owner pool) .program) Err.illegalOwner
    check ((← size pool) >= InsPoolOff.size) Err.invalidAccountData
    check ((← tag pool InsPoolOff.magic) == MAGIC_INS_POOL) PErr.invalidMagic)
    (fun p => checkInsPool (p.slot pool) p.pid) rfl
  check (← same (.owner receipt) .program) Err.illegalOwner
  check ((← size receipt) == InsRecOff.size) Err.invalidAccountData
  check ((← tag receipt InsRecOff.magic) == MAGIC_INS_RECPT) PErr.invalidMagic
  check (← same (.field receipt InsRecOff.pool) (.account pool)) IErr.poolMismatch
  check (← same (.field receipt InsRecOff.owner) (.account owner)) PErr.ownerMismatch
  let reqShares ← arg 1
  check (reqShares > 0) PErr.invalidParams
  let curSh ← word receipt InsRecOff.shares
  let delay ← word pool InsPoolOff.withdrawDelaySlots
  check (delay > 0) PErr.invalidParams
  check (← same (.account mkt) (.field pool InsPoolOff.market)) IErr.mktMismatch
  let totSh ← word pool InsPoolOff.totalShares
  check (totSh > 0) PErr.nonzeroState
  check (reqShares <= curSh) PErr.insufficientFunds
  check ((← word receipt InsRecOff.pendingWithdrawShares) == 0) IErr.withdrawAlreadyPending
  let navAtReq ← branch ((← same (.owner mkt) (.field pool InsPoolOff.percolatorProg)) &&
      (← size mkt) >= MktOff.size)
    (do
      branch ((← tag mkt MktOff.magic) == MAGIC_MARKET &&
          (← word mkt MktOff.marketId) == (← word pool InsPoolOff.marketId))
        (Query.specialize (navQuote kind)
          (fun p => requestNav kind (AccountView.dataPtr (p.slot mkt))) rfl)
        (Pure.pure 0))
    (Pure.pure 0)
  let capPayout ← mulDiv reqShares navAtReq totSh
  return (reqShares, delay, capPayout)

@[inline] def requestAction (kind : UInt8) : Query.Update Pos 9 (UInt64 × UInt64 × UInt64) UInt64 where
  target := .receipt
  read := quote kind
  compute := fun q slot => .add slot q.2.1
  fields := fun q slot unlock =>
    .put InsRecOff.pendingWithdrawShares q.1 <| .put InsRecOff.withdrawRequestSlot slot <|
    .put InsRecOff.withdrawUnlockSlot unlock <| .put InsRecOff.exitCapPayout q.2.2 .nil
  event := fun q slot unlock => ⟨EVT_INS_REQ_WITHDRAW, q.1, unlock, q.2.2, slot⟩

/-- Op 4 (`RequestWithdraw`): queue `reqShares` for withdrawal after `pool.withdrawDelaySlots`.
    Shares are NOT burned: the LP stays fully exposed to losses during `[curSlot, unlockSlot)`.
    Snapshots `exitCapPayout = floor(reqShares * (I + F) / totalShares)` so later fee yield is capped.
    Accounts (4): `0. pool`, `1. receipt (W)`, `2. owner (S)`, `3. mkt`.
    Ix data (`>= 9` bytes): `[4, reqShares:u64]`. -/
def handleRequestWithdrawK (kind : UInt8) (input : Ptr) : SolanaM Unit := do
  let (pool, receipt, owner, mkt, ix, progId) ← parseStrict4 input PErr.aliasedAccounts
  let slot (i : Pos) := match i with
    | .pool => pool
    | .receipt => receipt
    | .owner => owner
    | .mkt => mkt
  (requestAction kind).run getClockSlot ⟨slot, ix, progId⟩

/-- Op 5 (`CancelWithdraw`): clear a queued withdrawal and restart the risk-reward clock
    (`startSlot := curSlot`). Accounts (2): `0. receipt (W)`, `1. owner (S)`.
    Ix data (`>= 1` byte): `[5]`. -/
@[inline] def cancelAction : RecordAction where
  size := InsRecOff.size
  magic := MAGIC_INS_RECPT
  authority := InsRecOff.owner
  aliasErr := PErr.aliasedAccounts
  magicErr := PErr.invalidMagic
  authErr := PErr.ownerMismatch
  event := EVT_INS_CANCEL_WITHDRAW
  fields := fun slot =>
    .put InsRecOff.pendingWithdrawShares 0 <| .put InsRecOff.withdrawRequestSlot 0 <|
    .put InsRecOff.withdrawUnlockSlot 0 <| .put InsRecOff.exitCapPayout 0 <| .put InsRecOff.startSlot slot .nil

def handleCancelWithdraw (input : Ptr) : SolanaM Unit :=
  cancelAction.runEntry getClockSlot input

/-- Read the pubkey of account slot `i` as a `Query`. -/
@[inline] def readKey {ι : Type} {l : Nat} (i : ι) : LeanSVM.Verify.Query ι l LeanSVM.Verify.Pubkey :=
  ⟨fun p => LeanSVM.Verify.loadPubkeyAt (AccountView.keyPtr (p.slot i)) 0,
   fun x => .ok (x.key i),
   fun _ => True,
   fun h _ => by
     have hk := h.key (.account i) trivial
     exact (LeanSVM.Verify.loadPubkeyAt_ok_iff _ 0 _ _ _).mpr
       ⟨by simpa [LeanSVM.Verify.Query.Key.ptr, LeanSVM.Verify.Query.Key.get, LeanSVM.Verify.u64_add_0]
         using hk.symm, rfl⟩⟩

inductive InitPos where
  | pool | payer | mkt | dex | mint | core | sys

/-- Scalars validated by the `InitPool` prefix stage and stored by its post-stage. -/
structure InitPoolVals where
  bump : UInt8
  kind : UInt8
  cooldown : UInt64
  delay : UInt64
  marketId : UInt64

/-- Guards, rent top-up and PDA-signed `Allocate` + `Assign` of `InitPool`. -/
@[inline] def initPoolPrefix (p : LeanSVM.Verify.Query.Cursor InitPos) : SolanaM InitPoolVals := do
  let pool := p.slot .pool
  let payer := p.slot .payer
  let mkt := p.slot .mkt
  let dex := p.slot .dex
  let quoteMint := p.slot .mint
  let percProg := p.slot .core
  let sysProg := p.slot .sys
  let ix := p.ix
  let progId := p.pid
  SolanaM.require (ix.len >= 18) Err.invalidInstructionData
  SolanaM.require (← AccountView.isSigner payer) Err.missingRequiredSignature
  SolanaM.require (← AccountView.isWritable pool) Err.invalidAccountData
  SolanaM.require (← AccountView.isWritable payer) Err.invalidAccountData
  checkSystemProg sysProg
  SolanaM.require (!(← AccountView.isSigner pool)) PErr.invalidParams

  let bump          ← loadU8  ix.ptr 1
  let cooldownSlots ← loadU64 ix.ptr 2
  let rentLamports  ← loadU64 ix.ptr 10
  let withdrawDelaySlots ← if ix.len >= 26 then loadU64 ix.ptr 18 else pure 0
  let poolKind ← if ix.len >= 27 then loadU8 ix.ptr 26 else pure 0
  SolanaM.require (poolKind <= 1) PErr.invalidParams
  SolanaM.require (cooldownSlots <= MAX_COOLDOWN_SLOTS) PErr.invalidParams
  SolanaM.require (withdrawDelaySlots <= MAX_WITHDRAW_DELAY_SLOTS) PErr.invalidParams
  SolanaM.require (rentLamports >= 2_060_160) PErr.invalidParams

  -- Require `pool` is an uncreated System-owned 0-byte PDA (blocks re-init & dirty-buffer attacks
  -- while staying 100% immune to 1-lamport pre-funding griefing on real clusters!).
  SolanaM.require (← pubkeyEq (AccountView.ownerPtr pool) (AccountView.keyPtr sysProg)) Err.accountAlreadyInitialized
  SolanaM.require ((← AccountView.dataLen pool) == 0) Err.accountAlreadyInitialized

  -- Verify genuine Core `Market` & `Dex` owned by `percProg` and `mkt.insuranceAuth == pool.key`!
  SolanaM.require (← pubkeyEq (AccountView.ownerPtr mkt) (AccountView.keyPtr percProg)) Err.illegalOwner
  SolanaM.require ((← AccountView.dataLen mkt) >= MktOff.size) Err.invalidAccountData
  let mData := AccountView.dataPtr mkt
  SolanaM.require ((← loadU32 mData MktOff.magic) == MAGIC_MARKET) PErr.invalidMagic
  -- Bind the exact Core `Market` instance (Issue #54 #5): a re-created market at this pubkey differs.
  let marketId ← loadU64 mData MktOff.marketId
  SolanaM.require (← pubkeyEq (mData + MktOff.dex) (AccountView.keyPtr dex)) IErr.dexMismatch
  SolanaM.require (← pubkeyEq (mData + poolAuthOff poolKind)
    (AccountView.keyPtr pool)) IErr.authMismatch

  SolanaM.require (← pubkeyEq (AccountView.ownerPtr dex) (AccountView.keyPtr percProg)) Err.illegalOwner
  SolanaM.require ((← AccountView.dataLen dex) >= DexOff.size) Err.invalidAccountData
  let dData := AccountView.dataPtr dex
  SolanaM.require ((← loadU32 dData DexOff.magic) == MAGIC_DEX) PErr.invalidMagic
  SolanaM.require (← pubkeyEq (dData + DexOff.quoteMint) (AccountView.keyPtr quoteMint)) IErr.mintMismatch

  -- Create `pool` PDA on-chain via SystemProgram Transfer + PDA-signed Allocate + Assign!
  -- Combined with `!(isSigner pool)`, Agave runtime enforces exact off-curve PDA derivation
  -- `["ins_pool", mkt.key, cooldownSlots_le, bump]`, making hand-rolled `sysSha256` redundant.
  let curLam ← AccountView.lamports pool
  if curLam < rentLamports then
    systemTransfer sysProg payer pool (rentLamports - curLam)
  systemAllocateInsPoolSigned sysProg pool InsPoolOff.size (AccountView.keyPtr mkt) (ix.ptr + 2)
    withdrawDelaySlots bump (poolTag poolKind)
  systemAssignInsPoolSigned   sysProg pool progId (AccountView.keyPtr mkt) (ix.ptr + 2)
    withdrawDelaySlots bump (poolTag poolKind)

  return ⟨bump, poolKind, cooldownSlots, withdrawDelaySlots, marketId⟩

/-- Four consecutive words of a pubkey at byte offset `off`. -/
@[inline] def putKey (off : UInt64) (k : LeanSVM.Verify.Pubkey) (next : LeanSVM.Writes) : LeanSVM.Writes :=
  .put off k.w0 <| .put (off + 8) k.w1 <| .put (off + 16) k.w2 <| .put (off + 24) k.w3 next

/-- All 21 words of a fresh `InsPool`. -/
@[inline] def initPoolWrites (g : InitPoolVals) (percProg dex mkt quoteMint : LeanSVM.Verify.Pubkey) :
    LeanSVM.Writes :=
  .put 0 (MAGIC_INS_POOL.toUInt64 ||| (g.bump.toUInt64 <<< 32) ||| (g.kind.toUInt64 <<< 40)) <|
  .put InsPoolOff.cooldownSlots g.cooldown <| .put InsPoolOff.totalShares 0 <|
  putKey InsPoolOff.percolatorProg percProg <| putKey InsPoolOff.dex dex <|
  putKey InsPoolOff.market mkt <| putKey InsPoolOff.quoteMint quoteMint <|
  .put InsPoolOff.withdrawDelaySlots g.delay <| .put InsPoolOff.marketId g.marketId .nil

abbrev InitPoolKeys :=
  LeanSVM.Verify.Pubkey × LeanSVM.Verify.Pubkey × LeanSVM.Verify.Pubkey × LeanSVM.Verify.Pubkey

open InitPos LeanSVM.Verify.Query in
/-- Declarative init write of `InitPool`: one target, clock-free, `EVT_INS_INIT`. -/
@[inline] def initPoolUpdate (g : InitPoolVals) : Query.Update InitPos 18 InitPoolKeys Unit where
  target := .pool
  read := do
    let core ← readKey .core
    let dex ← readKey .dex
    let mkt ← readKey .mkt
    let mint ← readKey .mint
    return (core, dex, mkt, mint)
  compute := fun _ _ => ⟨Pure.pure (), .ok (), fun _ => rfl⟩
  fields := fun k _ _ => initPoolWrites g k.1 k.2.1 k.2.2.1 k.2.2.2
  event := fun _ _ _ => ⟨EVT_INS_INIT, g.cooldown, g.bump.toUInt64, g.delay, 0⟩

/-- Op 0 (`InitPool`): One-shot immutable on-chain PDA creation & setup binding `InsPool` PDA
    `["ins_pool", mkt.key, cooldownSlots_le, bump]` to a Core `Market` whose `Mkt.insuranceAuth == pool.key`.
    Accounts (7): `0. pool (W)`, `1. payer (S, W)`, `2. mkt`, `3. dex`, `4. quoteMint`, `5. percProg`, `6. sysProg`.
    Ix data (`>= 18` bytes): `[0, bump:u8, cooldownSlots:u64, rentLamports:u64]`, optionally followed by
    `withdrawDelaySlots:u64` at bytes `18..26` (absent ⇒ 0). When `withdrawDelaySlots > 0` the PDA is the
    5-seed `["ins_pool", mkt.key, cooldownSlots_le, withdrawDelaySlots_le, bump]`. -/
def handleInitPool (input : Ptr) : SolanaM Unit := do
  let (pool, payer, mkt, dex, quoteMint, percProg, sysProg, ix, progId) ← parseStrict7 input PErr.aliasedAccounts
  let slot (i : InitPos) := match i with
    | .pool => pool
    | .payer => payer
    | .mkt => mkt
    | .dex => dex
    | .mint => quoteMint
    | .core => percProg
    | .sys => sysProg
  let cur : LeanSVM.Verify.Query.Cursor InitPos := ⟨slot, ix, progId⟩
  let g ← initPoolPrefix cur
  (initPoolUpdate g).run (Pure.pure 0) cur

end Percolator.InsuranceModule
