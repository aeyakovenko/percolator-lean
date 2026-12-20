import Percolator.Core.Impl.Withdraw
import Percolator.Core.Impl.Cash

/-!
# Percolator.Core.Impl.SimpleOpsDsl

Declarative `LeanSVM.Verify.{VerifiedHandler, VerifiedHandler2, VerifiedCloseHandler}`
specifications directly compiled by `Percolator.Core.SimpleOps`:
- `initPortfolioHandler` (Op 5 `IxOp.initPortfolio`)
- `resolveMarketHandler` (Op 16 `IxOp.resolveMarket`)
- `closeAccountHandler` (Op 19 `IxOp.closeAccount`)
-/
namespace Percolator.Core.Impl.SimpleOpsDsl

open LeanSVM LeanSVM.Verify LeanSVM.Verify.Query LeanSVM.Verify.VerifiedHandler
open LeanSVM.Verify.VerifiedCpiHandler
open Percolator Percolator.Core.Impl

/-! ### Shared Account Specs & Write Combinators -/

/-- Read-only program-owned `Dex` account (`MAGIC_DEX`). -/
@[inline] def dexReadSpec {ι : Type} : AccountSpec ι :=
  { owner   := .program
    minSize := Dex.size
    tag     := some (Dex.magicOff, MAGIC_DEX)
    errTag  := PErr.invalidMagic }

/-- Writable program-owned `Dex` account (`MAGIC_DEX`). -/
@[inline] def dexWrSpec {ι : Type} : AccountSpec ι :=
  { writable := true
    owner    := .program
    minSize  := Dex.size
    tag      := some (Dex.magicOff, MAGIC_DEX)
    errTag   := PErr.invalidMagic }

/-- Writable program-owned `Market` account (`MAGIC_MARKET`). -/
@[inline] def marketWrSpec {ι : Type} : AccountSpec ι :=
  { writable := true
    owner    := .program
    minSize  := Market.size
    tag      := some (Market.magicOff, MAGIC_MARKET)
    errTag   := PErr.invalidMagic }

/-- Writable uninitialized program-owned account of minimum size `sz` (`tag 0 == 0`). -/
@[inline] def freshSpec {ι : Type} (sz : UInt64) : AccountSpec ι :=
  { writable := true
    owner    := .program
    minSize  := sz
    tag      := some (0, 0)
    errTag   := Err.accountAlreadyInitialized }

/-- Writable program-owned account (any size/magic, validated in `read`). -/
@[inline] def ownedWritableSpec {ι : Type} : AccountSpec ι :=
  { writable := true
    owner    := .program }

/-- Required transaction signer (`@[inline]` for sBPF specialization). -/
@[inline] def sigSpec {ι : Type} : AccountSpec ι :=
  { signer := true }

/-- Required writable account (`@[inline]` for sBPF specialization). -/
@[inline] def wrSpec {ι : Type} : AccountSpec ι :=
  { writable := true }

/-- Pure offset list for zeroing `n` consecutive 8-byte words starting at `off`. -/
def zeroWordEntries (off : UInt64) : Nat → List (UInt64 × UInt64)
  | 0 => []
  | n + 1 => (off, 0) :: zeroWordEntries (off + 8) n

private theorem wordStores_append (p : Ptr) (xs ys : List (UInt64 × UInt64)) (done : SolanaM Unit) :
    wordStores p (xs ++ ys) done = wordStores p xs (wordStores p ys done) := by
  induction xs with
  | nil => rfl
  | cons f rest ih =>
    simp only [List.cons_append, wordStores, ih]

private theorem zeroWords_eq_wordStores (p off nw : UInt64) (done : SolanaM Unit) :
    (LeanSVM.CPI.zeroWords p off nw >>= fun _ => done) =
      wordStores p (zeroWordEntries off nw.toNat) done := by
  suffices ∀ (n : Nat) (o w : UInt64), w.toNat = n →
      (LeanSVM.CPI.zeroWords p o w >>= fun _ => done) =
        wordStores p (zeroWordEntries o n) done from
    this nw.toNat off nw rfl
  intro n
  induction n with
  | zero =>
    intro o w hw
    have h0 : w = 0 := UInt64.toNat_inj.mp (by
      rw [hw]
      rfl)
    subst h0
    rw [LeanSVM.CPI.zeroWords.eq_def]
    simp only [beq_self_eq_true, ↓reduceDIte, zeroWordEntries, wordStores]
    rfl
  | succ k ih =>
    intro o w hw
    have hne : (w == 0) = false := by
      rw [beq_eq_false_iff_ne]
      intro h0
      rw [h0] at hw
      exact Nat.noConfusion hw
    have hSub : (w - 1).toNat = k := by
      have h1Le : (1 : UInt64) ≤ w := UInt64.le_iff_toNat_le.mpr (by
        rw [hw]
        exact Nat.succ_le_succ (Nat.zero_le _))
      rw [UInt64.toNat_sub_of_le _ _ h1Le]
      have h1 : (1 : UInt64).toNat = 1 := rfl
      rw [hw, h1]
      omega
    rw [LeanSVM.CPI.zeroWords.eq_def]
    simp only [hne, Bool.false_eq_true, ↓reduceDIte, zeroWordEntries, wordStores]
    funext s
    simp only [Bind.bind, SolanaM.bind]
    cases storeU64 p o 0 s with
    | err e s' => rfl
    | ok u s' =>
      exact congrFun (ih (o + 8) (w - 1) hSub) s'

/-- Loop-backed zero-wipe (`CPI.zeroWords`) as a declarative `LeanSVM.Writes` prefix. -/
@[inline] def writesZeroWords (nWords : UInt64) (next : LeanSVM.Writes) : LeanSVM.Writes :=
  ⟨zeroWordEntries 0 nWords.toNat ++ next.words,
   fun p done => LeanSVM.CPI.zeroWords p 0 nWords >>= fun _ => next.emit p done,
   fun p done => by rw [zeroWords_eq_wordStores, next.valid, wordStores_append]⟩

/-- Append the 4 64-bit little-endian words of a `Pubkey` at byte offset `off`. -/
@[inline] def writesPubkey (off : UInt64) (k : Pubkey) (next : LeanSVM.Writes) : LeanSVM.Writes :=
  next
    |>.put (off + 24) k.w3
    |>.put (off + 16) k.w2
    |>.put (off + 8) k.w1
    |>.put off k.w0

/-- Read whether a 32-byte `Pubkey` field at `off` in account `i` is non-zero. -/
@[inline] def fieldPubkeyNonZero {ι : Type} {l : Nat} (i : ι) (off : UInt64) : Query ι l Bool := do
  let w0 ← Query.word i off
  let w1 ← Query.word i (off + 8)
  let w2 ← Query.word i (off + 16)
  let w3 ← Query.word i (off + 24)
  return (w0 ||| w1 ||| w2 ||| w3) != 0

/-- Patch the `Market.status` byte inside word 0 (`Market.magicOff`) cleanly. -/
@[inline] def patchMarketStatus (w0 : UInt64) (st : UInt8) : UInt64 :=
  let shift : UInt64 := Market.statusOff * 8
  let mask : UInt64 := ~~~((0xFF : UInt64) <<< shift)
  (w0 &&& mask) ||| (st.toUInt64 <<< shift)

/-- Push a boolean branch inside `Query.run` so sBPF never passes a `Query` closure across a join point. -/
@[inline] def queryIf {ι α : Type} {l : Nat} (c : Bool) (t e : Query ι l α) : Query ι l α :=
  ⟨fun p => if c then t.run p else e.run p,
   fun x => if c then t.eval x else e.eval x,
   fun x => if c then t.bounded x else e.bounded x,
   fun hd hb => by
     cases c
     · exact e.valid hd hb
     · exact t.valid hd hb⟩
/-- Verify leg slot `j` in portfolio account `i` has `active == 0 && side == SIDE_FLAT`. -/
@[inline] def checkLegFlat {ι : Type} {l : Nat} (i : ι) (j : UInt64) : Query ι l Unit := do
  let off : UInt64 := PortfolioHeader.size + j * Leg.size
  let act ← Query.byte i (off + Leg.activeOff)
  let side ← Query.byte i (off + Leg.sideOff)
  Query.check (act == 0 && side == SIDE_FLAT) PErr.nonzeroState

/-- Verify all 8 portfolio leg slots in account `i` are flat (`active == 0 && side == SIDE_FLAT`). -/
@[inline] def checkAllLegsFlat {ι : Type} {l : Nat} (i : ι) : Query ι l Unit := do
  checkLegFlat i 0
  checkLegFlat i 1
  checkLegFlat i 2
  checkLegFlat i 3
  checkLegFlat i 4
  checkLegFlat i 5
  checkLegFlat i 6
  checkLegFlat i 7

/-- Direct non-recursive runner for `VerifiedHandler` with `specs = []`, `distinct = []`
    (propositionally equal to `h.run`, avoiding dynamic closure calls from recursive `checkSpecs`). -/
@[inline] def runDirect {ι α β : Type} {len : UInt64} (h : VerifiedHandler ι len α β)
    (clock : SolanaM UInt64) (p : Query.Cursor ι) : SolanaM Unit :=
  Query.Update.run ⟨h.target, h.read, h.compute, h.fields, h.event⟩ clock p

/-- Direct non-recursive runner for `VerifiedHandler2` with `specs = []`, `distinct = []`. -/
@[inline] def runDirect2 {ι α β : Type} {len : UInt64} (h : VerifiedHandler2 ι len α β)
    (clock : SolanaM UInt64) (p : Query.Cursor ι) : SolanaM Unit :=
  Query.Update2.run ⟨h.first, h.second, h.read, h.compute, h.fields₁, h.fields₂, h.event⟩ clock p

/-- Direct non-recursive runner for `VerifiedCloseHandler` with `specs = []`, `distinct = []`. -/
@[inline] def runDirectClose {ι α β : Type} {len : UInt64} (h : VerifiedCloseHandler ι len α β)
    (clock : SolanaM UInt64) (p : Query.Cursor ι) : SolanaM Unit :=
  Query.Close.run ⟨h.target, h.dest, h.read, h.compute, h.fields, h.event⟩ clock p

/-- 2-slot account index enum (avoids `Nat.decEq`/`.unreach` in sBPF lowering certification). -/
inductive Slot2 where | a0 | a1

/-- 3-slot account index enum (avoids `Nat.decEq`/`.unreach` in sBPF lowering certification). -/
inductive Slot3 where | a0 | a1 | a2

/-- Non-recursive 2-account strict prefix runner for `VerifiedHandler2` (avoids sBPF join-point boxing). -/
@[inline] def runStrict2 {len : UInt64} {α β : Type} (h : VerifiedHandler2 Slot2 len α β)
    (clock : SolanaM UInt64) (dupErr : UInt64) (input : Ptr) : SolanaM Unit := do
  let (a0, a1, ix, pid) ← Input.parseStrict2 input dupErr
  runDirect2 h clock ⟨fun | .a0 => a0 | .a1 => a1, ix, pid⟩

/-- Non-recursive 3-account strict prefix runner for `VerifiedHandler` (avoids sBPF join-point boxing). -/
@[inline] def runStrict3 {len : UInt64} {α β : Type} (h : VerifiedHandler Slot3 len α β)
    (clock : SolanaM UInt64) (dupErr : UInt64) (input : Ptr) : SolanaM Unit := do
  let (a0, a1, a2, ix, pid) ← Input.parseStrict3 input dupErr
  runDirect h clock ⟨fun | .a0 => a0 | .a1 => a1 | .a2 => a2, ix, pid⟩

/-! ### Op 5 (`IxOp.initPortfolio`): Fresh Portfolio Initialization -/

/-- Check a single account slot against `spec` using `AccountSpec.check` (inline, zero List recursion). -/
@[inline] def requireSpec {ι : Type} {l : Nat} (i : ι) (spec : AccountSpec ι) : Query ι l Unit :=
  spec.check i

/-- Check two account slots have distinct pubkeys (inline, zero List recursion). -/
@[inline] def requireDistinct {ι : Type} {l : Nat} (i j : ι) (err : UInt64 := PErr.aliasedAccounts) :
    Query ι l Unit := do
  let eq ← Query.same (.account i) (.account j)
  Query.check (!eq) err

/-- Op 5 (`IxOp.initPortfolio`): zero-initialize a fresh `Portfolio` account linked to `dex`
    and owned by signing `owner`. Accounts: `0: dex`, `1: pfl (W)`, `2: owner (S)`. -/
@[inline] def initPortfolioHandler : VerifiedHandler Slot3 1 (Pubkey × Pubkey) Unit where
  target   := .a1
  specs    := []
  distinct := []
  errAlias := PErr.aliasedAccounts
  read     := do
    requireSpec .a0 dexReadSpec
    requireSpec .a1 (freshSpec PflOff.size)
    requireSpec .a2 sigSpec
    let dSz ← Query.size .a0
    Query.check (dSz == Dex.size) Err.invalidAccountData
    let pSz ← Query.size .a1
    Query.check (pSz == PflOff.size) Err.invalidAccountData
    let dexKey ← readKey .a0
    let ownerKey ← readKey .a2
    return (dexKey, ownerKey)
  compute  := fun _ _ => Pure.pure ()
  fields   := fun keys _ _ =>
    writesZeroWords (PflOff.size >>> 3)
      (LeanSVM.Writes.nil
        |> writesPubkey PortfolioHeader.ownerOff keys.2
        |> writesPubkey PortfolioHeader.dexOff keys.1
        |>.put PortfolioHeader.magicOff MAGIC_PORTFOLIO.toUInt64)
  event    := fun _ _ _ => ⟨0, 0, 0, 0, 0⟩

/-! ### Op 16 (`IxOp.resolveMarket`): Wind-Down to Resolved + Terminal Dust Sweep -/

/-- Decoded inputs read by Op 16 (`IxOp.resolveMarket`). -/
structure ResolveRead where
  w0     : UInt64
  rPool  : UInt64
  totPnl : UInt64
  ins    : UInt64
  rew    : UInt64
  buf    : UInt64
  hasIns : Bool
  hasRew : Bool
  hasBuf : Bool
  dRes   : UInt64
  dIns   : UInt64
  dRew   : UInt64
  dBuf   : UInt64

/-- Computed post-resolution outputs for Op 16 (`IxOp.resolveMarket`). -/
structure ResolveOut where
  w0'    : UInt64
  resNum : UInt64
  rPool  : UInt64
  ins    : UInt64
  rew    : UInt64
  buf    : UInt64
  dRes   : UInt64
  dIns   : UInt64
  dRew   : UInt64
  dBuf   : UInt64

/-- Checked bucket transfer (`dSrc -= amt`, `mDst += amt`, `dDst += amt`) in `Except`. -/
def moveBucketSpec (amt dSrc mDst dDst : UInt64) : Except UInt64 (UInt64 × UInt64 × UInt64) := do
  let dSrc' ← (Scalar.sub dSrc amt).eval
  let mDst' ← (Scalar.add mDst amt).eval
  let dDst' ← (Scalar.add dDst amt).eval
  return (dSrc', mDst', dDst')

/-- Compiled checked bucket transfer (`SolanaM`) matching `moveBucketSpec`. -/
@[inline] def moveBucketRun (amt dSrc mDst dDst : UInt64) : SolanaM (UInt64 × UInt64 × UInt64) := do
  let dSrc' ← checkedSub64 dSrc amt
  let mDst' ← checkedAdd64 mDst amt
  let dDst' ← checkedAdd64 dDst amt
  return (dSrc', mDst', dDst')

private theorem bind_result {α β : Type} (e : Except UInt64 α) (f : α → Except UInt64 β) :
    (SolanaM.bind (fun st => Query.result st e) (fun a st => Query.result st (f a))) =
      fun st => Query.result st (e >>= f) := by
  funext s
  cases e with
  | error _ => rfl
  | ok _ => rfl

private theorem moveBucket_valid (amt dSrc mDst dDst : UInt64) :
    moveBucketRun amt dSrc mDst dDst = fun st => Query.result st (moveBucketSpec amt dSrc mDst dDst) := by
  unfold moveBucketRun moveBucketSpec
  have hA (a b : UInt64) : checkedAdd64 a b = fun st => Query.result st (Scalar.add a b).eval :=
    funext (Scalar.add a b).valid
  have hS (a b : UInt64) : checkedSub64 a b = fun st => Query.result st (Scalar.sub a b).eval :=
    funext (Scalar.sub a b).valid
  have hP {α : Type} (x : α) : (Pure.pure x : SolanaM α) = fun st => Query.result st (Pure.pure x) := rfl
  change SolanaM.bind (checkedSub64 dSrc amt) (fun dSrc' =>
    SolanaM.bind (checkedAdd64 mDst amt) (fun mDst' =>
      SolanaM.bind (checkedAdd64 dDst amt) (fun dDst' => Pure.pure (dSrc', mDst', dDst')))) = _
  simp only [hS, hA, hP, bind_result]

/-- Stage 1 of terminal dust sweep (`realizedPool` dust) in `Except`. -/
def sweepStage1Spec (r : ResolveRead) :
    Except UInt64 (UInt64 × UInt64 × UInt64 × UInt64 × UInt64 × UInt64) :=
  if r.rPool > 0 then
    if !r.hasIns && r.hasRew then do
      let (dRes', rew', dRew') ← moveBucketSpec r.rPool r.dRes r.rew r.dRew
      Pure.pure ((0 : UInt64), r.ins, rew', dRes', r.dIns, dRew')
    else do
      let (dRes', ins', dIns') ← moveBucketSpec r.rPool r.dRes r.ins r.dIns
      Pure.pure ((0 : UInt64), ins', r.rew, dRes', dIns', r.dRew)
  else Pure.pure (r.rPool, r.ins, r.rew, r.dRes, r.dIns, r.dRew)

/-- Compiled Stage 1 of terminal dust sweep (`SolanaM`). -/
@[inline] def sweepStage1Run (r : ResolveRead) :
    SolanaM (UInt64 × UInt64 × UInt64 × UInt64 × UInt64 × UInt64) :=
  if r.rPool > 0 then
    if !r.hasIns && r.hasRew then do
      let (dRes', rew', dRew') ← moveBucketRun r.rPool r.dRes r.rew r.dRew
      Pure.pure ((0 : UInt64), r.ins, rew', dRes', r.dIns, dRew')
    else do
      let (dRes', ins', dIns') ← moveBucketRun r.rPool r.dRes r.ins r.dIns
      Pure.pure ((0 : UInt64), ins', r.rew, dRes', dIns', r.dRew)
  else Pure.pure (r.rPool, r.ins, r.rew, r.dRes, r.dIns, r.dRew)

/-- Stage 2 of terminal dust sweep (orphan insurance) in `Except`. -/
def sweepStage2Spec (hasIns hasRew : Bool) (ins1 rew1 dIns1 dRew1 : UInt64) :
    Except UInt64 (UInt64 × UInt64 × UInt64 × UInt64) :=
  if !hasIns && hasRew && ins1 > 0 then do
    let (dIns', rew', dRew') ← moveBucketSpec ins1 dIns1 rew1 dRew1
    Pure.pure ((0 : UInt64), rew', dIns', dRew')
  else Pure.pure (ins1, rew1, dIns1, dRew1)

/-- Compiled Stage 2 of terminal dust sweep (`SolanaM`). -/
@[inline] def sweepStage2Run (hasIns hasRew : Bool) (ins1 rew1 dIns1 dRew1 : UInt64) :
    SolanaM (UInt64 × UInt64 × UInt64 × UInt64) :=
  if !hasIns && hasRew && ins1 > 0 then do
    let (dIns', rew', dRew') ← moveBucketRun ins1 dIns1 rew1 dRew1
    Pure.pure ((0 : UInt64), rew', dIns', dRew')
  else Pure.pure (ins1, rew1, dIns1, dRew1)

/-- Stage 3 of terminal dust sweep (orphan buffer) in `Except`. -/
def sweepStage3Spec (hasBuf hasRew hasIns : Bool) (ins2 rew2 buf dIns2 dRew2 dBuf : UInt64) :
    Except UInt64 (UInt64 × UInt64 × UInt64 × UInt64 × UInt64 × UInt64) :=
  if !hasBuf && buf > 0 then
    if hasRew then do
      let (dBuf', rew', dRew') ← moveBucketSpec buf dBuf rew2 dRew2
      Pure.pure (ins2, rew', (0 : UInt64), dIns2, dRew', dBuf')
    else if hasIns then do
      let (dBuf', ins', dIns') ← moveBucketSpec buf dBuf ins2 dIns2
      Pure.pure (ins', rew2, (0 : UInt64), dIns', dRew2, dBuf')
    else Pure.pure (ins2, rew2, buf, dIns2, dRew2, dBuf)
  else Pure.pure (ins2, rew2, buf, dIns2, dRew2, dBuf)

/-- Compiled Stage 3 of terminal dust sweep (`SolanaM`). -/
@[inline] def sweepStage3Run (hasBuf hasRew hasIns : Bool) (ins2 rew2 buf dIns2 dRew2 dBuf : UInt64) :
    SolanaM (UInt64 × UInt64 × UInt64 × UInt64 × UInt64 × UInt64) :=
  if !hasBuf && buf > 0 then
    if hasRew then do
      let (dBuf', rew', dRew') ← moveBucketRun buf dBuf rew2 dRew2
      Pure.pure (ins2, rew', (0 : UInt64), dIns2, dRew', dBuf')
    else if hasIns then do
      let (dBuf', ins', dIns') ← moveBucketRun buf dBuf ins2 dIns2
      Pure.pure (ins', rew2, (0 : UInt64), dIns', dRew2, dBuf')
    else Pure.pure (ins2, rew2, buf, dIns2, dRew2, dBuf)
  else Pure.pure (ins2, rew2, buf, dIns2, dRew2, dBuf)

/-- Pure `Except` specification for Op 16 (`ResolveMarket`) computation and 3-stage dust sweep. -/
def resolveComputeSpec (r : ResolveRead) : Except UInt64 ResolveOut := do
  let resNum := if r.rPool < r.totPnl then r.rPool else r.totPnl
  let w0' := patchMarketStatus r.w0 STATUS_RESOLVED
  if r.totPnl != 0 then
    Pure.pure ⟨w0', resNum, r.rPool, r.ins, r.rew, r.buf, r.dRes, r.dIns, r.dRew, r.dBuf⟩
  else
    let (rPool1, ins1, rew1, dRes1, dIns1, dRew1) ← sweepStage1Spec r
    let (ins2, rew2, dIns2, dRew2) ← sweepStage2Spec r.hasIns r.hasRew ins1 rew1 dIns1 dRew1
    let (ins3, rew3, buf3, dIns3, dRew3, dBuf3) ←
      sweepStage3Spec r.hasBuf r.hasRew r.hasIns ins2 rew2 r.buf dIns2 dRew2 r.dBuf
    Pure.pure ⟨w0', resNum, rPool1, ins3, rew3, buf3, dRes1, dIns3, dRew3, dBuf3⟩

/-- Compiled `SolanaM` implementation matching `resolveComputeSpec` exactly. -/
@[inline] def resolveComputeRun (r : ResolveRead) : SolanaM ResolveOut := do
  let resNum := if r.rPool < r.totPnl then r.rPool else r.totPnl
  let w0' := patchMarketStatus r.w0 STATUS_RESOLVED
  if r.totPnl != 0 then
    Pure.pure ⟨w0', resNum, r.rPool, r.ins, r.rew, r.buf, r.dRes, r.dIns, r.dRew, r.dBuf⟩
  else
    let (rPool1, ins1, rew1, dRes1, dIns1, dRew1) ← sweepStage1Run r
    let (ins2, rew2, dIns2, dRew2) ← sweepStage2Run r.hasIns r.hasRew ins1 rew1 dIns1 dRew1
    let (ins3, rew3, buf3, dIns3, dRew3, dBuf3) ←
      sweepStage3Run r.hasBuf r.hasRew r.hasIns ins2 rew2 r.buf dIns2 dRew2 r.dBuf
    Pure.pure ⟨w0', resNum, rPool1, ins3, rew3, buf3, dRes1, dIns3, dRew3, dBuf3⟩

private theorem stage1_valid (r : ResolveRead) :
    sweepStage1Run r = fun st => Query.result st (sweepStage1Spec r) := by
  unfold sweepStage1Run sweepStage1Spec
  have hP {α : Type} (x : α) : (Pure.pure x : SolanaM α) = fun st => Query.result st (Pure.pure x) := rfl
  have hB {α β : Type} (e : Except UInt64 α) (f : α → Except UInt64 β) :
      (Bind.bind (m := SolanaM) (fun st => Query.result st e) (fun a st => Query.result st (f a))) =
        fun st => Query.result st (e >>= f) := bind_result e f
  split
  · split
    · simp only [moveBucket_valid, hP, hB]
    · simp only [moveBucket_valid, hP, hB]
  · rfl

private theorem stage2_valid (hasIns hasRew : Bool) (ins1 rew1 dIns1 dRew1 : UInt64) :
    sweepStage2Run hasIns hasRew ins1 rew1 dIns1 dRew1 =
      fun st => Query.result st (sweepStage2Spec hasIns hasRew ins1 rew1 dIns1 dRew1) := by
  unfold sweepStage2Run sweepStage2Spec
  have hP {α : Type} (x : α) : (Pure.pure x : SolanaM α) = fun st => Query.result st (Pure.pure x) := rfl
  have hB {α β : Type} (e : Except UInt64 α) (f : α → Except UInt64 β) :
      (Bind.bind (m := SolanaM) (fun st => Query.result st e) (fun a st => Query.result st (f a))) =
        fun st => Query.result st (e >>= f) := bind_result e f
  split
  · simp only [moveBucket_valid, hP, hB]
  · rfl

private theorem stage3_valid (hasBuf hasRew hasIns : Bool) (ins2 rew2 buf dIns2 dRew2 dBuf : UInt64) :
    sweepStage3Run hasBuf hasRew hasIns ins2 rew2 buf dIns2 dRew2 dBuf =
      fun st => Query.result st (sweepStage3Spec hasBuf hasRew hasIns ins2 rew2 buf dIns2 dRew2 dBuf) := by
  unfold sweepStage3Run sweepStage3Spec
  have hP {α : Type} (x : α) : (Pure.pure x : SolanaM α) = fun st => Query.result st (Pure.pure x) := rfl
  have hB {α β : Type} (e : Except UInt64 α) (f : α → Except UInt64 β) :
      (Bind.bind (m := SolanaM) (fun st => Query.result st e) (fun a st => Query.result st (f a))) =
        fun st => Query.result st (e >>= f) := bind_result e f
  split
  · split
    · simp only [moveBucket_valid, hP, hB]
    · split
      · simp only [moveBucket_valid, hP, hB]
      · rfl
  · rfl

private theorem resolveCompute_valid (r : ResolveRead) (s : SvmState) :
    resolveComputeRun r s = Query.result s (resolveComputeSpec r) := by
  unfold resolveComputeRun resolveComputeSpec
  have hP {α : Type} (x : α) : (Pure.pure x : SolanaM α) = fun st => Query.result st (Pure.pure x) := rfl
  have hB {α β : Type} (e : Except UInt64 α) (f : α → Except UInt64 β) :
      (Bind.bind (m := SolanaM) (fun st => Query.result st e) (fun a st => Query.result st (f a))) =
        fun st => Query.result st (e >>= f) := bind_result e f
  by_cases hNz : (r.totPnl != 0) = true
  · simp only [hNz, ↓reduceIte]
    rfl
  · simp only [hNz, Bool.false_eq_true, ↓reduceIte, stage1_valid, stage2_valid, stage3_valid, hP, hB]

/-- Op 16 (`IxOp.resolveMarket`): transition a flat wind-down market to `STATUS_RESOLVED`,
    recording pro-rata `resolvedNum / resolvedDen`, zeroing `insFronted`, and running the
    3-stage terminal dust/orphan sweep when `totalPosPnl == 0`.
    Accounts: `0: dex (W)`, `1: mkt (W)`. -/
@[inline] def resolveMarketHandler : VerifiedHandler2 Slot2 1 ResolveRead ResolveOut where
  first    := .a0
  second   := .a1
  specs    := []
  distinct := []
  errAlias := PErr.aliasedAccounts
  read     := do
    requireSpec .a0 dexWrSpec
    requireSpec .a1 marketWrSpec
    requireDistinct .a0 .a1 PErr.aliasedAccounts
    let dSz ← Query.size .a0
    Query.check (dSz == Dex.size) Err.invalidAccountData
    let mSz ← Query.size .a1
    Query.check (mSz == Market.size) Err.invalidAccountData
    let dexOk ← Query.same (.field .a1 Market.dexOff) (.account .a0)
    Query.check dexOk PErr.dexMismatch
    let st ← Query.byte .a1 Market.statusOff
    Query.check (st == STATUS_WINDDOWN) PErr.invalidStatus
    let oiL ← Query.word .a1 Market.oiLongOff
    let oiS ← Query.word .a1 Market.oiShortOff
    let rL ← Query.word .a1 Market.rawBasisLongOff
    let rS ← Query.word .a1 Market.rawBasisShortOff
    let legs ← Query.word .a1 Market.activeLegsOff
    Query.check (oiL == 0 && oiS == 0 && rL == 0 && rS == 0 && legs == 0) PErr.nonzeroOi
    let w0 ← Query.word .a1 Market.magicOff
    let rPool ← Query.word .a1 Market.realizedPoolOff
    let totPnl ← Query.word .a1 Market.totalPosPnlOff
    let ins ← Query.word .a1 Market.insuranceOff
    let rew ← Query.word .a1 Market.rewardAccruedOff
    let buf ← Query.word .a1 Market.bufferOff
    let hasIns ← fieldPubkeyNonZero .a1 Market.insuranceAuthOff
    let hasRew ← fieldPubkeyNonZero .a1 Market.rewardRecipientOff
    let hasBuf ← fieldPubkeyNonZero .a1 Market.bufferAuthOff
    let dRes ← Query.word .a0 Dex.totalResidualOff
    let dIns ← Query.word .a0 Dex.totalInsuranceOff
    let dRew ← Query.word .a0 Dex.totalRewardsOff
    let dBuf ← Query.word .a0 Dex.totalBufferOff
    return ⟨w0, rPool, totPnl, ins, rew, buf, hasIns, hasRew, hasBuf, dRes, dIns, dRew, dBuf⟩
  compute  := fun r _ => ⟨resolveComputeRun r, resolveComputeSpec r, resolveCompute_valid r⟩
  fields₁  := fun _ _ out =>
    LeanSVM.Writes.nil
      |>.put Dex.totalBufferOff out.dBuf
      |>.put Dex.totalRewardsOff out.dRew
      |>.put Dex.totalInsuranceOff out.dIns
      |>.put Dex.totalResidualOff out.dRes
  fields₂  := fun r _ out =>
    LeanSVM.Writes.nil
      |>.put Market.bufferOff out.buf
      |>.put Market.rewardAccruedOff out.rew
      |>.put Market.insuranceOff out.ins
      |>.put Market.realizedPoolOff out.rPool
      |>.put Market.insFrontedOff 0
      |>.put Market.magicOff out.w0'
      |>.put Market.resolvedDenOff r.totPnl
      |>.put Market.resolvedNumOff out.resNum
  event    := fun _ _ _ => ⟨0, 0, 0, 0, 0⟩

/-! ### Op 19 (`IxOp.closeAccount`): Account Tombstone & Rent Reclaim -/

/-- Op 19 (`IxOp.closeAccount`): tombstone an empty `Portfolio` (owner-signed) or a drained
    `STATUS_RESOLVED` `Market` (permissionless signer), zeroing its data with `MAGIC_CLOSED`
    and draining all lamports to distinct writable `dest` (allowing `dest = dup_of 1`).
    Accounts: `0: acc (W)`, `1: authority (S)`, `2: dest (W, may dup 1)`. -/
@[inline] def closeAccountHandler : VerifiedCloseHandler Slot3 1 Bool Unit where
  target   := .a0
  dest     := .a2
  specs    := []
  distinct := []
  errAlias := PErr.aliasedAccounts
  read     := do
    requireSpec .a0 ownedWritableSpec
    requireSpec .a1 sigSpec
    requireSpec .a2 wrSpec
    requireDistinct .a0 .a2 PErr.aliasedAccounts
    let dlen ← Query.size .a0
    Query.check (dlen == PflOff.size || dlen == Market.size) Err.invalidAccountData
    let magic ← Query.tag .a0 PortfolioHeader.magicOff
    queryIf (magic == MAGIC_PORTFOLIO)
      (do
        Query.check (dlen == PflOff.size) Err.invalidAccountData
        let ownOk ← Query.same (.field .a0 PortfolioHeader.ownerOff) (.account .a1)
        Query.check ownOk PErr.ownerMismatch
        let cap ← Query.word .a0 PortfolioHeader.capitalOff
        let lmm ← Query.word .a0 PortfolioHeader.totalLockedMmOff
        let tmm ← Query.word .a0 PortfolioHeader.totalMmOff
        let tim ← Query.word .a0 PortfolioHeader.totalImOff
        Query.check (cap == 0 && lmm == 0 && tmm == 0 && tim == 0) PErr.nonzeroState
        checkAllLegsFlat .a0
        return true)
      (queryIf (magic == MAGIC_MARKET)
        (do
          Query.check (dlen == Market.size) Err.invalidAccountData
          let st ← Query.byte .a0 Market.statusOff
          Query.check (st == STATUS_RESOLVED) PErr.invalidStatus
          let oiL ← Query.word .a0 Market.oiLongOff
          let oiS ← Query.word .a0 Market.oiShortOff
          let rL ← Query.word .a0 Market.rawBasisLongOff
          let rS ← Query.word .a0 Market.rawBasisShortOff
          let ins ← Query.word .a0 Market.insuranceOff
          let frt ← Query.word .a0 Market.insFrontedOff
          let buf ← Query.word .a0 Market.bufferOff
          let rpl ← Query.word .a0 Market.realizedPoolOff
          let rew ← Query.word .a0 Market.rewardAccruedOff
          let legs ← Query.word .a0 Market.activeLegsOff
          let pnl ← Query.word .a0 Market.totalPosPnlOff
          Query.check
            (oiL == 0 && oiS == 0 && rL == 0 && rS == 0 && ins == 0 && frt == 0 &&
              buf == 0 && rpl == 0 && rew == 0 && legs == 0 && pnl == 0)
            PErr.nonzeroState
          return false)
        (do
          Query.check false PErr.invalidMagic
          return false))
  compute  := fun _ _ => Pure.pure ()
  fields   := fun isPfl _ _ =>
    let nWords := if isPfl then PflOff.size >>> 3 else Market.size >>> 3
    writesZeroWords nWords (LeanSVM.Writes.nil.put PortfolioHeader.magicOff MAGIC_CLOSED.toUInt64)
  event    := fun _ _ _ _ => ⟨0, 0, 0, 0, 0⟩

end Percolator.Core.Impl.SimpleOpsDsl
