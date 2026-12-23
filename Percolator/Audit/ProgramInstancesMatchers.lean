import Percolator.Audit.Program
import Percolator.Matchers.Proofs.Matcher
import LeanSVM.Verify.Hygiene

/-!
# Percolator.Audit.ProgramInstancesMatchers

`ProgramContract` over the real `Percolator.Matcher.dispatch` (PropAMM), for one context account `key`.
- `Inv`: `key` is still owned by the program and holds a context with the return magic and the pinned
  identity fields.
  It pins `owner`, `allowedCount` and the eight allowed markets.
- `Post` / `footprint`: a successful transaction changes only the first account.
- `Adm`: serialization bounds and funded writable accounts. Aliased accounts are not excluded.
- `Env`: `outsideStep`, one instruction of any other program under the runtime rules. No SPL Token
  assumption is needed: the invariant reads only the program-owned context account.
- CPI entry: `outsideStep` does not include it. The `*_cpi_binding_trace` theorems add it as
  `ProgramContract.CalleeStep.cpi` (Core Op 23 is how a matcher is normally called).
The Limit book has no contract here: its trace sentences are in `Matchers/Audit/LimitBook`.
The quote witnesses are taken from the audit non-vacuity theorems and run on the
same contract. OracleAmmMatcher is in `ProgramInstancesOracleAmm`.
-/

set_option autoImplicit false

namespace Percolator.Audit

open LeanSVM LeanSVM.Input LeanSVM.Verify LeanSVM.Verify.HandlerContract LeanSVM.Verify.VerifiedCpiHandler
open LeanSVM.Verify.DslLiveness Percolator Percolator.Matchers.Impl Percolator.Matchers.Audit
open Percolator.Matchers.Proofs

/-! ### 1. Shared rejection and frame facts -/

/-- The PropAMM entrypoint rejects empty instruction data. -/
private theorem empty_ix_rejected {c : Chain} {pid : Pubkey} {ms : List TxAccMeta} {sg : List Pubkey}
    {ix : ByteArray} (hB : AgaveTxBounds c ms sg ix) (h : ix.size = 0) :
    Contract.succeeded (Percolator.Matcher.dispatch ACC_MEM_LO (serializeTx c ms sg ix pid)) = false := by
  have h1 : ¬ (1 : UInt64) ≤ UInt64.ofNat ix.size := fun hLe => by
    have hNat := UInt64.le_iff_toNat_le.mp hLe
    rw [ixLen_toNat_of_bounds hB, h] at hNat
    exact absurd hNat (by decide)
  rw [Percolator.Matchers.Proofs.PropAmmInit.dispatch_eq]
  unfold LeanSVM.Verify.CheckedDispatch.dispatchRows
  simp only [Bind.bind, SolanaM.bind, parseIxOnly_of_bounds hB, SolanaM.require, ge_iff_le,
    h1, decide_false, Bool.false_eq_true, ↓reduceIte]
  rfl

theorem byte_ge_of_unassigned {n : Nat} {b : UInt8}
    (h : b ∉ (List.range n).map UInt8.ofNat) : n ≤ b.toNat :=
  Nat.le_of_not_lt fun hlt =>
    h (List.mem_map.mpr ⟨_, List.mem_range.mpr hlt, UInt8.ofNat_toNat⟩)

/-- Every account other than the first one is unchanged. -/
def CtxOnly (c : Chain) (ms : List TxAccMeta) (post : Pubkey → Option ChainAcct) : Prop :=
  ∃ ctx rest, ms = ctx :: rest ∧ ∀ k, k ≠ ctx.key → post k = c.accts k

theorem CtxOnly.frame {c : Chain} {ms : List TxAccMeta} {post : Pubkey → Option ChainAcct}
    (h : CtxOnly c ms post) {k : Pubkey} (hk : k ∉ (ms.take 1).map TxAccMeta.key) :
    post k = c.accts k := by
  obtain ⟨ctx, rest, rfl, hFrame⟩ := h
  exact hFrame k (by simpa using hk)

theorem acctOrEmpty_of_accts {c : Chain} {k : Pubkey} {a : ChainAcct}
    (h : c.accts k = some a) : c.acctOrEmpty k = a := by
  simp [Chain.acctOrEmpty, h]

/-- Per-op effect on the context account `ms[0]`, and the account frame. `magic` reads the return
    magic and `Held v` says the data holds a context with identity `v`. Op 0 starts from a zero
    magic. Every other op keeps the account's owner and every identity it held. -/
def CtxPost {V : Type} (magic : ByteArray → UInt32) (Held : V → ByteArray → Prop) (op : UInt8)
    (c : Chain) (ms : List TxAccMeta) (post : Pubkey → Option ChainAcct) : Prop :=
  CtxOnly c ms post ∧ ∃ ctx rest, ms = ctx :: rest ∧
    (op = 0 → magic (c.acctOrEmpty ctx.key).data = 0) ∧
    (op ≠ 0 → ∃ a', post ctx.key = some a' ∧ a'.owner = (c.acctOrEmpty ctx.key).owner ∧
      ∀ v, Held v (c.acctOrEmpty ctx.key).data → Held v a'.data)

/-- "`key` is owned by `pid` and holds identity `v`" survives every op satisfying `CtxPost`. -/
theorem CtxPost.bound {V : Type} {magic : ByteArray → UInt32} {Held : V → ByteArray → Prop}
    (hMagic : ∀ v d, Held v d → magic d ≠ 0) {pid key : Pubkey} {v : V} {op : UInt8}
    {c c' : Chain} {ms : List TxAccMeta}
    (inv : ∃ a, c.accts key = some a ∧ a.owner = pid ∧ Held v a.data)
    (post : CtxPost magic Held op c ms c'.accts) :
    ∃ a, c'.accts key = some a ∧ a.owner = pid ∧ Held v a.data := by
  obtain ⟨a, ha, hOwn, held⟩ := inv
  obtain ⟨⟨ctx, rest, hMs, hFrame⟩, ctx2, rest2, hMs2, hInit, hStep⟩ := post
  cases (List.cons.inj (hMs.symm.trans hMs2)).1
  by_cases hk : key = ctx.key
  · have hA := acctOrEmpty_of_accts (hk ▸ ha)
    rw [hA] at hInit hStep
    by_cases h0 : op = 0
    · exact absurd (hInit h0) (hMagic v _ held)
    · obtain ⟨a', ha', hOwn', keep⟩ := hStep h0
      exact ⟨a', hk ▸ ha', hOwn'.trans (hA ▸ hOwn), keep v held⟩
  · exact ⟨a, (hFrame key hk).trans ha, hOwn, held⟩

/-! ### 2. Entry by CPI -/

namespace ProgramContract

variable {P : ProgramDispatch} {pid : Pubkey} (K : ProgramContract P pid)
  {isOffCurve : IsOffCurvePda} {isProgPda allowedSigners : Pubkey → Prop}

/-- A contract step, or a successful run of the program entered by CPI from a caller such as Core
    Op 23 `TradeWithMatcher`.

    `cpi` runs the entrypoint on any account metas, signer set and data that satisfy `K.Adm`. It does
    not require the signers to be allowed or on curve, because a caller can sign for its own program
    addresses. This includes more runs than a real caller can make, so an invariant proved over these
    steps also holds for the real ones. The caller's own writes before and after the call are
    separate `top` steps (`outsideStep`).

    **NOT covered:** the callee input here is the chain-level serialization of `c`, not the memory
    that `calleeLinkedProgramCpiHandler` marshals from the caller. The `*_cpi_returns_ok` theorems
    speak about that memory and are not composed with these steps. -/
inductive CalleeStep (isOffCurve : IsOffCurvePda) (isProgPda allowedSigners : Pubkey → Prop) :
    Chain → LivenessEvent → Chain → Prop where
  | top {c c' : Chain} {ev : LivenessEvent}
      (h : K.Step isOffCurve isProgPda allowedSigners c ev c') :
      CalleeStep isOffCurve isProgPda allowedSigners c ev c'
  | cpi (c : Chain) (ms : List TxAccMeta) (sg : List Pubkey) (ix : ByteArray)
      (adm : K.Adm c ms sg ix) (ok : P.ok c pid ms sg ix = true) :
      CalleeStep isOffCurve isProgPda allowedSigners c (.tx ms sg ix) (P.run c pid ms sg ix)

/-- The ledger invariant is preserved by contract steps and by runs entered by CPI. -/
theorem calleeStep_inv {c c' : Chain} {ev : LivenessEvent} (hInv : K.Inv c)
    (h : K.CalleeStep isOffCurve isProgPda allowedSigners c ev c') : K.Inv c' := by
  cases h with
  | top h => exact K.step_inv hInv h
  | cpi ms sg ix adm ok =>
    obtain ⟨hPos, hMem⟩ := K.assigned_of_ok adm ok
    exact K.ledgerVC _ hMem c ms sg ix hInv adm hPos rfl ok (K.step _ hMem c ms sg ix adm hPos rfl ok)

/-- **Trace with CPI entry**: from any genesis state, the ledger invariant holds at the end. -/
theorem callee_trace {c0 cN : Chain} {tr : List LivenessEvent} (hGen : K.Genesis c0)
    (h : ReachChain (K.CalleeStep isOffCurve isProgPda allowedSigners) c0 cN tr) : K.Inv cN :=
  h.preserves (fun _ _ _ hInv hs => K.calleeStep_inv hInv hs) (K.genesis_inv _ hGen)

end ProgramContract

/-! ### 3. PropAMM -/

/-- Identity fields that Op 1 and Op 2 preserve and a second Op 0 cannot overwrite. -/
structure PropPin where
  owner : Pubkey
  count : UInt8
  allowed : Nat → UInt64

/-- `data` holds an initialized PropAMM context with identity `v`. -/
def PropHeld (v : PropPin) (data : ByteArray) : Prop :=
  (readPropCtx data).ret.magic = MAGIC_MRET ∧ (readPropCtx data).owner = v.owner ∧
    (readPropCtx data).allowedCount = v.count ∧
    ∀ i, i < MAX_LEGS.toNat → readPropAllowed data i = v.allowed i

/-- `key` is owned by `pid` and holds a PropAMM context with identity `v`. -/
def PropBound (pid key : Pubkey) (v : PropPin) (c : Chain) : Prop :=
  ∃ a, c.accts key = some a ∧ a.owner = pid ∧ PropHeld v a.data

theorem prop_post {c : Chain} {pid : Pubkey} {ms : List TxAccMeta} {sg : List Pubkey}
    {ix : ByteArray} {op : UInt8} (hMem : op ∈ [0, 1, 2]) (hB : AgaveTxBounds c ms sg ix)
    (live : Live c ms) (hPos : 0 < ix.size) (hOp : byteArrayRead ix 0 = op)
    (ok : matcherOk c pid ms sg ix = true) :
    CtxPost (fun d => (readPropCtx d).ret.magic) PropHeld op c ms
      (runMatcher c pid ms sg ix).accts := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hMem
  rcases hMem with rfl | rfl | rfl
  · obtain ⟨ctx, owner, rest, ctx', hMs, hRest⟩ :=
      matcherInitPinsAuthorityAndFrame_proved c pid ms sg ix hB live hPos hOp ok
    obtain ⟨_, _, _, _, _, _, hMagic, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hFrame⟩ := hRest
    exact ⟨⟨ctx, _, hMs, hFrame⟩, ctx, _, hMs, fun _ => hMagic, fun h => absurd rfl h⟩
  · obtain ⟨ctx, owner, rest, ctx', hMs, hRest⟩ :=
      matcherUpdateAuthAndImmutableAllowlist_proved c pid ms sg ix hB live hPos hOp ok
    obtain ⟨_, _, _, _, _, _, _, _, _, hCtx, hKeep, hMagic, hOwner, _, _, _, _, hCount, hList, hFrame⟩ := hRest
    refine ⟨⟨ctx, _, hMs, hFrame⟩, ctx, _, hMs, fun h => by simp at h, fun _ => ⟨ctx', hCtx, hKeep, ?_⟩⟩
    intro v ⟨_, hO, hC, hA⟩
    exact ⟨hMagic, hOwner.trans hO, hCount.trans hC, fun i hi => (hList i hi).trans (hA i hi)⟩
  · obtain ⟨ctx, rest, ctx', hMs, hRest⟩ :=
      matcherQuoteBoundsReturnAndFrame_proved c pid ms sg ix hB live hPos hOp ok
    obtain ⟨_, _, _, _, _, _, _, _, _, hCtx, hKeep, hRet, _, hOwner, _, _, _, _, hCount, hList, hFrame⟩ := hRest
    refine ⟨⟨ctx, _, hMs, hFrame⟩, ctx, _, hMs, fun h => by simp at h, fun _ => ⟨ctx', hCtx, hKeep, ?_⟩⟩
    intro v ⟨_, hO, hC, hA⟩
    exact ⟨by rw [hRet], hOwner.trans hO, hCount.trans hC, fun i hi => (hList i hi).trans (hA i hi)⟩

private def propHandler (op : UInt8) (input : Ptr) : SolanaM Unit :=
  if op == 0 then Percolator.Matcher.handleInitPropAmm input
  else if op == 1 then Percolator.Matcher.handleUpdatePropAmm input
  else if op == 2 then Percolator.Matcher.handlePropAmmQuote input
  else SolanaM.fail PErr.invalidInstruction

private def propOps : List UInt8 := (List.range 3).map UInt8.ofNat

/-- `ProgramContract` of PropAMM for context account `key` with identity `v`. -/
def propContract (pid key : Pubkey) (v : PropPin) :
    ProgramContract (plainProgram Percolator.Matcher.dispatch) pid where
  ops := propOps
  handler := propHandler
  route := fun op _ c ms sg ix hB hPos hOp => by
    subst hOp
    rw [show (plainProgram Percolator.Matcher.dispatch).cpiHandler = defaultCpiHandler from rfl,
      serializeTxWithCpi_default, plainProgram_exec]
    exact matcher_dispatch_eq hB hPos
  Adm := fun c ms sg ix => AgaveTxBounds c ms sg ix ∧ Live c ms
  closed := fun c ms sg ix adm h => by
    rw [plainProgram_ok]
    by_cases h0 : ix.size = 0
    · exact empty_ix_rejected adm.1 h0
    · have hNo := h.resolve_left h0
      exact (matcherRejectsBadAuthOrPausedOrUnknown_proved c pid ms sg ix adm.1
        (Nat.pos_of_ne_zero h0) (.inr (.inr (.inr (byte_ge_of_unassigned hNo))))).1
  Post := fun op c ms _ _ post => CtxPost (fun d => (readPropCtx d).ret.magic) PropHeld op c ms post
  step := fun _ hMem c ms sg ix adm hPos hOp ok => by
    rw [plainProgram_ok] at ok
    rw [plainProgram_run]
    exact prop_post hMem adm.1 adm.2 hPos hOp ok
  Inv := PropBound pid key v
  ledgerVC := fun _ _ _ _ _ _ inv _ _ _ _ post =>
    post.bound (fun _ _ h => by
      rw [h.1]
      decide) inv
  Genesis := fun c => ∃ c0 ctx rest sg ix,
    AgaveTxBounds c0 (ctx :: rest) sg ix ∧ Live c0 (ctx :: rest) ∧ 0 < ix.size ∧
    byteArrayRead ix 0 = 0 ∧ matcherOk c0 pid (ctx :: rest) sg ix = true ∧ ctx.key = key ∧
    c = runMatcher c0 pid (ctx :: rest) sg ix ∧
    ∀ a, c.accts key = some a → PropHeld v a.data
  genesis_inv := fun c ⟨c0, ctx, rest, sg, ix, hB, live, hPos, hOp, ok, hKey, hc, hView⟩ => by
    obtain ⟨ctx2, owner, rest2, ctx', hMs, hRest⟩ :=
      matcherInitPinsAuthorityAndFrame_proved c0 pid _ sg ix hB live hPos hOp ok
    obtain ⟨_, _, _, _, hPid, _, _, _, _, _, _, _, _, hCtx, hKeep, _⟩ := hRest
    cases (List.cons.inj hMs).1
    subst hc hKey
    exact ⟨ctx', hCtx, hKeep.trans hPid, hView ctx' hCtx⟩
  Env := outsideStep pid
  env_inv := fun _ _ ⟨_, ha, hOwn, held⟩ env => by
    obtain ⟨a', ha', hOwn', hData⟩ := env.keeps ha hOwn
    exact ⟨a', ha', hOwn', hData ▸ held⟩
  tick_inv := fun _ _ inv _ => inv
  footprint := fun _ ms => some ((ms.take 1).map TxAccMeta.key)
  frameVC := fun op hMem c ms sg ix fp hFp adm hPos hOp ok k hk _ => by
    rw [plainProgram_ok] at ok
    rw [plainProgram_run]
    cases hFp
    exact (prop_post hMem adm.1 adm.2 hPos hOp ok).1.frame hk

/-- Across every contract trace from a successful `InitPropAmm`, the context stays owned by the
    program and keeps its owner and allowlist. A trace consists of top-level PropAMM transactions
    (`Adm`), clock advances, and instructions of other programs (`outsideStep`).
    With CPI entry: `prop_cpi_binding_trace`. -/
theorem prop_binding_trace {pid key : Pubkey} {v : PropPin} {isOffCurve : IsOffCurvePda}
    {isProgPda allowed : Pubkey → Prop} {c0 cN : Chain} {tr : List LivenessEvent}
    (hGen : (propContract pid key v).Genesis c0)
    (h : ReachChain ((propContract pid key v).Step isOffCurve isProgPda allowed) c0 cN tr) :
    PropBound pid key v cN :=
  (propContract pid key v).trace hGen h

/-- `prop_binding_trace` with the matcher also entered by CPI (`CalleeStep.cpi`, the Core Op 23
    path): the context stays owned by the
    program and keeps its owner and allowlist. See `CalleeStep` for what the step models. -/
theorem prop_cpi_binding_trace {pid key : Pubkey} {v : PropPin} {isOffCurve : IsOffCurvePda}
    {isProgPda allowed : Pubkey → Prop} {c0 cN : Chain} {tr : List LivenessEvent}
    (hGen : (propContract pid key v).Genesis c0)
    (h : ReachChain ((propContract pid key v).CalleeStep isOffCurve isProgPda allowed) c0 cN tr) :
    PropBound pid key v cN :=
  (propContract pid key v).callee_trace hGen h

/-- The identity stored in a context's bytes. -/
def propPinOf (data : ByteArray) : PropPin :=
  ⟨(readPropCtx data).owner, (readPropCtx data).allowedCount, readPropAllowed data⟩

/-- An account whose bytes decode to a non-zero return magic is live. -/
theorem accts_of_data {c : Chain} {k : Pubkey} {P : ByteArray → Prop} (h : P (c.acctOrEmpty k).data)
    (hEmpty : ¬ P ByteArray.empty) : ∃ a, c.accts k = some a ∧ P a.data := by
  cases ha : c.accts k with
  | some a => exact ⟨a, rfl, acctOrEmpty_of_accts ha ▸ h⟩
  | none =>
    rw [show (c.acctOrEmpty k).data = ByteArray.empty by simp [Chain.acctOrEmpty, ha]] at h
    exact absurd h hEmpty

/-- Non-vacuity of Op 2: a state satisfying `Inv` for its own context has an admissible successful
    quote with a positive fill, on the same `propContract`. -/
theorem prop_quote_nonempty : ∃ c pid ctx rest sg ix,
    let ms : List TxAccMeta := ctx :: rest
    let K := propContract pid ctx.key (propPinOf (c.acctOrEmpty ctx.key).data)
    K.Inv c ∧ K.Adm c ms sg ix ∧ 0 < ix.size ∧ byteArrayRead ix 0 = 2 ∧
      (plainProgram Percolator.Matcher.dispatch).ok c pid ms sg ix = true ∧
      0 < readQuoteQty
        (((plainProgram Percolator.Matcher.dispatch).run c pid ms sg ix).acctOrEmpty ctx.key).data 0 := by
  obtain ⟨c, pid, ms, sg, ix, ctx, rest, _, hMs, hB, live, hPos, hOp, ok, _, hFill⟩ :=
    matcherQuoteBoundsReturnAndFrameNV_proved
  obtain ⟨ctx2, rest2, _, hMs2, hRest⟩ :=
    matcherQuoteBoundsReturnAndFrame_proved c pid ms sg ix hB live hPos hOp ok
  obtain ⟨_, hPid, hMagic, _⟩ := hRest
  cases (List.cons.inj (hMs2.symm.trans hMs)).1
  subst hMs
  obtain ⟨a, ha, hM⟩ := accts_of_data (P := fun d => (readPropCtx d).ret.magic = MAGIC_MRET) hMagic
    (by decide)
  have hA := acctOrEmpty_of_accts ha
  refine ⟨c, pid, ctx, rest, sg, ix, ⟨a, ha, hA ▸ hPid, ?_⟩, ⟨hB, live⟩, hPos, hOp, ?_, ?_⟩
  · rw [hA]
    exact ⟨hM, rfl, rfl, fun _ _ => rfl⟩
  · rw [plainProgram_ok]
    exact ok
  · rw [plainProgram_run]
    exact hFill

/-- `Genesis` is inhabited by the state after a concrete successful `InitPropAmm`. -/
theorem prop_genesis_nonempty : ∃ c0 pid ctx rest sg ix,
    matcherOk c0 pid (ctx :: rest) sg ix = true ∧
    let c := runMatcher c0 pid (ctx :: rest) sg ix
    (propContract pid ctx.key (propPinOf (c.acctOrEmpty ctx.key).data)).Genesis c := by
  obtain ⟨c0, pid, ms, sg, ix, hB, live, hPos, hOp, ok⟩ := matcherInitPinsAuthorityAndFrameNV_proved
  obtain ⟨ctx, owner, rest, _, hMs, _⟩ :=
    matcherInitPinsAuthorityAndFrame_proved c0 pid ms sg ix hB live hPos hOp ok
  subst hMs
  refine ⟨c0, pid, ctx, owner :: rest, sg, ix, ok, c0, ctx, _, sg, ix, hB, live, hPos, hOp, ok, rfl,
    rfl, fun a ha => ?_⟩
  obtain ⟨ctx2, _, _, ctx', hMs, hRest⟩ :=
    matcherInitPinsAuthorityAndFrame_proved c0 pid _ sg ix hB live hPos hOp ok
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, hCtx, _, hMagic, _⟩ := hRest
  cases (List.cons.inj hMs).1
  cases Option.some.inj (ha.symm.trans hCtx)
  rw [acctOrEmpty_of_accts ha]
  exact ⟨hMagic, rfl, rfl, fun _ _ => rfl⟩

#eval LeanSVM.Verify.Hygiene.auditCurrentModule "Percolator.Audit."

end Percolator.Audit
