import Percolator.Audit.ExitStepCorollaries

/-!
# Percolator.Audit.ExitStepChain

Composition of two `ExitStepIff` instructions in one slot (`percolator-lean#345`). Success comes from the
`Enabled → ok` direction of the two instances and the final state from their exact commits; no handler
run is assumed. The caller shows the second instruction is enabled on any chain holding the first commit.
-/

set_option autoImplicit false

namespace Percolator.Audit

open LeanSVM LeanSVM.Verify LeanSVM.Verify.Query LeanSVM.Verify.HandlerContract
open LeanSVM.Verify.VerifiedHandler LeanSVM.Verify.VerifiedCpiHandler
open LeanSVM.Verify.DslTrailAndMatcher LeanSVM.Verify.DslTrailAndMatcherExt
open LeanSVM.Verify.DslLiveness LeanSVM.Verify.ExitViewAuto

/-! ### 1. Reading the first commit -/

theorem words_lamports (k x : Pubkey) (fs : Contract.Words) (db : AccountDb) :
    ((Contract.words k fs).apply db x).lamports = (db x).lamports := by
  induction fs generalizing db with
  | nil => rfl
  | cons f fs ih =>
    simp only [Contract.words, Contract.apply]
    rw [ih]
    split
    all_goals simp_all

/-- On a funded transaction whose contract moves no lamports, every key of the committed chain reads as the
    working database. -/
theorem commit_view {K : Contract} {s : Scope} {c c₁ : Chain} (h : c₁.accts = K.commit s c)
    (funded : Funded c s.metas) (en : K.Enabled (fun _ _ => False) s c.acctOrEmpty)
    (lam : ∀ k, (K.apply c.acctOrEmpty k).lamports = (c.acctOrEmpty k).lamports) (k : Pubkey) :
    c₁.acctOrEmpty k = K.apply c.acctOrEmpty k := by
  have get : c₁.acctOrEmpty k = (match K.commit s c k with
      | some a => a
      | none => { key := k, owner := Pubkey.zero, lamports := 0, data := ByteArray.empty, executable := false }) := by
    rw [← h]
    rfl
  cases wr : metaIsWritable s.metas k
  · rw [get, Contract.readOnly en wr]
    simp only [Contract.commit, wr, Bool.false_eq_true, ↓reduceIte]
    rfl
  · obtain ⟨m, hm, hk⟩ := List.any_eq_true.mp wr
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hm
    have key : s.metas[i].key = k := beq_iff_eq.mp (Bool.and_eq_true _ _ ▸ hk).1
    have ne : (c.acctOrEmpty k).lamports ≠ 0 := key ▸ funded ⟨i, hi⟩ (key.symm ▸ wr)
    rw [get]
    simp only [Contract.commit, wr, ↓reduceIte, lam, beq_iff_eq, ne]

theorem totalAccsBytes_congr {c c' : Chain} (all : List TxAccMeta) (sg : List Pubkey)
    (size : ∀ k, (c'.acctOrEmpty k).data.size = (c.acctOrEmpty k).data.size) (ms : List TxAccMeta)
    (seen : List Pubkey) :
    totalAccsBytes (txAccSpecsAux c' all sg seen ms) = totalAccsBytes (txAccSpecsAux c all sg seen ms) := by
  have cons (a : SerializedAccSpec) (r : List SerializedAccSpec) :
      totalAccsBytes (a :: r) = a.stride.toNat + totalAccsBytes r := rfl
  induction ms generalizing seen with
  | nil => rfl
  | cons m rest ih =>
    simp only [txAccSpecsAux, cons]
    rw [ih]
    cases findKeyIdx m.key seen.reverse
    · simp only [SerializedAccSpec.stride, size]
    · rfl

/-- A commit that keeps every data size keeps the transaction's Agave bounds. -/
theorem bounds_of_sizes {c c' : Chain} {ms : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray}
    (B : AgaveTxBounds c ms sg ix) (size : ∀ k, (c'.acctOrEmpty k).data.size = (c.acctOrEmpty k).data.size) :
    AgaveTxBounds c' ms sg ix := by
  refine ⟨B.1, fun m hm => size m.key ▸ B.2.1 m hm, ?_⟩
  rw [txAccSpecs, totalAccsBytes_congr ms sg size]
  exact B.2.2

/-! ### 2. Composition -/

/-- **Two `ExitStepIff` instructions in one slot** (`B1.queue-chain`). The first is enabled at `c`; `next`
    shows the second is enabled on every chain `c₁` holding the first commit, and that its commit gives `Post`. -/
theorem exitStep_compose {P : ProgramDispatch} {n m : Nat}
    {op₁ op₂ : UInt8} {Pre₁ En₁ : Query.Inputs (Fin n) → Scope → Chain → Prop}
    {Pre₂ En₂ : Query.Inputs (Fin m) → Scope → Chain → Prop}
    {Eff₁ : Query.Inputs (Fin n) → Scope → Chain → (Pubkey → Option ChainAcct)}
    {Eff₂ : Query.Inputs (Fin m) → Scope → Chain → (Pubkey → Option ChainAcct)}
    (h₁ : ExitStepIff P op₁ (fun _ : Fin n => .distinct) Pre₁ En₁ none Eff₁)
    (h₂ : ExitStepIff P op₂ (fun _ : Fin m => .distinct) Pre₂ En₂ none Eff₂)
    {c : Chain} {pid : Pubkey} {sg : List Pubkey} {ms₁ ms₂ : List TxAccMeta} {ix₁ ix₂ : ByteArray}
    {isOffCurve : IsOffCurvePda} {isProgPda allowed : Pubkey → Prop}
    (hSign : ∀ k ∈ sg, allowed k ∧ ¬ isOffCurve k)
    (S₁ : PrefixWithDup n (fun _ => .distinct) c ms₁ sg ix₁ pid)
    (tag₁ : 0 < ix₁.size ∧ byteArrayRead ix₁ 0 = op₁) (tag₂ : 0 < ix₂.size ∧ byteArrayRead ix₂ 0 = op₂)
    (pre₁ : Pre₁ (Query.inputs c ms₁ sg ix₁ pid (prefixIndex n S₁.lenLe)) ⟨pid, ms₁, sg⟩ c)
    (en₁ : En₁ (Query.inputs c ms₁ sg ix₁ pid (prefixIndex n S₁.lenLe)) ⟨pid, ms₁, sg⟩ c)
    {Post : Chain → Prop}
    (next : ∀ c₁ : Chain, c₁.accts = Eff₁ (Query.inputs c ms₁ sg ix₁ pid (prefixIndex n S₁.lenLe))
        ⟨pid, ms₁, sg⟩ c → c₁.slot = c.slot →
      ∃ S₂ : PrefixWithDup m (fun _ => .distinct) c₁ ms₂ sg ix₂ pid,
        let x := Query.inputs c₁ ms₂ sg ix₂ pid (prefixIndex m S₂.lenLe)
        Pre₂ x ⟨pid, ms₂, sg⟩ c₁ ∧ En₂ x ⟨pid, ms₂, sg⟩ c₁ ∧
          ∀ c₂ : Chain, c₂.accts = Eff₂ x ⟨pid, ms₂, sg⟩ c₁ → c₂.slot = c₁.slot → Post c₂) :
    LivenessStage (DslChainStep pid P.entrypoint P.cpiHandler isOffCurve isProgPda allowed) (· = c) Post
      (fun c₀ c₂ => ∃ c₁ : Chain,
        c₁.accts = Eff₁ (Query.inputs c ms₁ sg ix₁ pid (prefixIndex n S₁.lenLe)) ⟨pid, ms₁, sg⟩ c₀ ∧
        ∃ S₂ : PrefixWithDup m (fun _ => .distinct) c₁ ms₂ sg ix₂ pid,
          c₂.accts = Eff₂ (Query.inputs c₁ ms₂ sg ix₂ pid (prefixIndex m S₂.lenLe)) ⟨pid, ms₂, sg⟩ c₁) := by
  have slot : ∀ {c' ms ix} {d : Chain},
      (∃ sPost, P.exec c' pid ms sg ix = .ok () sPost ∧ d = commitTx c' ms sg sPost) → d.slot = c'.slot :=
    fun ⟨_, _, e⟩ => e ▸ rfl
  have first := h₁.toStage (pid := pid) (isOffCurve := isOffCurve) (isProgPda := isProgPda) (allowedSigners := allowed)
    (Start := (· = c))
    (Post := fun c₁ => c₁.accts = Eff₁ (Query.inputs c ms₁ sg ix₁ pid (prefixIndex n S₁.lenLe))
      ⟨pid, ms₁, sg⟩ c ∧ c₁.slot = c.slot)
    (Rel := fun c₀ c₁ => c₁.accts = Eff₁ (Query.inputs c ms₁ sg ix₁ pid (prefixIndex n S₁.lenLe))
      ⟨pid, ms₁, sg⟩ c₀) (fun _ => ms₁) (fun _ => sg) (fun _ => ix₁) (fun _ _ => hSign)
    (fun _ e => by
      subst e
      exact ⟨S₁, tag₁.1, tag₁.2, pre₁, en₁, trivial⟩)
    (fun _ _ _ e hA h => by
      subst e
      exact ⟨⟨hA, slot h⟩, hA⟩)
  have second := h₂.toStage (pid := pid) (isOffCurve := isOffCurve) (isProgPda := isProgPda) (allowedSigners := allowed)
    (Start := fun c₁ => c₁.accts = Eff₁ (Query.inputs c ms₁ sg ix₁ pid (prefixIndex n S₁.lenLe))
      ⟨pid, ms₁, sg⟩ c ∧ c₁.slot = c.slot) (Post := Post)
    (Rel := fun c₁ c₂ => ∃ S₂ : PrefixWithDup m (fun _ => .distinct) c₁ ms₂ sg ix₂ pid,
      c₂.accts = Eff₂ (Query.inputs c₁ ms₂ sg ix₂ pid (prefixIndex m S₂.lenLe)) ⟨pid, ms₂, sg⟩ c₁)
    (fun _ => ms₂) (fun _ => sg) (fun _ => ix₂) (fun _ _ => hSign)
    (fun c₁ e => by
      obtain ⟨S₂, pre, en, _⟩ := next c₁ e.1 e.2
      exact ⟨S₂, tag₂.1, tag₂.2, pre, en, trivial⟩)
    (fun c₁ S c₂ e hA h => by
      obtain ⟨_, _, _, post⟩ := next c₁ e.1 e.2
      exact ⟨post c₂ hA (slot h), S, hA⟩)
  exact composeLiveness first second fun _ _ _ _ mid _ r₁ r₂ => ⟨_, r₁, r₂⟩

end Percolator.Audit
