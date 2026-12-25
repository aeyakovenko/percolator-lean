import LeanSVM.Verify.PromiseHistory

/-!
# Percolator.Incentives.Proofs.Ran

An instruction seen in a history ran, so a sentence about two of them needs no premise that they succeeded.
-/
set_option autoImplicit false

namespace Percolator.Incentives

open LeanSVM LeanSVM.Verify

/-- `d`, with what the called programs do replaced. -/
def withCallees {entry : Ptr → SolanaM Unit} {op : UInt8} {n : Nat} (d : Attempt entry op n)
    (cpi : VerifyCpiHandler) (linked : List (List UInt8))
    (returns : (UInt64 → UInt8) → CpiInvocation → Option (List UInt8 × List UInt8))
    (policy : CpiPolicyNested d.pid cpi) (unlinked : PinnedUnlinked linked) : Attempt entry op n where
  c := d.c
  pid := d.pid
  sg := d.sg
  ix := d.ix
  metas := d.metas
  cpi := cpi
  linked := linked
  returns := returns
  enough := d.enough
  fits := d.fits
  opcode := d.opcode
  policy := policy
  unlinked := unlinked

/-- A call seen in a history succeeded with what the called programs did there, which need not be what `d` says. -/
theorem stepped_ran {entry : Ptr → SolanaM Unit} {op : UInt8} {n : Nat} {dep : Deployment}
    {d : Attempt entry op n} (same : dep.entrypoint = entry) (stepped : Stepped dep d) :
    ∃ cpi linked returns policy unlinked,
      (withCallees d cpi linked returns policy unlinked).ok ∧
      (withCallees d cpi linked returns policy unlinked).committed = d.committed ∧
      Stepped dep (withCallees d cpi linked returns policy unlinked) := by
  obtain ⟨program, step⟩ := stepped
  have seen := step
  generalize after : d.committed = c' at step
  generalize made : d.calls = calls at step
  cases step with
  | @ours _ _ _ _ cpi linked returns post policy _ _ unlinked run recorded accepted =>
    refine ⟨cpi, linked, returns, program ▸ policy, unlinked, ?_⟩
    rw [same, ← program] at run
    rw [← program] at accepted
    have ran : entry ACC_MEM_LO (withCallees d cpi linked returns (program ▸ policy) unlinked).start =
        .ok () post := run
    have committed : (withCallees d cpi linked returns (program ▸ policy) unlinked).committed = d.committed := by
      rw [after]
      unfold Attempt.committed
      rw [Attempt.result_of_run _ ran accepted]
      rfl
    have traced : (withCallees d cpi linked returns (program ▸ policy) unlinked).calls = d.calls := by
      rw [made]
      unfold Attempt.calls
      rw [Attempt.result_of_run _ ran accepted]
      exact recorded
    refine ⟨⟨post, ran, accepted⟩, by rw [← after]; exact committed, program, ?_⟩
    change EntryStep dep d.c (.ours d.metas d.sg d.ix _) _
    rw [traced, committed]
    exact seen

/-- Both instructions of `Later`, with what the called programs did then. -/
theorem later_ran {entry : Ptr → SolanaM Unit} {op₁ op₂ : UInt8} {n₁ n₂ : Nat} {dep : Deployment}
    {d₁ : Attempt entry op₁ n₁} {d₂ : Attempt entry op₂ n₂} (later : Later dep d₁ d₂) :
    ∃ cpi linked returns policy unlinked cpi' linked' returns' policy' unlinked',
      Later dep (withCallees d₁ cpi linked returns policy unlinked)
        (withCallees d₂ cpi' linked' returns' policy' unlinked') ∧
      (withCallees d₁ cpi linked returns policy unlinked).ok ∧
      (withCallees d₂ cpi' linked' returns' policy' unlinked').ok := by
  obtain ⟨reached, stepped₁, stepped₂, between, path⟩ := later
  obtain ⟨cpi, linked, returns, policy, unlinked, ok₁, after, again₁⟩ := stepped_ran reached.1 stepped₁
  obtain ⟨cpi', linked', returns', policy', unlinked', ok₂, -, again₂⟩ := stepped_ran reached.1 stepped₂
  exact ⟨cpi, linked, returns, policy, unlinked, cpi', linked', returns', policy', unlinked',
    ⟨reached, again₁, again₂, between, after.symm ▸ path⟩, ok₁, ok₂⟩

end Percolator.Incentives
