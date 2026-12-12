import Percolator.Verify.TypedGovernanceSpecs
import Percolator.Verify.TypedIncentivesSpecs
open LeanSVM.AccountView (dataPtr keyPtr ownerPtr nextCursor)
open LeanSVM LeanSVM.Input LeanSVM.CPI LeanSVM.Verify LeanSVM.Verify.DoStep LeanSVM.Verify.SvmPeel
open Percolator Percolator.GovernanceModule Percolator.IncentivesModule
open Percolator.Verify.TypedGovernanceSpecs
open Percolator.Verify.TypedIncentivesSpecs
  (currentEpoch incentives_vetoPendingActivation_spec effValue_veto_pending)
namespace Percolator.Verify.TypedVetoComposition
/-! Astra W67: composition of the governance veto with the incentives pending-activation veto. -/
/-- A successful instant veto needs a strict veto majority over the original support and must land
    strictly inside the voting window, before activation. -/
theorem gov_veto_strict_margin_over_support (input : Ptr) (s s' : SvmState)
    (hLo : 41 ≤ s.stackSp.toNat) (hHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (h : handleVetoProposal input s = .ok () s') :
    ∃ n vetoProp ix progId origProp realm mint,
      parseIxOnly input s = .ok (n, vetoProp, ix, progId) s ∧
      nextCursor vetoProp s = .ok origProp s ∧
      nextCursor origProp s = .ok realm s ∧
      nextCursor realm s = .ok mint s ∧
      (let vp := GovProposal.read s (dataPtr vetoProp)
       let op := GovProposal.read s (dataPtr origProp)
       let supply := max vp.snapshotSupply.toNat (s.readU64 (dataPtr mint + 36)).toNat
       0 < supply ∧ supply / 2 < vp.yesVotes.toNat ∧
       min op.yesVotes.toNat (supply - 1) < vp.yesVotes.toNat ∧
       s.slot.toNat < vp.votingEndSlot.toNat +
         (GovRealm.read s (dataPtr realm)).votingPeriodSlots.toNat) := by
  obtain ⟨n, vetoProp, ix, progId, origProp, realm, mint, hp, h1, h2, h3, hV⟩ :=
    (gov_veto_requires_strict_veto_majority_and_window input s s' hLo hHi h).2
  obtain ⟨-, -, -, -, -, -, -, -, -, -, hwin, hsup0, hsup1, hmin, -⟩ := hV
  exact ⟨n, vetoProp, ix, progId, origProp, realm, mint, hp, h1, h2, h3, hsup0, hsup1, hmin, hwin⟩
/-- When a governance veto (`passed = 2`) matches a pending activation strictly before its
    activation epoch, the pending state is cleared (restoring the pre-pending effective value) and
    every unrelated target / schedule entry is preserved byte-for-byte. -/
theorem veto_cancels_pending_and_preserves_other_targets (input : Ptr) (s s' : SvmState)
    (hLo : 145 ≤ s.stackSp.toNat) (hHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (h : handleVetoPendingActivation input s = .ok () s') :
    CpiHandlerFree (handleVetoPendingActivation input) ∧
    ∃ n cfg ix progId origProp target,
      parseIxOnly input s = .ok (n, cfg, ix, progId) s ∧
      nextCursor cfg s = .ok origProp s ∧
      nextCursor origProp s = .ok target s ∧
      (GovProposal.read s (dataPtr origProp)).passed = 2 ∧
      (∀ (_ : SpanValid (dataPtr cfg) IncentiveConfig.size)
        (_ : SpanValid (dataPtr target) IncentiveTarget.size)
        (_ : spansDisjoint (dataPtr target) IncentiveTarget.size
          (dataPtr cfg) IncentiveConfig.size),
        (GovProposal.read s (dataPtr origProp)).actionKind = 2 →
        (currentEpoch s cfg).toNat <
          (IncentiveConfig.read s (dataPtr cfg)).pendingMintActivateEpoch.toNat ∧
        (IncentiveConfig.read s' (dataPtr cfg)).pendingMintBps = 0 ∧
        (IncentiveConfig.read s' (dataPtr cfg)).pendingMintActivateEpoch = 0 ∧
        (IncentiveConfig.read s' (dataPtr cfg)).pendingMintPropId = 0 ∧
        IncentiveTarget.read s' (dataPtr target) = IncentiveTarget.read s (dataPtr target) ∧
        ∀ e : UInt64,
          effValue (IncentiveConfig.read s' (dataPtr cfg)).activeMintBps
            (IncentiveConfig.read s' (dataPtr cfg)).pendingMintBps
            (IncentiveConfig.read s' (dataPtr cfg)).pendingMintActivateEpoch e =
          (IncentiveConfig.read s (dataPtr cfg)).activeMintBps) ∧
      (∀ (_ : SpanValid (dataPtr cfg) IncentiveConfig.size)
        (_ : SpanValid (dataPtr target) IncentiveTarget.size)
        (_ : spansDisjoint (dataPtr target) IncentiveTarget.size
          (dataPtr cfg) IncentiveConfig.size),
        ∀ other sz a, SpanValid other sz →
          spansDisjoint other sz (dataPtr cfg) IncentiveConfig.size →
          spansDisjoint other sz (dataPtr target) IncentiveTarget.size →
          inSpan other sz a → s'.mem a = s.mem a) := by
  obtain ⟨hCpi, n, cfg, ix, progId, origProp, target, hp, h1, h2, hV⟩ :=
    incentives_vetoPendingActivation_spec input s s' hLo hHi h
  obtain ⟨-, -, -, hpass, -, -, -, -, -, hbig⟩ := hV
  refine ⟨hCpi, n, cfg, ix, progId, origProp, target, hp, h1, h2, hpass, ?_, ?_⟩
  · intro validCfg validTarget apart hkind
    obtain ⟨-, -, -, -, hkind2, -, -⟩ := hbig validCfg validTarget apart
    obtain ⟨hlt, _, hc', ht', heff⟩ := hkind2 hkind
    exact ⟨hlt, congrArg IncentiveConfig.pendingMintBps hc',
      congrArg IncentiveConfig.pendingMintActivateEpoch hc',
      congrArg IncentiveConfig.pendingMintPropId hc', ht', heff⟩
  · intro validCfg validTarget apart other sz a valid djC djT ha
    obtain ⟨hW, -, -, -, -, -, -⟩ := hbig validCfg validTarget apart
    exact hW.kept valid (fun w hw => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
      rcases hw with rfl | rfl
      · exact djC
      · exact djT) a ha
/-- Corollary: cancelling a pending activation before activation restores the prior `curValue`
    for every epoch, with zero residual pending state. -/
theorem veto_restores_effective_value_immediately (input : Ptr) (s s' : SvmState)
    (hLo : 145 ≤ s.stackSp.toNat) (hHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (h : handleVetoPendingActivation input s = .ok () s') :
    ∃ n cfg ix progId origProp target,
      parseIxOnly input s = .ok (n, cfg, ix, progId) s ∧
      nextCursor cfg s = .ok origProp s ∧
      nextCursor origProp s = .ok target s ∧
      ∀ (_ : SpanValid (dataPtr cfg) IncentiveConfig.size)
        (_ : SpanValid (dataPtr target) IncentiveTarget.size)
        (_ : spansDisjoint (dataPtr target) IncentiveTarget.size
          (dataPtr cfg) IncentiveConfig.size),
        (GovProposal.read s (dataPtr origProp)).actionKind = 2 →
        (∀ e : UInt64,
          effValue (IncentiveConfig.read s' (dataPtr cfg)).activeMintBps
            (IncentiveConfig.read s' (dataPtr cfg)).pendingMintBps
            (IncentiveConfig.read s' (dataPtr cfg)).pendingMintActivateEpoch e =
          (IncentiveConfig.read s (dataPtr cfg)).activeMintBps) ∧
        (IncentiveConfig.read s' (dataPtr cfg)).pendingMintBps = 0 ∧
        (IncentiveConfig.read s' (dataPtr cfg)).pendingMintActivateEpoch = 0 ∧
        (IncentiveConfig.read s' (dataPtr cfg)).pendingMintPropId = 0 := by
  obtain ⟨-, n, cfg, ix, progId, origProp, target, hp, h1, h2, hV⟩ :=
    incentives_vetoPendingActivation_spec input s s' hLo hHi h
  obtain ⟨-, -, -, -, -, -, -, -, -, hbig⟩ := hV
  refine ⟨n, cfg, ix, progId, origProp, target, hp, h1, h2,
    fun validCfg validTarget apart hkind => ?_⟩
  obtain ⟨-, -, -, -, hkind2, -, -⟩ := hbig validCfg validTarget apart
  obtain ⟨_, _, hc', _, heff⟩ := hkind2 hkind
  exact ⟨heff, congrArg IncentiveConfig.pendingMintBps hc',
    congrArg IncentiveConfig.pendingMintActivateEpoch hc',
    congrArg IncentiveConfig.pendingMintPropId hc'⟩
open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedVetoComposition."
end Percolator.Verify.TypedVetoComposition