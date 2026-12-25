import LeanSVM.Verify.HandlerCloses
import Percolator.Incentives.Proofs.VetoAddWorks

/-!
# Percolator.Incentives.Proofs.VetoAddEffect

The audit's promises of op 11.
-/
set_option autoImplicit false

namespace Percolator.Incentives

open LeanSVM LeanSVM.Verify LeanSVM.Verify.Query LeanSVM.Verify.CallRecord LeanSVM.Verify.VerifiedHandler
open LeanSVM.Verify.DslMultiWrite
open ConstructiveChainAuto TxForward

def AddEffect (d : VetoAdd) : Prop :=
  let c := d.cfg.before
  let t := d.target.before
  d.target.Closed ∧ d.payer.new.lamports.toNat = d.payer.old.lamports.toNat + d.target.old.lamports.toNat ∧
  d.payer.new = { d.payer.old with lamports := d.payer.new.lamports } ∧
  d.cfg.after.targetCount.toNat + 1 = c.targetCount.toNat ∧
  d.cfg.after.weightReserve.toNat + reserved t.activeWeight t.pendingWeight t.pendingActivateEpoch =
    c.weightReserve.toNat ∧
  d.cfg.after = { c with targetCount := d.cfg.after.targetCount, weightReserve := d.cfg.after.weightReserve } ∧
  d.cfg.OnlyDataChanges ∧ d.OnlyChanges [d.cfg.key, d.target.key, d.payer.key]

theorem add_full (d : VetoAdd) (h : d.ok) : AddEffect d ∧ byteArrayReadU32 d.cfg.new.data 0 = CONFIG := by
  obtain ⟨allowed, c₁, new, restIs, countIs, cfgNow, others, shut⟩ := add_facts d h
  obtain ⟨distinct, four, _, _, _, _, cfgRecord, targetRecord, _, _, _, _, _, _, _, _, _, _, idle, _, _, _,
    early, _⟩ := allowed
  have apart (i j : Fin VetoAddAcc.count) (ne : i.val ≠ j.val) : d.key i ≠ d.key j := by
    have dd := distinct
    unfold Attempt.Distinct at dd
    intro e
    have il : i.val < (d.metas.map TxAccMeta.key).length := by
      rw [List.length_map, four]
      exact i.isLt
    have jl : j.val < (d.metas.map TxAccMeta.key).length := by
      rw [List.length_map, four]
      exact j.isLt
    refine ne ((List.Nodup.getElem_inj dd (hi := il) (hj := jl)).mp ?_)
    rw [List.getElem_map, List.getElem_map]
    exact e
  have payerCfg : d.payer.key ≠ d.cfg.key := (apart VetoAddAcc.cfg VetoAddAcc.payer (show 0 ≠ 3 by decide)).symm
  have targetCfg : d.target.key ≠ d.cfg.key := (apart VetoAddAcc.cfg VetoAddAcc.target (show 0 ≠ 2 by decide)).symm
  have closed : d.target.Closed := (shut.closed d VetoAddAcc.target IncentiveTarget.readBytes rfl).1
  have limit (k : Pubkey) : Handler.InLimit d.c c₁ k := by
    unfold Handler.InLimit
    by_cases here : k = d.cfg.key
    · subst here
      rw [cfgNow]
      change (DslLifecycle.applyWordsBytes d.cfg.old.data _).size ≤ _
      rw [DslLifecycle.applyWordsBytes_size]
      exact Nat.le_add_right _ _
    · rw [others k here]
      exact Nat.le_add_right _ _
  have sum := shut.lamports
  rw [others _ payerCfg, others _ targetCfg] at sum
  have positive : (d.c.acctOrEmpty d.target.key).lamports.toNat ≠ 0 := fun zero =>
    targetRecord.1 (UInt64.toNat_inj.mp zero)
  have stays : (d.committed.acctOrEmpty d.payer.key).lamports ≠ 0 := fun zero => by
    rw [zero] at sum
    have : (0 : UInt64).toNat = 0 := rfl
    omega
  have paid : d.payer.new = d.committed.acctOrEmpty d.payer.key := d.after_acct h (.inl stays)
  have cfgKept : d.committed.acctOrEmpty d.cfg.key = c₁.acctOrEmpty d.cfg.key := by
    unfold Chain.acctOrEmpty
    rw [shut.others _ (Ne.symm targetCfg) (Ne.symm payerCfg) (limit _)]
  have live : (d.committed.acctOrEmpty d.cfg.key).lamports ≠ 0 := by
    rw [cfgKept, cfgNow]
    exact cfgRecord.1
  have cfgNew : d.cfg.new = { d.cfg.old with data := addData d.cfg.old.data new } := by
    have is : d.cfg.new = d.committed.acctOrEmpty d.cfg.key := d.after_acct h (.inl live)
    rw [is, cfgKept, cfgNow]
  have size : d.cfg.old.data.size = 208 := cfgRecord.2.2.1
  have cfgAfter : d.cfg.after = { d.cfg.before with targetCount := new.2, weightReserve := new.1 } := by
    change IncentiveConfig.readBytes d.cfg.new.data = { IncentiveConfig.readBytes d.cfg.old.data with
      targetCount := new.2, weightReserve := new.1 }
    rw [cfgNew]
    change IncentiveConfig.readBytes (DslLifecycle.applyWordsBytes d.cfg.old.data
      (IncentiveConfig.set [.targetCount new.2, .weightReserve new.1]).words) = _
    rw [IncentiveConfig.readBytes_set d.cfg.old.data [.targetCount new.2, .weightReserve new.1]
      (show 208 ≤ d.cfg.old.data.size by omega)]
    rfl
  have cfgMark : byteArrayReadU32 d.cfg.new.data 0 = CONFIG := by
    rw [cfgNew]
    change byteArrayReadU32 (DslLifecycle.applyWordsBytes d.cfg.old.data
      (IncentiveConfig.set [.targetCount new.2, .weightReserve new.1]).words) 0 = _
    rw [IncentiveConfig.set_marker _ _ (show 208 ≤ d.cfg.old.data.size by omega)]
    · rfl
    · exact cfgRecord.2.2.2
  refine ⟨?_, cfgMark⟩
  refine ⟨closed, ?_, ?_, ?_, ?_, ?_, ⟨cfgRecord.1, ?_, ?_⟩, fun k out => ?_⟩
  · rw [paid]
    exact sum
  · rw [paid]
    have whole := shut.dest (limit _)
    rw [others _ payerCfg] at whole
    exact whole
  · rw [cfgAfter]
    exact countIs
  · rw [cfgAfter, reserved_eq early, idle_held _ idle]
    exact restIs
  · rw [cfgAfter]
  · rw [cfgNew]
  · rw [cfgNew]
    exact DslLifecycle.applyWordsBytes_size _ _
  · simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at out
    rw [← others k out.1]
    unfold Chain.acctOrEmpty
    rw [shut.others k out.2.1 out.2.2 (limit _)]

theorem add_effect (d : VetoAdd) (h : d.ok) : AddEffect d := (add_full d h).1

#print axioms add_onlyIf
#print axioms add_works
#print axioms add_effect

theorem vetoAdd_onlyIf : ∀ d : VetoAdd, d.ok → d.Allowed := fun d h => by
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, ak, a17, a18, a19, a20, a21, a22,
    a23, a24⟩ := add_onlyIf d h
  exact ⟨a1, a2, a3, ⟨a4, a7, a9, a10, a11, a12, a13, a14, a15, a20, a21⟩, ⟨a5, a8, a16, a22, a17, a23⟩, ak, a18, a24.1,
    a19, a6, a24.2⟩

theorem vetoAdd_works : ∀ d : VetoAdd, d.Allowed → d.ok := fun d h => by
  obtain ⟨a1, a2, a3, ⟨a4, a7, a9, a10, a11, a12, a13, a14, a15, a20, a21⟩, ⟨a5, a8, a16, a22, a17, a23⟩, ak, a18,
      count,
    a19, a6, room⟩ := h
  exact add_works d ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, ak, a17, a18, a19, a20,
    a21, a22, a23, count, room⟩

theorem vetoAdd_effect : VetoAdd.Effect := fun d h => add_effect d h

theorem vetoAdd_whoCan : VetoAdd.WhoCan := fun d => ⟨vetoAdd_onlyIf d, vetoAdd_works d⟩

#print axioms vetoAdd_whoCan
#print axioms vetoAdd_effect

theorem vetoAdd_keeps : ∀ d : VetoAdd, d.ok → byteArrayReadU32 d.cfg.new.data 0 = CONFIG := fun d h => (add_full d h).2

end Percolator.Incentives
