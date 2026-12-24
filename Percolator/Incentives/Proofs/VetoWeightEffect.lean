import Percolator.Incentives.Proofs.VetoWeightWorks

/-!
# Percolator.Incentives.Proofs.VetoWeightEffect

The audit's promises of op 10.
-/
set_option autoImplicit false

namespace Percolator.Incentives

open LeanSVM LeanSVM.Verify LeanSVM.Verify.Query LeanSVM.Verify.CallRecord LeanSVM.Verify.VerifiedHandler
open LeanSVM.Verify.DslMultiWrite
open ConstructiveChainAuto TxForward

def WeightEffect (d : VetoWeight) : Prop :=
  let c := d.cfg.before
  let t := d.target.before
  d.target.after = { t with pendingWeight := 0, pendingActivateEpoch := 0, pendingPropId := 0 } ∧
  d.cfg.after.weightReserve.toNat + reserved t.activeWeight t.pendingWeight t.pendingActivateEpoch =
    c.weightReserve.toNat + t.activeWeight.toNat ∧
  d.cfg.after = { c with weightReserve := d.cfg.after.weightReserve } ∧
  d.cfg.OnlyDataChanges ∧ d.target.OnlyDataChanges ∧ d.OnlyChanges [d.cfg.key, d.target.key]

theorem weight_full (d : VetoWeight) (h : d.ok) : WeightEffect d ∧
    byteArrayReadU32 d.cfg.new.data 0 = CONFIG ∧ byteArrayReadU32 d.target.new.data 0 = TARGET := by
  have allowed := weight_onlyIf d h
  have ran := d.row (rows := rows) rfl (by simp [rows] : ((10 : UInt8), vetoWeightEntry) ∈ rows) h
  rw [weightEntry_eq] at ran
  obtain ⟨three, ran⟩ := RanCalling.exactly d.fits ran (show 3 < 2 ^ 64 by decide)
  obtain ⟨count, v, new, b, before, done, saw, sat, read, computed, _, _, _, _, _, _, _, _, _, _, _, wrote, stepped,
    agree, _, _⟩ := Handler.ran vetoWeight (weight_safe d.c.slot) (weight_bounded d.c.slot) d.fits ran
      (show 3 < 2 ^ 64 by decide)
  cases stepped
  have key := d.key_eq saw
  obtain ⟨_, _, _, _, _, ⟨cfgLamports, _, cfgSize, cfgTag⟩,
    ⟨targetLamports, _, targetSize, targetTag⟩, _, _, _, _, _, _, _, _, _,
    _, _, _, early, _⟩ := allowed
  obtain ⟨a, get, _⟩ := saw.account (sat _ (List.Mem.head _)) rfl
  obtain ⟨a', get2, _⟩ := saw.account (sat _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))) rfl
  have get' : d.c.accts (d.key VetoWeightAcc.cfg) = some a := by
    rw [key]
    exact get
  have get2' : d.c.accts (d.key VetoWeightAcc.target) = some a' := by
    rw [key]
    exact get2
  have old : d.c.acctOrEmpty (d.key VetoWeightAcc.cfg) = a := by simp only [Chain.acctOrEmpty, get']
  have old2 : d.c.acctOrEmpty (d.key VetoWeightAcc.target) = a' := by simp only [Chain.acctOrEmpty, get2']
  have size : a.data.size = 208 := old ▸ cfgSize
  have size2 : a'.data.size = 168 := old2 ▸ targetSize
  -- The new reserve is the one the two reads give.
  have newIs : new.toNat + (held d.target.before.activeWeight d.target.before.pendingWeight).toNat =
      d.cfg.before.weightReserve.toNat + d.target.before.activeWeight.toNat := by
    have data (i : Fin VetoWeightAcc.count) := show (trailingInputs d.c d.metas d.sg d.ix d.pid
        (prefixIndex VetoWeightAcc.count count) VetoWeightAcc.count).acct i = d.c.acctOrEmpty (d.key i) by
      rw [saw.acct, ← key]
    have vIs : v.active = d.target.before.activeWeight ∧ v.pending = d.target.before.pendingWeight ∧
        v.reserve = d.cfg.before.weightReserve := by
      simp only [vetoWeight, query_bind, query_pure] at read
      obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
        _, _, _, _, _, _, _, _, _, _, _, _, a4, ha, p, hp, r, hr, hv⟩ := read
      rw [← hv]
      refine ⟨?_, ?_, ?_⟩
      · injection ha with q
        rw [← q]
        change byteArrayReadU64 (Inputs.acct _ _).data 104 = _
        rw [data]
        rfl
      · injection hp with q
        rw [← q]
        change byteArrayReadU64 (Inputs.acct _ _).data 112 = _
        rw [data]
        rfl
      · injection hr with q
        rw [← q]
        change byteArrayReadU64 (Inputs.acct _ _).data 200 = _
        rw [data]
        rfl
    simp only [vetoWeight, Scalar.eval_ok_bind, Scalar.eval_ok_require] at computed
    obtain ⟨_, _, _, _, _, _, rest, hrest, hadd⟩ := computed
    have both : (do
        let rest ← Scalar.sub v.reserve (held v.active v.pending)
        Scalar.add rest v.active : Scalar UInt64).eval = .ok new := by
      simp only [Scalar.eval_ok_bind]
      exact ⟨rest, hrest, hadd⟩
    obtain ⟨part', e⟩ := (reserve_ok (active_le_held _ _)).mp both
    rw [e, ← vIs.1, ← vIs.2.1, ← vIs.2.2]
    exact reserve_toNat (active_le_held _ _) part'
  let cfgWords : HandlerContract.Contract.Words := (IncentiveConfig.set [.weightReserve new]).words
  let targetWords : HandlerContract.Contract.Words :=
    (IncentiveTarget.set [.pendingWeight 0, .pendingActivateEpoch 0, .pendingPropId 0]).words
  have written := wrote.written (d.key VetoWeightAcc.cfg, cfgWords) (List.mem_ofFn.mpr ⟨0, by
    rw [key]
    rfl⟩) a get'
  have written2 := wrote.written (d.key VetoWeightAcc.target, targetWords) (List.mem_ofFn.mpr ⟨1, by
    rw [key]
    rfl⟩) a' get2'
  have account (k : Pubkey) (x : ChainAcct) (words : HandlerContract.Contract.Words) (live : x.lamports ≠ 0)
      (w : (commitIx d.c d.metas d.sg before).accts k = some { x with data := afterWrites x words }) :
      d.after.acctOrEmpty k = { x with data := DslLifecycle.applyWordsBytes x.data words } := by
    have is : d.committed.acctOrEmpty k = { x with data := afterWrites x words } := by
      simp only [Chain.acctOrEmpty, (agree k).trans w]
    rw [d.after_acct h (.inl (is ▸ live)), is, show afterWrites x words = DslLifecycle.applyWordsBytes x.data words
      from DslLifecycle.contract_words_apply_data ..]
  have new1 : d.cfg.new = { a with data := DslLifecycle.applyWordsBytes a.data cfgWords } :=
    account _ a cfgWords (old ▸ cfgLamports) written
  have new2 : d.target.new = { a' with data := DslLifecycle.applyWordsBytes a'.data targetWords } :=
    account _ a' targetWords (old2 ▸ targetLamports) written2
  have was : d.cfg.old = a := old
  have was2 : d.target.old = a' := old2
  have cfgAfter : d.cfg.after = { d.cfg.before with weightReserve := new } := by
    change IncentiveConfig.readBytes d.cfg.new.data = { IncentiveConfig.readBytes d.cfg.old.data with weightReserve
        := new }
    rw [new1, was]
    change IncentiveConfig.readBytes (DslLifecycle.applyWordsBytes a.data (IncentiveConfig.set [.weightReserve
        new]).words) = _
    rw [IncentiveConfig.readBytes_set a.data [.weightReserve new] (show 208 ≤ a.data.size by omega)]
    rfl
  have cfgMark : byteArrayReadU32 d.cfg.new.data 0 = CONFIG := by
    rw [new1]
    change byteArrayReadU32 (DslLifecycle.applyWordsBytes a.data cfgWords) 0 = _
    unfold cfgWords
    rw [IncentiveConfig.set_marker _ _ (show 208 ≤ a.data.size by omega)]
    · rfl
    · exact was ▸ cfgTag
  have targetMark : byteArrayReadU32 d.target.new.data 0 = TARGET := by
    rw [new2]
    change byteArrayReadU32 (DslLifecycle.applyWordsBytes a'.data targetWords) 0 = _
    unfold targetWords
    rw [IncentiveTarget.set_marker _ _ (show 168 ≤ a'.data.size by omega)]
    · rfl
    · exact was2 ▸ targetTag
  refine ⟨?_, cfgMark, targetMark⟩
  refine ⟨?_, ?_, ?_, ⟨cfgLamports, ?_, ?_⟩, ⟨targetLamports, ?_, ?_⟩, fun k out => ?_⟩
  · change IncentiveTarget.readBytes d.target.new.data = { IncentiveTarget.readBytes d.target.old.data with
      pendingWeight := 0, pendingActivateEpoch := 0, pendingPropId := 0 }
    rw [new2, was2]
    change IncentiveTarget.readBytes (DslLifecycle.applyWordsBytes a'.data
      (IncentiveTarget.set [.pendingWeight 0, .pendingActivateEpoch 0, .pendingPropId 0]).words) = _
    rw [IncentiveTarget.readBytes_set a'.data [.pendingWeight 0, .pendingActivateEpoch 0, .pendingPropId 0]
      (show 168 ≤ a'.data.size by omega)]
    rfl
  · rw [cfgAfter, reserved_eq early]
    exact newIs
  · rw [cfgAfter]
  · rw [new1, was]
  · rw [new1, was]
    exact DslLifecycle.applyWordsBytes_size _ _
  · rw [new2, was2]
  · rw [new2, was2]
    exact DslLifecycle.applyWordsBytes_size _ _
  · simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at out
    have same : d.committed.acctOrEmpty k = (commitIx d.c d.metas d.sg before).acctOrEmpty k := by
      unfold Chain.acctOrEmpty
      rw [agree k]
    rw [same]
    refine wrote.others k fun member => ?_
    obtain ⟨p, listed, rfl⟩ := List.mem_map.mp member
    obtain ⟨j, rfl⟩ := List.mem_ofFn.mp listed
    match j with
    | 0 => exact out.1 (key _).symm
    | 1 => exact out.2 (key _).symm

theorem weight_effect (d : VetoWeight) (h : d.ok) : WeightEffect d := (weight_full d h).1

theorem vetoWeight_onlyIf : ∀ d : VetoWeight, d.ok → d.Allowed := fun d h => by
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17, a18, a19, a20, a21⟩ :=
    weight_onlyIf d h
  exact ⟨a1, a2, a3, ⟨a4, a6, a8, a9, a10, a11, a12, a13, a14, a18, a19⟩, ⟨a5, a7, a15, a20, a17, a21⟩, a16⟩

theorem vetoWeight_works : ∀ d : VetoWeight, d.Allowed → d.ok := fun d h => by
  obtain ⟨a1, a2, a3, ⟨a4, a6, a8, a9, a10, a11, a12, a13, a14, a18, a19⟩, ⟨a5, a7, a15, a20, a17, a21⟩, a16⟩ := h
  exact weight_works d
    ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17, a18, a19, a20, a21⟩

theorem vetoWeight_effect : VetoWeight.Effect := fun d h => weight_effect d h

theorem vetoWeight_whoCan : VetoWeight.WhoCan := fun d => ⟨vetoWeight_onlyIf d, vetoWeight_works d⟩

#print axioms vetoWeight_whoCan
#print axioms vetoWeight_effect

theorem vetoWeight_keeps : ∀ d : VetoWeight, d.ok →
    byteArrayReadU32 d.cfg.new.data 0 = CONFIG ∧ byteArrayReadU32 d.target.new.data 0 = TARGET :=
  fun d h => (weight_full d h).2

end Percolator.Incentives
