import Percolator.Incentives.Proofs.VetoWeight

/-!
# Percolator.Incentives.Proofs.VetoWeightWorks

Not yet part of the deployed program: the Incentives module still runs the old handlers.

Op 10: an allowed veto of a weight succeeds.
-/
set_option autoImplicit false

namespace Percolator.Incentives

open LeanSVM LeanSVM.Verify LeanSVM.Verify.Query LeanSVM.Verify.CallRecord LeanSVM.Verify.VerifiedHandler
open LeanSVM.Verify.DslMultiWrite
open ConstructiveChainAuto TxForward

theorem weight_works (d : VetoWeight) (allowed : WeightAllowed d) : d.ok := by
  obtain ⟨distinct, three, one, wcfg, wtarget, cfgRecord, targetRecord, govIs, propSize, lamports, magic, realm,
    vetoed, weight, ofCfg, targetIs, same, positive, started, early, part'⟩ := allowed
  have part : (held d.target.before.activeWeight d.target.before.pendingWeight).toNat ≤
      d.cfg.before.weightReserve.toNat := reserved_eq early ▸ part'
  have count : VetoWeightAcc.count ≤ d.metas.length := d.enough
  have unique : ((d.metas.take VetoWeightAcc.count).map TxAccMeta.key).Nodup := by
    rw [List.take_of_length_le (Nat.le_of_eq three)]
    exact distinct
  let x := trailingInputs d.c d.metas d.sg d.ix d.pid (prefixIndex VetoWeightAcc.count count) VetoWeightAcc.count
  have saw : Saw x d.c d.metas d.sg d.ix d.pid := by
    have s := Saw.of_inputs (c := d.c) (sg := d.sg) (ix := d.ix) (pid := d.pid) count
    exact ⟨s.keys, s.acct, s.writable, s.signer, s.data, s.program⟩
  have key := d.key_eq saw
  have cfgData : x.acct VetoWeightAcc.cfg = d.cfg.old := by
    rw [saw.acct, ← key]
    rfl
  have propData : x.acct VetoWeightAcc.prop = d.prop.old := by
    rw [saw.acct, ← key]
    rfl
  have targetData : x.acct VetoWeightAcc.target = d.target.old := by
    rw [saw.acct, ← key]
    rfl
  obtain ⟨cfgLamports, cfgOwner, cfgSize, cfgTag⟩ := cfgRecord
  obtain ⟨targetLamports, targetOwner, targetSize, targetTag⟩ := targetRecord
  have cfgSize' : d.cfg.old.data.size = 208 := cfgSize
  have targetSize' : d.target.old.data.size = 168 := targetSize
  have sat : ∀ p ∈ (vetoWeight d.c.slot).specs, p.2.Sat x p.1 := by
    intro p listed
    simp only [vetoWeight, List.mem_cons, List.not_mem_nil, or_false] at listed
    rcases listed with rfl | rfl | rfl
    · refine ⟨fun _ => ?_, fun h => (by cases h), ?_, fun _ => ?_, (fun _ _ h => (by cases h)), fun off v h => ?_,
        fun _ => ?_, fun n h => ?_⟩
      · rw [saw.writable, ← key]
        exact wcfg
      · change (x.acct VetoWeightAcc.cfg).owner = x.pid
        rw [cfgData, saw.program]
        exact cfgOwner
      · change (208 : UInt64) ≤ UInt64.ofNat (x.acct VetoWeightAcc.cfg).data.size
        rw [cfgData, cfgSize']
        decide
      · cases h
        change byteArrayReadU32 (x.acct VetoWeightAcc.cfg).data 0 = IncentiveConfig.marker
        rw [cfgData]
        exact cfgTag
      · change (x.acct VetoWeightAcc.cfg).lamports ≠ 0
        rw [cfgData]
        exact cfgLamports
      · cases h
        change UInt64.ofNat (x.acct VetoWeightAcc.cfg).data.size = 208
        rw [cfgData, cfgSize']
        rfl
    · refine ⟨fun h => (by cases h), fun h => (by cases h), trivial, fun _ => ?_, (fun _ _ h => (by cases h)),
        fun off v h => ?_, fun h => (by cases h), fun n h => ?_⟩
      · change (144 : UInt64) ≤ UInt64.ofNat (x.acct VetoWeightAcc.prop).data.size
        rw [propData, propSize]
        decide
      · cases h
        change byteArrayReadU32 (x.acct VetoWeightAcc.prop).data 0 = 0x50525647
        rw [propData]
        exact magic
      · cases h
        change UInt64.ofNat (x.acct VetoWeightAcc.prop).data.size = 144
        rw [propData, propSize]
        rfl
    · refine ⟨fun _ => ?_, fun h => (by cases h), ?_, fun _ => ?_, (fun _ _ h => (by cases h)), fun off v h => ?_,
        fun _ => ?_, fun n h => ?_⟩
      · rw [saw.writable, ← key]
        exact wtarget
      · change (x.acct VetoWeightAcc.target).owner = x.pid
        rw [targetData, saw.program]
        exact targetOwner
      · change (168 : UInt64) ≤ UInt64.ofNat (x.acct VetoWeightAcc.target).data.size
        rw [targetData, targetSize']
        decide
      · cases h
        change byteArrayReadU32 (x.acct VetoWeightAcc.target).data 0 = IncentiveTarget.marker
        rw [targetData]
        exact targetTag
      · change (x.acct VetoWeightAcc.target).lamports ≠ 0
        rw [targetData]
        exact targetLamports
      · cases h
        change UInt64.ofNat (x.acct VetoWeightAcc.target).data.size = 168
        rw [targetData, targetSize']
        rfl
  let t := d.target.before
  let v : WeightView := ⟨d.cfg.before.genesisSlot, d.cfg.before.epochLenSlots, t.pendingActivateEpoch,
    t.activeWeight, t.pendingWeight, d.cfg.before.weightReserve⟩
  have ok {b : Bool} {e : UInt64} (h : b = true) :
      (check b e : Query (Fin VetoWeightAcc.count) 1 Unit).eval x = .ok () :=
    congrArg (fun c : Bool => (if c then Except.ok () else Except.error e : Except UInt64 Unit)) h
  have apartKeys : x.key VetoWeightAcc.cfg ≠ x.key VetoWeightAcc.target := by
    have ne : d.key VetoWeightAcc.cfg ≠ d.key VetoWeightAcc.target := by
      have dd := distinct
      unfold Attempt.Distinct at dd
      match m : d.metas, three with
      | [a, b, c], _ =>
        rw [m] at dd
        simp only [List.map_cons, List.map_nil, List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false,
          not_or, List.nodup_nil, and_true, not_false_eq_true] at dd
        simp only [Attempt.key, VetoWeightAcc.cfg, VetoWeightAcc.target, m]
        exact dd.1.2
    rwa [key, key] at ne
  have read : (vetoWeight d.c.slot).read.eval x = .ok v := by
    simp only [vetoWeight, query_bind, query_pure]
    have len : UInt64.ofNat x.ix.size = 1 := by
      rw [saw.data, one]
      rfl
    have s1 : (decide ((x.acct VetoWeightAcc.prop).owner = byteArrayReadPubkey (x.acct VetoWeightAcc.cfg).data 40)) =
        true := by
      refine decide_eq_true ?_
      rw [cfgData, propData]
      exact govIs
    have s3 : (decide (byteArrayReadPubkey (x.acct VetoWeightAcc.prop).data 8 =
        byteArrayReadPubkey (x.acct VetoWeightAcc.cfg).data 72)) = true := by
      refine decide_eq_true ?_
      rw [cfgData, propData]
      exact realm
    have s6 : (decide (byteArrayReadPubkey (x.acct VetoWeightAcc.target).data 8 = x.key VetoWeightAcc.cfg)) = true := by
      refine decide_eq_true ?_
      rw [targetData, ← key]
      exact ofCfg
    have s7 : (decide (byteArrayReadPubkey (x.acct VetoWeightAcc.prop).data 48 = x.key VetoWeightAcc.target)) =
        true := by
      refine decide_eq_true ?_
      rw [propData, ← key]
      exact targetIs.symm
    have live : ((x.acct VetoWeightAcc.prop).lamports != 0) = true := by
      rw [propData]
      exact bne_iff_ne.mpr lamports
    have passed : (byteArrayRead (x.acct VetoWeightAcc.prop).data 4 == 2) = true := by
      rw [propData]
      exact beq_iff_eq.mpr vetoed
    have kind : (byteArrayRead (x.acct VetoWeightAcc.prop).data 5 == 1) = true := by
      rw [propData]
      exact beq_iff_eq.mpr weight
    have ids : (byteArrayReadU64 (x.acct VetoWeightAcc.target).data 128 ==
        byteArrayReadU64 (x.acct VetoWeightAcc.prop).data 40) = true := by
      rw [propData, targetData]
      exact beq_iff_eq.mpr same
    have r1 : byteArrayReadU64 (x.acct VetoWeightAcc.cfg).data 136 = v.genesis := by
      rw [cfgData]
      rfl
    have r2 : byteArrayReadU64 (x.acct VetoWeightAcc.cfg).data 128 = v.len := by
      rw [cfgData]
      rfl
    have r3 : byteArrayReadU64 (x.acct VetoWeightAcc.target).data 120 = v.activate := by
      rw [targetData]
      rfl
    have r4 : byteArrayReadU64 (x.acct VetoWeightAcc.target).data 104 = v.active := by
      rw [targetData]
      rfl
    have r5 : byteArrayReadU64 (x.acct VetoWeightAcc.target).data 112 = v.pending := by
      rw [targetData]
      rfl
    have r6 : byteArrayReadU64 (x.acct VetoWeightAcc.cfg).data 200 = v.reserve := by
      rw [cfgData]
      rfl
    exact ⟨1, congrArg Except.ok len, (), ok (show ((1 : UInt64) == 1) = true from rfl),
      true, congrArg Except.ok s1, (), ok rfl, _, rfl, (), ok live, true, congrArg Except.ok s3, (), ok rfl,
      _, rfl, (), ok passed, _, rfl, (), ok kind, true, congrArg Except.ok s6, (), ok rfl,
      true, congrArg Except.ok s7, (), ok rfl, _, rfl, _, rfl, (), ok ids,
      _, congrArg Except.ok r1, _, congrArg Except.ok r2, _, congrArg Except.ok r3, _, congrArg Except.ok r4,
      _, congrArg Except.ok r5, _, congrArg Except.ok r6, rfl⟩
  let new := v.reserve - held v.active v.pending + v.active
  have computed : ((vetoWeight d.c.slot).compute v d.c.slot).eval = .ok new := by
    simp only [vetoWeight, Scalar.eval_ok_bind, Scalar.eval_ok_require]
    have le : v.genesis.toNat ≤ d.c.slot.toNat := started
    have diff : (d.c.slot - v.genesis).toNat = d.c.slot.toNat - v.genesis.toNat :=
      UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr le)
    have nonzero : v.len ≠ 0 := fun zero => by
      change 0 < v.len.toNat at positive
      rw [zero] at positive
      exact absurd positive (by decide)
    have small : (d.c.slot - v.genesis).toNat / v.len.toNat < 2 ^ 64 :=
      Nat.lt_of_le_of_lt (Nat.div_le_self _ _) (UInt64.toNat_lt _)
    have rest := (reserve_ok (reserve := v.reserve) (active_le_held v.active v.pending) (new := new)).mpr
      ⟨part, rfl⟩
    simp only [Scalar.eval_ok_bind] at rest
    obtain ⟨r, hr, ha⟩ := rest
    refine ⟨d.c.slot - v.genesis, sub_ok.mpr ⟨le, rfl⟩,
      UInt64.ofNat ((d.c.slot - v.genesis).toNat / v.len.toNat), ?_, (), decide_eq_true ?_, r, hr, ha⟩
    · change (if v.len ≠ 0 ∧ (d.c.slot - v.genesis).toNat * (1 : UInt64).toNat / v.len.toNat < 2 ^ 64
        then Except.ok (UInt64.ofNat ((d.c.slot - v.genesis).toNat * (1 : UInt64).toNat / v.len.toNat))
        else Except.error _) = .ok _
      rw [show (1 : UInt64).toNat = 1 from rfl, Nat.mul_one]
      exact ite_eq_left ⟨nonzero, small⟩
    · rw [UInt64.lt_iff_toNat_lt, UInt64.toNat_ofNat', Nat.mod_eq_of_lt small, diff]
      exact early
  let dep : Deployment :=
    { progId := d.pid, entrypoint := Handler.entry vetoWeight getClockSlot 1, isOffCurve := fun _ => False,
      isProgPda := fun _ => False, userSigns := fun _ => True, pdaSigns := fun _ => True }
  have works := Handler.works vetoWeight (weight_safe d.c.slot) (weight_bounded d.c.slot) (dupErr := 1) dep
    (ms := d.metas) (sg := d.sg) (ix := d.ix) (cpi := d.cpi) (linked := d.linked) (returns := d.returns)
    d.policy d.unlinked rfl (fun k _ => Or.inl ⟨trivial, fun h => h⟩) d.fits count unique
    (show UInt64.toNat 1 ≤ d.ix.size by rw [one]; decide) sat
    (fun p listed => by
      simp only [vetoWeight, List.mem_cons, List.not_mem_nil, or_false] at listed
      subst listed
      exact apartKeys) read computed (fun s _ => ⟨s, rfl⟩)
  obtain ⟨_, _, _, post, _, _, _, run, _⟩ := works
  refine ⟨post, ?_⟩
  have handler : entry ACC_MEM_LO d.start = vetoWeightEntry ACC_MEM_LO d.start := by
    have member : (byteArrayRead d.ix 0, vetoWeightEntry) ∈ rows := by
      rw [d.opcode.2]
      simp [rows]
    exact Handler.dispatchRows_run d.fits d.opcode.1 member
  have counted : vetoWeightEntry ACC_MEM_LO d.start =
      Handler.entry vetoWeight getClockSlot 1 ACC_MEM_LO d.start := by
    rw [weightEntry_eq, CheckedDispatch.exactly_run (st := d.start) d.fits rfl (show 3 < 2 ^ 64 by decide),
      ite_eq_right (by omega), ite_eq_right (by omega)]
  rw [handler, counted]
  exact run

end Percolator.Incentives
