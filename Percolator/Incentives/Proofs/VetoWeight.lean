import Percolator.Incentives.Proofs.Shared
import Percolator.Incentives.Audit.Veto

/-!
# Percolator.Incentives.Proofs.VetoWeight

Not yet part of the deployed program: the Incentives module still runs the old handlers.

Op 10: success means the vetoed weight was pending.
-/
set_option autoImplicit false

namespace Percolator.Incentives

open LeanSVM LeanSVM.Verify LeanSVM.Verify.Query LeanSVM.Verify.CallRecord LeanSVM.Verify.VerifiedHandler
open LeanSVM.Verify.DslMultiWrite
open ConstructiveChainAuto TxForward

theorem weightEntry_eq : vetoWeightEntry =
    CheckedDispatch.exactly 3 (Handler.entry vetoWeight getClockSlot 1) Err.invalidArgument := rfl

theorem weight_safe (now : UInt64) : (vetoWeight now).toUpdateN.Safe := by
  refine (vetoWeight now).toVerifiedHandlerN.safe
    (tSpecs := fun i => if i = 0 then IncentiveConfig.account { writable := true } else IncentiveTarget.account {
        writable := true })
    (fun i j ne => ?_) (fun i => ?_) (fun i => ?_) (fun i => ?_) (fun _ _ _ _ _ _ _ _ _ i => ?_)
  · match i, j with
    | 0, 0 => exact absurd rfl ne
    | 0, 1 => exact .inl (List.Mem.head _)
    | 1, 0 => exact .inr (List.Mem.head _)
    | 1, 1 => exact absurd rfl ne
  · match i with
    | 0 => exact List.Mem.head _
    | 1 => exact List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))
  · match i with
    | 0 => rfl
    | 1 => rfl
  · match i with
    | 0 => rfl
    | 1 => rfl
  · match i with
    | 0 => exact fun f hf => IncentiveConfig.set_inside _ f hf
    | 1 => exact fun f hf => IncentiveTarget.set_inside _ f hf

theorem weight_bounded (now : UInt64) : (vetoWeight now).toUpdateN.Bounded := by
  refine (vetoWeight now).toVerifiedHandlerN.bounded (fun p hp => ?_) (fun x long sat _ => ?_)
  · simp only [vetoWeight, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl
    · exact ⟨trivial, show 0 + 4 ≤ 208 by decide⟩
    · exact ⟨trivial, show 0 + 4 ≤ 144 by decide⟩
    · exact ⟨trivial, show 0 + 4 ≤ 168 by decide⟩
  · have cfgSize : UInt64.ofNat (x.acct VetoWeightAcc.cfg).data.size = 208 :=
      (sat _ (List.Mem.head _)).exactSize 208 rfl
    have propSize : UInt64.ofNat (x.acct VetoWeightAcc.prop).data.size = 144 :=
      (sat _ (List.Mem.tail _ (List.Mem.head _))).exactSize 144 rfl
    have targetSize : UInt64.ofNat (x.acct VetoWeightAcc.target).data.size = 168 :=
      (sat _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))).exactSize 168 rfl
    change 1 ≤ x.ix.size at long
    simp only [vetoWeight]
    repeat' first
      | exact trivial
      | apply And.intro
      | intro _ _
    all_goals first
      | (show (_ : Nat) ≤ (UInt64.ofNat (x.acct VetoWeightAcc.cfg).data.size).toNat
         rw [cfgSize]
         decide)
      | (show (_ : Nat) ≤ (UInt64.ofNat (x.acct VetoWeightAcc.prop).data.size).toNat
         rw [propSize]
         decide)
      | (show (_ : Nat) ≤ (UInt64.ofNat (x.acct VetoWeightAcc.target).data.size).toNat
         rw [targetSize]
         decide)
      | exact Nat.le_trans (show _ ≤ 1 by decide) long

def WeightAllowed (d : VetoWeight) : Prop :=
  let c := d.cfg.before
  let p := d.prop.before
  let t := d.target.before
  d.Distinct ∧ d.metas.length = 3 ∧ d.ix.size = 1 ∧ d.cfg.writable ∧ d.target.writable ∧
  IsRecord d.cfg.old d.pid IncentiveConfig.size IncentiveConfig.marker ∧ IsRecord d.target.old d.pid
      IncentiveTarget.size IncentiveTarget.marker ∧
  d.prop.old.owner = c.govProgram ∧ d.prop.old.data.size = 144 ∧ d.prop.old.lamports ≠ 0 ∧
  p.magic = PROPOSAL ∧ p.realm = c.govRealm ∧ p.passed = VETOED ∧ p.actionKind = SET_WEIGHT ∧
  t.cfg = d.cfg.key ∧ d.target.key = p.targetKey ∧ t.pendingPropId = p.proposalId ∧
  0 < c.epochLenSlots.toNat ∧ c.genesisSlot.toNat ≤ d.c.slot.toNat ∧
  epochAt c d.c.slot < t.pendingActivateEpoch.toNat ∧
  reserved t.activeWeight t.pendingWeight t.pendingActivateEpoch ≤ c.weightReserve.toNat

theorem active_le_held (a b : UInt64) : a.toNat ≤ (held a b).toNat := by
  unfold held
  split
  · next lt => exact Nat.le_of_lt (UInt64.lt_iff_toNat_lt.mp lt)
  · exact Nat.le_refl _

/-- The new reserve is computed without overflow exactly when what the target holds is part of it. -/
theorem reserve_ok {reserve h active : UInt64} (le : active.toNat ≤ h.toNat) {new : UInt64} :
    (do
      let rest ← Scalar.sub reserve h
      Scalar.add rest active : Scalar UInt64).eval = .ok new ↔
      h.toNat ≤ reserve.toNat ∧ new = reserve - h + active := by
  simp only [Scalar.eval_ok_bind, sub_ok, add_ok]
  constructor
  · rintro ⟨_, ⟨held_, rfl⟩, _, e⟩
    exact ⟨held_, e⟩
  · rintro ⟨held_, e⟩
    refine ⟨_, ⟨held_, rfl⟩, ?_, e⟩
    rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr held_)]
    have := UInt64.toNat_lt reserve
    omega

theorem reserve_toNat {reserve h active : UInt64} (le : active.toNat ≤ h.toNat) (part : h.toNat ≤ reserve.toNat) :
    (reserve - h + active).toNat + h.toNat = reserve.toNat + active.toNat := by
  have := UInt64.toNat_lt reserve
  rw [UInt64.toNat_add, UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr part)]
  omega

theorem weight_onlyIf (d : VetoWeight) (h : d.ok) : WeightAllowed d := by
  have ran := d.row (rows := rows) rfl (by simp [rows] : ((10 : UInt8), vetoWeightEntry) ∈ rows) h
  rw [weightEntry_eq] at ran
  obtain ⟨three, ran⟩ := RanCalling.exactly d.fits ran (show 3 < 2 ^ 64 by decide)
  obtain ⟨count, v, new, b, before, done, saw, sat, read, computed, _, slots, _⟩ :=
    Handler.ran vetoWeight (weight_safe d.c.slot) (weight_bounded d.c.slot) d.fits ran (show 3 < 2 ^ 64 by decide)
  have key := d.key_eq saw
  have cfgSat := sat _ (List.Mem.head _)
  have propSat := sat _ (List.Mem.tail _ (List.Mem.head _))
  have targetSat := sat _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))
  have data (i : Fin VetoWeightAcc.count) := show (trailingInputs d.c d.metas d.sg d.ix d.pid
      (prefixIndex VetoWeightAcc.count count) VetoWeightAcc.count).acct i = d.c.acctOrEmpty (d.key i) by
    rw [saw.acct, ← key]
  have cfgSize : (d.c.acctOrEmpty (d.key VetoWeightAcc.cfg)).data.size = 208 := by
    refine record_size d _ 208 ?_
    have h' := cfgSat.exactSize 208 rfl
    rwa [data] at h'
  have propSize : (d.c.acctOrEmpty (d.key VetoWeightAcc.prop)).data.size = 144 := by
    refine record_size d _ 144 ?_
    have h' := propSat.exactSize 144 rfl
    rwa [data] at h'
  have targetSize : (d.c.acctOrEmpty (d.key VetoWeightAcc.target)).data.size = 168 := by
    refine record_size d _ 168 ?_
    have h' := targetSat.exactSize 168 rfl
    rwa [data] at h'
  have record (i : Fin VetoWeightAcc.count) {spec : AccountSpec (Fin VetoWeightAcc.count)}
      (s : spec.Sat (trailingInputs d.c d.metas d.sg d.ix d.pid (prefixIndex VetoWeightAcc.count count)
        VetoWeightAcc.count) i) (program : spec.owner = .program) :
      (d.c.acctOrEmpty (d.key i)).lamports ≠ 0 ∧ (d.c.acctOrEmpty (d.key i)).owner = d.pid := by
    obtain ⟨a, get, _, owner, lamports⟩ := saw.account s program
    have is : d.c.acctOrEmpty (d.key i) = a := by
      rw [key]
      simp only [Chain.acctOrEmpty, get]
    rw [is]
    exact ⟨lamports, owner⟩
  have cfgRecord : IsRecord d.cfg.old d.pid IncentiveConfig.size IncentiveConfig.marker := by
    refine ⟨(record _ cfgSat rfl).1, (record _ cfgSat rfl).2, cfgSize, ?_⟩
    have t := cfgSat.tag 0 IncentiveConfig.marker rfl
    rwa [data] at t
  have targetRecord : IsRecord d.target.old d.pid IncentiveTarget.size IncentiveTarget.marker := by
    refine ⟨(record _ targetSat rfl).1, (record _ targetSat rfl).2, targetSize, ?_⟩
    have t := targetSat.tag 0 IncentiveTarget.marker rfl
    rwa [data] at t
  have magic : d.prop.before.magic = PROPOSAL := by
    have t := propSat.tag 0 0x50525647 rfl
    rwa [data] at t
  simp only [vetoWeight, query_bind, query_pure] at read
  obtain ⟨len, hlen, _, c0, s1, hs1, _, c1, lam, hlam, _, c2, s3, hs3, _, c3, passed, hpassed, _, c4,
    kind, hkind, _, c5, s6, hs6, _, c6, s7, hs7, _, c7, id, hid, pid, hpid, _, c8, g, hg, l, hl, act, hact,
    a, ha, p, hp, r, hr, hv⟩ := read
  have one : d.ix.size = 1 := by
    refine ix_size d len 1 ?_ (eq_of_beq (check_true c0))
    injection hlen with q
  have govIs : d.prop.old.owner = d.cfg.before.govProgram := by
    injection hs1 with q
    rw [check_true c1] at q
    have q' := of_decide_eq_true q
    change (Inputs.acct _ _).owner = byteArrayReadPubkey (Inputs.acct _ _ ).data 40 at q'
    rw [data, data] at q'
    exact q'
  have lamports : d.prop.old.lamports ≠ 0 := by
    have b2 := check_true c2
    injection hlam with q
    rw [← q, data] at b2
    change (d.c.acctOrEmpty (d.key VetoWeightAcc.prop)).lamports ≠ 0
    simpa using b2
  have realm : d.prop.before.realm = d.cfg.before.govRealm := by
    injection hs3 with q
    rw [check_true c3] at q
    have q' := of_decide_eq_true q
    change byteArrayReadPubkey (Inputs.acct _ _).data 8 = byteArrayReadPubkey (Inputs.acct _ _ ).data 72 at q'
    rw [data, data] at q'
    exact q'
  have vetoed : d.prop.before.passed = VETOED := by
    have b4 := eq_of_beq (check_true c4)
    injection hpassed with q
    rw [← q] at b4
    change byteArrayRead (Inputs.acct _ _).data 4 = 2 at b4
    rw [data] at b4
    exact b4
  have weight : d.prop.before.actionKind = SET_WEIGHT := by
    have b5 := eq_of_beq (check_true c5)
    injection hkind with q
    rw [← q] at b5
    change byteArrayRead (Inputs.acct _ _).data 5 = 1 at b5
    rw [data] at b5
    exact b5
  have ofCfg : d.target.before.cfg = d.cfg.key := by
    injection hs6 with q
    rw [check_true c6] at q
    have q' := of_decide_eq_true q
    change byteArrayReadPubkey (Inputs.acct _ _).data 8 = (trailingInputs d.c d.metas d.sg d.ix d.pid
      (prefixIndex VetoWeightAcc.count count) VetoWeightAcc.count).key VetoWeightAcc.cfg at q'
    rw [data, ← key] at q'
    exact q'
  have targetIs : d.target.key = d.prop.before.targetKey := by
    injection hs7 with q
    rw [check_true c7] at q
    have q' := of_decide_eq_true q
    change byteArrayReadPubkey (Inputs.acct _ _).data 48 = (trailingInputs d.c d.metas d.sg d.ix d.pid
      (prefixIndex VetoWeightAcc.count count) VetoWeightAcc.count).key VetoWeightAcc.target at q'
    rw [data, ← key] at q'
    exact q'.symm
  have same : d.target.before.pendingPropId = d.prop.before.proposalId := by
    have b8 := eq_of_beq (check_true c8)
    injection hid with q
    injection hpid with q'
    rw [← q, ← q'] at b8
    change byteArrayReadU64 (Inputs.acct _ _).data 128 = byteArrayReadU64 (Inputs.acct _ _).data 40 at b8
    rw [data, data] at b8
    exact b8
  have vIs : v = ⟨d.cfg.before.genesisSlot, d.cfg.before.epochLenSlots, d.target.before.pendingActivateEpoch,
      d.target.before.activeWeight, d.target.before.pendingWeight, d.cfg.before.weightReserve⟩ := by
    rw [← hv]
    have a1 : g = d.cfg.before.genesisSlot := by
      injection hg with q
      rw [← q]
      change byteArrayReadU64 (Inputs.acct _ _).data 136 = _
      rw [data]
      rfl
    have a2 : l = d.cfg.before.epochLenSlots := by
      injection hl with q
      rw [← q]
      change byteArrayReadU64 (Inputs.acct _ _).data 128 = _
      rw [data]
      rfl
    have a3 : act = d.target.before.pendingActivateEpoch := by
      injection hact with q
      rw [← q]
      change byteArrayReadU64 (Inputs.acct _ _).data 120 = _
      rw [data]
      rfl
    have a4 : a = d.target.before.activeWeight := by
      injection ha with q
      rw [← q]
      change byteArrayReadU64 (Inputs.acct _ _).data 104 = _
      rw [data]
      rfl
    have a5 : p = d.target.before.pendingWeight := by
      injection hp with q
      rw [← q]
      change byteArrayReadU64 (Inputs.acct _ _).data 112 = _
      rw [data]
      rfl
    have a6 : r = d.cfg.before.weightReserve := by
      injection hr with q
      rw [← q]
      change byteArrayReadU64 (Inputs.acct _ _).data 200 = _
      rw [data]
      rfl
    rw [a1, a2, a3, a4, a5, a6]
  simp only [vetoWeight, Scalar.eval_ok_bind, Scalar.eval_ok_require] at computed
  obtain ⟨since, hsince, now, hnow, _, early, rest, hrest, _⟩ := computed
  obtain ⟨started, positive, is⟩ := now_ok hsince hnow
  have part := (sub_ok.mp hrest).1
  rw [vIs] at started positive is early part
  have apart (i j : Fin VetoWeightAcc.count) (ne : i.val ≠ j.val) : d.key i ≠ d.key j := by
    intro e
    have ni := (slots i).1
    have nj := (slots j).1
    exact ne (txAccSpecs_nonDup_unique d.c d.metas d.sg (prefixIndex VetoWeightAcc.count count i).isLt
      (prefixIndex VetoWeightAcc.count count j).isLt (b.hNonDup _ ni) (b.hNonDup _ nj) e)
  have distinct : d.Distinct := by
    have a1 := apart VetoWeightAcc.cfg VetoWeightAcc.prop (show 0 ≠ 1 by decide)
    have a2 := apart VetoWeightAcc.cfg VetoWeightAcc.target (show 0 ≠ 2 by decide)
    have a3 := apart VetoWeightAcc.prop VetoWeightAcc.target (show 1 ≠ 2 by decide)
    unfold Attempt.Distinct
    match m : d.metas, three with
    | [x, y, z], _ =>
      simp only [Attempt.key, VetoWeightAcc.cfg, VetoWeightAcc.prop, VetoWeightAcc.target, m] at a1 a2 a3
      simp only [List.map_cons, List.map_nil, List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false,
        not_or, List.nodup_nil, and_true, not_false_eq_true]
      exact ⟨⟨a1, a2⟩, a3⟩
  have wcfg : d.cfg.writable := by
    change metaIsWritable d.metas (d.key VetoWeightAcc.cfg) = true
    rw [key, ← saw.writable]
    exact cfgSat.writable rfl
  have wtarget : d.target.writable := by
    change metaIsWritable d.metas (d.key VetoWeightAcc.target) = true
    rw [key, ← saw.writable]
    exact targetSat.writable rfl
  refine ⟨distinct, three, one, wcfg, wtarget, cfgRecord, targetRecord, govIs, propSize, lamports, magic, realm,
    vetoed, weight, ofCfg, targetIs, same, positive, started, ?_, ?_⟩
  all_goals
    have less : epochAt d.cfg.before d.c.slot < d.target.before.pendingActivateEpoch.toNat := by
      unfold epochAt
      rw [← is]
      exact UInt64.lt_iff_toNat_lt.mp (of_decide_eq_true early)
  · exact less
  · rw [reserved_eq less]
    exact part

end Percolator.Incentives
