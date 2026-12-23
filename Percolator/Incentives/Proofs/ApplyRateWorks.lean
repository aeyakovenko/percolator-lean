import LeanSVM.Verify.PassedWalkAttempt
import Percolator.Incentives.Proofs.ApplyRate

/-!
# Percolator.Incentives.Proofs.ApplyRateWorks

Not yet part of the deployed program: the Incentives module still runs the old handlers.

The audit's promises of op 4: what a success had and did, and that an allowed call succeeds.
-/
set_option autoImplicit false

namespace Percolator.Incentives

open LeanSVM LeanSVM.Verify ConstructiveChainAuto HandlerContract
open LeanSVM.Verify.Query LeanSVM.Verify.VerifiedHandler LeanSVM.Verify.DslPdaExt LeanSVM.Verify.DslPubkeyQuery

/-- What the address of the mark of a proposal is made of. -/
def markSeeds (cfg prop : Pubkey) : List UInt8 :=
  u32ToLeBytes seedMarker ++ pubkeyToBytes cfg ++ pubkeyToBytes prop

theorem mark_accepted_iff (x : Query.Inputs (Fin RateApplyAcc.count)) : rateMark.address.matchesPda x = true ↔
    AtCanonical (markSeeds (x.key RateApplyAcc.cfg) (x.key RateApplyAcc.prop)) x.pid (x.key RateApplyAcc.applied) := by
  have bytes : rateMark.address.flatBytes x = markSeeds (x.key RateApplyAcc.cfg) (x.key RateApplyAcc.prop) := by
    rw [markSeeds, List.append_assoc]
    rfl
  constructor
  · intro ok
    rw [PdaCheck.matchesPda_iff] at ok
    unfold PdaSeeds.canonical at ok
    rw [bytes] at ok
    exact ⟨_, ok⟩
  · rintro ⟨bump, found⟩
    rw [PdaCheck.matchesPda_iff]
    unfold PdaSeeds.canonical
    rw [bytes]
    have same : rateMark.address.bump x = bump := by
      unfold PdaCheck.bump PdaSeeds.canonical
      rw [bytes]
      exact congrArg (fun r : Option (List UInt8 × UInt8) => (r.map Prod.snd).getD 0) found
    rw [same]
    exact found

/-- The mark that op 4 writes. -/
def rateMarkData (d : ApplyRate) : AppliedProposal :=
  AppliedProposal.mk d.cfg.key d.prop.key d.prop.before.proposalId (rateOut d).deadline d.payer.key

/-- The config that op 4 leaves. -/
def rateAfter (d : ApplyRate) : IncentiveConfig :=
  { d.cfg.before with
    activeMintBps := (rateOut d).inForce
    pendingMintBps := d.prop.before.newValue
    pendingMintActivateEpoch := (rateOut d).activate
    pendingMintPropId := d.prop.before.proposalId }

theorem applyRate_full (d : ApplyRate) (h : d.ok) : (d.Allowed ∧
    (New d.c.rent d.pid AppliedProposal.size d.applied ∧ d.applied.Survives ∧
      byteArrayReadU32 d.applied.new.data 0 = MARKER ∧ d.applied.after = rateMarkData d ∧ d.cfg.after = rateAfter d ∧
      d.cfg.OnlyDataChanges ∧ Paid d.payer (missing d.c.rent d.applied AppliedProposal.size) ∧
      d.OnlyChanges [d.cfg.key, d.applied.key, d.payer.key])) ∧
    byteArrayReadU32 d.cfg.new.data 0 = CONFIG := by
  have ran := d.row (rows := rows) rfl (by simp [rows] : ((4 : UInt8), applyRateEntry) ∈ rows) h
  unfold applyRateEntry at ran
  obtain ⟨five, ran⟩ := RanCalling.exactly d.fits ran (show 5 < 2 ^ 64 by decide)
  rw [applyRateCreate_eq] at ran
  obtain ⟨many, v, new, _, saw, differ, address, signed, system, sat, read, computed, _, made, _, wrote⟩ :=
    Handler.ran_create applyRate (create := rateMark) (rateApply_safe _) (rateApply_bounded _) d.fits ran
      (fun _ => ⟨show (0 : Fin 5) ≠ 3 by decide, show (0 : Fin 5) ≠ 2 by decide⟩)
      (show RateApplyAcc.count < 2 ^ 64 by decide)
  have key := d.key_eq saw
  have same : trailingInputs d.c d.metas d.sg d.ix d.pid (prefixIndex RateApplyAcc.count many) RateApplyAcc.count
      = d.inputs := rfl
  simp only [same] at differ address signed system sat read computed made wrote key
  have pid : d.inputs.pid = d.pid := saw.program ▸ by rw [same]
  have ix : d.inputs.ix = d.ix := rfl
  obtain ⟨⟨cfgW, cfgRec⟩, propSat, appliedW, payerW, payerS⟩ := (rateApply_specs_iff d).mp sat
  obtain ⟨propSize, magic⟩ := (prop_sat_iff d).mp propSat
  obtain ⟨len, owner, live, realm, passed, kind, newer, rfl⟩ := (rateApply_reads_iff d v).mp read
  obtain ⟨delay, span, start, fits, soon, next, part, rfl⟩ := (rateApply_computed_iff d new).mp computed
  have distinct : d.Distinct := by
    unfold Attempt.Distinct
    rw [List.nodup_iff_pairwise_ne, List.pairwise_iff_getElem]
    intro i j hi hj lt
    rw [List.length_map] at hi hj
    have ne := differ ⟨i, show i < 5 by omega⟩ ⟨j, show j < 5 by omega⟩ (fun e => Nat.ne_of_lt lt (Fin.mk.inj e))
    rw [← key, ← key] at ne
    rw [List.getElem_map, List.getElem_map]
    exact ne
  have size : d.ix.size = 1 := (d.ix_size_iff 1 (by decide)).mp len
  have at' := (mark_accepted_iff d.inputs).mp address
  rw [← key, ← key, ← key, pid] at at'
  have made' : Created d.c d.committed d.pid (d.key RateApplyAcc.payer) (d.key RateApplyAcc.applied)
      AppliedProposal.size (AppliedProposal.init (rateMarkData d)).words := by
    rw [key, key]
    exact made
  obtain ⟨fresh, paid, stays, bytes⟩ := d.created h made' id AppliedProposal.readBytes
  have sys : d.sys.key = systemProgId := (key RateApplyAcc.sys).trans system
  have room : 120 ≤ (DslCreateRecord.zeroData AppliedProposal.size).size := by
    rw [DslCreateRecord.zeroData, ByteArray.size, Array.size_replicate]
    decide
  -- the write to the config
  have cfgSize : d.cfg.old.data.size = 208 := cfgRec.2.2.1
  have there : (d.c.acctOrEmpty (d.key RateApplyAcc.cfg)).lamports ≠ 0 := cfgRec.1
  let words := (IncentiveConfig.set [.activeMintBps (rateOut d).inForce, .pendingMintBps d.prop.before.newValue,
    .pendingMintActivateEpoch (rateOut d).activate, .pendingMintPropId d.prop.before.proposalId]).words
  have listed : (d.key RateApplyAcc.cfg, words) ∈ List.ofFn (n := 1) fun _ => (d.key RateApplyAcc.cfg, words) :=
    List.mem_ofFn.mpr ⟨0, rfl⟩
  have writes : WroteBut d.c d.committed d.pid (List.ofFn (n := 1) fun _ => (d.key RateApplyAcc.cfg, words))
      [d.key RateApplyAcc.payer, d.key RateApplyAcc.applied] := by
    rw [key, key, key]
    exact wrote
  have free : d.key RateApplyAcc.cfg ∉ [d.key RateApplyAcc.payer, d.key RateApplyAcc.applied] := by
    rw [key, key, key]
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]
    exact ⟨differ _ _ (by decide), differ _ _ (by decide)⟩
  have data := d.newData h writes listed free there IncentiveConfig.readBytes
  have cfgMark : byteArrayReadU32 d.cfg.new.data 0 = CONFIG := by
    change byteArrayReadU32 (d.account RateApplyAcc.cfg IncentiveConfig.readBytes).new.data 0 = _
    rw [data]
    change byteArrayReadU32 (afterWrites d.cfg.old words) 0 = _
    rw [TypedRecord.afterWrites_eq, IncentiveConfig.set_marker _ _ (show 208 ≤ d.cfg.old.data.size by omega)]
    · rfl
    · exact cfgRec.2.2.2
  refine ⟨?_, cfgMark⟩
  refine ⟨⟨distinct, five, size, sys, cfgW, appliedW, payerS, payerW, cfgRec,
    ⟨owner, propSize, live, magic, realm, passed, soon⟩, at', fresh.1, delay, span, start, fits, next, kind, part,
    newer⟩,
    fresh, stays, ?_, ?_, ?_, d.onlyData h writes listed free there _, paid, ?_⟩
  · rw [bytes]
    exact AppliedProposal.init_marker _ _ room
  · change AppliedProposal.readBytes (d.account RateApplyAcc.applied AppliedProposal.readBytes).new.data = _
    rw [bytes]
    exact AppliedProposal.readBytes_init _ _ room
  · change IncentiveConfig.readBytes (d.account RateApplyAcc.cfg IncentiveConfig.readBytes).new.data = _
    rw [data]
    change IncentiveConfig.readBytes (afterWrites d.cfg.old words) = _
    rw [TypedRecord.afterWrites_eq, IncentiveConfig.readBytes_set _ _ (show 208 ≤ d.cfg.old.data.size by omega)]
    rfl
  · refine d.onlyChanges writes (fun p member => ?_) (fun k member => ?_)
    · obtain ⟨_, rfl⟩ := List.mem_ofFn.mp member
      exact List.Mem.head _
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at member ⊢
      exact .inr member.symm

theorem applyRate_both (d : ApplyRate) (h : d.ok) : d.Allowed ∧
    (New d.c.rent d.pid AppliedProposal.size d.applied ∧ d.applied.Survives ∧
      byteArrayReadU32 d.applied.new.data 0 = MARKER ∧ d.applied.after = rateMarkData d ∧ d.cfg.after = rateAfter d ∧
      d.cfg.OnlyDataChanges ∧ Paid d.payer (missing d.c.rent d.applied AppliedProposal.size) ∧
      d.OnlyChanges [d.cfg.key, d.applied.key, d.payer.key]) := (applyRate_full d h).1

theorem applyRate_onlyIf : ApplyRate.OnlyIf := fun d h => (applyRate_both d h).1

theorem applyRate_marks : ApplyRate.Marks := fun d h => by
  obtain ⟨allowed, new, stays, mark, after, _⟩ := applyRate_both d h
  have fits : applyDeadline d.cfg.before d.prop.before < 2 ^ 64 := by
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, fits, _⟩ := allowed
    exact fits
  refine ⟨new, stays, mark, ?_, ?_, ?_, ?_, ?_⟩
  all_goals (rw [after]; try rfl)
  change (UInt64.ofNat (applyDeadline d.cfg.before d.prop.before)).toNat = _
  rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt fits]

theorem applyRate_rate : ApplyRate.Rate := fun d h => by
  obtain ⟨allowed, _, _, _, _, after, only, paid, changes⟩ := applyRate_both d h
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, next, _⟩ := allowed
  dsimp only
  rw [after]
  refine ⟨rfl, rfl, ?_, rfl, only, paid, changes⟩
  change (UInt64.ofNat (epochAt d.cfg.before d.c.slot + d.cfg.before.activationDelayEpochs.toNat)).toNat = _
  rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt next]

theorem applyRate_neverOlder : ApplyRate.NeverOlder := fun d h => by
  obtain ⟨allowed, _, _, _, _, after, _⟩ := applyRate_both d h
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, newer⟩ := allowed
  rw [after]
  exact newer

theorem applyRate_replaces : ApplyRate.Replaces := fun d h pending => by
  obtain ⟨_, _, _, _, _, after, _⟩ := applyRate_both d h
  rw [after]
  refine ⟨?_, rfl⟩
  change inForce _ _ _ _ = _
  unfold inForce
  rw [ite_eq_right (fun both => Nat.lt_irrefl _ (Nat.lt_of_lt_of_le pending both.2))]

theorem applyRate_works : ApplyRate.Works := fun d plain plainPayer usual pays allowed => by
  obtain ⟨distinct, five, size, sys, cfgW, appliedW, payerS, payerW, cfgRec,
    ⟨owner, propSize, live, magic, realm, passed, soon⟩, address, unused, delay, span, start, fits, next, kind, part,
    newer⟩ :=
    allowed
  have long : UInt64.toNat 1 ≤ d.ix.size := by rw [size]; decide
  have len : UInt64.ofNat d.ix.size = 1 := by rw [size]; rfl
  have different : d.payer.key ≠ d.applied.key := by
    have few : (d.metas.map (·.key)).length = 5 := (List.length_map _).trans five
    intro same
    refine absurd ?_ (List.pairwise_iff_getElem.mp distinct 2 3 (few ▸ by decide) (few ▸ by decide) (by decide))
    simp only [List.getElem_map]
    exact same.symm
  have unique : ((d.metas.take RateApplyAcc.count).map (·.key)).Nodup := by
    rw [List.take_of_length_le (Nat.le_of_eq five)]
    exact distinct
  have runs : entry ACC_MEM_LO d.start =
      Handler.createEntry rateMark applyRate Err.invalidAccountData ACC_MEM_LO d.start := by
    rw [d.row_start (rows := rows) rfl (by simp [rows] : ((4 : UInt8), applyRateEntry) ∈ rows)]
    unfold applyRateEntry
    refine (CheckedDispatch.exactly_run (n := 5) (c := d.c) (ms := d.metas) (sg := d.sg) (ix := d.ix) (pid := d.pid)
      (st := d.start) d.fits rfl (by decide)).trans ?_
    rw [ite_eq_right (by omega), ite_eq_right (by omega), applyRateCreate_eq]
  refine d.create_ok applyRate (create := rateMark) (dupErr := Err.invalidAccountData) (rateApply_safe _)
    (rateApply_bounded _) runs unique long
    ((rateApply_specs_iff d).mpr ⟨⟨cfgW, cfgRec⟩, (prop_sat_iff d).mpr ⟨propSize, magic⟩, appliedW, payerW, payerS⟩)
    (fun p member => (List.not_mem_nil member).elim) (v := rateView d)
    ((rateApply_reads_iff d _).mpr ⟨len, owner, live, realm, passed, kind, newer, rfl⟩)
    ((rateApply_computed_iff d _).mpr ⟨delay, span, start, fits, soon, next, part, rfl⟩) ?_
  exact {
    atItsAddress := (mark_accepted_iff d.inputs).mpr address
    seedsInside := ⟨trivial, trivial, trivial, trivial⟩
    system := sys
    signs := payerS
    different := different
    writable := ⟨payerW, appliedW⟩
    unused := ⟨unused.1, unused.2, plain⟩
    pays := fun less => by
      have need := pays.2.2 (Nat.sub_pos_of_lt less)
      exact ⟨need.1.1, need.1.2, plainPayer, Nat.sub_le_iff_le_add'.mp need.2⟩
    rent := usual }

#print axioms applyRate_neverOlder
#print axioms applyRate_onlyIf
#print axioms applyRate_works
#print axioms applyRate_marks
#print axioms applyRate_rate
#print axioms applyRate_replaces

theorem applyRate_keeps : ApplyRate.KeepsMarkers := fun d h => (applyRate_full d h).2

end Percolator.Incentives
