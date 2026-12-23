import LeanSVM.Verify.PassedWalkAttempt
import Percolator.Incentives.Impl.Dispatch
import Percolator.Incentives.Proofs.AddTarget

/-!
# Percolator.Incentives.Proofs.AddTargetWorks

Not yet part of the deployed program: the Incentives module still runs the old handlers.

The audit's promises of op 9: what a success had and did, and that an allowed call succeeds.
-/
set_option autoImplicit false

namespace Percolator.Incentives

open LeanSVM LeanSVM.Verify ConstructiveChainAuto HandlerContract
open LeanSVM.Verify.Query LeanSVM.Verify.VerifiedHandler LeanSVM.Verify.DslPdaExt LeanSVM.Verify.DslPubkeyQuery
open LeanSVM.Verify.DslMultiWrite

/-- The record that op 9 writes. -/
def addedData (d : AddTarget) : IncentiveTarget :=
  IncentiveTarget.mk d.prop.before.targetKind 0 0 d.cfg.key d.rewarded.key d.prop.before.receiptProgram 0
    d.prop.before.newValue (addTargetOut d).activate d.prop.before.proposalId d.payer.key

/-- The config that op 9 leaves. -/
def addCfgAfter (d : AddTarget) : IncentiveConfig :=
  { d.cfg.before with targetCount := (addTargetOut d).count, weightReserve := (addTargetOut d).reserve }

theorem addTarget_row : ((9 : UInt8), addTargetEntry) ∈ rows := by simp [rows]

theorem addTarget_full (d : AddTarget) (h : d.ok) : (d.Allowed ∧
    (New d.c.rent d.pid IncentiveTarget.size d.target ∧ d.target.Survives ∧
      byteArrayReadU32 d.target.new.data 0 = TARGET ∧ d.target.after = addedData d ∧
      d.cfg.after = addCfgAfter d ∧ d.cfg.OnlyDataChanges ∧
      Paid d.payer (missing d.c.rent d.target IncentiveTarget.size) ∧
      d.OnlyChanges [d.cfg.key, d.payer.key, d.target.key])) ∧
    byteArrayReadU32 d.cfg.new.data 0 = CONFIG := by
  have ran := d.row (rows := rows) rfl addTarget_row h
  unfold addTargetEntry at ran
  obtain ⟨six, ran⟩ := RanCalling.exactly d.fits ran (show 6 < 2 ^ 64 by decide)
  rw [addTargetCreate_eq] at ran
  obtain ⟨many, v, new, _, saw, differ, address, signed, system, sat, read, computed, _, made, _, wrote⟩ :=
    Handler.ran_create addTarget (create := addedTarget) (addTarget_safe _) (addTarget_bounded _) d.fits ran
      (fun _ => ⟨show (0 : Fin 6) ≠ 2 by decide, show (0 : Fin 6) ≠ 4 by decide⟩)
      (show AddAcc.count < 2 ^ 64 by decide)
  have key := d.key_eq saw
  have same : trailingInputs d.c d.metas d.sg d.ix d.pid (prefixIndex AddAcc.count many) AddAcc.count
      = d.inputs := rfl
  simp only [same] at differ address signed system sat read computed made wrote key
  have pid : d.inputs.pid = d.pid := saw.program ▸ by rw [same]
  obtain ⟨⟨cfgW, cfgRec⟩, propSat, ⟨payerW, payerS⟩, targetW⟩ := (addTarget_specs_iff d).mp sat
  obtain ⟨propSize, magic⟩ := (addTargetProp_sat_iff d).mp propSat
  obtain ⟨len, owner, live, realm, passed, kind, tkey, rfl⟩ := (addTarget_reads_iff d v).mp read
  obtain ⟨delay, span, start, fits, soon, next, value, tkind, count, most, room, rfl⟩ :=
    (addTarget_computed_iff d new).mp computed
  have distinct : d.Distinct := by
    unfold Attempt.Distinct
    rw [List.nodup_iff_pairwise_ne, List.pairwise_iff_getElem]
    intro i j hi hj lt
    rw [List.length_map] at hi hj
    have ne := differ ⟨i, show i < 6 by omega⟩ ⟨j, show j < 6 by omega⟩ (fun e => Nat.ne_of_lt lt (Fin.mk.inj e))
    rw [← key, ← key] at ne
    rw [List.getElem_map, List.getElem_map]
    exact ne
  have size : d.ix.size = 1 := (d.ix_size_iff 1 (by decide)).mp len
  have at' := (addTarget_accepted_iff d.inputs).mp address
  rw [← key, ← key, ← key, pid] at at'
  have made' : Created d.c d.committed d.pid (d.key AddAcc.payer) (d.key AddAcc.target)
      IncentiveTarget.size (IncentiveTarget.init (addedData d)).words := by
    rw [key, key]
    exact made
  obtain ⟨fresh, paid, stays, bytes⟩ := d.created h made' id IncentiveTarget.readBytes
  have sys : d.sys.key = systemProgId := (key AddAcc.sys).trans system
  have zeros : 168 ≤ (DslCreateRecord.zeroData IncentiveTarget.size).size := by
    rw [DslCreateRecord.zeroData, ByteArray.size, Array.size_replicate]
    decide
  -- the write to the config
  have cfgSize : d.cfg.old.data.size = 208 := cfgRec.2.2.1
  let cfgWords := (IncentiveConfig.set
    [.targetCount (addTargetOut d).count, .weightReserve (addTargetOut d).reserve]).words
  let list : List (Pubkey × Contract.Words) := List.ofFn (n := 1) fun _ => (d.key AddAcc.cfg, cfgWords)
  have listedCfg : (d.key AddAcc.cfg, cfgWords) ∈ list := List.mem_ofFn.mpr ⟨0, rfl⟩
  have writes : WroteBut d.c d.committed d.pid list [d.key AddAcc.payer, d.key AddAcc.target] := by
    have shape : list = List.ofFn (n := 1) fun i =>
        ((trailingInputs d.c d.metas d.sg d.ix d.pid (prefixIndex AddAcc.count many) AddAcc.count).key
          ((addTarget d.c.slot).targets i),
          ((addTarget d.c.slot).fields i (addTargetView d) d.c.slot (addTargetOut d)).words) := by
      refine congrArg List.ofFn (funext fun _ => ?_)
      exact Prod.ext (key _) rfl
    rw [shape, key, key]
    exact wrote
  have freeCfg : d.key AddAcc.cfg ∉ [d.key AddAcc.payer, d.key AddAcc.target] := by
    rw [key, key, key]
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]
    exact ⟨differ _ _ (by decide), differ _ _ (by decide)⟩
  have dataCfg := d.newData h writes listedCfg freeCfg cfgRec.1 IncentiveConfig.readBytes
  have cfgMark : byteArrayReadU32 d.cfg.new.data 0 = CONFIG := by
    change byteArrayReadU32 (d.account AddAcc.cfg IncentiveConfig.readBytes).new.data 0 = _
    rw [dataCfg]
    change byteArrayReadU32 (afterWrites d.cfg.old cfgWords) 0 = _
    rw [TypedRecord.afterWrites_eq, IncentiveConfig.set_marker _ _ (show 208 ≤ d.cfg.old.data.size by omega)]
    · rfl
    · exact cfgRec.2.2.2
  refine ⟨?_, cfgMark⟩
  refine ⟨⟨distinct, six, size, sys, cfgW, payerS, payerW, targetW, cfgRec,
    ⟨owner, propSize, live, magic, realm, passed, soon⟩, kind, tkey.symm, at', fresh.1, value, tkind, count, most,
    room, delay, span, start, fits, next⟩,
    fresh, stays, ?_, ?_, ?_, d.onlyData h writes listedCfg freeCfg cfgRec.1 _, paid, ?_⟩
  · rw [bytes]
    exact IncentiveTarget.init_marker _ _ zeros
  · change IncentiveTarget.readBytes (d.account AddAcc.target IncentiveTarget.readBytes).new.data = _
    rw [bytes]
    exact IncentiveTarget.readBytes_init _ _ zeros
  · change IncentiveConfig.readBytes (d.account AddAcc.cfg IncentiveConfig.readBytes).new.data = _
    rw [dataCfg]
    change IncentiveConfig.readBytes (afterWrites d.cfg.old cfgWords) = _
    rw [TypedRecord.afterWrites_eq, IncentiveConfig.readBytes_set _ _ (show 208 ≤ d.cfg.old.data.size by omega)]
    rfl
  · refine d.onlyChanges writes (fun p member => ?_) (fun k member => ?_)
    · obtain ⟨i, rfl⟩ := List.mem_ofFn.mp member
      exact List.Mem.head _
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at member ⊢
      rcases member with rfl | rfl
      · exact .inr (.inl rfl)
      · exact .inr (.inr rfl)

theorem addTarget_both (d : AddTarget) (h : d.ok) : d.Allowed ∧
    (New d.c.rent d.pid IncentiveTarget.size d.target ∧ d.target.Survives ∧
      byteArrayReadU32 d.target.new.data 0 = TARGET ∧ d.target.after = addedData d ∧
      d.cfg.after = addCfgAfter d ∧ d.cfg.OnlyDataChanges ∧
      Paid d.payer (missing d.c.rent d.target IncentiveTarget.size) ∧
      d.OnlyChanges [d.cfg.key, d.payer.key, d.target.key]) := (addTarget_full d h).1

theorem addTarget_onlyIf : AddTarget.OnlyIf := fun d h => (addTarget_both d h).1

theorem addTarget_effect : AddTarget.Effect := fun d h => by
  obtain ⟨allowed, new, stays, mark, after, cfgAfter, cfgOnly, paid, changes⟩ := addTarget_both d h
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, count, most, room, _, _, _, _, next⟩ := allowed
  have nat (n : Nat) (small : n < 2 ^ 64) : (UInt64.ofNat n).toNat = n := by
    rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt small]
  dsimp only
  have one : (addTargetOut d).count.toNat = d.cfg.before.targetCount.toNat + 1 := by
    change (d.cfg.before.targetCount + 1).toNat = _
    have big := d.cfg.before.maxTargets.toNat_lt
    rw [UInt64.toNat_add, Nat.mod_eq_of_lt (show _ + (1 : UInt64).toNat < 2 ^ 64 by
      have : (1 : UInt64).toNat = 1 := rfl
      omega)]
    rfl
  have reserve : (addTargetOut d).reserve.toNat =
      d.cfg.before.weightReserve.toNat + d.prop.before.newValue.toNat := by
    change (d.cfg.before.weightReserve + d.prop.before.newValue).toNat = _
    have : FULL < 2 ^ 64 := by decide
    rw [UInt64.toNat_add, Nat.mod_eq_of_lt (by omega)]
  rw [after, cfgAfter]
  exact ⟨new, stays, mark, rfl, rfl, rfl, rfl, rfl, rfl, nat _ next, rfl, rfl, one, reserve, rfl, cfgOnly, paid,
    changes⟩

theorem addTarget_works : AddTarget.Works := fun d plain plainPayer usual pays allowed => by
  obtain ⟨distinct, six, size, sys, cfgW, payerS, payerW, targetW, cfgRec,
    ⟨owner, propSize, live, magic, realm, passed, soon⟩, kind, tkey, address, unused, value, tkind, count, most, room,
    delay, span, start, fits, next⟩ := allowed
  have long : UInt64.toNat 1 ≤ d.ix.size := by rw [size]; decide
  have len : UInt64.ofNat d.ix.size = 1 := by rw [size]; rfl
  have different : d.payer.key ≠ d.target.key := by
    have few : (d.metas.map (·.key)).length = 6 := (List.length_map _).trans six
    intro same
    refine absurd ?_ (List.pairwise_iff_getElem.mp distinct 2 4 (few ▸ by decide) (few ▸ by decide) (by decide))
    simp only [List.getElem_map]
    exact same
  have unique : ((d.metas.take AddAcc.count).map (·.key)).Nodup := by
    rw [List.take_of_length_le (Nat.le_of_eq six)]
    exact distinct
  have runs : entry ACC_MEM_LO d.start =
      Handler.createEntry addedTarget addTarget Err.invalidAccountData ACC_MEM_LO d.start := by
    rw [d.row_start (rows := rows) rfl addTarget_row]
    unfold addTargetEntry
    refine (CheckedDispatch.exactly_run (n := 6) (c := d.c) (ms := d.metas) (sg := d.sg) (ix := d.ix) (pid := d.pid)
      (st := d.start) d.fits rfl (by decide)).trans ?_
    rw [ite_eq_right (by omega), ite_eq_right (by omega), addTargetCreate_eq]
  refine d.create_ok addTarget (create := addedTarget) (dupErr := Err.invalidAccountData) (addTarget_safe _)
    (addTarget_bounded _) runs unique long
    ((addTarget_specs_iff d).mpr ⟨⟨cfgW, cfgRec⟩, (addTargetProp_sat_iff d).mpr ⟨propSize, magic⟩,
      ⟨payerW, payerS⟩, targetW⟩)
    (fun p member => (List.not_mem_nil member).elim) (v := addTargetView d)
    ((addTarget_reads_iff d _).mpr ⟨len, owner, live, realm, passed, kind, tkey.symm, rfl⟩)
    ((addTarget_computed_iff d _).mpr ⟨delay, span, start, fits, soon, next, value, tkind, count, most, room, rfl⟩) ?_
  exact {
    atItsAddress := (addTarget_accepted_iff d.inputs).mpr address
    seedsInside := ⟨trivial, trivial, trivial, trivial⟩
    system := sys
    signs := payerS
    different := different
    writable := ⟨payerW, targetW⟩
    unused := ⟨unused.1, unused.2, plain⟩
    pays := fun less => by
      have need := pays.2.2 (Nat.sub_pos_of_lt less)
      exact ⟨need.1.1, need.1.2, plainPayer, Nat.sub_le_iff_le_add'.mp need.2⟩
    rent := usual }

#print axioms addTarget_onlyIf
#print axioms addTarget_works
#print axioms addTarget_effect

theorem addTarget_keeps : AddTarget.KeepsMarkers := fun d h => (addTarget_full d h).2

end Percolator.Incentives
