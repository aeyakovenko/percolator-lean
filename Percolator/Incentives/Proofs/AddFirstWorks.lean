import LeanSVM.Verify.PromiseHandler
import LeanSVM.Verify.PassedWalkAttempt
import Percolator.Incentives.Proofs.AddFirst

/-!
# Percolator.Incentives.Proofs.AddFirstWorks

Not yet part of the deployed program: the Incentives module still runs the old handlers.

The audit's promises of op 5: what a success had and did, and that an allowed call succeeds.
-/
set_option autoImplicit false

namespace Percolator.Incentives

open LeanSVM LeanSVM.Verify ConstructiveChainAuto HandlerContract
open LeanSVM.Verify.Query LeanSVM.Verify.VerifiedHandler LeanSVM.Verify.DslPdaExt LeanSVM.Verify.DslPubkeyQuery
open LeanSVM.Verify.DslMultiWrite

/-- The target that op 5 writes. -/
def firstData (d : AddFirst) : IncentiveTarget :=
  IncentiveTarget.mk d.kind 0 0 d.cfg.key d.rewarded.key (byteArrayReadPubkey d.ix 2) d.weight 0 0 0 d.payer.key

/-- The config that op 5 leaves. -/
def firstAfter (d : AddFirst) : IncentiveConfig :=
  { d.cfg.before with
    version := 1, pad := 0, reservedHead := 0
    targetCount := (firstOut d).count
    genesisSlot := (firstOut d).genesis
    weightReserve := (firstOut d).reserve }

theorem addFirst_both (d : AddFirst) (h : d.ok) : d.Allowed ∧
    (New d.c.rent d.pid IncentiveTarget.size d.target ∧ d.target.Survives ∧
      byteArrayReadU32 d.target.new.data 0 = TARGET ∧ d.target.after = firstData d ∧ d.cfg.after = firstAfter d ∧
      byteArrayReadU32 d.cfg.new.data 0 = (if d.last = 1 then CONFIG else BUILDING) ∧
      d.cfg.OnlyDataChanges ∧ Paid d.payer (missing d.c.rent d.target IncentiveTarget.size) ∧
      d.OnlyChanges [d.cfg.key, d.target.key, d.payer.key]) := by
  have ran := d.row (rows := rows) rfl (by simp [rows] : ((5 : UInt8), addFirstEntry) ∈ rows) h
  unfold addFirstEntry at ran
  obtain ⟨five, ran⟩ := RanCalling.exactly d.fits ran (show 5 < 2 ^ 64 by decide)
  rw [addFirstCreate_eq] at ran
  obtain ⟨many, v, new, _, saw, differ, address, signed, system, sat, read, computed, _, made, _, wrote⟩ :=
    Handler.ran_create addFirst (create := firstTarget) (first_safe _) (first_bounded _) d.fits ran
      (fun _ => ⟨show (0 : Fin 5) ≠ 2 by decide, show (0 : Fin 5) ≠ 1 by decide⟩)
      (show FirstAcc.count < 2 ^ 64 by decide)
  have key := d.key_eq saw
  have same : trailingInputs d.c d.metas d.sg d.ix d.pid (prefixIndex FirstAcc.count many) FirstAcc.count
      = d.inputs := rfl
  simp only [same] at differ address signed system sat read computed made wrote key
  have pid : d.inputs.pid = d.pid := saw.program ▸ by rw [same]
  have ix : d.inputs.ix = d.ix := rfl
  obtain ⟨⟨cfgW, cfgS, cfgRec⟩, targetW, payerW, payerS⟩ := (first_specs_iff d).mp sat
  obtain ⟨len, rfl⟩ := (first_reads_iff d v).mp read
  obtain ⟨kind, some_, part, share, room, under, last, rfl⟩ := (first_computed_iff d new).mp computed
  have distinct : d.Distinct := by
    unfold Attempt.Distinct
    rw [List.nodup_iff_pairwise_ne, List.pairwise_iff_getElem]
    intro i j hi hj lt
    rw [List.length_map] at hi hj
    have ne := differ ⟨i, show i < 5 by omega⟩ ⟨j, show j < 5 by omega⟩ (fun e => Nat.ne_of_lt lt (Fin.mk.inj e))
    rw [← key, ← key] at ne
    rw [List.getElem_map, List.getElem_map]
    exact ne
  have size : d.ix.size = 43 := (d.ix_size_iff 43 (by decide)).mp len
  have at' := (first_accepted_iff d.inputs).mp address
  rw [← key, ← key, ← key, pid] at at'
  have made' : Created d.c d.committed d.pid (d.key FirstAcc.payer) (d.key FirstAcc.target)
      IncentiveTarget.size (IncentiveTarget.init (firstData d)).words := by
    rw [key, key]
    exact made
  obtain ⟨fresh, paid, stays, bytes⟩ := d.created h made' id IncentiveTarget.readBytes
  have sys : d.sys.key = systemProgId := (key FirstAcc.sys).trans system
  have room' : 168 ≤ (DslCreateRecord.zeroData IncentiveTarget.size).size := by
    rw [DslCreateRecord.zeroData, ByteArray.size, Array.size_replicate]
    decide
  -- the write to the config
  have cfgSize : d.cfg.old.data.size = 208 := cfgRec.2.2.1
  have there : (d.c.acctOrEmpty (d.key FirstAcc.cfg)).lamports ≠ 0 := cfgRec.1
  let sets := (IncentiveConfig.set [.targetCount (firstOut d).count, .genesisSlot (firstOut d).genesis,
    .weightReserve (firstOut d).reserve]).words
  let words : Contract.Words := (0, (firstOut d).word) :: sets
  have listed : (d.key FirstAcc.cfg, words) ∈ List.ofFn (n := 1) fun _ => (d.key FirstAcc.cfg, words) :=
    List.mem_ofFn.mpr ⟨0, rfl⟩
  have writes : WroteBut d.c d.committed d.pid (List.ofFn (n := 1) fun _ => (d.key FirstAcc.cfg, words))
      [d.key FirstAcc.payer, d.key FirstAcc.target] := by
    rw [key, key, key]
    exact wrote
  have free : d.key FirstAcc.cfg ∉ [d.key FirstAcc.payer, d.key FirstAcc.target] := by
    rw [key, key, key]
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]
    exact ⟨differ _ _ (by decide), differ _ _ (by decide)⟩
  have data := d.newData h writes listed free there IncentiveConfig.readBytes
  have stored : 208 ≤ (TypedRecord.store d.cfg.old.data 0 (firstOut d).word).size := by
    rw [TypedRecord.store_size]
    omega
  have newData : (d.account FirstAcc.cfg IncentiveConfig.readBytes).new.data =
      DslLifecycle.applyWordsBytes (TypedRecord.store d.cfg.old.data 0 (firstOut d).word) sets := by
    rw [data]
    change afterWrites d.cfg.old words = _
    rw [TypedRecord.afterWrites_eq]
    rfl
  have head : (firstOut d).word >>> 32 = 1 ∧ (firstOut d).word >>> 40 = 0 ∧ (firstOut d).word >>> 48 = 0 ∧
      (firstOut d).word.toUInt32 = if d.last = 1 then CONFIG else BUILDING := by
    unfold firstOut
    by_cases is : d.last = 1
    · simp only [is, beq_self_eq_true, ite_true]
      decide
    · simp only [beq_iff_eq, is, ite_false]
      decide
  refine ⟨⟨distinct, five, size, sys, cfgS, cfgW, cfgRec, payerS, payerW, targetW, fresh.1, at', kind, some_,
    share, room, under, last⟩, fresh, stays, ?_, ?_, ?_, ?_, d.onlyData h writes listed free there _, paid, ?_⟩
  · rw [bytes]
    exact IncentiveTarget.init_marker _ _ room'
  · change IncentiveTarget.readBytes (d.account FirstAcc.target IncentiveTarget.readBytes).new.data = _
    rw [bytes]
    exact IncentiveTarget.readBytes_init _ _ room'
  · change IncentiveConfig.readBytes (d.account FirstAcc.cfg IncentiveConfig.readBytes).new.data = _
    rw [newData, IncentiveConfig.readBytes_set _ _ stored, config_head _ _ (by omega), head.1, head.2.1, head.2.2.1]
    rfl
  · change byteArrayReadU32 (d.account FirstAcc.cfg IncentiveConfig.readBytes).new.data 0 = _
    rw [newData]
    change byteArrayReadU32 (DslLifecycle.applyWordsBytes (TypedRecord.store d.cfg.old.data 0 (firstOut d).word)
      [(184, (firstOut d).count), (136, (firstOut d).genesis), (200, (firstOut d).reserve)]) 0 = _
    simp (disch := decide) only [TypedRecord.applyWordsBytes_cons, TypedRecord.applyWordsBytes_nil,
      TypedRecord.read32_out, UInt64.reduceToNat]
    rw [TypedRecord.read32_in _ 0 0 _ ⟨by omega, by omega, by omega⟩]
    exact head.2.2.2
  · refine d.onlyChanges writes (fun p member => ?_) (fun k member => ?_)
    · obtain ⟨_, rfl⟩ := List.mem_ofFn.mp member
      exact List.Mem.head _
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at member ⊢
      exact .inr member.symm

theorem addFirst_onlyIf : AddFirst.OnlyIf := fun d h => (addFirst_both d h).1

theorem addFirst_effect : AddFirst.Effect := fun d h => by
  obtain ⟨allowed, new, stays, mark, made, after, head, only, paid, changes⟩ := addFirst_both d h
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, room, under, _⟩ := allowed
  have count : (d.cfg.before.targetCount + 1).toNat = d.cfg.before.targetCount.toNat + 1 := by
    have := d.cfg.before.maxTargets.toNat_lt
    have one : (1 : UInt64).toNat = 1 := rfl
    rw [UInt64.toNat_add, one, Nat.mod_eq_of_lt (by omega)]
  have reserve : (d.cfg.before.weightReserve + d.weight).toNat = d.cfg.before.weightReserve.toNat + d.weight.toNat := by
    have : FULL = 10000 := rfl
    rw [UInt64.toNat_add, Nat.mod_eq_of_lt (by omega)]
  have genesis : d.cfg.after.genesisSlot = if d.last = 1 then d.c.slot else 0 := by
    rw [after]
    change (if d.last == 1 then d.c.slot else 0) = _
    simp only [beq_iff_eq]
  dsimp only
  refine ⟨new, stays, mark, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, head, genesis, ?_, only, paid, changes⟩
  all_goals first
    | (rw [made]; rfl)
    | (rw [after]; exact count)
    | (rw [after]; exact reserve)
    | (rw [after]; rfl)

theorem addFirst_works : AddFirst.Works := fun d plain plainPayer usual pays allowed => by
  obtain ⟨distinct, five, size, sys, cfgS, cfgW, cfgRec, payerS, payerW, targetW, unused, address, kind, some_, share,
    room, under, last⟩ := allowed
  have long : UInt64.toNat 43 ≤ d.ix.size := by rw [size]; decide
  have len : UInt64.ofNat d.ix.size = 43 := by rw [size]; rfl
  have part : d.weight.toNat ≤ FULL := by omega
  have different : d.payer.key ≠ d.target.key := by
    have few : (d.metas.map (·.key)).length = 5 := (List.length_map _).trans five
    intro same
    refine absurd ?_ (List.pairwise_iff_getElem.mp distinct 1 2 (few ▸ by decide) (few ▸ by decide) (by decide))
    simp only [List.getElem_map]
    exact same.symm
  have unique : ((d.metas.take FirstAcc.count).map (·.key)).Nodup := by
    rw [List.take_of_length_le (Nat.le_of_eq five)]
    exact distinct
  have runs : entry ACC_MEM_LO d.start =
      Handler.createEntry firstTarget addFirst Err.invalidAccountData ACC_MEM_LO d.start := by
    rw [d.row_start (rows := rows) rfl (by simp [rows] : ((5 : UInt8), addFirstEntry) ∈ rows)]
    unfold addFirstEntry
    refine (CheckedDispatch.exactly_run (n := 5) (c := d.c) (ms := d.metas) (sg := d.sg) (ix := d.ix) (pid := d.pid)
      (st := d.start) d.fits rfl (by decide)).trans ?_
    rw [ite_eq_right (by omega), ite_eq_right (by omega), addFirstCreate_eq]
  refine d.create_ok addFirst (create := firstTarget) (dupErr := Err.invalidAccountData) (first_safe _)
    (first_bounded _) runs unique long
    ((first_specs_iff d).mpr ⟨⟨cfgW, cfgS, cfgRec⟩, targetW, payerW, payerS⟩)
    (fun p member => (List.not_mem_nil member).elim) (v := firstView d)
    ((first_reads_iff d _).mpr ⟨len, rfl⟩)
    ((first_computed_iff d _).mpr ⟨kind, some_, part, share, room, under, last, rfl⟩) ?_
  exact {
    atItsAddress := (first_accepted_iff d.inputs).mpr address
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

#print axioms addFirst_onlyIf
#print axioms addFirst_effect
#print axioms addFirst_works

end Percolator.Incentives
