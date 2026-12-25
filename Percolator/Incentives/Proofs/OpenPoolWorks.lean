import Percolator.Incentives.Proofs.OpenPoolRun
import LeanSVM.Verify.PromiseHandler
import LeanSVM.Verify.PassedWalkAttempt

/-!
# Percolator.Incentives.Proofs.OpenPoolWorks

The audit's promises of op 1: what a success had and did, and that an allowed call succeeds.
-/
set_option autoImplicit false

namespace Percolator.Incentives

open LeanSVM LeanSVM.Verify ConstructiveChainAuto HandlerContract
open LeanSVM.Verify.Query LeanSVM.Verify.VerifiedHandler LeanSVM.Verify.DslPdaExt LeanSVM.Verify.DslPubkeyQuery

/-- The pool that op 1 writes. -/
def openedPool (d : OpenPool) : EpochPool :=
  EpochPool.mk d.cfg.key (byteArrayReadU64 d.ix 1) (UInt64.ofNat d.cap) 0 0 d.target.key

/-- The config that op 1 leaves. -/
def poolCfgAfter (d : OpenPool) : IncentiveConfig := { d.cfg.before with weightReserve := (poolPlan d).reserve }

/-- The target that op 1 leaves. -/
def poolTargetAfter (d : OpenPool) : IncentiveTarget :=
  { d.target.before with
    activeWeight := (poolPlan d).weight
    pendingWeight := (poolPlan d).nextWeight
    pendingActivateEpoch := (poolPlan d).weightFrom }

theorem openPool_full (d : OpenPool) (h : d.ok) : (d.Allowed ∧
    (New d.c.rent d.pid EpochPool.size d.pool ∧ d.pool.Survives ∧ byteArrayReadU32 d.pool.new.data 0 = POOL ∧
      d.pool.after = openedPool d ∧ d.cfg.after = poolCfgAfter d ∧ d.cfg.OnlyDataChanges ∧
      d.target.after = poolTargetAfter d ∧ d.target.OnlyDataChanges ∧
      Paid d.payer (missing d.c.rent d.pool EpochPool.size) ∧
      d.OnlyChanges [d.pool.key, d.payer.key, d.cfg.key, d.target.key])) ∧
    byteArrayReadU32 d.cfg.new.data 0 = CONFIG ∧ byteArrayReadU32 d.target.new.data 0 = TARGET := by
  have ran := d.row (rows := rows) rfl (by simp [rows] : ((1 : UInt8), openPoolEntry) ∈ rows) h
  unfold openPoolEntry at ran
  obtain ⟨five, ran⟩ := RanCalling.exactly d.fits ran (show 5 < 2 ^ 64 by decide)
  rw [openPoolCreate_eq] at ran
  obtain ⟨many, v, new, _, saw, differ, address, signed, system, sat, read, computed, _, made, _, wrote⟩ :=
    Handler.ran_create openPool (create := newPool) (pool_safe _) (pool_bounded _) d.fits ran
      (fun i => by
        match i with
        | 0 => exact ⟨show (0 : Fin 5) ≠ 3 by decide, show (0 : Fin 5) ≠ 2 by decide⟩
        | 1 => exact ⟨show (1 : Fin 5) ≠ 3 by decide, show (1 : Fin 5) ≠ 2 by decide⟩)
      (show PoolAcc.count < 2 ^ 64 by decide)
  have key := d.key_eq saw
  have same : trailingInputs d.c d.metas d.sg d.ix d.pid (prefixIndex PoolAcc.count many) PoolAcc.count = d.inputs :=
    rfl
  simp only [same] at differ address signed system sat read computed made wrote key
  have pid : d.inputs.pid = d.pid := saw.program ▸ by rw [same]
  have ix : d.inputs.ix = d.ix := rfl
  obtain ⟨⟨cfgW, cfgRec⟩, ⟨targetW, targetRec⟩, poolW, payerW, payerS⟩ := (pool_specs_iff d).mp sat
  obtain ⟨len, tcfg, rfl⟩ := (pool_reads_iff d v).mp read
  obtain ⟨span, start, epoch, fits, part, some_, share, held, rfl⟩ := (pool_computed_iff d new).mp computed
  have distinct : d.Distinct := by
    unfold Attempt.Distinct
    rw [List.nodup_iff_pairwise_ne, List.pairwise_iff_getElem]
    intro i j hi hj lt
    rw [List.length_map] at hi hj
    have ne := differ ⟨i, show i < 5 by omega⟩ ⟨j, show j < 5 by omega⟩ (fun e => Nat.ne_of_lt lt (Fin.mk.inj e))
    rw [← key, ← key] at ne
    rw [List.getElem_map, List.getElem_map]
    exact ne
  have size : d.ix.size = 9 := (d.ix_size_iff 9 (by decide)).mp len
  have at' := (accepted_iff d.inputs).mp address
  rw [← key, ← key, pid, ix] at at'
  have made' : Created d.c d.committed d.pid (d.key PoolAcc.payer) (d.key PoolAcc.pool) EpochPool.size
      (EpochPool.init (openedPool d)).words := by
    rw [key, key]
    exact made
  obtain ⟨fresh, paid, stays, bytes⟩ := d.created h made' id EpochPool.readBytes
  have sys : d.sys.key = systemProgId := (key PoolAcc.sys).trans system
  -- the writes to the config and the target
  have cfgSize : d.cfg.old.data.size = 208 := cfgRec.2.2.1
  have targetSize : d.target.old.data.size = 168 := targetRec.2.2.1
  let cfgWords := (IncentiveConfig.set [.weightReserve (poolPlan d).reserve]).words
  let targetWords := (IncentiveTarget.set [.activeWeight (poolPlan d).weight, .pendingWeight (poolPlan d).nextWeight,
    .pendingActivateEpoch (poolPlan d).weightFrom]).words
  let list : List (Pubkey × Contract.Words) := List.ofFn (n := 2) fun i =>
    if i = 0 then (d.key PoolAcc.cfg, cfgWords) else (d.key PoolAcc.target, targetWords)
  have listedCfg : (d.key PoolAcc.cfg, cfgWords) ∈ list := List.mem_ofFn.mpr ⟨0, rfl⟩
  have listedTarget : (d.key PoolAcc.target, targetWords) ∈ list := List.mem_ofFn.mpr ⟨1, rfl⟩
  have writes : WroteBut d.c d.committed d.pid list [d.key PoolAcc.payer, d.key PoolAcc.pool] := by
    have shape : list = List.ofFn (n := 2) fun i =>
        ((trailingInputs d.c d.metas d.sg d.ix d.pid (prefixIndex PoolAcc.count many) PoolAcc.count).key
          ((openPool d.c.slot).targets i),
          ((openPool d.c.slot).fields i (poolView d) d.c.slot (poolPlan d)).words) := by
      refine congrArg List.ofFn (funext fun i => ?_)
      match i with
      | 0 => exact Prod.ext (key _) rfl
      | 1 => exact Prod.ext (key _) rfl
    rw [shape, key, key]
    exact wrote
  have freeCfg : d.key PoolAcc.cfg ∉ [d.key PoolAcc.payer, d.key PoolAcc.pool] := by
    rw [key, key, key]
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]
    exact ⟨differ _ _ (by decide), differ _ _ (by decide)⟩
  have freeTarget : d.key PoolAcc.target ∉ [d.key PoolAcc.payer, d.key PoolAcc.pool] := by
    rw [key, key, key]
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]
    exact ⟨differ _ _ (by decide), differ _ _ (by decide)⟩
  have apart : d.key PoolAcc.cfg ≠ d.key PoolAcc.target := by
    rw [key, key]
    exact differ _ _ (by decide)
  have dataCfg := d.newData h writes listedCfg freeCfg cfgRec.1 IncentiveConfig.readBytes
  have dataTarget := d.newData h writes listedTarget freeTarget targetRec.1 IncentiveTarget.readBytes
  have cfgMark : byteArrayReadU32 d.cfg.new.data 0 = CONFIG := by
    change byteArrayReadU32 (d.account PoolAcc.cfg IncentiveConfig.readBytes).new.data 0 = _
    rw [dataCfg]
    change byteArrayReadU32 (afterWrites d.cfg.old cfgWords) 0 = _
    rw [TypedRecord.afterWrites_eq, IncentiveConfig.set_marker _ _ (show 208 ≤ d.cfg.old.data.size by omega)]
    · rfl
    · exact cfgRec.2.2.2
  have targetMark : byteArrayReadU32 d.target.new.data 0 = TARGET := by
    change byteArrayReadU32 (d.account PoolAcc.target IncentiveTarget.readBytes).new.data 0 = _
    rw [dataTarget]
    change byteArrayReadU32 (afterWrites d.target.old targetWords) 0 = _
    rw [TypedRecord.afterWrites_eq, IncentiveTarget.set_marker _ _ (show 168 ≤ d.target.old.data.size by omega)]
    · rfl
    · exact targetRec.2.2.2
  refine ⟨?_, cfgMark, targetMark⟩
  have givesBack : d.Due → reserved d.target.before.activeWeight d.target.before.pendingWeight
      d.target.before.pendingActivateEpoch - d.target.before.pendingWeight.toNat ≤
        d.cfg.before.weightReserve.toNat := fun due => by
    unfold poolFreed at held
    rwa [ite_eq_left due] at held
  refine ⟨⟨distinct, five, size, sys, poolW, payerS, payerW, cfgW, targetW, cfgRec, targetRec, tcfg, at', fresh.1,
    span, start, epoch, fits, part, some_, share, givesBack⟩, fresh, stays, ?_, ?_, ?_,
    d.onlyData h writes listedCfg freeCfg cfgRec.1 _, ?_,
    d.onlyData h writes listedTarget freeTarget targetRec.1 _, paid, ?_⟩
  · rw [bytes]
    exact EpochPool.init_marker _ _ (by rw [DslCreateRecord.zeroData, ByteArray.size, Array.size_replicate]; decide)
  · change EpochPool.readBytes (d.account PoolAcc.pool EpochPool.readBytes).new.data = _
    rw [bytes]
    exact EpochPool.readBytes_init _ _ (by rw [DslCreateRecord.zeroData, ByteArray.size, Array.size_replicate]; decide)
  · change IncentiveConfig.readBytes (d.account PoolAcc.cfg IncentiveConfig.readBytes).new.data = _
    rw [dataCfg]
    change IncentiveConfig.readBytes (afterWrites d.cfg.old cfgWords) = _
    rw [TypedRecord.afterWrites_eq, IncentiveConfig.readBytes_set _ _ (show 208 ≤ d.cfg.old.data.size by omega)]
    rfl
  · change IncentiveTarget.readBytes (d.account PoolAcc.target IncentiveTarget.readBytes).new.data = _
    rw [dataTarget]
    change IncentiveTarget.readBytes (afterWrites d.target.old targetWords) = _
    rw [TypedRecord.afterWrites_eq, IncentiveTarget.readBytes_set _ _ (show 168 ≤ d.target.old.data.size by omega)]
    rfl
  · refine d.onlyChanges writes (fun p member => ?_) (fun k member => ?_)
    · obtain ⟨i, rfl⟩ := List.mem_ofFn.mp member
      match i with
      | 0 => exact List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))
      | 1 => exact List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at member ⊢
      rcases member with rfl | rfl
      · exact .inr (.inl rfl)
      · exact .inl rfl

theorem openPool_both (d : OpenPool) (h : d.ok) : d.Allowed ∧
    (New d.c.rent d.pid EpochPool.size d.pool ∧ d.pool.Survives ∧ byteArrayReadU32 d.pool.new.data 0 = POOL ∧
      d.pool.after = openedPool d ∧ d.cfg.after = poolCfgAfter d ∧ d.cfg.OnlyDataChanges ∧
      d.target.after = poolTargetAfter d ∧ d.target.OnlyDataChanges ∧
      Paid d.payer (missing d.c.rent d.pool EpochPool.size) ∧
      d.OnlyChanges [d.pool.key, d.payer.key, d.cfg.key, d.target.key]) := (openPool_full d h).1

theorem openPool_keeps : ∀ d : OpenPool, d.ok →
    byteArrayReadU32 d.cfg.new.data 0 = CONFIG ∧ byteArrayReadU32 d.target.new.data 0 = TARGET :=
  fun d h => (openPool_full d h).2

/-- What op 1 leaves of the two records: the names stay, the config changes only in its reserve, and the target stays
as it is or has no plan any more. -/
theorem openPool_target_names (d : OpenPool) (h : d.ok) :
    d.target.after.cfg = d.target.before.cfg ∧ d.target.after.targetKey = d.target.before.targetKey ∧
    d.cfg.after = { d.cfg.before with weightReserve := d.cfg.after.weightReserve } := by
  obtain ⟨-, -, -, -, -, cfgAfter, -, after, -⟩ := openPool_both d h
  rw [after, cfgAfter]
  exact ⟨rfl, rfl, rfl⟩

theorem openPool_onlyIf : OpenPool.OnlyIf := fun d h => (openPool_both d h).1

theorem openPool_effect : OpenPool.Effect := fun d h => by
  obtain ⟨allowed, new, stays, mark, after, _, _, _, _, paid, only⟩ := openPool_both d h
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, part, _, share, _⟩ := allowed
  have cap : d.cap < 2 ^ 64 := by
    refine Nat.lt_of_le_of_lt ?_ d.cfg.before.terminalEpochMint.toNat_lt
    have shrink (a b : Nat) (le : b ≤ FULL) : a * b / FULL ≤ a := by
      have := Nat.div_le_div_right (c := FULL) (Nat.mul_le_mul_left a le)
      rwa [Nat.mul_div_cancel _ (by decide : 0 < FULL)] at this
    exact Nat.le_trans (shrink _ _ share) (Nat.le_trans (shrink _ _ part) (Nat.min_le_left _ _))
  refine ⟨new, stays, mark, ?_, ?_, ?_, ?_, ?_, ?_, paid, only⟩
  all_goals (rw [after]; try rfl)
  change (UInt64.ofNat d.cap).toNat = d.cap
  rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt cap]

theorem openPool_settles : OpenPool.Settles := fun d h => by
  obtain ⟨allowed, _, _, _, _, cfgAfter, cfgOnly, after, only, _⟩ := openPool_both d h
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, held⟩ := allowed
  dsimp only
  refine ⟨fun due => ?_, fun not => ?_, cfgOnly, only⟩
  · have now : (poolPlan d).weight = d.target.before.pendingWeight := by
      change inForce _ _ _ _ = _
      unfold inForce
      exact ite_eq_left due
    have nextW : (poolPlan d).nextWeight = 0 := ite_eq_left due
    have nextF : (poolPlan d).weightFrom = 0 := ite_eq_left due
    have freed : poolFreed d = reserved d.target.before.activeWeight d.target.before.pendingWeight
        d.target.before.pendingActivateEpoch - d.target.before.pendingWeight.toNat := ite_eq_left due
    refine ⟨?_, ?_, ?_⟩
    · rw [after]
      unfold poolTargetAfter
      rw [now, nextW, nextF]
    · have small : d.cfg.before.weightReserve.toNat - poolFreed d < 2 ^ 64 :=
        Nat.lt_of_le_of_lt (Nat.sub_le _ _) d.cfg.before.weightReserve.toNat_lt
      have reserve : d.cfg.after.weightReserve.toNat = d.cfg.before.weightReserve.toNat - poolFreed d := by
        rw [cfgAfter]
        change (UInt64.ofNat _).toNat = _
        rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt small]
      have le := pending_le_reserved d.target.before.activeWeight d.target.before.pendingWeight
        d.target.before.pendingActivateEpoch due.1
      have fits := held due
      rw [reserve, freed]
      omega
    · rw [cfgAfter]
      rfl
  · have now : (poolPlan d).weight = d.target.before.activeWeight := by
      change inForce _ _ _ _ = _
      unfold inForce
      exact ite_eq_right not
    have nextW : (poolPlan d).nextWeight = d.target.before.pendingWeight := ite_eq_right not
    have nextF : (poolPlan d).weightFrom = d.target.before.pendingActivateEpoch := ite_eq_right not
    have freed : poolFreed d = 0 := ite_eq_right not
    refine ⟨?_, ?_⟩
    · rw [after]
      unfold poolTargetAfter
      rw [now, nextW, nextF]
    · have reserve : (poolPlan d).reserve = d.cfg.before.weightReserve := by
        change UInt64.ofNat (_ - poolFreed d) = _
        rw [freed, Nat.sub_zero, UInt64.ofNat_toNat]
      rw [cfgAfter]
      unfold poolCfgAfter
      rw [reserve]

theorem openPool_works : OpenPool.Works := fun d plain plainPayer usual pays allowed => by
  obtain ⟨distinct, five, size, sys, poolW, payerS, payerW, cfgW, targetW, cfgRec, targetRec, tcfg, address, unused,
    span, start, epoch, fits, part, some_, share, givesBack⟩ := allowed
  have held : poolFreed d ≤ d.cfg.before.weightReserve.toNat := by
    unfold poolFreed
    split
    · rename_i due
      exact givesBack due
    · exact Nat.zero_le _
  have apart : d.cfg.key ≠ d.target.key := by
    have few : (d.metas.map (·.key)).length = 5 := (List.length_map _).trans five
    intro same
    refine absurd ?_ (List.pairwise_iff_getElem.mp distinct 0 1 (few ▸ by decide) (few ▸ by decide) (by decide))
    simp only [List.getElem_map]
    exact same
  have long : UInt64.toNat 9 ≤ d.ix.size := by rw [size]; decide
  have len : UInt64.ofNat d.ix.size = 9 := by rw [size]; rfl
  have different : d.payer.key ≠ d.pool.key := by
    have few : (d.metas.map (·.key)).length = 5 := (List.length_map _).trans five
    intro same
    refine absurd ?_ (List.pairwise_iff_getElem.mp distinct 2 3 (few ▸ by decide) (few ▸ by decide) (by decide))
    simp only [List.getElem_map]
    exact same.symm
  have unique : ((d.metas.take PoolAcc.count).map (·.key)).Nodup := by
    rw [List.take_of_length_le (Nat.le_of_eq five)]
    exact distinct
  have runs : entry ACC_MEM_LO d.start = Handler.createEntry newPool openPool Err.invalidAccountData ACC_MEM_LO d.start
      := by
    rw [d.row_start (rows := rows) rfl (by simp [rows] : ((1 : UInt8), openPoolEntry) ∈ rows)]
    unfold openPoolEntry
    refine (CheckedDispatch.exactly_run (n := 5) (c := d.c) (ms := d.metas) (sg := d.sg) (ix := d.ix) (pid := d.pid)
      (st := d.start) d.fits rfl (by decide)).trans ?_
    rw [ite_eq_right (by omega), ite_eq_right (by omega), openPoolCreate_eq]
  refine d.create_ok openPool (create := newPool) (dupErr := Err.invalidAccountData) (pool_safe _) (pool_bounded _)
    runs unique long ((pool_specs_iff d).mpr ⟨⟨cfgW, cfgRec⟩, ⟨targetW, targetRec⟩, poolW, payerW, payerS⟩)
    (fun p member => by
      rcases List.mem_singleton.mp member with rfl
      exact apart) (v := poolView d) ((pool_reads_iff d _).mpr ⟨len, tcfg, rfl⟩)
    ((pool_computed_iff d _).mpr ⟨span, start, epoch, fits, part, some_, share, held, rfl⟩) ?_
  exact {
    atItsAddress := (accepted_iff d.inputs).mpr address
    seedsInside := by
      simp only [newPool, DslPdaExt.PdaCheck.bounded, DslPdaExt.PdaSeeds.fits, DslPdaExt.PdaSeedItem.fits,
        Query.Key.fits, and_true, true_and]
      change UInt64.toNat 1 + 8 ≤ (UInt64.ofNat d.ix.size).toNat
      rw [len]
      decide
    system := sys
    signs := payerS
    different := different
    writable := ⟨payerW, poolW⟩
    unused := ⟨unused.1, unused.2, plain⟩
    pays := fun less => by
      have need := pays.2.2 (Nat.sub_pos_of_lt less)
      exact ⟨need.1.1, need.1.2, plainPayer, Nat.sub_le_iff_le_add'.mp need.2⟩
    rent := usual }

#print axioms openPool_onlyIf
#print axioms openPool_effect
#print axioms openPool_settles
#print axioms openPool_works

end Percolator.Incentives
