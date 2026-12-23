import Percolator.Incentives.Proofs.OpenPoolRun
import LeanSVM.Verify.PromiseHandler
import LeanSVM.Verify.PassedWalkAttempt

/-!
# Percolator.Incentives.Proofs.OpenPoolWorks

Not yet part of the deployed program: the Incentives module still runs the old handlers.

The audit's promises of op 1: what a success had and did, and that an allowed call succeeds.
-/
set_option autoImplicit false

namespace Percolator.Incentives

open LeanSVM LeanSVM.Verify ConstructiveChainAuto HandlerContract
open LeanSVM.Verify.Query LeanSVM.Verify.VerifiedHandler LeanSVM.Verify.DslPdaExt LeanSVM.Verify.DslPubkeyQuery

/-- The pool that op 1 writes. -/
def openedPool (d : OpenPool) : EpochPool :=
  EpochPool.mk d.cfg.key (byteArrayReadU64 d.ix 1) (UInt64.ofNat d.cap) 0 0 d.target.key

theorem openPool_both (d : OpenPool) (h : d.ok) : d.Allowed ∧
    (New d.c.rent d.pid EpochPool.size d.pool ∧ d.pool.Survives ∧ byteArrayReadU32 d.pool.new.data 0 = POOL ∧
      d.pool.after = openedPool d ∧
      Paid d.payer (missing d.c.rent d.pool EpochPool.size) ∧ d.OnlyChanges [d.pool.key, d.payer.key]) := by
  have ran := d.row (rows := rows) rfl (by simp [rows] : ((1 : UInt8), openPoolEntry) ∈ rows) h
  unfold openPoolEntry at ran
  obtain ⟨five, ran⟩ := RanCalling.exactly d.fits ran (show 5 < 2 ^ 64 by decide)
  rw [openPoolCreate_eq] at ran
  obtain ⟨many, v, new, _, saw, differ, address, signed, system, sat, read, computed, _, made, _, wrote⟩ :=
    Handler.ran_create openPool (create := newPool) (pool_safe _) (pool_bounded _) d.fits ran (fun i => i.elim0)
      (show PoolAcc.count < 2 ^ 64 by decide)
  have key := d.key_eq saw
  have same : trailingInputs d.c d.metas d.sg d.ix d.pid (prefixIndex PoolAcc.count many) PoolAcc.count = d.inputs :=
    rfl
  simp only [same] at differ address signed system sat read computed made wrote key
  have pid : d.inputs.pid = d.pid := saw.program ▸ by rw [same]
  have ix : d.inputs.ix = d.ix := rfl
  obtain ⟨cfgRec, targetRec, poolW, payerW, payerS⟩ := (pool_specs_iff d).mp sat
  obtain ⟨len, tcfg, rfl⟩ := (pool_reads_iff d v).mp read
  obtain ⟨span, start, epoch, fits, part, some_, share, rfl⟩ := (pool_computed_iff d new).mp computed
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
  refine ⟨⟨distinct, five, size, sys, poolW, payerS, payerW, cfgRec, targetRec, tcfg, at', fresh.1, span, start,
    epoch, fits, part, some_, share⟩, fresh, stays, ?_, ?_, paid, ?_⟩
  · rw [bytes]
    exact EpochPool.init_marker _ _ (by rw [DslCreateRecord.zeroData, ByteArray.size, Array.size_replicate]; decide)
  · change EpochPool.readBytes (d.account PoolAcc.pool EpochPool.readBytes).new.data = _
    rw [bytes]
    exact EpochPool.readBytes_init _ _ (by rw [DslCreateRecord.zeroData, ByteArray.size, Array.size_replicate]; decide)
  · have writes : WroteBut d.c d.committed d.pid [] [d.key PoolAcc.payer, d.key PoolAcc.pool] := by
      rw [key, key]
      exact wrote
    refine d.onlyChanges writes (fun p member => (List.not_mem_nil member).elim) (fun k member => ?_)
    simp only [List.mem_cons, List.not_mem_nil, or_false] at member ⊢
    exact member.symm

theorem openPool_onlyIf : OpenPool.OnlyIf := fun d h => (openPool_both d h).1

theorem openPool_effect : OpenPool.Effect := fun d h => by
  obtain ⟨⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, part, _, share⟩, new, stays, mark, after, paid, only⟩ :=
    openPool_both d h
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

theorem openPool_works : OpenPool.Works := fun d plain plainPayer usual pays allowed => by
  obtain ⟨distinct, five, size, sys, poolW, payerS, payerW, cfgRec, targetRec, tcfg, address, unused, span, start,
    epoch, fits, part, some_, share⟩ := allowed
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
    runs unique long ((pool_specs_iff d).mpr ⟨cfgRec, targetRec, poolW, payerW, payerS⟩)
    (fun p member => (List.not_mem_nil member).elim) (v := poolView d) ((pool_reads_iff d _).mpr ⟨len, tcfg, rfl⟩)
    ((pool_computed_iff d _).mpr ⟨span, start, epoch, fits, part, some_, share, rfl⟩) ?_ (fun i => i.elim0)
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
#print axioms openPool_works

end Percolator.Incentives
