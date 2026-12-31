import LeanSVM.Verify.PromiseHandler
import LeanSVM.Verify.PassedWalkAttempt
import Percolator.Incentives.Proofs.Submit

/-!
# Percolator.Incentives.Proofs.SubmitWorks

The audit's promises of op 2: what a success had and did, and that an allowed call succeeds.
-/
set_option autoImplicit false

namespace Percolator.Incentives

open LeanSVM LeanSVM.Verify ConstructiveChainAuto HandlerContract
open LeanSVM.Verify.Query LeanSVM.Verify.VerifiedHandler LeanSVM.Verify.DslPubkeyQuery LeanSVM.Verify.DslMultiWrite

theorem submit_distinct_specs : ∀ slot, ∀ p ∈ (submit slot).distinct, p.1 ≠ p.2 := by
  intro slot p member
  simp only [submit, List.mem_cons, List.not_mem_nil, or_false] at member
  subst member
  decide

theorem submit_meets_iff (d : Submit) : d.Meets (submit d.c.slot) ↔
    d.Distinct ∧ d.metas.length = 6 ∧ d.ix.size = 2 ∧ d.pool.writable ∧ d.chk.writable ∧ d.owner.signed ∧
    d.Matching ∧ d.CheckpointReady ∧ 0 < d.cfg.before.epochLenSlots.toNat ∧
    0 < d.pool.before.epochMintCap.toNat ∧ claimOpen d.cfg.before d.pool.before.epoch.toNat < 2 ^ 64 ∧
    d.c.slot.toNat < claimOpen d.cfg.before d.pool.before.epoch.toNat ∧
    d.pool.before.totalScore.toNat + d.added < 2 ^ 64 := by
  have size := d.ix_size_iff 2 (by decide)
  have scoreNat : (d.chk.before.epochScore = 0) ↔ d.chk.before.epochScore.toNat = 0 := by
    rw [← UInt64.toNat_inj]
    rfl
  have le (a b : UInt64) : a ≤ b ↔ a.toNat ≤ b.toNat := UInt64.le_iff_toNat_le
  have lt (a b : UInt64) : a < b ↔ a.toNat < b.toNat := UInt64.lt_iff_toNat_lt
  constructor
  · rintro ⟨count, distinct, sat, v, out, read, computed⟩
    obtain ⟨cfgRec, targetRec, ⟨poolW, poolRec⟩, ⟨chkW, chkRec⟩, long, signed⟩ := (submit_specs_iff d).mp sat
    obtain ⟨len, tcfg, kind, program, live, sized, magic, target, signer, pc, pt, kc, kt, kr, rfl⟩ :=
      (submit_reads_iff d v).mp read
    obtain ⟨len', cap, fits, soon, last, total, c1, c2, score, rfl⟩ := (submit_computed_iff d out).mp computed
    refine ⟨distinct, count, size.mp len, poolW, chkW, signed,
      ⟨⟨cfgRec, targetRec, tcfg, kind, program, live, sized, magic, target, signer⟩, poolRec, pc, pt⟩,
      ⟨chkRec, kc, kt, kr, last, fun same => ?_, fun before unclaimed some_ => ?_⟩, len', cap, fits, soon, total⟩
    · have notFresh : ¬ d.fresh := fun f => by
        unfold Submit.fresh at f
        rw [same] at f
        exact UInt64.lt_irrefl _ f
      rcases c1 with c | ⟨claimed, owner⟩
      · exact absurd c notFresh
      refine ⟨claimed, owner, ?_⟩
      rwa [scoreBefore, ite_eq_right notFresh] at score
    · rcases c2 with c | c | c | c
      · exact absurd before c
      · exact absurd unclaimed c
      · exact absurd c some_
      · exact c
  · rintro ⟨distinct, count, is, poolW, chkW, signed,
      ⟨⟨cfgRec, targetRec, tcfg, kind, program, live, sized, magic, target, signer⟩, poolRec, pc, pt⟩,
      ⟨chkRec, kc, kt, kr, last, same, older⟩, len', cap, fits, soon, total⟩
    have long : 128 ≤ d.receipt.old.data.size := by
      rw [sized]
      split <;> decide
    have split : d.fresh ∨ d.chk.before.lastEpoch = d.pool.before.epoch := by
      rcases Nat.lt_or_eq_of_le ((le _ _).mp last) with h | h
      · exact .inl ((lt _ _).mpr h)
      · exact .inr (UInt64.toNat_inj.mp h)
    refine ⟨count, distinct, (submit_specs_iff d).mpr ⟨cfgRec, targetRec, ⟨poolW, poolRec⟩, ⟨chkW, chkRec⟩,
      long, signed⟩, submitView d, submitOut d, (submit_reads_iff d _).mpr ⟨size.mpr is, tcfg, kind, program, live,
      sized, magic, target, signer, pc, pt, kc, kt, kr, rfl⟩, (submit_computed_iff d _).mpr ⟨len', cap, fits, soon,
      last, total, ?_, ?_, ?_, rfl⟩⟩
    · rcases split with f | e
      · exact .inl f
      · exact .inr ⟨(same e).1, (same e).2.1⟩
    · by_cases f : d.fresh
      · refine .inr ?_
        by_cases claimed : d.chk.before.hasClaimed = 0
        · by_cases zero : d.chk.before.epochScore = 0
          · exact .inr (.inl zero)
          · exact .inr (.inr (older f claimed zero))
        · exact .inl claimed
      · exact .inl f
    · rcases split with f | e
      · rw [scoreBefore, ite_eq_left f, Nat.zero_add]
        omega
      · have f : ¬ d.fresh := fun f => by
          unfold Submit.fresh at f
          rw [e] at f
          exact UInt64.lt_irrefl _ f
        rw [scoreBefore, ite_eq_right f]
        exact (same e).2.2

theorem submit_row : ((2 : UInt8), CheckedDispatch.exactly 6 (Handler.entry submit getClockSlot 1)
    Err.invalidArgument) ∈ rows := by
  rw [← submitEntry_eq]
  simp [rows]

theorem submit_onlyIf : ∀ d : Submit, d.ok → d.Allowed := fun d h =>
  (submit_meets_iff d).mp (d.met submit (rows := rows) rfl
    submit_row (submit_safe _) (submit_bounded _) h)

theorem submit_works : ∀ d : Submit, d.Allowed → d.ok := fun d allowed => by
  have size : d.ix.size = 2 := allowed.2.2.1
  refine d.meets submit (rows := rows) rfl
    submit_row (submit_safe _) (submit_bounded _) (fun _ _ _ => rfl)
    (submit_distinct_specs _) ?_ ((submit_meets_iff d).mpr allowed)
  rw [size]
  decide

theorem submit_scores_stays : Submit.Scores ∧ ∀ d : Submit, d.ok → byteArrayReadU32 d.pool.new.data 0 = POOL := by
  refine forall_and.mp fun d => forall_and.mp fun h => ?_
  have allowed := submit_onlyIf d h
  obtain ⟨_, _, _, _, _, _, ⟨_, poolRec, _, _⟩, ⟨chkRec, kc, kt, kr, _, same, _⟩, len, _, fits, soon, total⟩ :=
    allowed
  have ran := d.row (rows := rows) rfl (by simp [rows] : ((2 : UInt8), submitEntry) ∈ rows) h
  rw [submitEntry_eq] at ran
  obtain ⟨_, ran⟩ := RanCalling.exactly d.fits ran (show 6 < 2 ^ 64 by decide)
  obtain ⟨count, v, new, saw, _, read, computed, apart, _, wrote⟩ :=
    Handler.ran_quiet submit (submit_safe _) (submit_bounded _) (fun _ _ _ _ => rfl) d.fits ran
      (show 6 < 2 ^ 64 by decide)
  have key := d.key_eq saw
  have inputs : trailingInputs d.c d.metas d.sg d.ix d.pid (prefixIndex SubmitAcc.count count) SubmitAcc.count
      = d.inputs := rfl
  simp only [inputs] at read computed apart wrote key
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, rfl⟩ := (submit_reads_iff d v).mp read
  obtain ⟨_, _, _, _, _, _, _, _, score, rfl⟩ := (submit_computed_iff d new).mp computed
  have different : d.key SubmitAcc.pool ≠ d.key SubmitAcc.chk := by
    rw [key, key]
    exact apart 0 1 (by decide)
  have keyOf (i : Fin 2) : d.inputs.key ((submit d.c.slot).targets i) =
      d.key ((submit d.c.slot).targets i) := (key _).symm
  let poolWords := (EpochPool.set [.totalScore (submitOut d).total]).words
  let chkWords := (ReceiptCheckpoint.set [.header 0 0 0, .owner d.owner.key, .lastEpoch d.pool.before.epoch,
    .lastCountedSlot (submitOut d).counted, .epochScore (submitOut d).score]).words
  have poolListed : (d.key SubmitAcc.pool, poolWords) ∈ List.ofFn fun i : Fin 2 =>
      (d.inputs.key ((submit d.c.slot).targets i), ((submit d.c.slot).fields i (submitView d) d.c.slot
        (submitOut d)).words) := List.mem_ofFn.mpr ⟨0, by rw [keyOf]; rfl⟩
  have chkListed : (d.key SubmitAcc.chk, chkWords) ∈ List.ofFn fun i : Fin 2 =>
      (d.inputs.key ((submit d.c.slot).targets i), ((submit d.c.slot).fields i (submitView d) d.c.slot
        (submitOut d)).words) := List.mem_ofFn.mpr ⟨1, by rw [keyOf]; rfl⟩
  have poolSize : d.pool.old.data.size = 104 := poolRec.2.2.1
  have chkSize : d.chk.old.data.size = 160 := chkRec.2.2.1
  have poolData := d.newData h wrote poolListed (List.not_mem_nil) poolRec.1 EpochPool.readBytes
  have chkData := d.newData h wrote chkListed (List.not_mem_nil) chkRec.1 ReceiptCheckpoint.readBytes
  have poolAfter : d.pool.after = { d.pool.before with totalScore := (submitOut d).total } := by
    change EpochPool.readBytes (d.account SubmitAcc.pool EpochPool.readBytes).new.data = _
    rw [poolData]
    change EpochPool.readBytes (afterWrites d.pool.old poolWords) = _
    rw [TypedRecord.afterWrites_eq, EpochPool.readBytes_set _ _ (show 104 ≤ d.pool.old.data.size by omega)]
    rfl
  have chkNew : (d.account SubmitAcc.chk ReceiptCheckpoint.readBytes).new.data =
      DslLifecycle.applyWordsBytes d.chk.old.data chkWords := by
    rw [chkData]
    change afterWrites d.chk.old chkWords = _
    rw [TypedRecord.afterWrites_eq]
  have chkAfter : d.chk.after = { d.chk.before with
      hasClaimed := 0, reservedHead := 0, reservedHead2 := 0, owner := d.owner.key
      lastEpoch := d.pool.before.epoch, lastCountedSlot := (submitOut d).counted
      epochScore := (submitOut d).score } := by
    change ReceiptCheckpoint.readBytes (d.account SubmitAcc.chk ReceiptCheckpoint.readBytes).new.data = _
    rw [chkNew, ReceiptCheckpoint.readBytes_set _ _ (show 160 ≤ d.chk.old.data.size by omega)]
    rfl
  have mark : byteArrayReadU32 d.chk.new.data 0 = CHECKPOINT := by
    change byteArrayReadU32 (d.account SubmitAcc.chk ReceiptCheckpoint.readBytes).new.data 0 = _
    rw [chkNew, ReceiptCheckpoint.set_marker _ _ (show 160 ≤ d.chk.old.data.size by omega)]
    · rfl
    · exact chkRec.2.2.2
  have nat (n : Nat) (small : n < 2 ^ 64) : (UInt64.ofNat n).toNat = n := by
    rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt small]
  have counted : (submitOut d).counted.toNat = if 0 < d.added then d.to else d.seen := by
    change (if 0 < d.added then UInt64.ofNat d.to else d.chk.before.lastCountedSlot).toNat = _
    have small : d.to < 2 ^ 64 := Nat.lt_of_le_of_lt (Nat.min_le_left _ _) d.c.slot.toNat_lt
    split
    · exact nat _ small
    · rfl
  have poolMark : byteArrayReadU32 d.pool.new.data 0 = POOL := by
    change byteArrayReadU32 (d.account SubmitAcc.pool EpochPool.readBytes).new.data 0 = _
    rw [poolData]
    change byteArrayReadU32 (afterWrites d.pool.old poolWords) 0 = _
    rw [TypedRecord.afterWrites_eq, EpochPool.set_marker _ _ (show 104 ≤ d.pool.old.data.size by omega)]
    · rfl
    · exact poolRec.2.2.2
  refine ⟨?_, poolMark⟩
  refine ⟨?_, ?_, d.onlyData h wrote poolListed (List.not_mem_nil) poolRec.1 _, mark, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, d.onlyData h wrote chkListed (List.not_mem_nil) chkRec.1 _, ?_⟩
  · rw [poolAfter]
    exact nat _ total
  · rw [poolAfter]
  · rw [chkAfter]
    exact kc
  · rw [chkAfter]
    exact kt
  · rw [chkAfter]
    exact kr
  · rw [chkAfter]
  · rw [chkAfter]
  · rw [chkAfter]
  · rw [chkAfter]
    exact nat _ score
  · rw [chkAfter]
    exact counted
  · refine d.onlyChanges wrote (fun p member => ?_) (fun k member => (List.not_mem_nil member).elim)
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp member
    match i with
    | 0 => exact (keyOf 0).symm ▸ List.Mem.head _
    | 1 => exact (keyOf 1).symm ▸ List.Mem.tail _ (List.Mem.head _)

theorem submit_scores : Submit.Scores := submit_scores_stays.1
theorem submit_poolStays : ∀ d : Submit, d.ok → byteArrayReadU32 d.pool.new.data 0 = POOL := submit_scores_stays.2

theorem submit_whoCan : Submit.WhoCan := fun d => ⟨submit_onlyIf d, submit_works d⟩

#print axioms submit_whoCan
#print axioms submit_scores
#print axioms submit_keepsEarned
#print axioms submit_nothingAfterAsking

end Percolator.Incentives
