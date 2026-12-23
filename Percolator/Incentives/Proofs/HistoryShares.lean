import Percolator.Incentives.Audit.HistoryShares
import Percolator.Incentives.Proofs.Twice

/-!
# Percolator.Incentives.Proofs.HistoryShares

The sentences of `Audit.HistoryShares`: a claim succeeds only when the submissions to its pool are over.
-/
set_option autoImplicit false

namespace Percolator.Incentives

open LeanSVM LeanSVM.Verify

/-- `d`, with what the called programs do replaced. -/
def withCallees {entry : Ptr → SolanaM Unit} {op : UInt8} {n : Nat} (d : Attempt entry op n)
    (cpi : VerifyCpiHandler) (linked : List (List UInt8))
    (returns : (UInt64 → UInt8) → CpiInvocation → Option (List UInt8 × List UInt8))
    (policy : CpiPolicyNested d.pid cpi) (unlinked : PinnedUnlinked linked) : Attempt entry op n where
  c := d.c
  pid := d.pid
  sg := d.sg
  ix := d.ix
  metas := d.metas
  cpi := cpi
  linked := linked
  returns := returns
  enough := d.enough
  fits := d.fits
  opcode := d.opcode
  policy := policy
  unlinked := unlinked

/-- A call seen in a history succeeded with what the called programs did there, which need not be what `d` says. -/
theorem stepped_ran {entry : Ptr → SolanaM Unit} {op : UInt8} {n : Nat} {dep : Deployment}
    {d : Attempt entry op n} (same : dep.entrypoint = entry) (stepped : Stepped dep d) :
    ∃ cpi linked returns policy unlinked,
      (withCallees d cpi linked returns policy unlinked).ok ∧
      (withCallees d cpi linked returns policy unlinked).committed = d.committed := by
  obtain ⟨program, step⟩ := stepped
  generalize after : d.committed = c' at step
  cases step with
  | @ours _ _ _ _ cpi linked returns post policy _ _ unlinked run _ =>
    refine ⟨cpi, linked, returns, program ▸ policy, unlinked, ?_⟩
    rw [same, ← program] at run
    have ran : entry ACC_MEM_LO (withCallees d cpi linked returns (program ▸ policy) unlinked).start =
        .ok () post := run
    refine ⟨⟨post, ran⟩, ?_⟩
    unfold Attempt.committed
    rw [ran]
    rfl

/-- After a successful claim, a submission to its pool is refused, whenever it comes. -/
theorem submit_refused {dep : Deployment} (a : Claim) (b : Submit) {history : List TxEntry}
    (reached : Reached entry dep a.c) (mine : a.pid = dep.progId) (ok₁ : a.ok) (ok₂ : b.ok)
    (path : HistoryPath (EntryStep dep) a.c history b.c) (pool : a.pool.key = b.pool.key) : False := by
  obtain ⟨-, -, -, -, -, -, config₁, poolRecord₁, -, poolCfg₁, -, -, -, -, -, open₁, -⟩ := claim_onlyIf a ok₁
  obtain ⟨-, -, -, -, -, -, matching₂, -, -, -, -, early, -⟩ := submit_onlyIf b ok₂
  have kept := (scheduleFixed dep a.c b.c _ a.cfg.key reached path (mine ▸ config₁)).2
  obtain ⟨-, cfg, -, epoch, -⟩ := poolsKept dep a.c b.c _ a.pool.key reached path (mine ▸ poolRecord₁)
  have read₁ : poolAt a.c a.pool.key = a.pool.before := rfl
  have read₂ : poolAt b.c a.pool.key = b.pool.before := by
    rw [pool]
    rfl
  rw [read₁, read₂] at cfg epoch
  have key : b.cfg.key = a.cfg.key := matching₂.2.2.1.symm.trans (cfg.trans poolCfg₁)
  have schedule : configAt b.c a.cfg.key = b.cfg.before := by
    rw [← key]
    rfl
  rw [← schedule, claimOpen_same kept, epoch] at early
  change claimOpen a.cfg.before _ ≤ a.c.slot.toNat at open₁
  change b.c.slot.toNat < claimOpen a.cfg.before _ at early
  have slot := path_slot path
  omega

theorem noSubmitAfterClaim : NoSubmitAfterClaim := by
  intro dep d₁ d₂ later pool
  obtain ⟨reached, stepped₁, stepped₂, between, path⟩ := later
  obtain ⟨cpi, linked, returns, policy, unlinked, ok₁, -⟩ := stepped_ran reached.1 stepped₁
  obtain ⟨cpi', linked', returns', policy', unlinked', ok₂, -⟩ := stepped_ran reached.1 stepped₂
  obtain ⟨mine, step⟩ := stepped₁
  exact submit_refused (withCallees d₁ cpi linked returns policy unlinked)
    (withCallees d₂ cpi' linked' returns' policy' unlinked') reached mine ok₁ ok₂
    (show HistoryPath (EntryStep dep) d₁.c (_ :: between) d₂.c from .entry step path) pool

theorem HistoryPath.append {R : Chain → TxEntry → Chain → Prop} {a b c : Chain} {xs ys : List TxEntry}
    (first : HistoryPath R a xs b) (then_ : HistoryPath R b ys c) : HistoryPath R a (xs ++ ys) c := by
  induction first with
  | nil => exact then_
  | entry step _ ih => exact .entry step (ih then_)
  | reap _ ih => exact .reap (ih then_)
  | time slot accts _ ih => exact .time slot accts (ih then_)

/-- The pool `k` is there with the total `total`, at the end of a history that begins at `start`. -/
def Unchanged (dep : Deployment) (start : Chain) (k : Pubkey) (total : UInt64) (c : Chain) : Prop :=
  (∃ history, HistoryPath (EntryStep dep) start history c) ∧ IsPool dep.progId c k ∧
  (c.acctOrEmpty k).lamports ≠ 0 ∧ (poolAt c k).totalScore = total

theorem unchanged_still {dep : Deployment} {start c c' : Chain} {k : Pubkey} {total : UInt64}
    {history : List TxEntry} (path : HistoryPath (EntryStep dep) c history c')
    (same : Percolator.Incentives.Still dep.progId c c' k) (held : Unchanged dep start k total c) :
    Unchanged dep start k total c' := by
  obtain ⟨⟨before, sofar⟩, pool, live, score⟩ := held
  obtain ⟨pool', data, live'⟩ := same.keep claimed_pool pool live
  refine ⟨⟨_, HistoryPath.append sofar path⟩, pool', live', ?_⟩
  unfold poolAt at score ⊢
  rw [data]
  exact score

theorem sameShares : SameShares := by
  intro dep d₁ d₂ later pool
  obtain ⟨reached, stepped₁, stepped₂, between, path⟩ := later
  have notSystem := reached.2.1
  have same := reached.1
  obtain ⟨cpi, linked, returns, policy, unlinked, ok₁, after₁⟩ := stepped_ran same stepped₁
  obtain ⟨mine₁, step₁⟩ := stepped₁
  let a : Claim := withCallees d₁ cpi linked returns policy unlinked
  have whole : HistoryPath (EntryStep dep) d₁.c (_ :: between) d₂.c := .entry step₁ path
  obtain ⟨-, -, -, -, -, -, -, record₁, -⟩ := claim_onlyIf a ok₁
  obtain ⟨-, -, -, poolEq, poolData, -⟩ := claim_effect a ok₁
  have here : PoolIn d₁.c dep.progId d₁.pool.key := mine₁ ▸ record₁
  obtain ⟨-, -, -, -, cap, -⟩ := poolsKept dep d₁.c d₂.c _ d₁.pool.key reached whole here
  have read₂ : poolAt d₂.c d₁.pool.key = d₂.pool.before := by
    rw [pool]
    rfl
  refine ⟨?_, by
    rw [← read₂]
    exact cap⟩
  have instruction (c c' : Chain) {history : List TxEntry} (one : HistoryPath (EntryStep dep) c history c')
      (step : Step dep.progId c c') (held : Unchanged dep d₁.c d₁.pool.key d₁.pool.before.totalScore c) :
      Unchanged dep d₁.c d₁.pool.key d₁.pool.before.totalScore c' := by
    obtain ⟨⟨before, sofar⟩, isPool, live, score⟩ := held
    have still (h : Percolator.Incentives.Still dep.progId c c' d₁.pool.key) :=
      unchanged_still one h ⟨⟨before, sofar⟩, isPool, live, score⟩
    have notChk (h : Chk dep.progId c d₁.pool.key) : False := absurd (isPool.2.1.symm.trans h.2.1) (by decide)
    cases step with
    | quiet h => exact still (h _)
    | submit d ok program others =>
      by_cases at_ : d₁.pool.key = d.pool.key
      · exact (submit_refused a d reached mine₁ ok₁ ok sofar at_).elim
      refine still (others _ (fun chk => ?_) at_)
      obtain ⟨-, -, -, -, -, -, -, ready, -⟩ := submit_onlyIf d ok
      exact notChk (chk ▸ program ▸ rec_before ready.1)
    | claim d ok program others =>
      obtain ⟨-, -, -, -, -, -, -, poolRecord, chkRecord, -⟩ := claim_onlyIf d ok
      by_cases at_ : d₁.pool.key = d.pool.key
      · obtain ⟨-, -, -, eq, data, -⟩ := claim_effect d ok
        have now := now_data ok data
        obtain ⟨pool', -, live'⟩ : IsPool d.pid d.committed d.pool.key ∧ True ∧
            (d.committed.acctOrEmpty d.pool.key).lamports ≠ 0 := by
          have owner : d.pool.new.owner = d.pool.old.owner := congrArg (·.owner) data.2.1
          have lamports : d.pool.new.lamports = d.pool.old.lamports := congrArg (·.lamports) data.2.1
          refine ⟨?_, trivial, ?live⟩
          case live =>
            rw [now, lamports]
            exact data.1
          unfold IsPool Rec
          rw [now]
          exact ⟨owner.trans poolRecord.2.1, data.2.2.trans poolRecord.2.2.1, claim_poolStays d ok⟩
        refine ⟨⟨_, HistoryPath.append sofar one⟩, at_ ▸ program ▸ pool', at_ ▸ live', ?_⟩
        have new : poolAt d.committed d.pool.key = d.pool.after := by
          unfold poolAt
          rw [now]
          rfl
        have old : poolAt d.c d.pool.key = d.pool.before := rfl
        rw [at_, new, eq]
        rw [at_, old] at score
        exact score
      refine still (others _ (fun chk => ?_) at_)
      exact notChk (chk ▸ program ▸ rec_before chkRecord)
    | pool d ok program others =>
      refine still (others _ fun at_ => ?_)
      obtain ⟨new, -⟩ := openPool_effect d ok
      exact notSystem (isPool.1.symm.trans (at_ ▸ new.1.1))
    | close d ok program others =>
      refine still (others _ fun chk => ?_)
      obtain ⟨-, -, -, -, -, -, -, chkRecord, -⟩ := closeCheckpoint_onlyIf d ok
      exact notChk (chk ▸ program ▸ rec_before chkRecord)
    | opened d ok program others =>
      refine still (others _ fun at_ => ?_)
      obtain ⟨new, -⟩ := openCheckpoint_effect d ok
      exact notSystem (isPool.1.symm.trans (at_ ▸ new.1.1))
  have carry {a b : Chain} {es : List TxEntry} (run : HistoryPath (EntryStep dep) a es b) :
      Unchanged dep d₁.c d₁.pool.key d₁.pool.before.totalScore a →
      Unchanged dep d₁.c d₁.pool.key d₁.pool.before.totalScore b := by
    induction run with
    | nil => exact id
    | @entry a b _ e _ one _ ih =>
      intro held
      have short : HistoryPath (EntryStep dep) a [e] b := .entry one (.nil _)
      refine ih ?_
      cases e with
      | ours ms sg ix calls => exact instruction a b short (ours_step dep same notSystem a b one) held
      | other p => exact unchanged_still short (other_still dep notSystem a b p one _).1 held
    | reap _ ih =>
      intro held
      exact ih (unchanged_still (.reap (.nil _)) (reap_still dep notSystem _ _) held)
    | time slot accts _ ih =>
      intro held
      refine ih (unchanged_still (.time slot accts (.nil _)) (still_same ?_) held)
      simp only [Chain.acctOrEmpty, accts]
  have start : Unchanged dep d₁.c d₁.pool.key d₁.pool.before.totalScore d₁.committed := by
    have first : HistoryPath (EntryStep dep) d₁.c [_] d₁.committed := .entry step₁ (.nil _)
    have now : a.committed.acctOrEmpty d₁.pool.key = a.pool.new := now_data ok₁ poolData
    have lamports : a.pool.new.lamports = a.pool.old.lamports := congrArg (·.lamports) poolData.2.1
    have owner : a.pool.new.owner = a.pool.old.owner := congrArg (·.owner) poolData.2.1
    rw [← after₁]
    refine ⟨⟨_, after₁ ▸ first⟩, ?_, ?_, ?_⟩
    · unfold IsPool Rec
      rw [now]
      exact ⟨owner.trans (mine₁ ▸ record₁.2.1), poolData.2.2.trans record₁.2.2.1, claim_poolStays a ok₁⟩
    · rw [now, lamports]
      exact poolData.1
    · unfold poolAt
      rw [now]
      change a.pool.after.totalScore = _
      rw [poolEq]
      rfl
  have done := (carry path start).2.2.2
  rw [read₂] at done
  exact done

#print axioms noSubmitAfterClaim
#print axioms sameShares

end Percolator.Incentives
