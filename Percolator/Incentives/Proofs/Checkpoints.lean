import Percolator.Incentives.Proofs.Applied

/-!
# Percolator.Incentives.Proofs.Checkpoints

What one step can do to a checkpoint, and so: no slot is counted twice and no epoch is claimed twice.
-/
set_option autoImplicit false

namespace Percolator.Incentives

open LeanSVM LeanSVM.Verify

def Chk (pid : Pubkey) (c : Chain) (k : Pubkey) : Prop := Rec pid c k ReceiptCheckpoint.size CHECKPOINT
def chkAt (c : Chain) (k : Pubkey) : ReceiptCheckpoint := ReceiptCheckpoint.readBytes (c.acctOrEmpty k).data

/-- A record of the program of one of the two sizes that claims count: a pool or a checkpoint. -/
def Tr (pid : Pubkey) (c : Chain) (k : Pubkey) : Prop :=
  (c.acctOrEmpty k).owner = pid ∧ (c.acctOrEmpty k).data.size ∈ [104, 160] ∧
  byteArrayReadU32 (c.acctOrEmpty k).data 0 ≠ 0

/-- The sizes and tags of pools and checkpoints. -/
def Claimed (size : UInt64) (tag : UInt32) : Prop := size.toNat ∈ [104, 160] ∧ tag ≠ 0

theorem claimed_pool : Claimed EpochPool.size POOL := by unfold Claimed; decide
theorem claimed_chk : Claimed ReceiptCheckpoint.size CHECKPOINT := by unfold Claimed; decide

theorem Rec.tr {pid : Pubkey} {c : Chain} {k : Pubkey} {size : UInt64} {tag : UInt32} (is : Rec pid c k size tag)
    (counted : Claimed size tag) : Tr pid c k := ⟨is.1, is.2.1 ▸ counted.1, is.2.2.symm ▸ counted.2⟩

/-- A pool or checkpoint at `k` with lamports stays as it is, and `k` becomes neither. -/
def Still (pid : Pubkey) (c c' : Chain) (k : Pubkey) : Prop :=
  ((c'.acctOrEmpty k).owner = (c.acctOrEmpty k).owner ∧ (c'.acctOrEmpty k).data = (c.acctOrEmpty k).data ∧
      ((c.acctOrEmpty k).lamports ≠ 0 → (c'.acctOrEmpty k).lamports ≠ 0)) ∨
    (¬(Tr pid c k ∧ (c.acctOrEmpty k).lamports ≠ 0) ∧ ¬Tr pid c' k)

/-- What one instruction can do to pools and checkpoints. -/
inductive Step (pid : Pubkey) : Chain → Chain → Prop where
  | quiet {c c' : Chain} (same : ∀ k, Still pid c c' k) : Step pid c c'
  | submit (d : Submit) (ok : d.ok) (program : d.pid = pid)
      (others : ∀ k, k ≠ d.chk.key → k ≠ d.pool.key → Still pid d.c d.committed k) : Step pid d.c d.committed
  | claim (d : Claim) (ok : d.ok) (program : d.pid = pid)
      (others : ∀ k, k ≠ d.chk.key → k ≠ d.pool.key → Still pid d.c d.committed k) : Step pid d.c d.committed
  | pool (d : OpenPool) (ok : d.ok) (program : d.pid = pid)
      (others : ∀ k, k ≠ d.pool.key → Still pid d.c d.committed k) : Step pid d.c d.committed
  | close (d : CloseCheckpoint) (ok : d.ok) (program : d.pid = pid)
      (others : ∀ k, k ≠ d.chk.key → Still pid d.c d.committed k) : Step pid d.c d.committed
  | opened (d : OpenCheckpoint) (ok : d.ok) (program : d.pid = pid)
      (others : ∀ k, k ≠ d.chk.key → Still pid d.c d.committed k) : Step pid d.c d.committed

theorem Still.back {pid : Pubkey} {c c' : Chain} {k : Pubkey} {size : UInt64} {tag : UInt32}
    (same : Still pid c c' k) (counted : Claimed size tag) (is : Rec pid c' k size tag) :
    Rec pid c k size tag ∧ (c'.acctOrEmpty k).data = (c.acctOrEmpty k).data := by
  rcases same with ⟨owner, data, -⟩ | ⟨-, none⟩
  · unfold Rec at is ⊢
    rw [owner, data] at is
    exact ⟨is, data⟩
  · exact absurd (is.tr counted) none

theorem Still.keep {pid : Pubkey} {c c' : Chain} {k : Pubkey} {size : UInt64} {tag : UInt32}
    (same : Still pid c c' k) (counted : Claimed size tag) (is : Rec pid c k size tag)
    (live : (c.acctOrEmpty k).lamports ≠ 0) :
    Rec pid c' k size tag ∧ (c'.acctOrEmpty k).data = (c.acctOrEmpty k).data ∧
      (c'.acctOrEmpty k).lamports ≠ 0 := by
  rcases same with ⟨owner, data, lamports⟩ | ⟨none, -⟩
  · unfold Rec at is ⊢
    rw [owner, data]
    exact ⟨is, rfl, lamports live⟩
  · exact absurd ⟨is.tr counted, live⟩ none

section
variable {pid : Pubkey} {c c' : Chain} {k : Pubkey}

theorem not_tr_size {n : Nat} (size : (c.acctOrEmpty k).data.size = n) (other : n ∉ [104, 160]) :
    ¬Tr pid c k := fun is => other (size ▸ is.2.1)

theorem not_tr_owner (other : (c.acctOrEmpty k).owner ≠ pid) : ¬Tr pid c k := fun is => other is.1

theorem still_same (same : c'.acctOrEmpty k = c.acctOrEmpty k) : Still pid c c' k :=
  .inl ⟨by rw [same], by rw [same], fun live => by rwa [same]⟩

theorem still_sizes {n m : Nat} (before : (c.acctOrEmpty k).data.size = n) (after : (c'.acctOrEmpty k).data.size = m)
    (b : n ∉ [104, 160]) (a : m ∉ [104, 160]) : Still pid c c' k :=
  .inr ⟨fun h => not_tr_size before b h.1, not_tr_size after a⟩

end

section
variable {entry : Ptr → SolanaM Unit} {op : UInt8} {n : Nat} {d : Attempt entry op n} {i : Fin n} {R : Type}
  {read : ByteArray → R}

theorem still_rest {keys : List Pubkey} (only : d.OnlyChanges keys) {k : Pubkey} (out : k ∉ keys) :
    Still d.pid d.c d.committed k := still_same (only k out)

/-- A record of another size whose data is written. -/
theorem still_data (h : d.ok) {size : UInt64} {tag : UInt32} (record : IsRecord (d.account i read).old d.pid size tag)
    (only : (d.account i read).OnlyDataChanges) (other : size.toNat ∉ [104, 160]) :
    Still d.pid d.c d.committed (d.account i read).key := by
  refine still_sizes record.2.2.1 ?_ (m := size.toNat) other other
  rw [now_data h only, only.2.2]
  exact record.2.2.1

theorem still_new (program : d.pid ≠ systemProgId) {rent : RentSysvar} {size : UInt64}
    (new : New rent d.pid size (d.account i read)) (other : size.toNat ∉ [104, 160]) :
    Still d.pid d.c d.committed (d.account i read).key :=
  .inr ⟨fun h => not_tr_owner (fun own => program (own.symm.trans new.1.1)) h.1, not_tr_size new.2.2.1 other⟩

theorem still_closed (program : d.pid ≠ systemProgId) {size : UInt64} {tag : UInt32}
    (record : IsRecord (d.account i read).old d.pid size tag) (closed : (d.account i read).Closed)
    (other : size.toNat ∉ [104, 160]) : Still d.pid d.c d.committed (d.account i read).key :=
  .inr ⟨fun h => not_tr_size record.2.2.1 other h.1,
    not_tr_owner fun own => program (own.symm.trans closed.2.2)⟩

theorem still_paid {amount : Nat} (paid : Paid (d.account i read) amount)
    (empty : 0 < amount → (d.account i read).old.data.size = 0) :
    Still d.pid d.c d.committed (d.account i read).key := by
  by_cases none : amount = 0
  · refine still_same ?_
    obtain ⟨sum, only⟩ := paid
    have lamports : (d.account i read).committed.lamports = (d.account i read).old.lamports :=
      UInt64.toNat_inj.mp (by omega)
    rw [lamports] at only
    exact only
  · have before := empty (Nat.pos_of_ne_zero none)
    have after : (d.account i read).committed.data.size = 0 := by
      rw [paid.2]
      exact before
    exact still_sizes before after (by decide) (by decide)

/-- An account that receives the lamports of a closed record. -/
theorem still_gained (h : d.ok)
    (only : (d.account i read).new =
      { (d.account i read).old with lamports := (d.account i read).new.lamports })
    (kept : (d.account i read).new.lamports ≠ 0) : Still d.pid d.c d.committed (d.account i read).key := by
  have now : d.committed.acctOrEmpty (d.account i read).key = (d.account i read).new :=
    (d.after_survivor h kept).symm
  refine .inl ⟨?_, ?_, fun _ => now ▸ kept⟩
  · rw [now]
    exact congrArg (·.owner) only
  · rw [now]
    exact congrArg (·.data) only

end

/-! ### The fourteen ops -/

theorem ours_step (dep : Deployment) (same : dep.entrypoint = entry) (notSystem : dep.progId ≠ systemProgId)
    (c c' : Chain) {ms : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray} {calls : List CpiCall}
    (step : EntryStep dep c (.ours ms sg ix calls) c') : Step dep.progId c c' := by
  refine ours_cases (P := fun c c' => Step dep.progId c c') same step
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> intro d program h <;>
    have user : d.pid ≠ systemProgId := by rw [program]; exact notSystem
  -- Init
  · refine .quiet fun k => program ▸ ?_
    obtain ⟨data, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, only⟩ := init_effect d h
    obtain ⟨-, -, -, -, -, record, -⟩ := init_onlyIf d h
    by_cases cfg : k = d.cfg.key
    · subst cfg
      exact still_data h record data (by decide)
    exact still_rest only (by simpa using cfg)
  -- OpenPool
  · refine .pool d h program fun k pool => program ▸ ?_
    obtain ⟨-, -, -, -, -, -, -, -, -, paid, only⟩ := openPool_effect d h
    obtain ⟨-, -, -, -, -, -, data, -, tdata, -⟩ := openPool_both d h
    obtain ⟨-, -, -, -, -, -, -, -, -, record, targetRecord, -⟩ := openPool_onlyIf d h
    by_cases config : k = d.cfg.key
    · subst config
      exact still_data h record data (by decide)
    by_cases target : k = d.target.key
    · subst target
      exact still_data h targetRecord tdata (by decide)
    by_cases payer : k = d.payer.key
    · subst payer
      exact still_paid paid (openPool_payer d h)
    exact still_rest only (by simp [config, target, pool, payer])
  -- Submit
  · refine .submit d h program fun k chk pool => program ▸ ?_
    obtain ⟨-, -, -, -, -, -, ⟨-, poolRecord, -⟩, -⟩ := submit_onlyIf d h
    obtain ⟨-, -, poolData, -, -, -, -, -, -, -, -, -, -, only⟩ := submit_scores d h
    exact still_rest only (by simp [pool, chk])
  -- Claim
  · refine .claim d h program fun k chk pool => program ▸ ?_
    obtain ⟨⟨-, -, -, -, -, -, -, -, -, -, -, -, poolRecord, -, -, -, -, -, -, -, -, -⟩,
      -, -, -, -, -⟩ := claim_onlyIf d h
    obtain ⟨-, -, -, -, poolData, -, only⟩ := claim_effect d h
    have before := claim_token_sizes_before d h
    have after := claim_token_sizes d h
    by_cases mint : k = d.mint.key
    · subst mint
      exact still_sizes before.1 after.1 (by decide) (by decide)
    by_cases dest : k = d.dest.key
    · subst dest
      exact still_sizes before.2 after.2 (by decide) (by decide)
    exact still_rest only (by simp [pool, chk, mint, dest])
  -- ApplyRate
  · refine .quiet fun k => program ▸ ?_
    obtain ⟨new, -⟩ := applyRate_marks d h
    obtain ⟨-, -, -, -, data, paid, only⟩ := applyRate_rate d h
    obtain ⟨-, -, -, -, -, -, -, -, record, -⟩ := applyRate_onlyIf d h
    by_cases config : k = d.cfg.key
    · subst config
      exact still_data h record data (by decide)
    by_cases mark : k = d.applied.key
    · subst mark
      exact still_new user new (by decide)
    by_cases payer : k = d.payer.key
    · subst payer
      exact still_paid paid (applyRate_payer d h)
    exact still_rest only (by simp [config, mark, payer])
  -- AddFirst
  · refine .quiet fun k => program ▸ ?_
    obtain ⟨-, -, -, -, -, -, record, -⟩ := addFirst_onlyIf d h
    obtain ⟨new, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, data, paid, only⟩ := addFirst_effect d h
    by_cases config : k = d.cfg.key
    · subst config
      exact still_data h record data (by decide)
    by_cases target : k = d.target.key
    · subst target
      exact still_new user new (by decide)
    by_cases payer : k = d.payer.key
    · subst payer
      exact still_paid paid (addFirst_payer d h)
    exact still_rest only (by simp [config, target, payer])
  -- CloseCheckpoint
  · refine .close d h program fun k chk => program ▸ ?_
    obtain ⟨-, sum, paid, only⟩ := closeCheckpoint_effect d h
    obtain ⟨-, -, -, -, -, -, -, record, -⟩ := closeCheckpoint_onlyIf d h
    by_cases owner : k = d.owner.key
    · subst owner
      refine still_gained h paid fun zero => record.1 (UInt64.toNat_inj.mp ?_)
      have z : d.owner.new.lamports.toNat = 0 := by rw [zero]; rfl
      show d.chk.old.lamports.toNat = 0
      omega
    exact still_rest only (by simp [chk, owner])
  -- CloseApplied
  · refine .quiet fun k => program ▸ ?_
    obtain ⟨closed, sum, paid, only⟩ := closeApplied_effect d h
    obtain ⟨-, -, -, -, -, record, -⟩ := closeApplied_onlyIf d h
    by_cases applied : k = d.applied.key
    · subst applied
      exact still_closed user record closed (by decide)
    by_cases payer : k = d.payer.key
    · subst payer
      refine still_gained h paid fun zero => record.1 (UInt64.toNat_inj.mp ?_)
      have z : d.payer.new.lamports.toNat = 0 := by rw [zero]; rfl
      show d.applied.old.lamports.toNat = 0
      omega
    exact still_rest only (by simp [applied, payer])
  -- VetoRate
  · refine .quiet fun k => program ▸ ?_
    obtain ⟨-, -, -, ⟨-, record, -⟩, -⟩ := vetoRate_onlyIf d h
    obtain ⟨-, data, only⟩ := vetoRate_effect d h
    by_cases config : k = d.cfg.key
    · subst config
      exact still_data h record data (by decide)
    exact still_rest only (by simpa using config)
  -- AddTarget
  · refine .quiet fun k => program ▸ ?_
    obtain ⟨-, -, -, -, -, -, -, -, record, -⟩ := addTarget_onlyIf d h
    obtain ⟨new, -, -, -, -, -, -, -, -, -, -, -, -, -, -, data, paid, only⟩ := addTarget_effect d h
    by_cases config : k = d.cfg.key
    · subst config
      exact still_data h record data (by decide)
    by_cases target : k = d.target.key
    · subst target
      exact still_new user new (by decide)
    by_cases payer : k = d.payer.key
    · subst payer
      exact still_paid paid (addTarget_payer d h)
    exact still_rest only (by simp [config, target, payer])
  -- VetoWeight
  · refine .quiet fun k => program ▸ ?_
    obtain ⟨-, -, -, ⟨-, record, -⟩, ⟨-, targetRecord, -⟩, -⟩ := vetoWeight_onlyIf d h
    obtain ⟨-, -, -, data, tdata, only⟩ := vetoWeight_effect d h
    by_cases config : k = d.cfg.key
    · subst config
      exact still_data h record data (by decide)
    by_cases target : k = d.target.key
    · subst target
      exact still_data h targetRecord tdata (by decide)
    exact still_rest only (by simp [config, target])
  -- VetoAdd
  · refine .quiet fun k => program ▸ ?_
    obtain ⟨-, -, -, ⟨-, record, -⟩, ⟨-, targetRecord, -⟩, -⟩ := vetoAdd_onlyIf d h
    obtain ⟨closed, sum, paid, -, -, -, data, only⟩ := vetoAdd_effect d h
    by_cases config : k = d.cfg.key
    · subst config
      exact still_data h record data (by decide)
    by_cases target : k = d.target.key
    · subst target
      exact still_closed user targetRecord closed (by decide)
    by_cases payer : k = d.payer.key
    · subst payer
      refine still_gained h paid fun zero => targetRecord.1 (UInt64.toNat_inj.mp ?_)
      have z : d.payer.new.lamports.toNat = 0 := by rw [zero]; rfl
      show d.target.old.lamports.toNat = 0
      omega
    exact still_rest only (by simp [config, target, payer])
  -- ApplyWeight
  · refine .quiet fun k => program ▸ ?_
    obtain ⟨new, -⟩ := applyWeight_marks d h
    obtain ⟨-, -, -, -, -, -, data, tdata, paid, only⟩ := applyWeight_weight d h
    obtain ⟨-, -, -, -, -, -, -, -, record, -, -, -, -, -, -, -, -, -, -, -, targetRecord, -⟩ :=
      applyWeight_onlyIf d h
    by_cases config : k = d.cfg.key
    · subst config
      exact still_data h record data (by decide)
    by_cases mark : k = d.applied.key
    · subst mark
      exact still_new user new (by decide)
    by_cases payer : k = d.payer.key
    · subst payer
      exact still_paid paid (applyWeight_payer d h)
    by_cases target : k = d.target.key
    · subst target
      exact still_data h targetRecord tdata (by decide)
    exact still_rest only (by simp [config, mark, payer, target])
  -- OpenCheckpoint
  · refine .opened d h program fun k chk => program ▸ ?_
    obtain ⟨-, -, -, -, -, -, -, -, -, -, -, paid, only⟩ := openCheckpoint_effect d h
    by_cases owner : k = d.owner.key
    · subst owner
      exact still_paid paid (openCheckpoint_payer d h)
    exact still_rest only (by simp [chk, owner])

/-! ### Steps of others, time and removal of empty accounts -/

theorem other_still (dep : Deployment) (notSystem : dep.progId ≠ systemProgId) (c c' : Chain) (p : Pubkey)
    (step : EntryStep dep c (.other p) c') (k : Pubkey) : Still dep.progId c c' k ∧ c'.slot = c.slot := by
  cases step with
  | other notOurs rules clock =>
    refine ⟨?_, congrArg (·.slot) clock⟩
    by_cases mine : (c.acctOrEmpty k).owner = dep.progId
    · cases had : c.accts k with
      | none =>
        refine absurd mine fun mine => notSystem (mine.symm.trans ?_)
        simp only [Chain.acctOrEmpty, had]
        rfl
      | some a =>
        have old : c.acctOrEmpty k = a := by simp only [Chain.acctOrEmpty, had]
        rw [old] at mine
        obtain ⟨lam, more, now⟩ := rules.ownerRule k a had (fun same => notOurs (same.symm.trans mine))
        have new : c'.acctOrEmpty k = { a with lamports := lam } := by simp only [Chain.acctOrEmpty, now]
        refine .inl ⟨by rw [new, old], by rw [new, old], fun live zero => live (UInt64.toNat_inj.mp ?_)⟩
        rw [new] at zero
        have z : lam.toNat = 0 := by
          rw [show lam = 0 from zero]
          rfl
        rw [old]
        show a.lamports.toNat = 0
        omega
    · refine .inr ⟨fun h => not_tr_owner mine h.1, fun is => ?_⟩
      cases get : c'.accts k with
      | none =>
        refine absurd is.1 fun own => notSystem (own.symm.trans ?_)
        simp only [Chain.acctOrEmpty, get]
        rfl
      | some a' =>
        have now : c'.acctOrEmpty k = a' := by simp only [Chain.acctOrEmpty, get]
        have new : c.accts k = none ∨ ∃ a, c.accts k = some a ∧ a.owner ≠ dep.progId := by
          cases had : c.accts k with
          | none => exact .inl rfl
          | some a =>
            have old : c.acctOrEmpty k = a := by simp only [Chain.acctOrEmpty, had]
            exact .inr ⟨a, rfl, old ▸ mine⟩
        obtain ⟨own, size, tag⟩ := is
        rw [now] at own size tag
        have zeros := rules.assignZeroInit dep.progId k a' (fun same => notOurs same.symm) new get own
        have long : 4 ≤ a'.data.size := by
          rcases List.mem_cons.mp size with h | h
          · omega
          rcases List.mem_cons.mp h with h | h
          · omega
          exact absurd h List.not_mem_nil
        refine tag ?_
        unfold byteArrayReadU32
        simp only [zeros 0 (by omega), zeros 1 (by omega), zeros 2 (by omega), zeros 3 (by omega), Nat.zero_add]
        rfl

theorem reap_still (dep : Deployment) (notSystem : dep.progId ≠ systemProgId) (c : Chain) (k : Pubkey) :
    Still dep.progId c (reapZeroLamportAccounts c) k := by
  cases had : c.accts k with
  | none =>
    refine .inr ⟨fun is => notSystem (is.1.1.symm.trans ?_), fun is => ?_⟩
    · simp only [Chain.acctOrEmpty, had]
      rfl
    cases get : (reapZeroLamportAccounts c).accts k with
    | none =>
      refine notSystem (is.1.symm.trans ?_)
      simp only [Chain.acctOrEmpty, get]
      rfl
    | some x => exact absurd (reapZeroLamportAccounts_accts_some.mp get).1 (by rw [had]; simp)
  | some a =>
    have old : c.acctOrEmpty k = a := by simp only [Chain.acctOrEmpty, had]
    by_cases live : a.lamports = 0
    · cases get : (reapZeroLamportAccounts c).accts k with
      | none =>
        have gone : ¬Tr dep.progId (reapZeroLamportAccounts c) k := fun is => by
          refine notSystem (is.1.symm.trans ?_)
          simp only [Chain.acctOrEmpty, get]
          rfl
        exact .inr ⟨fun h => h.2 (old ▸ live), gone⟩
      | some x =>
        have kept := (reapZeroLamportAccounts_accts_some.mp get)
        exact absurd live (by
          have : x = a := Option.some.inj (kept.1.symm.trans had)
          exact this ▸ kept.2)
    · have still := reapZeroLamportAccounts_accts_some.mpr ⟨had, live⟩
      refine still_same ?_
      rw [old]
      simp only [Chain.acctOrEmpty, still]

/-- A record of one kind at `k` stays as it is, and `k` becomes no such record. -/
structure RecStill (pid : Pubkey) (size : UInt64) (tag : UInt32) (c c' : Chain) (k : Pubkey) : Prop where
  back : Rec pid c' k size tag → Rec pid c k size tag ∧ (c'.acctOrEmpty k).data = (c.acctOrEmpty k).data
  keep : Rec pid c k size tag → (c.acctOrEmpty k).lamports ≠ 0 → Rec pid c' k size tag ∧
    (c'.acctOrEmpty k).data = (c.acctOrEmpty k).data ∧ (c'.acctOrEmpty k).lamports ≠ 0

theorem Still.rec {pid : Pubkey} {c c' : Chain} {k : Pubkey} {size : UInt64} {tag : UInt32} (same : Still pid c c' k)
    (counted : Claimed size tag) : RecStill pid size tag c c' k :=
  ⟨fun is => same.back counted is, fun is live => same.keep counted is live⟩

/-- A record of another size before and after is none of this kind. -/
theorem recStill_other {pid : Pubkey} {c c' : Chain} {k : Pubkey} {size : UInt64} {tag : UInt32} {n : Nat}
    (before : (c.acctOrEmpty k).data.size = n) (after : (c'.acctOrEmpty k).data.size = n) (other : n ≠ size.toNat) :
    RecStill pid size tag c c' k :=
  ⟨fun is => absurd (after.symm.trans is.2.1) other, fun is _ => absurd (before.symm.trans is.2.1) other⟩

/-- What one instruction can do to a checkpoint. -/
inductive ChkStep (pid k : Pubkey) : Chain → Chain → Prop where
  | still {c c' : Chain} (same : RecStill pid ReceiptCheckpoint.size CHECKPOINT c c' k) : ChkStep pid k c c'
  | submit (d : Submit) (ok : d.ok) (program : d.pid = pid) (key : d.chk.key = k) : ChkStep pid k d.c d.committed
  | claim (d : Claim) (ok : d.ok) (program : d.pid = pid) (key : d.chk.key = k) : ChkStep pid k d.c d.committed
  | close (d : CloseCheckpoint) (ok : d.ok) (program : d.pid = pid) (key : d.chk.key = k) :
      ChkStep pid k d.c d.committed
  | opened (d : OpenCheckpoint) (ok : d.ok) (program : d.pid = pid) (key : d.chk.key = k) :
      ChkStep pid k d.c d.committed

theorem submit_pool_size (d : Submit) (ok : d.ok) :
    (d.c.acctOrEmpty d.pool.key).data.size = EpochPool.size.toNat ∧
      (d.committed.acctOrEmpty d.pool.key).data.size = EpochPool.size.toNat := by
  obtain ⟨-, -, -, -, -, -, ⟨-, record, -⟩, -⟩ := submit_onlyIf d ok
  obtain ⟨-, -, data, -⟩ := submit_scores d ok
  refine ⟨record.2.2.1, ?_⟩
  rw [now_data ok data, data.2.2]
  exact record.2.2.1

theorem claim_pool_size (d : Claim) (ok : d.ok) :
    (d.c.acctOrEmpty d.pool.key).data.size = EpochPool.size.toNat ∧
      (d.committed.acctOrEmpty d.pool.key).data.size = EpochPool.size.toNat := by
  obtain ⟨⟨-, -, -, -, -, -, -, -, -, -, -, -, record, -, -, -, -, -, -, -, -, -⟩,
      -, -, -, -, -⟩ := claim_onlyIf d ok
  obtain ⟨-, -, -, -, data, -⟩ := claim_effect d ok
  refine ⟨record.2.2.1, ?_⟩
  rw [now_data ok data, data.2.2]
  exact record.2.2.1

theorem Step.chk {pid : Pubkey} {c c' : Chain} (program : pid ≠ systemProgId) (step : Step pid c c') (k : Pubkey) :
    ChkStep pid k c c' := by
  cases step with
  | quiet same => exact .still ((same k).rec claimed_chk)
  | submit d ok owner others =>
    by_cases chk : d.chk.key = k
    · exact .submit d ok owner chk
    by_cases pool : k = d.pool.key
    · subst pool
      exact .still (recStill_other (submit_pool_size d ok).1 (submit_pool_size d ok).2 (by decide))
    exact .still ((others k (Ne.symm chk) pool).rec claimed_chk)
  | claim d ok owner others =>
    by_cases chk : d.chk.key = k
    · exact .claim d ok owner chk
    by_cases pool : k = d.pool.key
    · subst pool
      exact .still (recStill_other (claim_pool_size d ok).1 (claim_pool_size d ok).2 (by decide))
    exact .still ((others k (Ne.symm chk) pool).rec claimed_chk)
  | pool d ok owner others =>
    by_cases pool : k = d.pool.key
    · subst pool
      obtain ⟨new, -⟩ := openPool_effect d ok
      refine .still ⟨fun is => ?_, fun is _ => ?_⟩
      · exact absurd (new.2.2.1.symm.trans is.2.1) (by decide)
      · exact absurd (is.1.symm.trans new.1.1) program
    exact .still ((others k pool).rec claimed_chk)
  | close d ok owner others =>
    by_cases chk : d.chk.key = k
    · exact .close d ok owner chk
    exact .still ((others k (Ne.symm chk)).rec claimed_chk)
  | opened d ok owner others =>
    by_cases chk : d.chk.key = k
    · exact .opened d ok owner chk
    exact .still ((others k (Ne.symm chk)).rec claimed_chk)

end Percolator.Incentives
