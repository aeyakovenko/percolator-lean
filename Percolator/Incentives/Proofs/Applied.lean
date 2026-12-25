import Percolator.Incentives.Proofs.Ran
import Percolator.Incentives.Proofs.Epoch
import Percolator.Incentives.Proofs.Schedule

/-!
# Percolator.Incentives.Proofs.Applied

The mark of an applied proposal stays until the proposal has expired, so a proposal is applied once.
-/
set_option autoImplicit false

namespace Percolator.Incentives

open LeanSVM LeanSVM.Verify

def Mark (c : Chain) (pid k : Pubkey) : Prop := IsRecord (c.acctOrEmpty k) pid AppliedProposal.size MARKER
def closeAt (c : Chain) (k : Pubkey) : Nat := (AppliedProposal.readBytes (c.acctOrEmpty k).data).closeSlot.toNat

/-- What one instruction has to show for one account: a mark stays as it is, unless its proposal has expired. -/
def Marked (pid : Pubkey) (c c' : Chain) (k : Pubkey) : Prop :=
  Mark c pid k → (Mark c' pid k ∧ (c'.acctOrEmpty k).data = (c.acctOrEmpty k).data) ∨ closeAt c k ≤ c.slot.toNat

section
variable {pid : Pubkey} {c c' : Chain} {k : Pubkey}

theorem marked_lamports {l : UInt64} (only : c'.acctOrEmpty k = { c.acctOrEmpty k with lamports := l })
    (kept : (c.acctOrEmpty k).lamports ≠ 0 → l ≠ 0) : Marked pid c c' k := by
  intro mark
  unfold Mark IsRecord
  rw [only]
  exact .inl ⟨⟨kept mark.1, mark.2⟩, rfl⟩

theorem marked_same (same : c'.acctOrEmpty k = c.acctOrEmpty k) : Marked pid c c' k :=
  marked_lamports (l := (c.acctOrEmpty k).lamports) same id

theorem marked_size {n : Nat} (size : (c.acctOrEmpty k).data.size = n) (other : n ≠ AppliedProposal.size.toNat) :
    Marked pid c c' k := fun mark => absurd (size.symm.trans mark.2.2.1) other

end

section
variable {entry : Ptr → SolanaM Unit} {op : UInt8} {n : Nat} {d : Attempt entry op n} {i : Fin n} {R : Type}
  {read : ByteArray → R}

theorem marked_record {size : UInt64} {tag : UInt32} (record : IsRecord (d.account i read).old d.pid size tag)
    (other : size.toNat ≠ AppliedProposal.size.toNat) : Marked d.pid d.c d.committed (d.account i read).key :=
  marked_size record.2.2.1 other

theorem marked_unused (program : d.pid ≠ systemProgId) (unused : Unused (d.account i read)) :
    Marked d.pid d.c d.committed (d.account i read).key :=
  fun mark => absurd (mark.2.1.symm.trans unused.1) program

theorem marked_paid {amount : Nat} (paid : Paid (d.account i read) amount)
    (empty : 0 < amount → (d.account i read).old.data.size = 0) :
    Marked d.pid d.c d.committed (d.account i read).key := by
  by_cases none : amount = 0
  · refine marked_same ?_
    obtain ⟨sum, only⟩ := paid
    have lamports : (d.account i read).committed.lamports = (d.account i read).old.lamports :=
      UInt64.toNat_inj.mp (by omega)
    rw [lamports] at only
    exact only
  · exact marked_size (empty (Nat.pos_of_ne_zero none)) (by decide)

theorem marked_gained (h : d.ok)
    (only : (d.account i read).new =
      { (d.account i read).old with lamports := (d.account i read).new.lamports })
    (more : (d.account i read).old.lamports.toNat ≤ (d.account i read).new.lamports.toNat) :
    Marked d.pid d.c d.committed (d.account i read).key := by
  by_cases kept : (d.account i read).new.lamports = 0
  · intro mark
    refine absurd (UInt64.toNat_inj.mp ?_) mark.1
    have z : (d.account i read).new.lamports.toNat = 0 := by rw [kept]; rfl
    show (d.account i read).old.lamports.toNat = 0
    omega
  · have now : d.committed.acctOrEmpty (d.account i read).key = (d.account i read).new :=
      (d.after_survivor h kept).symm
    exact marked_lamports (now.trans only) fun _ => kept

theorem marked_rest {keys : List Pubkey} (only : d.OnlyChanges keys) {k : Pubkey} (out : k ∉ keys) :
    Marked d.pid d.c d.committed k := marked_same (only k out)

end

/-! ### The fourteen ops -/

theorem init_marked (d : Init) (h : d.ok) (k : Pubkey) : Marked d.pid d.c d.committed k := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, only⟩ := init_effect d h
  by_cases cfg : k = d.cfg.key
  · subst cfg
    obtain ⟨-, -, -, -, -, record, -⟩ := init_onlyIf d h
    exact marked_record record (by decide)
  · exact marked_rest only (by simpa using cfg)

theorem openPool_marked (d : OpenPool) (program : d.pid ≠ systemProgId) (h : d.ok) (k : Pubkey) :
    Marked d.pid d.c d.committed k := by
  obtain ⟨new, -, -, -, -, -, -, -, -, paid, only⟩ := openPool_effect d h
  obtain ⟨-, -, -, -, -, -, -, -, -, record, targetRecord, -⟩ := openPool_onlyIf d h
  by_cases config : k = d.cfg.key
  · subst config
    exact marked_record record (by decide)
  by_cases ofTarget : k = d.target.key
  · subst ofTarget
    exact marked_record targetRecord (by decide)
  by_cases pool : k = d.pool.key
  · subst pool
    exact marked_unused program new.1
  by_cases payer : k = d.payer.key
  · subst payer
    exact marked_paid paid (openPool_payer d h)
  exact marked_rest only (by simp [config, ofTarget, pool, payer])

theorem submit_marked (d : Submit) (h : d.ok) (k : Pubkey) : Marked d.pid d.c d.committed k := by
  obtain ⟨-, -, -, -, -, -, ⟨-, poolRecord, -⟩, ready, -⟩ := submit_onlyIf d h
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, only⟩ := submit_scores d h
  by_cases pool : k = d.pool.key
  · subst pool
    exact marked_record poolRecord (by decide)
  by_cases chk : k = d.chk.key
  · subst chk
    exact marked_record ready.1 (by decide)
  exact marked_rest only (by simp [pool, chk])

theorem claim_marked (d : Claim) (h : d.ok) (k : Pubkey) : Marked d.pid d.c d.committed k := by
  obtain ⟨⟨-, -, -, -, -, -, -, -, -, -, -, -, poolRecord, chkRecord, -, -, -, -, -, -, -, -⟩,
      -, -, -, -, -⟩ := claim_onlyIf d h
  obtain ⟨-, -, -, -, -, -, only⟩ := claim_effect d h
  by_cases pool : k = d.pool.key
  · subst pool
    exact marked_record poolRecord (by decide)
  by_cases chk : k = d.chk.key
  · subst chk
    exact marked_record chkRecord (by decide)
  have sizes := claim_token_sizes_before d h
  by_cases mint : k = d.mint.key
  · subst mint
    exact marked_size sizes.1 (by decide)
  by_cases dest : k = d.dest.key
  · subst dest
    exact marked_size sizes.2 (by decide)
  exact marked_rest only (by simp [pool, chk, mint, dest])

theorem applyRate_marked (d : ApplyRate) (program : d.pid ≠ systemProgId) (h : d.ok) (k : Pubkey) :
    Marked d.pid d.c d.committed k := by
  obtain ⟨new, -⟩ := applyRate_marks d h
  obtain ⟨-, -, -, -, -, paid, only⟩ := applyRate_rate d h
  obtain ⟨-, -, -, -, -, -, -, -, record, -⟩ := applyRate_onlyIf d h
  by_cases config : k = d.cfg.key
  · subst config
    exact marked_record record (by decide)
  by_cases mark : k = d.applied.key
  · subst mark
    exact marked_unused program new.1
  by_cases payer : k = d.payer.key
  · subst payer
    exact marked_paid paid (applyRate_payer d h)
  exact marked_rest only (by simp [config, mark, payer])

theorem addFirst_marked (d : AddFirst) (program : d.pid ≠ systemProgId) (h : d.ok) (k : Pubkey) :
    Marked d.pid d.c d.committed k := by
  obtain ⟨-, -, -, -, -, -, record, -⟩ := addFirst_onlyIf d h
  obtain ⟨new, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, paid, only⟩ := addFirst_effect d h
  by_cases config : k = d.cfg.key
  · subst config
    exact marked_record record (by decide)
  by_cases target : k = d.target.key
  · subst target
    exact marked_unused program new.1
  by_cases payer : k = d.payer.key
  · subst payer
    exact marked_paid paid (addFirst_payer d h)
  exact marked_rest only (by simp [config, target, payer])

theorem closeCheckpoint_marked (d : CloseCheckpoint) (h : d.ok) (k : Pubkey) : Marked d.pid d.c d.committed k := by
  obtain ⟨-, sum, paid, only⟩ := closeCheckpoint_effect d h
  obtain ⟨-, -, -, -, -, -, -, record, -⟩ := closeCheckpoint_onlyIf d h
  by_cases chk : k = d.chk.key
  · subst chk
    exact marked_record record (by decide)
  by_cases owner : k = d.owner.key
  · subst owner
    exact marked_gained h paid (show d.owner.old.lamports.toNat ≤ d.owner.new.lamports.toNat by omega)
  exact marked_rest only (by simp [chk, owner])

theorem closeApplied_marked (d : CloseApplied) (h : d.ok) (k : Pubkey) : Marked d.pid d.c d.committed k := by
  obtain ⟨-, sum, paid, only⟩ := closeApplied_effect d h
  obtain ⟨-, -, -, -, -, record, expired, -⟩ := closeApplied_onlyIf d h
  by_cases applied : k = d.applied.key
  · subst applied
    exact fun _ => .inr expired
  by_cases payer : k = d.payer.key
  · subst payer
    exact marked_gained h paid (show d.payer.old.lamports.toNat ≤ d.payer.new.lamports.toNat by omega)
  exact marked_rest only (by simp [applied, payer])

theorem vetoRate_marked (d : VetoRate) (h : d.ok) (k : Pubkey) : Marked d.pid d.c d.committed k := by
  obtain ⟨-, -, -, ⟨-, record, -⟩, -⟩ := vetoRate_onlyIf d h
  obtain ⟨-, -, only⟩ := vetoRate_effect d h
  by_cases config : k = d.cfg.key
  · subst config
    exact marked_record record (by decide)
  exact marked_rest only (by simpa using config)

theorem addTarget_marked (d : AddTarget) (program : d.pid ≠ systemProgId) (h : d.ok) (k : Pubkey) :
    Marked d.pid d.c d.committed k := by
  obtain ⟨-, -, -, -, -, -, -, -, record, -⟩ := addTarget_onlyIf d h
  obtain ⟨new, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, paid, only⟩ := addTarget_effect d h
  by_cases config : k = d.cfg.key
  · subst config
    exact marked_record record (by decide)
  by_cases target : k = d.target.key
  · subst target
    exact marked_unused program new.1
  by_cases payer : k = d.payer.key
  · subst payer
    exact marked_paid paid (addTarget_payer d h)
  exact marked_rest only (by simp [config, target, payer])

theorem vetoWeight_marked (d : VetoWeight) (h : d.ok) (k : Pubkey) : Marked d.pid d.c d.committed k := by
  obtain ⟨-, -, -, ⟨-, record, -⟩, ⟨-, targetRecord, -⟩, -⟩ := vetoWeight_onlyIf d h
  obtain ⟨-, -, -, -, -, only⟩ := vetoWeight_effect d h
  by_cases config : k = d.cfg.key
  · subst config
    exact marked_record record (by decide)
  by_cases target : k = d.target.key
  · subst target
    exact marked_record targetRecord (by decide)
  exact marked_rest only (by simp [config, target])

theorem vetoAdd_marked (d : VetoAdd) (h : d.ok) (k : Pubkey) : Marked d.pid d.c d.committed k := by
  obtain ⟨-, -, -, ⟨-, record, -⟩, ⟨-, targetRecord, -⟩, -⟩ := vetoAdd_onlyIf d h
  obtain ⟨-, sum, paid, -, -, -, -, only⟩ := vetoAdd_effect d h
  by_cases config : k = d.cfg.key
  · subst config
    exact marked_record record (by decide)
  by_cases target : k = d.target.key
  · subst target
    exact marked_record targetRecord (by decide)
  by_cases payer : k = d.payer.key
  · subst payer
    exact marked_gained h paid (show d.payer.old.lamports.toNat ≤ d.payer.new.lamports.toNat by omega)
  exact marked_rest only (by simp [config, target, payer])

theorem applyWeight_marked (d : ApplyWeight) (program : d.pid ≠ systemProgId) (h : d.ok) (k : Pubkey) :
    Marked d.pid d.c d.committed k := by
  obtain ⟨new, -⟩ := applyWeight_marks d h
  obtain ⟨-, -, -, -, -, -, -, -, paid, only⟩ := applyWeight_weight d h
  obtain ⟨-, -, -, -, -, -, -, -, record, -, -, -, -, -, -, -, -, -, -, -, targetRecord, -⟩ := applyWeight_onlyIf d h
  by_cases config : k = d.cfg.key
  · subst config
    exact marked_record record (by decide)
  by_cases mark : k = d.applied.key
  · subst mark
    exact marked_unused program new.1
  by_cases payer : k = d.payer.key
  · subst payer
    exact marked_paid paid (applyWeight_payer d h)
  by_cases target : k = d.target.key
  · subst target
    exact marked_record targetRecord (by decide)
  exact marked_rest only (by simp [config, mark, payer, target])

theorem openCheckpoint_marked (d : OpenCheckpoint) (program : d.pid ≠ systemProgId) (h : d.ok) (k : Pubkey) :
    Marked d.pid d.c d.committed k := by
  obtain ⟨new, -, -, -, -, -, -, -, -, -, -, paid, only⟩ := openCheckpoint_effect d h
  by_cases chk : k = d.chk.key
  · subst chk
    exact marked_unused program new.1
  by_cases owner : k = d.owner.key
  · subst owner
    exact marked_paid paid (openCheckpoint_payer d h)
  exact marked_rest only (by simp [chk, owner])

theorem step_marked (dep : Deployment) (same : dep.entrypoint = entry) (notSystem : dep.progId ≠ systemProgId)
    (c c' : Chain) (e : TxEntry) (step : EntryStep dep c e c') (k : Pubkey) : Marked dep.progId c c' k := by
  cases e with
  | ours ms sg ix calls =>
    refine ours_cases (P := fun c c' => Marked dep.progId c c' k) same step
      ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;>
      · intro d program ok
        have user : d.pid ≠ systemProgId := by
          rw [program]
          exact notSystem
        rw [← program]
        first
        | exact init_marked d ok k
        | exact openPool_marked d user ok k
        | exact submit_marked d ok k
        | exact claim_marked d ok k
        | exact applyRate_marked d user ok k
        | exact addFirst_marked d user ok k
        | exact closeCheckpoint_marked d ok k
        | exact closeApplied_marked d ok k
        | exact vetoRate_marked d ok k
        | exact addTarget_marked d user ok k
        | exact vetoWeight_marked d ok k
        | exact vetoAdd_marked d ok k
        | exact applyWeight_marked d user ok k
        | exact openCheckpoint_marked d user ok k
  | other p =>
    cases step with
    | other notOurs rules _ =>
      intro mark
      cases had : c.accts k with
      | none => exact absurd (by simp [Chain.acctOrEmpty, had]) mark.1
      | some a =>
        have old : c.acctOrEmpty k = a := by simp only [Chain.acctOrEmpty, had]
        have mine : a.owner = dep.progId := old ▸ mark.2.1
        obtain ⟨lam, more, now⟩ := rules.ownerRule k a had (fun same => notOurs (same.symm.trans mine))
        refine marked_lamports (l := lam) ?_ (fun live zero => live (UInt64.toNat_inj.mp ?_)) mark
        · rw [old]
          simp only [Chain.acctOrEmpty, now]
        · have z : lam.toNat = 0 := by rw [zero]; rfl
          rw [old]
          show a.lamports.toNat = 0
          omega

/-- From a mark on, at any later time: the mark is there, or its proposal has expired. -/
theorem mark_kept {dep : Deployment} {c c' : Chain} {es : List TxEntry} (reached : Reached entry dep c)
    (path : HistoryPath (EntryStep dep) c es c') (k : Pubkey) (mark : Mark c dep.progId k) :
    (Mark c' dep.progId k ∧ closeAt c' k = closeAt c k) ∨ closeAt c k ≤ c'.slot.toNat := by
  obtain ⟨same, notSystem, -⟩ := reached
  have later : ∀ {a b : Chain} {fs : List TxEntry}, HistoryPath (EntryStep dep) a fs b →
    a.slot.toNat ≤ b.slot.toNat := by
    intro a b fs path
    induction path with
    | nil => exact Nat.le_refl _
    | entry step _ ih =>
      refine Nat.le_trans (Nat.le_of_eq ?_) ih
      cases step with
      | ours => rfl
      | other _ _ clock => rw [clock]
    | reap _ ih => exact ih
    | time slot _ _ ih => exact Nat.le_trans slot ih
  induction path with
  | nil => exact .inl ⟨mark, rfl⟩
  | @entry a b _ e _ step rest ih =>
    rcases step_marked dep same notSystem a b e step k mark with ⟨kept, data⟩ | expired
    · have close : closeAt b k = closeAt a k := by unfold closeAt; rw [data]
      exact close ▸ ih kept
    · exact .inr (Nat.le_trans expired (later (.entry step rest)))
  | @reap a _ _ rest ih =>
    have kept : (reapZeroLamportAccounts a).acctOrEmpty k = a.acctOrEmpty k := by
      cases had : a.accts k with
      | none => exact absurd (by simp [Chain.acctOrEmpty, had]) mark.1
      | some x =>
        have old : a.acctOrEmpty k = x := by simp only [Chain.acctOrEmpty, had]
        have still := reapZeroLamportAccounts_accts_some.mpr ⟨had, old ▸ mark.1⟩
        rw [old]
        simp only [Chain.acctOrEmpty, still]
    have close : closeAt (reapZeroLamportAccounts a) k = closeAt a k := by unfold closeAt; rw [kept]
    exact close ▸ ih (by unfold Mark; rw [kept]; exact mark)
  | @time a b _ _ slot accts rest ih =>
    have kept : b.acctOrEmpty k = a.acctOrEmpty k := by simp only [Chain.acctOrEmpty, accts]
    have close : closeAt b k = closeAt a k := by unfold closeAt; rw [kept]
    rcases ih (by unfold Mark; rw [kept]; exact mark) with h | h
    · exact .inl (close ▸ h)
    · exact .inr (close ▸ h)

/-- What an apply leaves behind, and what it asks: the two halves of `NoApplyTwice`. -/
structure Applies (dep : Deployment) (c c' : Chain) (cfg prop : Pubkey) (p : GovProposal) : Prop where
  active : IsRecord (c.acctOrEmpty cfg) dep.progId IncentiveConfig.size CONFIG
  early : c.slot.toNat < applyDeadline (configAt c cfg) p
  fresh : ∃ m, AtCanonical (u32ToLeBytes seedMarker ++ pubkeyToBytes cfg ++ pubkeyToBytes prop) dep.progId m ∧
    ¬Mark c dep.progId m ∧ Mark c' dep.progId m ∧ closeAt c' m = applyDeadline (configAt c cfg) p

theorem not_twice {dep : Deployment} {c₁ c₁' c₂ c₂' : Chain} {es : List TxEntry} {cfg prop : Pubkey}
    {p₁ p₂ : GovProposal} (reached : Reached entry dep c₁) {e : TxEntry} (step : EntryStep dep c₁ e c₁')
    (between : HistoryPath (EntryStep dep) c₁' es c₂) (first : Applies dep c₁ c₁' cfg prop p₁)
    (second : Applies dep c₂ c₂' cfg prop p₂) (ends : p₂.votingEndSlot = p₁.votingEndSlot) : False := by
  obtain ⟨m, canonical, -, mark, close⟩ := first.fresh
  obtain ⟨m', canonical', gone, -, -⟩ := second.fresh
  have same : m' = m := AtCanonical.unique canonical' canonical
  subst same
  have next : Reached entry dep c₁' := reached_after reached (.entry step (.nil _))
  have expired : closeAt c₁' m' ≤ c₂.slot.toNat := by
    rcases mark_kept next between m' mark with ⟨still, -⟩ | h
    · exact absurd still gone
    · exact h
  have fixed := (scheduleFixed dep c₁ c₂ (e :: es) cfg reached (.entry step between) first.active).2
  have deadline : applyDeadline (configAt c₂ cfg) p₂ = applyDeadline (configAt c₁ cfg) p₁ := by
    unfold applyDeadline
    rw [fixed, ends]
  have early := second.early
  omega

theorem applyRate_applies {dep : Deployment} {d : ApplyRate} (stepped : Stepped dep d) (ok : d.ok)
    (notSystem : dep.progId ≠ systemProgId) :
    Applies dep d.c d.committed d.cfg.key d.prop.key d.prop.before := by
  have program := stepped.1
  obtain ⟨-, -, -, -, -, -, -, -, active, passed, canonical, unused, -⟩ := applyRate_onlyIf d ok
  obtain ⟨new, survives, marker, -, -, -, close, -⟩ := applyRate_marks d ok
  have now : d.committed.acctOrEmpty d.applied.key = d.applied.new := (d.after_survivor ok survives).symm
  refine ⟨program ▸ active, passed.2.2.2.2.2.2, d.applied.key, program ▸ canonical, fun mark => ?_, ?_, ?_⟩
  · exact notSystem (mark.2.1.symm.trans unused.1)
  · have made := rec_new ok new survives marker
    refine ⟨made.2, ?_⟩
    rw [← program]
    exact made.1
  · unfold closeAt
    rw [now]
    exact close

theorem applyWeight_applies {dep : Deployment} {d : ApplyWeight} (stepped : Stepped dep d) (ok : d.ok)
    (notSystem : dep.progId ≠ systemProgId) :
    Applies dep d.c d.committed d.cfg.key d.prop.key d.prop.before := by
  have program := stepped.1
  obtain ⟨-, -, -, -, -, -, -, -, active, passed, canonical, unused, -⟩ := applyWeight_onlyIf d ok
  obtain ⟨new, survives, marker, -, -, -, close, -⟩ := applyWeight_marks d ok
  have now : d.committed.acctOrEmpty d.applied.key = d.applied.new := (d.after_survivor ok survives).symm
  refine ⟨program ▸ active, passed.2.2.2.2.2.2, d.applied.key, program ▸ canonical, fun mark => ?_, ?_, ?_⟩
  · exact notSystem (mark.2.1.symm.trans unused.1)
  · have made := rec_new ok new survives marker
    refine ⟨made.2, ?_⟩
    rw [← program]
    exact made.1
  · unfold closeAt
    rw [now]
    exact close

/-- A lemma about one history of this program alone: it applies a proposal for a rate or a weight once. The sentence on
the page, `ProposalUsedOnce`, is about the proposal's number and both programs; this one is about its address, with
`votingEndSlot` as a premise for another governance program that might change a proposal. -/
def NoApplyTwice : Prop :=
  (∀ (dep : Deployment) (d₁ : ApplyRate) (d₂ : ApplyRate), Later dep d₁ d₂ → d₁.cfg.key = d₂.cfg.key →
    d₁.prop.key = d₂.prop.key → d₂.prop.before.votingEndSlot = d₁.prop.before.votingEndSlot → False) ∧
  (∀ (dep : Deployment) (d₁ : ApplyRate) (d₂ : ApplyWeight), Later dep d₁ d₂ → d₁.cfg.key = d₂.cfg.key →
    d₁.prop.key = d₂.prop.key → d₂.prop.before.votingEndSlot = d₁.prop.before.votingEndSlot → False) ∧
  (∀ (dep : Deployment) (d₁ : ApplyWeight) (d₂ : ApplyRate), Later dep d₁ d₂ → d₁.cfg.key = d₂.cfg.key →
    d₁.prop.key = d₂.prop.key → d₂.prop.before.votingEndSlot = d₁.prop.before.votingEndSlot → False) ∧
  (∀ (dep : Deployment) (d₁ : ApplyWeight) (d₂ : ApplyWeight), Later dep d₁ d₂ →
    d₁.cfg.key = d₂.cfg.key →
    d₁.prop.key = d₂.prop.key → d₂.prop.before.votingEndSlot = d₁.prop.before.votingEndSlot → False)

private def NoApplyTwiceOk : Prop :=
  (∀ (dep : Deployment) (d₁ : ApplyRate) (d₂ : ApplyRate), Later dep d₁ d₂ → d₁.ok → d₂.ok → d₁.cfg.key = d₂.cfg.key →
    d₁.prop.key = d₂.prop.key → d₂.prop.before.votingEndSlot = d₁.prop.before.votingEndSlot → False) ∧
  (∀ (dep : Deployment) (d₁ : ApplyRate) (d₂ : ApplyWeight), Later dep d₁ d₂ → d₁.ok → d₂.ok → d₁.cfg.key = d₂.cfg.key →
    d₁.prop.key = d₂.prop.key → d₂.prop.before.votingEndSlot = d₁.prop.before.votingEndSlot → False) ∧
  (∀ (dep : Deployment) (d₁ : ApplyWeight) (d₂ : ApplyRate), Later dep d₁ d₂ → d₁.ok → d₂.ok → d₁.cfg.key = d₂.cfg.key →
    d₁.prop.key = d₂.prop.key → d₂.prop.before.votingEndSlot = d₁.prop.before.votingEndSlot → False) ∧
  (∀ (dep : Deployment) (d₁ : ApplyWeight) (d₂ : ApplyWeight), Later dep d₁ d₂ → d₁.ok → d₂.ok →
    d₁.cfg.key = d₂.cfg.key →
    d₁.prop.key = d₂.prop.key → d₂.prop.before.votingEndSlot = d₁.prop.before.votingEndSlot → False)

private theorem noApplyTwice_ok : NoApplyTwiceOk := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro dep d₁ d₂ ⟨reached, one, two, between, path⟩ ok₁ ok₂ cfg prop ends
    have second := applyRate_applies two ok₂ reached.2.1
    rw [← cfg, ← prop] at second
    exact not_twice reached one.2 path (applyRate_applies one ok₁ reached.2.1) second ends
  · intro dep d₁ d₂ ⟨reached, one, two, between, path⟩ ok₁ ok₂ cfg prop ends
    have second := applyWeight_applies two ok₂ reached.2.1
    rw [← cfg, ← prop] at second
    exact not_twice reached one.2 path (applyRate_applies one ok₁ reached.2.1) second ends
  · intro dep d₁ d₂ ⟨reached, one, two, between, path⟩ ok₁ ok₂ cfg prop ends
    have second := applyRate_applies two ok₂ reached.2.1
    rw [← cfg, ← prop] at second
    exact not_twice reached one.2 path (applyWeight_applies one ok₁ reached.2.1) second ends
  · intro dep d₁ d₂ ⟨reached, one, two, between, path⟩ ok₁ ok₂ cfg prop ends
    have second := applyWeight_applies two ok₂ reached.2.1
    rw [← cfg, ← prop] at second
    exact not_twice reached one.2 path (applyWeight_applies one ok₁ reached.2.1) second ends

theorem noApplyTwice : NoApplyTwice := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> intro dep d₁ d₂ later cfg prop ends <;>
    obtain ⟨_, _, _, _, _, _, _, _, _, _, later', ok₁, ok₂⟩ := later_ran later
  · exact noApplyTwice_ok.1 dep _ _ later' ok₁ ok₂ cfg prop ends
  · exact noApplyTwice_ok.2.1 dep _ _ later' ok₁ ok₂ cfg prop ends
  · exact noApplyTwice_ok.2.2.1 dep _ _ later' ok₁ ok₂ cfg prop ends
  · exact noApplyTwice_ok.2.2.2 dep _ _ later' ok₁ ok₂ cfg prop ends

#print axioms noApplyTwice

end Percolator.Incentives
