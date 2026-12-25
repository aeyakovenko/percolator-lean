import Percolator.Incentives.Proofs.Epoch
import Percolator.Incentives.Proofs.Ran

/-!
# Percolator.Incentives.Proofs.TargetsKept

Only `VetoAdd` closes a target. `TargetOnce` uses the same steps for one target per proposal.
-/
set_option autoImplicit false

namespace Percolator.Incentives

open LeanSVM LeanSVM.Verify

/-- What one instruction has to show for one account: a target stays one, and what `Q` says of its data stays. -/
def Lives (Q : ByteArray → Prop) (pid : Pubkey) (c c' : Chain) (k : Pubkey) : Prop :=
  TargetIn c pid k → Q (c.acctOrEmpty k).data → TargetIn c' pid k ∧ Q (c'.acctOrEmpty k).data

section
variable {Q : ByteArray → Prop} {pid : Pubkey} {c c' : Chain} {k : Pubkey}

/-- The data and the owner are as they were, and lamports that were there still are. -/
theorem lives_lamports {l : UInt64} (only : c'.acctOrEmpty k = { c.acctOrEmpty k with lamports := l })
    (kept : (c.acctOrEmpty k).lamports ≠ 0 → l ≠ 0) : Lives Q pid c c' k := by
  intro target holds
  unfold TargetIn IsRecord
  rw [only]
  exact ⟨⟨kept target.1, target.2⟩, holds⟩

theorem lives_same (same : c'.acctOrEmpty k = c.acctOrEmpty k) : Lives Q pid c c' k :=
  lives_lamports (l := (c.acctOrEmpty k).lamports) same id

/-- What was there was no target: it had another size. -/
theorem lives_size {n : Nat} (size : (c.acctOrEmpty k).data.size = n) (other : n ≠ IncentiveTarget.size.toNat) :
    Lives Q pid c c' k := fun target _ => absurd (size.symm.trans target.2.2.1) other

end

section
variable {entry : Ptr → SolanaM Unit} {op : UInt8} {n : Nat} {d : Attempt entry op n} {i : Fin n} {R : Type}
  {read : ByteArray → R} {Q : ByteArray → Prop}

theorem lives_record {size : UInt64} {tag : UInt32} (record : IsRecord (d.account i read).old d.pid size tag)
    (other : size.toNat ≠ IncentiveTarget.size.toNat) : Lives Q d.pid d.c d.committed (d.account i read).key :=
  lives_size record.2.2.1 other

theorem lives_unused (program : d.pid ≠ systemProgId) (unused : Unused (d.account i read)) :
    Lives Q d.pid d.c d.committed (d.account i read).key :=
  fun target _ => absurd (target.2.1.symm.trans unused.1) program

/-- A payer: if it paid anything it had no data, and a target has. -/
theorem lives_paid {amount : Nat} (paid : Paid (d.account i read) amount)
    (empty : 0 < amount → (d.account i read).old.data.size = 0) :
    Lives Q d.pid d.c d.committed (d.account i read).key := by
  by_cases none : amount = 0
  · refine lives_same ?_
    obtain ⟨sum, only⟩ := paid
    have lamports : (d.account i read).committed.lamports = (d.account i read).old.lamports :=
      UInt64.toNat_inj.mp (by omega)
    rw [lamports] at only
    exact only
  · exact lives_size (empty (Nat.pos_of_ne_zero none)) (by decide)

/-- An account that gains lamports. -/
theorem lives_gained (h : d.ok)
    (only : (d.account i read).new =
      { (d.account i read).old with lamports := (d.account i read).new.lamports })
    (more : (d.account i read).old.lamports.toNat ≤ (d.account i read).new.lamports.toNat) :
    Lives Q d.pid d.c d.committed (d.account i read).key := by
  by_cases kept : (d.account i read).new.lamports = 0
  · intro target _
    refine absurd (UInt64.toNat_inj.mp ?_) target.1
    have z : (d.account i read).new.lamports.toNat = 0 := by rw [kept]; rfl
    show (d.account i read).old.lamports.toNat = 0
    omega
  · have now : d.committed.acctOrEmpty (d.account i read).key = (d.account i read).new :=
      (d.after_survivor h kept).symm
    exact lives_lamports (now.trans only) fun _ => kept

/-- A target whose data changes, and stays a target's. -/
theorem lives_target (h : d.ok) (only : (d.account i read).OnlyDataChanges)
    (marker : byteArrayReadU32 (d.account i read).new.data 0 = TARGET)
    (keep : Q (d.account i read).old.data → Q (d.account i read).new.data) :
    Lives Q d.pid d.c d.committed (d.account i read).key := by
  intro target holds
  have now := now_data h only
  unfold TargetIn IsRecord
  rw [now]
  have owner : (d.account i read).new.owner = (d.account i read).old.owner := congrArg (·.owner) only.2.1
  have lamports : (d.account i read).new.lamports = (d.account i read).old.lamports :=
    congrArg (·.lamports) only.2.1
  refine ⟨⟨?_, ?_, only.2.2.trans target.2.2.1, marker⟩, keep holds⟩
  · rw [lamports]
    exact target.1
  · rw [owner]
    exact target.2.1

theorem lives_rest {keys : List Pubkey} (only : d.OnlyChanges keys) {k : Pubkey} (out : k ∉ keys) :
    Lives Q d.pid d.c d.committed k := lives_same (only k out)

end

/-! ### The fourteen ops -/

section
variable {Q : ByteArray → Prop}

theorem init_lives (d : Init) (h : d.ok) (k : Pubkey) : Lives Q d.pid d.c d.committed k := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, only⟩ := init_effect d h
  by_cases cfg : k = d.cfg.key
  · subst cfg
    obtain ⟨-, -, -, -, -, record, -⟩ := init_onlyIf d h
    exact lives_record record (by decide)
  · exact lives_rest only (by simpa using cfg)

theorem openPool_lives (d : OpenPool) (program : d.pid ≠ systemProgId) (h : d.ok) (k : Pubkey)
    (keep : k = d.target.key → Q d.target.old.data → Q d.target.new.data) : Lives Q d.pid d.c d.committed k := by
  obtain ⟨new, -, -, -, -, -, -, -, -, paid, only⟩ := openPool_effect d h
  obtain ⟨-, -, -, -, -, -, -, -, tdata, -⟩ := openPool_both d h
  obtain ⟨-, -, -, -, -, -, -, -, -, record, -⟩ := openPool_onlyIf d h
  by_cases config : k = d.cfg.key
  · subst config
    exact lives_record record (by decide)
  by_cases target : k = d.target.key
  · subst target
    exact lives_target h tdata (openPool_keeps d h).2 (keep rfl)
  by_cases pool : k = d.pool.key
  · subst pool
    exact lives_unused program new.1
  by_cases payer : k = d.payer.key
  · subst payer
    exact lives_paid paid (openPool_payer d h)
  exact lives_rest only (by simp [config, target, pool, payer])

theorem submit_lives (d : Submit) (h : d.ok) (k : Pubkey) : Lives Q d.pid d.c d.committed k := by
  obtain ⟨-, -, -, -, -, -, matching, ready, -⟩ := submit_onlyIf d h
  obtain ⟨-, poolEq, poolData, -, -, -, -, -, -, -, -, -, -, only⟩ := submit_scores d h
  by_cases pool : k = d.pool.key
  · subst pool
    exact lives_record matching.2.1 (by decide)
  by_cases chk : k = d.chk.key
  · subst chk
    exact lives_record ready.1 (by decide)
  exact lives_rest only (by simp [pool, chk])

theorem claim_lives (d : Claim) (h : d.ok) (k : Pubkey) : Lives Q d.pid d.c d.committed k := by
  obtain ⟨⟨-, -, -, -, -, -, -, -, -, -, -, -, poolRecord, chkRecord, -, -, -, -, -, -, -, -⟩,
      -, -, -, -, -⟩ := claim_onlyIf d h
  obtain ⟨-, -, minted, poolEq, poolData, -, only⟩ := claim_effect d h
  by_cases pool : k = d.pool.key
  · subst pool
    exact lives_record poolRecord (by decide)
  by_cases chk : k = d.chk.key
  · subst chk
    exact lives_record chkRecord (by decide)
  have sizes := claim_token_sizes_before d h
  by_cases mint : k = d.mint.key
  · subst mint
    exact lives_size sizes.1 (by decide)
  by_cases dest : k = d.dest.key
  · subst dest
    exact lives_size sizes.2 (by decide)
  exact lives_rest only (by simp [pool, chk, mint, dest])

theorem applyRate_lives (d : ApplyRate) (program : d.pid ≠ systemProgId) (h : d.ok) (k : Pubkey) :
    Lives Q d.pid d.c d.committed k := by
  obtain ⟨new, -⟩ := applyRate_marks d h
  obtain ⟨-, -, -, -, -, paid, only⟩ := applyRate_rate d h
  obtain ⟨-, -, -, -, -, -, -, -, record, -⟩ := applyRate_onlyIf d h
  by_cases config : k = d.cfg.key
  · subst config
    exact lives_record record (by decide)
  by_cases mark : k = d.applied.key
  · subst mark
    exact lives_unused program new.1
  by_cases payer : k = d.payer.key
  · subst payer
    exact lives_paid paid (applyRate_payer d h)
  exact lives_rest only (by simp [config, mark, payer])

theorem addFirst_lives (d : AddFirst) (program : d.pid ≠ systemProgId) (h : d.ok) (k : Pubkey) :
    Lives Q d.pid d.c d.committed k := by
  obtain ⟨-, -, -, -, -, -, record, -⟩ := addFirst_onlyIf d h
  obtain ⟨new, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, paid, only⟩ := addFirst_effect d h
  by_cases config : k = d.cfg.key
  · subst config
    exact lives_record record (by decide)
  by_cases target : k = d.target.key
  · subst target
    exact lives_unused program new.1
  by_cases payer : k = d.payer.key
  · subst payer
    exact lives_paid paid (addFirst_payer d h)
  exact lives_rest only (by simp [config, target, payer])

theorem closeCheckpoint_lives (d : CloseCheckpoint) (h : d.ok) (k : Pubkey) : Lives Q d.pid d.c d.committed k := by
  obtain ⟨-, sum, paid, only⟩ := closeCheckpoint_effect d h
  obtain ⟨-, -, -, -, -, -, -, record, -⟩ := closeCheckpoint_onlyIf d h
  by_cases chk : k = d.chk.key
  · subst chk
    exact lives_record record (by decide)
  by_cases owner : k = d.owner.key
  · subst owner
    exact lives_gained h paid (show d.owner.old.lamports.toNat ≤ d.owner.new.lamports.toNat by omega)
  exact lives_rest only (by simp [chk, owner])

theorem closeApplied_lives (d : CloseApplied) (h : d.ok) (k : Pubkey) : Lives Q d.pid d.c d.committed k := by
  obtain ⟨-, sum, paid, only⟩ := closeApplied_effect d h
  obtain ⟨-, -, -, -, -, record, -⟩ := closeApplied_onlyIf d h
  by_cases applied : k = d.applied.key
  · subst applied
    exact lives_record record (by decide)
  by_cases payer : k = d.payer.key
  · subst payer
    exact lives_gained h paid (show d.payer.old.lamports.toNat ≤ d.payer.new.lamports.toNat by omega)
  exact lives_rest only (by simp [applied, payer])

theorem vetoRate_lives (d : VetoRate) (h : d.ok) (k : Pubkey) : Lives Q d.pid d.c d.committed k := by
  obtain ⟨-, -, -, ⟨-, record, -⟩, -⟩ := vetoRate_onlyIf d h
  obtain ⟨-, -, only⟩ := vetoRate_effect d h
  by_cases config : k = d.cfg.key
  · subst config
    exact lives_record record (by decide)
  exact lives_rest only (by simpa using config)

theorem addTarget_lives (d : AddTarget) (program : d.pid ≠ systemProgId) (h : d.ok) (k : Pubkey) :
    Lives Q d.pid d.c d.committed k := by
  obtain ⟨-, -, -, -, -, -, -, -, record, -⟩ := addTarget_onlyIf d h
  obtain ⟨new, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, paid, only⟩ := addTarget_effect d h
  by_cases config : k = d.cfg.key
  · subst config
    exact lives_record record (by decide)
  by_cases target : k = d.target.key
  · subst target
    exact lives_unused program new.1
  by_cases payer : k = d.payer.key
  · subst payer
    exact lives_paid paid (addTarget_payer d h)
  exact lives_rest only (by simp [config, target, payer])

theorem vetoWeight_lives (d : VetoWeight) (h : d.ok) (k : Pubkey)
    (keep : k = d.target.key → Q d.target.old.data → Q d.target.new.data) : Lives Q d.pid d.c d.committed k := by
  obtain ⟨-, -, -, ⟨-, record, -⟩, -⟩ := vetoWeight_onlyIf d h
  obtain ⟨-, -, -, -, tdata, only⟩ := vetoWeight_effect d h
  by_cases config : k = d.cfg.key
  · subst config
    exact lives_record record (by decide)
  by_cases target : k = d.target.key
  · subst target
    exact lives_target h tdata (vetoWeight_keeps d h).2 (keep rfl)
  exact lives_rest only (by simp [config, target])

theorem vetoAdd_lives (d : VetoAdd) (h : d.ok) (k : Pubkey) (other : k ≠ d.target.key) :
    Lives Q d.pid d.c d.committed k := by
  obtain ⟨-, -, -, ⟨-, record, -⟩, -⟩ := vetoAdd_onlyIf d h
  obtain ⟨-, sum, paid, -, -, -, -, only⟩ := vetoAdd_effect d h
  by_cases config : k = d.cfg.key
  · subst config
    exact lives_record record (by decide)
  by_cases payer : k = d.payer.key
  · subst payer
    exact lives_gained h paid (show d.payer.old.lamports.toNat ≤ d.payer.new.lamports.toNat by omega)
  exact lives_rest only (by simp [config, other, payer])

theorem applyWeight_lives (d : ApplyWeight) (program : d.pid ≠ systemProgId) (h : d.ok) (k : Pubkey)
    (keep : k = d.target.key → Q d.target.old.data → Q d.target.new.data) : Lives Q d.pid d.c d.committed k := by
  obtain ⟨new, -⟩ := applyWeight_marks d h
  obtain ⟨-, -, -, -, -, -, -, tdata, paid, only⟩ := applyWeight_weight d h
  obtain ⟨-, -, -, -, -, -, -, -, record, -⟩ := applyWeight_onlyIf d h
  by_cases config : k = d.cfg.key
  · subst config
    exact lives_record record (by decide)
  by_cases mark : k = d.applied.key
  · subst mark
    exact lives_unused program new.1
  by_cases payer : k = d.payer.key
  · subst payer
    exact lives_paid paid (applyWeight_payer d h)
  by_cases target : k = d.target.key
  · subst target
    exact lives_target h tdata (applyWeight_keeps d h).2 (keep rfl)
  exact lives_rest only (by simp [config, mark, payer, target])

theorem openCheckpoint_lives (d : OpenCheckpoint) (program : d.pid ≠ systemProgId) (h : d.ok) (k : Pubkey) :
    Lives Q d.pid d.c d.committed k := by
  obtain ⟨new, -, -, -, -, -, -, -, -, -, -, paid, only⟩ := openCheckpoint_effect d h
  by_cases chk : k = d.chk.key
  · subst chk
    exact lives_unused program new.1
  by_cases owner : k = d.owner.key
  · subst owner
    exact lives_paid paid (openCheckpoint_payer d h)
  exact lives_rest only (by simp [chk, owner])

theorem step_lives (dep : Deployment) (same : dep.entrypoint = entry) (notSystem : dep.progId ≠ systemProgId)
    (c c' : Chain) (e : TxEntry) (step : EntryStep dep c e c') (k : Pubkey) (kept : ¬VetoesTarget k e)
    (weight : ∀ d : ApplyWeight, d.c = c → d.pid = dep.progId → d.ok → k = d.target.key →
      Q d.target.old.data → Q d.target.new.data)
    (unweight : ∀ d : VetoWeight, d.c = c → d.pid = dep.progId → d.ok → k = d.target.key →
      Q d.target.old.data → Q d.target.new.data)
    (opened : ∀ d : OpenPool, d.c = c → d.pid = dep.progId → d.ok → k = d.target.key →
      Q d.target.old.data → Q d.target.new.data) :
    Lives Q dep.progId c c' k := by
  cases e with
  | ours ms sg ix calls =>
    refine ours_cases_at (P := fun a b =>
        (∀ d : ApplyWeight, d.c = a → d.pid = dep.progId → d.ok → k = d.target.key →
          Q d.target.old.data → Q d.target.new.data) →
        (∀ d : VetoWeight, d.c = a → d.pid = dep.progId → d.ok → k = d.target.key →
          Q d.target.old.data → Q d.target.new.data) →
        (∀ d : OpenPool, d.c = a → d.pid = dep.progId → d.ok → k = d.target.key →
          Q d.target.old.data → Q d.target.new.data) → Lives Q dep.progId a b k) same step
      ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ weight unweight opened
    case refine_12 =>
      intro d metas data program ok _ _ _
      rw [← program]
      refine vetoAdd_lives d ok k fun is => kept ⟨ms, sg, ix, calls, rfl, data ▸ d.opcode.2, ?_⟩
      have length := (vetoAdd_onlyIf d ok).2.1
      subst metas
      rw [is, List.getElem?_eq_getElem (show 2 < d.metas.length by omega)]
      rfl
    all_goals
      intro d _ _ program ok weight unweight opened
      have user : d.pid ≠ systemProgId := by
        rw [program]
        exact notSystem
      rw [← program]
      first
      | exact init_lives d ok k
      | exact openPool_lives d user ok k (opened d rfl program ok)
      | exact submit_lives d ok k
      | exact claim_lives d ok k
      | exact applyRate_lives d user ok k
      | exact addFirst_lives d user ok k
      | exact closeCheckpoint_lives d ok k
      | exact closeApplied_lives d ok k
      | exact vetoRate_lives d ok k
      | exact addTarget_lives d user ok k
      | exact vetoWeight_lives d ok k (unweight d rfl program ok)
      | exact applyWeight_lives d user ok k (weight d rfl program ok)
      | exact openCheckpoint_lives d user ok k
  | other p =>
    cases step with
    | other notOurs rules _ =>
      intro target holds
      cases had : c.accts k with
      | none => exact absurd (by simp [Chain.acctOrEmpty, had]) target.1
      | some a =>
        have old : c.acctOrEmpty k = a := by simp only [Chain.acctOrEmpty, had]
        have mine : a.owner = dep.progId := old ▸ target.2.1
        obtain ⟨lam, more, now⟩ := rules.ownerRule k a had (fun same => notOurs (same.symm.trans mine))
        refine lives_lamports (l := lam) ?_ (fun live zero => live (UInt64.toNat_inj.mp ?_)) target holds
        · rw [old]
          simp only [Chain.acctOrEmpty, now]
        · have z : lam.toNat = 0 := by rw [zero]; rfl
          rw [old]
          show a.lamports.toNat = 0
          omega

end

theorem targetClosedOnlyByVeto : TargetClosedOnlyByVeto := by
  intro dep c c' history k reached path target kept
  obtain ⟨same, notSystem, -⟩ := reached
  induction path with
  | nil => exact target
  | @entry a b _ e _ step _ ih =>
    exact ih (step_lives (Q := fun _ => True) dep same notSystem a b e step k (kept e List.mem_cons_self)
        (fun _ _ _ _ _ _ => trivial) (fun _ _ _ _ _ _ => trivial)
        (fun _ _ _ _ _ _ => trivial) target trivial).1
      fun x listed => kept x (List.mem_cons_of_mem _ listed)
  | @reap a _ _ _ ih =>
    refine ih (lives_same (Q := fun _ => True) ?_ target trivial).1 kept
    cases had : a.accts k with
    | none => exact absurd (by simp [Chain.acctOrEmpty, had]) target.1
    | some x =>
      have old : a.acctOrEmpty k = x := by simp only [Chain.acctOrEmpty, had]
      have still := reapZeroLamportAccounts_accts_some.mpr ⟨had, old ▸ target.1⟩
      rw [old]
      simp only [Chain.acctOrEmpty, still]
  | @time a b _ _ _ accts _ ih =>
    refine ih (lives_same (Q := fun _ => True) ?_ target trivial).1 kept
    simp only [Chain.acctOrEmpty, accts]

/-- With nothing assumed of the governance program: the same proposal account and key add a target of a distributor
again only after a `VetoAdd` of that target. -/
theorem oneTargetUnlessVetoAdd (dep : Deployment) (d₁ d₂ : AddTarget) (between : List TxEntry) :
    Reached entry dep d₁.c → Stepped dep d₁ → Stepped dep d₂ →
    HistoryPath (EntryStep dep) d₁.committed between d₂.c →
    d₁.cfg.key = d₂.cfg.key → d₁.prop.key = d₂.prop.key →
    d₂.prop.before.targetKey = d₁.prop.before.targetKey → ∃ e ∈ between, VetoesTarget d₁.target.key e := by
  intro reached stepped₁ stepped₂ path sameCfg sameProp sameKey
  obtain ⟨cpi, linked, returns, policy, unlinked, ok₁, after, -⟩ := stepped_ran reached.1 stepped₁
  obtain ⟨cpi', linked', returns', policy', unlinked', ok₂, -, -⟩ := stepped_ran reached.1 stepped₂
  have allowed₁ := addTarget_onlyIf _ ok₁
  have allowed₂ := addTarget_onlyIf _ ok₂
  obtain ⟨new, survives, marker, -⟩ := addTarget_effect _ ok₁
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, rewarded₁, at₁, -⟩ := allowed₁
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, rewarded₂, at₂, unused, -⟩ := allowed₂
  have key : d₂.target.key = d₁.target.key := by
    change AtCanonical (u32ToLeBytes seedTarget ++ pubkeyToBytes d₁.cfg.key ++ pubkeyToBytes d₁.rewarded.key)
      d₁.pid d₁.target.key at at₁
    change AtCanonical (u32ToLeBytes seedTarget ++ pubkeyToBytes d₂.cfg.key ++ pubkeyToBytes d₂.rewarded.key)
      d₂.pid d₂.target.key at at₂
    change d₁.rewarded.key = d₁.prop.before.targetKey at rewarded₁
    change d₂.rewarded.key = d₂.prop.before.targetKey at rewarded₂
    rw [← sameCfg, rewarded₂, sameKey, ← rewarded₁, stepped₂.1, ← stepped₁.1] at at₂
    exact AtCanonical.unique at₂ at₁
  refine Classical.byContradiction fun none => ?_
  have next : Reached entry dep d₁.committed := reached_after reached (.entry stepped₁.2 (.nil _))
  have there : TargetIn d₁.committed dep.progId d₁.target.key := by
    have made := rec_new ok₁ new survives marker
    rw [after] at made
    exact ⟨made.2, stepped₁.1 ▸ made.1⟩
  have still := targetClosedOnlyByVeto dep d₁.committed d₂.c between d₁.target.key next path there
    fun e listed veto => none ⟨e, listed, veto⟩
  rw [← key] at still
  have owner : (d₂.c.acctOrEmpty d₂.target.key).owner = systemProgId := unused.1
  exact reached.2.1 (still.2.1.symm.trans owner)

#print axioms targetClosedOnlyByVeto
#print axioms oneTargetUnlessVetoAdd

end Percolator.Incentives
