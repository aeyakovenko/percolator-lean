import Percolator.Incentives.Proofs.AddressesOps
import Percolator.Incentives.Proofs.Payer

/-!
# Percolator.Incentives.Proofs.Pools

No instruction closes a pool or changes what names it or what it may mint.
-/
set_option autoImplicit false

namespace Percolator.Incentives

open LeanSVM LeanSVM.Verify

/-- What one instruction has to show for one account. -/
def Stays (pid : Pubkey) (c c' : Chain) (k : Pubkey) : Prop := PoolIn c pid k → SamePool pid c c' k

section
variable {pid : Pubkey} {c c' : Chain} {k : Pubkey}

/-- The data and the owner are as they were, and lamports that were there still are. -/
theorem stays_lamports {l : UInt64} (only : c'.acctOrEmpty k = { c.acctOrEmpty k with lamports := l })
    (kept : (c.acctOrEmpty k).lamports ≠ 0 → l ≠ 0) : Stays pid c c' k := by
  intro pool
  unfold SamePool poolAt PoolIn IsRecord
  rw [only]
  exact ⟨⟨kept pool.1, pool.2⟩, rfl, rfl, rfl, rfl, Nat.le_refl _⟩

theorem stays_same (same : c'.acctOrEmpty k = c.acctOrEmpty k) : Stays pid c c' k :=
  stays_lamports (l := (c.acctOrEmpty k).lamports) same id

/-- What was there was no pool: it had another size. -/
theorem stays_size {n : Nat} (size : (c.acctOrEmpty k).data.size = n) (other : n ≠ EpochPool.size.toNat) :
    Stays pid c c' k := fun pool => absurd (size.symm.trans pool.2.2.1) other

end

section
variable {entry : Ptr → SolanaM Unit} {op : UInt8} {n : Nat} {d : Attempt entry op n} {i : Fin n} {R : Type}
  {read : ByteArray → R}

theorem stays_record {size : UInt64} {tag : UInt32} (record : IsRecord (d.account i read).old d.pid size tag)
    (other : size.toNat ≠ EpochPool.size.toNat) : Stays d.pid d.c d.committed (d.account i read).key :=
  stays_size record.2.2.1 other

theorem stays_unused (program : d.pid ≠ systemProgId) (unused : Unused (d.account i read)) :
    Stays d.pid d.c d.committed (d.account i read).key :=
  fun pool => absurd (pool.2.1.symm.trans unused.1) program

/-- A payer: if it paid anything it had no data, and a pool has. -/
theorem stays_paid {amount : Nat} (paid : Paid (d.account i read) amount)
    (empty : 0 < amount → (d.account i read).old.data.size = 0) :
    Stays d.pid d.c d.committed (d.account i read).key := by
  by_cases none : amount = 0
  · refine stays_same ?_
    obtain ⟨sum, only⟩ := paid
    have lamports : (d.account i read).committed.lamports = (d.account i read).old.lamports :=
      UInt64.toNat_inj.mp (by omega)
    rw [lamports] at only
    exact only
  · exact stays_size (empty (Nat.pos_of_ne_zero none)) (by decide)

/-- An account that gains lamports. -/
theorem stays_gained (h : d.ok)
    (only : (d.account i read).new =
      { (d.account i read).old with lamports := (d.account i read).new.lamports })
    (more : (d.account i read).old.lamports.toNat ≤ (d.account i read).new.lamports.toNat) :
    Stays d.pid d.c d.committed (d.account i read).key := by
  by_cases kept : (d.account i read).new.lamports = 0
  · intro pool
    refine absurd (UInt64.toNat_inj.mp ?_) pool.1
    have z : (d.account i read).new.lamports.toNat = 0 := by rw [kept]; rfl
    show (d.account i read).old.lamports.toNat = 0
    omega
  · have now : d.committed.acctOrEmpty (d.account i read).key = (d.account i read).new :=
      (d.after_survivor h kept).symm
    exact stays_lamports (now.trans only) fun _ => kept

/-- A pool whose data changes but not its names, cap or marker. -/
theorem stays_pool (h : d.ok) (only : (d.account i read).OnlyDataChanges)
    (marker : byteArrayReadU32 (d.account i read).new.data 0 = POOL)
    (fields : let a := EpochPool.readBytes (d.account i read).old.data
      let b := EpochPool.readBytes (d.account i read).new.data
      b.cfg = a.cfg ∧ b.target = a.target ∧ b.epoch = a.epoch ∧ b.epochMintCap = a.epochMintCap ∧
      a.totalMinted.toNat ≤ b.totalMinted.toNat) : Stays d.pid d.c d.committed (d.account i read).key := by
  intro pool
  have now := now_data h only
  unfold SamePool poolAt PoolIn IsRecord
  rw [now]
  have owner : (d.account i read).new.owner = (d.account i read).old.owner := congrArg (·.owner) only.2.1
  have lamports : (d.account i read).new.lamports = (d.account i read).old.lamports :=
    congrArg (·.lamports) only.2.1
  refine ⟨⟨?_, ?_, only.2.2.trans pool.2.2.1, marker⟩, fields⟩
  · rw [lamports]
    exact pool.1
  · rw [owner]
    exact pool.2.1

theorem stays_rest {keys : List Pubkey} (only : d.OnlyChanges keys) {k : Pubkey} (out : k ∉ keys) :
    Stays d.pid d.c d.committed k := stays_same (only k out)

end

/-! ### The fourteen ops -/

theorem init_stays (d : Init) (h : d.ok) (k : Pubkey) : Stays d.pid d.c d.committed k := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, only⟩ := init_effect d h
  by_cases cfg : k = d.cfg.key
  · subst cfg
    obtain ⟨-, -, -, -, -, record, -⟩ := init_onlyIf d h
    exact stays_record record (by decide)
  · exact stays_rest only (by simpa using cfg)

theorem openPool_stays (d : OpenPool) (program : d.pid ≠ systemProgId) (h : d.ok) (k : Pubkey) :
    Stays d.pid d.c d.committed k := by
  obtain ⟨new, -, -, -, -, -, -, -, -, paid, only⟩ := openPool_effect d h
  obtain ⟨-, -, -, -, -, -, -, -, -, record, targetRecord, -⟩ := openPool_onlyIf d h
  by_cases config : k = d.cfg.key
  · subst config
    exact stays_record record (by decide)
  by_cases ofTarget : k = d.target.key
  · subst ofTarget
    exact stays_record targetRecord (by decide)
  by_cases pool : k = d.pool.key
  · subst pool
    exact stays_unused program new.1
  by_cases payer : k = d.payer.key
  · subst payer
    exact stays_paid paid (openPool_payer d h)
  exact stays_rest only (by simp [config, ofTarget, pool, payer])

theorem submit_stays (d : Submit) (h : d.ok) (k : Pubkey) : Stays d.pid d.c d.committed k := by
  obtain ⟨-, -, -, -, -, -, -, ready, -⟩ := submit_onlyIf d h
  obtain ⟨-, poolEq, poolData, -, -, -, -, -, -, -, -, -, -, only⟩ := submit_scores d h
  by_cases pool : k = d.pool.key
  · subst pool
    refine stays_pool h poolData (submit_poolStays d h) ?_
    change d.pool.after.cfg = d.pool.before.cfg ∧ d.pool.after.target = d.pool.before.target ∧
      d.pool.after.epoch = d.pool.before.epoch ∧ d.pool.after.epochMintCap = d.pool.before.epochMintCap ∧
      d.pool.before.totalMinted.toNat ≤ d.pool.after.totalMinted.toNat
    rw [poolEq]
    exact ⟨rfl, rfl, rfl, rfl, Nat.le_refl _⟩
  by_cases chk : k = d.chk.key
  · subst chk
    exact stays_record ready.1 (by decide)
  exact stays_rest only (by simp [pool, chk])

theorem claim_stays (d : Claim) (h : d.ok) (k : Pubkey) : Stays d.pid d.c d.committed k := by
  obtain ⟨⟨-, -, -, -, -, -, -, -, -, -, -, -, -, chkRecord, -, -, -, -, -, -, -, -⟩,
      -, -, -, -, -⟩ := claim_onlyIf d h
  obtain ⟨-, -, minted, poolEq, poolData, -, only⟩ := claim_effect d h
  by_cases pool : k = d.pool.key
  · subst pool
    refine stays_pool h poolData (claim_poolStays d h) ?_
    change d.pool.after.cfg = d.pool.before.cfg ∧ d.pool.after.target = d.pool.before.target ∧
      d.pool.after.epoch = d.pool.before.epoch ∧ d.pool.after.epochMintCap = d.pool.before.epochMintCap ∧
      d.pool.before.totalMinted.toNat ≤ d.pool.after.totalMinted.toNat
    refine ⟨?_, ?_, ?_, ?_, by omega⟩ <;> rw [poolEq]
  by_cases chk : k = d.chk.key
  · subst chk
    exact stays_record chkRecord (by decide)
  have sizes := claim_token_sizes_before d h
  by_cases mint : k = d.mint.key
  · subst mint
    exact stays_size sizes.1 (by decide)
  by_cases dest : k = d.dest.key
  · subst dest
    exact stays_size sizes.2 (by decide)
  exact stays_rest only (by simp [pool, chk, mint, dest])

theorem applyRate_stays (d : ApplyRate) (program : d.pid ≠ systemProgId) (h : d.ok) (k : Pubkey) :
    Stays d.pid d.c d.committed k := by
  obtain ⟨new, -⟩ := applyRate_marks d h
  obtain ⟨-, -, -, -, -, paid, only⟩ := applyRate_rate d h
  obtain ⟨-, -, -, -, -, -, -, -, record, -⟩ := applyRate_onlyIf d h
  by_cases config : k = d.cfg.key
  · subst config
    exact stays_record record (by decide)
  by_cases mark : k = d.applied.key
  · subst mark
    exact stays_unused program new.1
  by_cases payer : k = d.payer.key
  · subst payer
    exact stays_paid paid (applyRate_payer d h)
  exact stays_rest only (by simp [config, mark, payer])

theorem addFirst_stays (d : AddFirst) (program : d.pid ≠ systemProgId) (h : d.ok) (k : Pubkey) :
    Stays d.pid d.c d.committed k := by
  obtain ⟨-, -, -, -, -, -, record, -⟩ := addFirst_onlyIf d h
  obtain ⟨new, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, paid, only⟩ := addFirst_effect d h
  by_cases config : k = d.cfg.key
  · subst config
    exact stays_record record (by decide)
  by_cases target : k = d.target.key
  · subst target
    exact stays_unused program new.1
  by_cases payer : k = d.payer.key
  · subst payer
    exact stays_paid paid (addFirst_payer d h)
  exact stays_rest only (by simp [config, target, payer])

theorem closeCheckpoint_stays (d : CloseCheckpoint) (h : d.ok) (k : Pubkey) : Stays d.pid d.c d.committed k := by
  obtain ⟨-, sum, paid, only⟩ := closeCheckpoint_effect d h
  obtain ⟨-, -, -, -, -, -, -, record, -⟩ := closeCheckpoint_onlyIf d h
  by_cases chk : k = d.chk.key
  · subst chk
    exact stays_record record (by decide)
  by_cases owner : k = d.owner.key
  · subst owner
    exact stays_gained h paid (show d.owner.old.lamports.toNat ≤ d.owner.new.lamports.toNat by omega)
  exact stays_rest only (by simp [chk, owner])

theorem closeApplied_stays (d : CloseApplied) (h : d.ok) (k : Pubkey) : Stays d.pid d.c d.committed k := by
  obtain ⟨-, sum, paid, only⟩ := closeApplied_effect d h
  obtain ⟨-, -, -, -, -, record, -⟩ := closeApplied_onlyIf d h
  by_cases applied : k = d.applied.key
  · subst applied
    exact stays_record record (by decide)
  by_cases payer : k = d.payer.key
  · subst payer
    exact stays_gained h paid (show d.payer.old.lamports.toNat ≤ d.payer.new.lamports.toNat by omega)
  exact stays_rest only (by simp [applied, payer])

theorem vetoRate_stays (d : VetoRate) (h : d.ok) (k : Pubkey) : Stays d.pid d.c d.committed k := by
  obtain ⟨-, -, -, ⟨-, record, -⟩, -⟩ := vetoRate_onlyIf d h
  obtain ⟨-, -, only⟩ := vetoRate_effect d h
  by_cases config : k = d.cfg.key
  · subst config
    exact stays_record record (by decide)
  exact stays_rest only (by simpa using config)

theorem addTarget_stays (d : AddTarget) (program : d.pid ≠ systemProgId) (h : d.ok) (k : Pubkey) :
    Stays d.pid d.c d.committed k := by
  obtain ⟨-, -, -, -, -, -, -, -, record, -⟩ := addTarget_onlyIf d h
  obtain ⟨new, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, paid, only⟩ := addTarget_effect d h
  by_cases config : k = d.cfg.key
  · subst config
    exact stays_record record (by decide)
  by_cases target : k = d.target.key
  · subst target
    exact stays_unused program new.1
  by_cases payer : k = d.payer.key
  · subst payer
    exact stays_paid paid (addTarget_payer d h)
  exact stays_rest only (by simp [config, target, payer])

theorem vetoWeight_stays (d : VetoWeight) (h : d.ok) (k : Pubkey) : Stays d.pid d.c d.committed k := by
  obtain ⟨-, -, -, ⟨-, record, -⟩, ⟨-, targetRecord, -⟩, -⟩ := vetoWeight_onlyIf d h
  obtain ⟨-, -, -, -, -, only⟩ := vetoWeight_effect d h
  by_cases config : k = d.cfg.key
  · subst config
    exact stays_record record (by decide)
  by_cases target : k = d.target.key
  · subst target
    exact stays_record targetRecord (by decide)
  exact stays_rest only (by simp [config, target])

theorem vetoAdd_stays (d : VetoAdd) (h : d.ok) (k : Pubkey) : Stays d.pid d.c d.committed k := by
  obtain ⟨-, -, -, ⟨-, record, -⟩, ⟨-, targetRecord, -⟩, -⟩ := vetoAdd_onlyIf d h
  obtain ⟨-, sum, paid, -, -, -, -, only⟩ := vetoAdd_effect d h
  by_cases config : k = d.cfg.key
  · subst config
    exact stays_record record (by decide)
  by_cases target : k = d.target.key
  · subst target
    exact stays_record targetRecord (by decide)
  by_cases payer : k = d.payer.key
  · subst payer
    exact stays_gained h paid (show d.payer.old.lamports.toNat ≤ d.payer.new.lamports.toNat by omega)
  exact stays_rest only (by simp [config, target, payer])

theorem applyWeight_stays (d : ApplyWeight) (program : d.pid ≠ systemProgId) (h : d.ok) (k : Pubkey) :
    Stays d.pid d.c d.committed k := by
  obtain ⟨new, -⟩ := applyWeight_marks d h
  obtain ⟨-, -, -, -, -, -, -, -, paid, only⟩ := applyWeight_weight d h
  obtain ⟨-, -, -, -, -, -, -, -, record, -, -, -, -, -, -, -, -, -, -, -, targetRecord, -⟩ := applyWeight_onlyIf d h
  by_cases config : k = d.cfg.key
  · subst config
    exact stays_record record (by decide)
  by_cases mark : k = d.applied.key
  · subst mark
    exact stays_unused program new.1
  by_cases payer : k = d.payer.key
  · subst payer
    exact stays_paid paid (applyWeight_payer d h)
  by_cases target : k = d.target.key
  · subst target
    exact stays_record targetRecord (by decide)
  exact stays_rest only (by simp [config, mark, payer, target])

theorem openCheckpoint_stays (d : OpenCheckpoint) (program : d.pid ≠ systemProgId) (h : d.ok) (k : Pubkey) :
    Stays d.pid d.c d.committed k := by
  obtain ⟨new, -, -, -, -, -, -, -, -, -, -, paid, only⟩ := openCheckpoint_effect d h
  by_cases chk : k = d.chk.key
  · subst chk
    exact stays_unused program new.1
  by_cases owner : k = d.owner.key
  · subst owner
    exact stays_paid paid (openCheckpoint_payer d h)
  exact stays_rest only (by simp [chk, owner])

end Percolator.Incentives
