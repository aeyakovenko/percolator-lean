import Percolator.Incentives.Proofs.Addresses
import Percolator.Incentives.Proofs.AddFirstWorks
import Percolator.Incentives.Proofs.AddTargetWorks
import Percolator.Incentives.Proofs.ApplyRateWorks
import Percolator.Incentives.Proofs.ApplyWeightWorks
import Percolator.Incentives.Proofs.CloseAppliedWorks
import Percolator.Incentives.Proofs.CloseCheckpointWorks
import Percolator.Incentives.Proofs.Init
import Percolator.Incentives.Proofs.OpenCheckpointWorks
import Percolator.Incentives.Proofs.OpenPoolWorks
import Percolator.Incentives.Proofs.SubmitWorks
import Percolator.Incentives.Proofs.VetoAddEffect
import Percolator.Incentives.Proofs.VetoRateWorks
import Percolator.Incentives.Proofs.VetoWeightEffect

/-!
# Percolator.Incentives.Proofs.AddressesOps

No op moves a record of the program or changes the fields that name it, and each makes its records at their addresses.
-/
set_option autoImplicit false

namespace Percolator.Incentives

open LeanSVM LeanSVM.Verify

section
variable {entry : Ptr → SolanaM Unit} {op : UInt8} {n : Nat} {d : Attempt entry op n} {i : Fin n} {R : Type}
  {read : ByteArray → R}

/-- A record whose data alone changes holds the new data right after the instruction. -/
theorem now_data (h : d.ok) (only : (d.account i read).OnlyDataChanges) :
    d.committed.acctOrEmpty (d.account i read).key = (d.account i read).new := by
  refine (d.after_survivor h fun empty => only.1 ?_).symm
  have new : (d.account i read).new.lamports = (d.account i read).old.lamports := by
    exact congrArg (·.lamports) only.2.1
  exact new.symm.trans empty

theorem fine_data (h : d.ok) (kind : Addressed)
    (record : IsRecord (d.account i read).old d.pid kind.size kind.tag)
    (only : (d.account i read).OnlyDataChanges)
    (names : kind.seeds (d.account i read).new.data = kind.seeds (d.account i read).old.data) :
    Fine d.pid d.c d.committed (d.account i read).key := by
  have now := now_data h only
  refine fine_kept kind record ?_ ?_
  · rw [now, only.2.2]
    exact record.2.2.1
  · rw [now]
    exact names

/-- A config, which no record with an address is as large as. -/
theorem fine_config {tag : UInt32} (h : d.ok)
    (record : IsRecord (d.account i read).old d.pid IncentiveConfig.size tag)
    (only : (d.account i read).OnlyDataChanges) : Fine d.pid d.c d.committed (d.account i read).key := by
  refine fine_size (n := 208) ?_ (fun kind => by cases kind <;> decide)
  rw [now_data h only, only.2.2]
  exact record.2.2.1

theorem fine_created (h : d.ok) (kind : Addressed) {rent : RentSysvar}
    (new : New rent d.pid kind.size (d.account i read)) (survives : (d.account i read).Survives)
    (canonical : AtCanonical (kind.seeds (d.account i read).new.data) d.pid (d.account i read).key) :
    Fine d.pid d.c d.committed (d.account i read).key := by
  have now : d.committed.acctOrEmpty (d.account i read).key = (d.account i read).new :=
    (d.after_survivor h survives).symm
  refine fine_new kind new.2.2.1 ?_
  rw [now]
  exact canonical

theorem fine_paid {amount : Nat} (paid : Paid (d.account i read) amount) :
    Fine d.pid d.c d.committed (d.account i read).key := fine_lamports paid.2

/-- An account that only gains or loses lamports and keeps some. -/
theorem fine_refunded (h : d.ok)
    (only : (d.account i read).new =
      { (d.account i read).old with lamports := (d.account i read).new.lamports })
    (kept : (d.account i read).new.lamports ≠ 0) : Fine d.pid d.c d.committed (d.account i read).key := by
  have now : d.committed.acctOrEmpty (d.account i read).key = (d.account i read).new :=
    (d.after_survivor h kept).symm
  exact fine_lamports (now.trans only)

theorem fine_closed (program : d.pid ≠ systemProgId) (closed : (d.account i read).Closed) :
    Fine d.pid d.c d.committed (d.account i read).key :=
  fine_other fun own => program (own.symm.trans closed.2.2)

theorem fine_rest {keys : List Pubkey} (only : d.OnlyChanges keys) {k : Pubkey} (out : k ∉ keys) :
    Fine d.pid d.c d.committed k := fine_same (only k out)

end

/-! ### The fourteen ops -/

theorem init_fine (d : Init) (h : d.ok) (k : Pubkey) : Fine d.pid d.c d.committed k := by
  obtain ⟨data, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, only⟩ := init_effect d h
  by_cases cfg : k = d.cfg.key
  · subst cfg
    obtain ⟨-, -, -, -, -, record, -⟩ := init_onlyIf d h
    exact fine_config h record data
  · exact fine_rest only (by simpa using cfg)

theorem openPool_fine (d : OpenPool) (h : d.ok) (k : Pubkey) : Fine d.pid d.c d.committed k := by
  have allowed := openPool_onlyIf d h
  obtain ⟨new, survives, -, -, target, epoch, -, -, -, paid, only⟩ := openPool_effect d h
  obtain ⟨-, -, -, -, -, -, data, -, targetData, -⟩ := openPool_both d h
  have names := openPool_target_names d h
  have record : IsRecord d.cfg.old d.pid IncentiveConfig.size CONFIG := by
    obtain ⟨-, -, -, -, -, -, -, -, -, record, -⟩ := allowed
    exact record
  have targetRecord : IsRecord d.target.old d.pid IncentiveTarget.size TARGET := by
    obtain ⟨-, -, -, -, -, -, -, -, -, -, record, -⟩ := allowed
    exact record
  by_cases config : k = d.cfg.key
  · subst config
    exact fine_config h record data
  by_cases ofTarget : k = d.target.key
  · subst ofTarget
    refine fine_data h .target targetRecord targetData ?_
    change u32ToLeBytes seedTarget ++ pubkeyToBytes d.target.after.cfg ++ pubkeyToBytes d.target.after.targetKey =
      u32ToLeBytes seedTarget ++ pubkeyToBytes d.target.before.cfg ++ pubkeyToBytes d.target.before.targetKey
    rw [names.1, names.2.1]
  by_cases pool : k = d.pool.key
  · subst pool
    refine fine_created h .pool new survives ?_
    obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, canonical, -⟩ := allowed
    change AtCanonical (u32ToLeBytes seedPool ++ pubkeyToBytes d.pool.after.target ++
      u64ToLeBytes d.pool.after.epoch) d.pid d.pool.key
    rw [target, epoch]
    exact canonical
  by_cases payer : k = d.payer.key
  · subst payer
    exact fine_paid paid
  exact fine_rest only (by simp [config, ofTarget, pool, payer])

theorem submit_fine (d : Submit) (h : d.ok) (k : Pubkey) : Fine d.pid d.c d.committed k := by
  obtain ⟨-, -, -, -, -, -, ⟨-, poolRecord, -⟩, ready, -⟩ := submit_onlyIf d h
  obtain ⟨-, poolEq, poolData, -, cfg, -, receipt, -, -, -, -, -, chkData, only⟩ := submit_scores d h
  by_cases pool : k = d.pool.key
  · subst pool
    refine fine_data h .pool poolRecord poolData ?_
    have t : d.pool.after.target = d.pool.before.target := by rw [poolEq]
    have e : d.pool.after.epoch = d.pool.before.epoch := by rw [poolEq]
    change u32ToLeBytes seedPool ++ pubkeyToBytes d.pool.after.target ++ u64ToLeBytes d.pool.after.epoch =
      u32ToLeBytes seedPool ++ pubkeyToBytes d.pool.before.target ++ u64ToLeBytes d.pool.before.epoch
    rw [t, e]
  by_cases chk : k = d.chk.key
  · subst chk
    obtain ⟨record, wasCfg, -, wasReceipt, -⟩ := ready
    refine fine_data h .checkpoint record chkData ?_
    change u32ToLeBytes seedCheckpoint ++ pubkeyToBytes d.chk.after.cfg ++ pubkeyToBytes d.chk.after.receiptKey =
      u32ToLeBytes seedCheckpoint ++ pubkeyToBytes d.chk.before.cfg ++ pubkeyToBytes d.chk.before.receiptKey
    rw [cfg, receipt, wasCfg, wasReceipt]
  exact fine_rest only (by simp [pool, chk])

/-- A claim leaves the mint and the destination of their sizes. -/
theorem claim_token_sizes (d : Claim) (h : d.ok) :
    (d.committed.acctOrEmpty d.mint.key).data.size = 82 ∧
      (d.committed.acctOrEmpty d.dest.key).data.size = 165 := by
  have ours := (claim_both d h).1
  obtain ⟨c₁, mem, inv, mem', wrote, presents, accepted, answered⟩ := claim_took d h
  obtain ⟨nodup, mint, dest⟩ := claim_untouched d ours wrote
  rw [d.policy.token_call presents.program (mintOp presents)] at accepted
  have took := SplMintTo.minted_of_answered presents nodup accepted answered
  exact ⟨took.mintBytes.2.1.trans took.mintAccount.2, took.destinationBytes.2.1.trans took.destination.2.1⟩

/-- The mint and the destination of a claim had their sizes before it. -/
theorem claim_token_sizes_before (d : Claim) (h : d.ok) :
    d.mint.old.data.size = 82 ∧ d.dest.old.data.size = 165 := by
  have ours := (claim_both d h).1
  obtain ⟨c₁, mem, inv, mem', wrote, presents, accepted, answered⟩ := claim_took d h
  obtain ⟨nodup, mint, dest⟩ := claim_untouched d ours wrote
  rw [d.policy.token_call presents.program (mintOp presents)] at accepted
  have took := SplMintTo.minted_of_answered presents nodup accepted answered
  have m : (c₁.acctOrEmpty d.mint.key).data.size = 82 := took.mintAccount.2
  have t : (c₁.acctOrEmpty d.dest.key).data.size = 165 := took.destination.2.1
  rw [mint] at m
  rw [dest] at t
  exact ⟨m, t⟩

theorem claim_fine (d : Claim) (h : d.ok) (k : Pubkey) : Fine d.pid d.c d.committed k := by
  obtain ⟨⟨-, -, -, -, -, -, -, -, -, -, -, -, poolRecord, chkRecord, -, -, -, -, -, -, -, -⟩,
      -, -, -, -, -⟩ := claim_onlyIf d h
  obtain ⟨chkEq, chkData, -, poolEq, poolData, -, only⟩ := claim_effect d h
  by_cases pool : k = d.pool.key
  · subst pool
    refine fine_data h .pool poolRecord poolData ?_
    have t : d.pool.after.target = d.pool.before.target := by rw [poolEq]
    have e : d.pool.after.epoch = d.pool.before.epoch := by rw [poolEq]
    change u32ToLeBytes seedPool ++ pubkeyToBytes d.pool.after.target ++ u64ToLeBytes d.pool.after.epoch =
      u32ToLeBytes seedPool ++ pubkeyToBytes d.pool.before.target ++ u64ToLeBytes d.pool.before.epoch
    rw [t, e]
  by_cases chk : k = d.chk.key
  · subst chk
    refine fine_data h .checkpoint chkRecord chkData ?_
    have c : d.chk.after.cfg = d.chk.before.cfg := by rw [chkEq]
    have r : d.chk.after.receiptKey = d.chk.before.receiptKey := by rw [chkEq]
    change u32ToLeBytes seedCheckpoint ++ pubkeyToBytes d.chk.after.cfg ++ pubkeyToBytes d.chk.after.receiptKey =
      u32ToLeBytes seedCheckpoint ++ pubkeyToBytes d.chk.before.cfg ++ pubkeyToBytes d.chk.before.receiptKey
    rw [c, r]
  by_cases mint : k = d.mint.key
  · subst mint
    exact fine_size (claim_token_sizes d h).1 (fun kind => by cases kind <;> decide)
  by_cases dest : k = d.dest.key
  · subst dest
    exact fine_size (claim_token_sizes d h).2 (fun kind => by cases kind <;> decide)
  exact fine_rest only (by simp [pool, chk, mint, dest])

theorem applyRate_fine (d : ApplyRate) (h : d.ok) (k : Pubkey) : Fine d.pid d.c d.committed k := by
  have allowed := applyRate_onlyIf d h
  obtain ⟨new, survives, -, cfg, proposal, -, -, -⟩ := applyRate_marks d h
  obtain ⟨-, -, -, -, data, paid, only⟩ := applyRate_rate d h
  obtain ⟨-, -, -, -, -, -, -, -, record, -, canonical, -⟩ := allowed
  by_cases config : k = d.cfg.key
  · subst config
    exact fine_config h record data
  by_cases mark : k = d.applied.key
  · subst mark
    refine fine_created h .marker new survives ?_
    change AtCanonical (u32ToLeBytes seedMarker ++ pubkeyToBytes d.applied.after.cfg ++
      pubkeyToBytes d.applied.after.proposalKey) d.pid d.applied.key
    rw [cfg, proposal]
    exact canonical
  by_cases payer : k = d.payer.key
  · subst payer
    exact fine_paid paid
  exact fine_rest only (by simp [config, mark, payer])

theorem addFirst_fine (d : AddFirst) (h : d.ok) (k : Pubkey) : Fine d.pid d.c d.committed k := by
  obtain ⟨-, -, -, -, -, -, record, -, -, -, -, canonical, -⟩ := addFirst_onlyIf d h
  obtain ⟨new, survives, -, cfg, -, rewarded, -, -, -, -, -, -, -, -, -, -, -, data, paid, only⟩ :=
    addFirst_effect d h
  by_cases config : k = d.cfg.key
  · subst config
    exact fine_config h record data
  by_cases target : k = d.target.key
  · subst target
    refine fine_created h .target new survives ?_
    change AtCanonical (u32ToLeBytes seedTarget ++ pubkeyToBytes d.target.after.cfg ++
      pubkeyToBytes d.target.after.targetKey) d.pid d.target.key
    rw [cfg, rewarded]
    exact canonical
  by_cases payer : k = d.payer.key
  · subst payer
    exact fine_paid paid
  exact fine_rest only (by simp [config, target, payer])

theorem closeCheckpoint_fine (d : CloseCheckpoint) (program : d.pid ≠ systemProgId) (h : d.ok) (k : Pubkey) :
    Fine d.pid d.c d.committed k := by
  obtain ⟨closed, sum, paid, only⟩ := closeCheckpoint_effect d h
  obtain ⟨-, -, -, -, -, -, -, record, -⟩ := closeCheckpoint_onlyIf d h
  by_cases chk : k = d.chk.key
  · subst chk
    exact fine_closed program closed
  by_cases owner : k = d.owner.key
  · subst owner
    refine fine_refunded h paid fun zero => record.1 (UInt64.toNat_inj.mp ?_)
    have z : d.owner.new.lamports.toNat = 0 := by rw [zero]; rfl
    show d.chk.old.lamports.toNat = 0
    omega
  exact fine_rest only (by simp [chk, owner])

theorem closeApplied_fine (d : CloseApplied) (program : d.pid ≠ systemProgId) (h : d.ok) (k : Pubkey) :
    Fine d.pid d.c d.committed k := by
  obtain ⟨closed, sum, paid, only⟩ := closeApplied_effect d h
  obtain ⟨-, -, -, -, -, record, -⟩ := closeApplied_onlyIf d h
  by_cases applied : k = d.applied.key
  · subst applied
    exact fine_closed program closed
  by_cases payer : k = d.payer.key
  · subst payer
    refine fine_refunded h paid fun zero => record.1 (UInt64.toNat_inj.mp ?_)
    have z : d.payer.new.lamports.toNat = 0 := by rw [zero]; rfl
    show d.applied.old.lamports.toNat = 0
    omega
  exact fine_rest only (by simp [applied, payer])

theorem vetoRate_fine (d : VetoRate) (h : d.ok) (k : Pubkey) : Fine d.pid d.c d.committed k := by
  obtain ⟨-, -, -, ⟨-, record, -⟩, -⟩ := vetoRate_onlyIf d h
  obtain ⟨-, data, only⟩ := vetoRate_effect d h
  by_cases config : k = d.cfg.key
  · subst config
    exact fine_config h record data
  exact fine_rest only (by simpa using config)

theorem addTarget_fine (d : AddTarget) (h : d.ok) (k : Pubkey) : Fine d.pid d.c d.committed k := by
  obtain ⟨-, -, -, -, -, -, -, -, record, -, -, -, canonical, -⟩ := addTarget_onlyIf d h
  obtain ⟨new, survives, -, cfg, rewarded, -, -, -, -, -, -, -, -, -, -, data, paid, only⟩ := addTarget_effect d h
  by_cases config : k = d.cfg.key
  · subst config
    exact fine_config h record data
  by_cases target : k = d.target.key
  · subst target
    refine fine_created h .target new survives ?_
    change AtCanonical (u32ToLeBytes seedTarget ++ pubkeyToBytes d.target.after.cfg ++
      pubkeyToBytes d.target.after.targetKey) d.pid d.target.key
    rw [cfg, rewarded]
    exact canonical
  by_cases payer : k = d.payer.key
  · subst payer
    exact fine_paid paid
  exact fine_rest only (by simp [config, target, payer])

theorem vetoWeight_fine (d : VetoWeight) (h : d.ok) (k : Pubkey) : Fine d.pid d.c d.committed k := by
  obtain ⟨-, -, -, ⟨-, record, -⟩, ⟨-, targetRecord, -⟩, -⟩ := vetoWeight_onlyIf d h
  obtain ⟨targetEq, -, -, data, targetData, only⟩ := vetoWeight_effect d h
  by_cases config : k = d.cfg.key
  · subst config
    exact fine_config h record data
  by_cases target : k = d.target.key
  · subst target
    refine fine_data h .target targetRecord targetData ?_
    have c : d.target.after.cfg = d.target.before.cfg := by rw [targetEq]
    have r : d.target.after.targetKey = d.target.before.targetKey := by rw [targetEq]
    change u32ToLeBytes seedTarget ++ pubkeyToBytes d.target.after.cfg ++ pubkeyToBytes d.target.after.targetKey =
      u32ToLeBytes seedTarget ++ pubkeyToBytes d.target.before.cfg ++ pubkeyToBytes d.target.before.targetKey
    rw [c, r]
  exact fine_rest only (by simp [config, target])

theorem vetoAdd_fine (d : VetoAdd) (program : d.pid ≠ systemProgId) (h : d.ok) (k : Pubkey) :
    Fine d.pid d.c d.committed k := by
  obtain ⟨-, -, -, ⟨-, record, -⟩, ⟨-, targetRecord, -⟩, -⟩ := vetoAdd_onlyIf d h
  obtain ⟨closed, sum, paid, -, -, -, data, only⟩ := vetoAdd_effect d h
  by_cases config : k = d.cfg.key
  · subst config
    exact fine_config h record data
  by_cases target : k = d.target.key
  · subst target
    exact fine_closed program closed
  by_cases payer : k = d.payer.key
  · subst payer
    refine fine_refunded h paid fun zero => targetRecord.1 (UInt64.toNat_inj.mp ?_)
    have z : d.payer.new.lamports.toNat = 0 := by rw [zero]; rfl
    show d.target.old.lamports.toNat = 0
    omega
  exact fine_rest only (by simp [config, target, payer])

theorem applyWeight_fine (d : ApplyWeight) (h : d.ok) (k : Pubkey) : Fine d.pid d.c d.committed k := by
  have allowed := applyWeight_onlyIf d h
  obtain ⟨new, survives, -, cfg, proposal, -, -, -⟩ := applyWeight_marks d h
  obtain ⟨-, -, -, targetEq, -, -, data, targetData, paid, only⟩ := applyWeight_weight d h
  obtain ⟨-, -, -, -, -, -, -, -, record, -, canonical, -, -, -, -, -, -, -, -, -, targetRecord, -⟩ := allowed
  by_cases config : k = d.cfg.key
  · subst config
    exact fine_config h record data
  by_cases mark : k = d.applied.key
  · subst mark
    refine fine_created h .marker new survives ?_
    change AtCanonical (u32ToLeBytes seedMarker ++ pubkeyToBytes d.applied.after.cfg ++
      pubkeyToBytes d.applied.after.proposalKey) d.pid d.applied.key
    rw [cfg, proposal]
    exact canonical
  by_cases payer : k = d.payer.key
  · subst payer
    exact fine_paid paid
  by_cases target : k = d.target.key
  · subst target
    refine fine_data h .target targetRecord targetData ?_
    have c : d.target.after.cfg = d.target.before.cfg := by rw [targetEq]
    have r : d.target.after.targetKey = d.target.before.targetKey := by rw [targetEq]
    change u32ToLeBytes seedTarget ++ pubkeyToBytes d.target.after.cfg ++ pubkeyToBytes d.target.after.targetKey =
      u32ToLeBytes seedTarget ++ pubkeyToBytes d.target.before.cfg ++ pubkeyToBytes d.target.before.targetKey
    rw [c, r]
  exact fine_rest only (by simp [config, mark, payer, target])

theorem openCheckpoint_fine (d : OpenCheckpoint) (h : d.ok) (k : Pubkey) : Fine d.pid d.c d.committed k := by
  obtain ⟨-, -, -, -, -, -, -, -, canonical, -⟩ := openCheckpoint_onlyIf d h
  obtain ⟨new, survives, -, cfg, -, receipt, -, -, -, -, -, paid, only⟩ := openCheckpoint_effect d h
  by_cases chk : k = d.chk.key
  · subst chk
    refine fine_created h .checkpoint new survives ?_
    change AtCanonical (u32ToLeBytes seedCheckpoint ++ pubkeyToBytes d.chk.after.cfg ++
      pubkeyToBytes d.chk.after.receiptKey) d.pid d.chk.key
    rw [cfg, receipt]
    exact canonical
  by_cases owner : k = d.owner.key
  · subst owner
    exact fine_paid paid
  exact fine_rest only (by simp [chk, owner])

end Percolator.Incentives
