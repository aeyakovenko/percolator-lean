import Percolator.Insurance.Proofs.InsuranceAll

/-! The two old promises over the records (`ShareLedgerGenesis`, `OwnerOnlyReceiptFrame`, Insurance/Audit/InsuranceCpi
at e5372d76) from `HistoryPromises` alone, in every chain that the program can be in. The old ones spoke of one step
from any chain that obeys their invariant, also one that the program can never be in. -/
set_option autoImplicit false
namespace DeriveHistory
open LeanSVM LeanSVM.Verify Percolator.InsuranceModule Percolator.Insurance.Audit

variable {dep : Deployment} {c c' : Chain}

open Classical in
/-- `liveReceiptSum`: the shares of those keys that are receipts of the pool. -/
noncomputable def liveSum (c : Chain) (pid pool : Pubkey) (keys : List Pubkey) : Nat :=
  (keys.map fun k => if IsReceipt c pid k ∧ (receiptAt c k).pool = pool then (receiptAt c k).shares.toNat else 0).sum

theorem sum_filter (P : Pubkey → Prop) [DecidablePred P] (f : Pubkey → Nat) (keys : List Pubkey) :
    (keys.map fun k => if P k then f k else 0).sum = ((keys.filter fun k => decide (P k)).map f).sum := by
  induction keys with
  | nil => rfl
  | cons k rest ih => by_cases h : P k <;> simp [h, ih]

open Classical in
/-- `ShareLedgerInv`, for every list of different keys and in every chain of every history. -/
theorem ledger (all : HistoryPromises) (reached : Reached dispatch dep c) (pool : Pubkey) (keys : List Pubkey)
    (isPool : IsPool c dep.progId pool) (distinct : keys.Nodup) :
    liveSum c dep.progId pool keys ≤ (poolAt c pool).totalShares.toNat := by
  have covered := (all.1 dep c pool (keys.filter fun k => decide (IsReceipt c dep.progId k ∧
    (receiptAt c k).pool = pool)) reached isPool (distinct.filter _)
    (fun k listed => by simpa using (List.mem_filter.mp listed).2)).1
  refine Nat.le_trans (Nat.le_of_eq (sum_filter (fun k => IsReceipt c dep.progId k ∧ (receiptAt c k).pool = pool)
    (fun k => (receiptAt c k).shares.toNat) keys)) ?_
  rcases covered with some_ | ⟨_, none_⟩
  · exact Nat.le_trans (Nat.le_add_right _ _) some_
  · exact Nat.le_trans (Nat.le_of_eq none_) (Nat.zero_le _)

/-- A new pool starts without receipts: the first half of `ShareLedgerGenesis`. -/
theorem genesis (all : InsurancePromises) (kind : PoolKind) (d : InitPoolCall kind) (ok : d.ok) :
    d.pool.after.totalShares = 0 := by
  obtain ⟨_, _, _, _, new⟩ := all.1.2.1 kind d ok
  rw [new]

/-- `OwnerOnlyReceiptFrame`: one call that the owner did not sign. -/
theorem owner_only (all : HistoryPromises) (reached : Reached dispatch dep c) {ms : List TxAccMeta} {sg : List Pubkey}
    {ix : ByteArray} {calls : List CpiCall} (step : EntryStep dep c (.ours ms sg ix calls) c') (k : Pubkey)
    (is : IsReceipt c dep.progId k) (other : (receiptAt c k).owner ∉ sg) :
    IsReceipt c' dep.progId k ∧ (c'.acctOrEmpty k).data = (c.acctOrEmpty k).data := by
  have := all.2.1 dep c c' [_] k reached (.entry step (.nil _)) is (fun _ _ _ _ listed => by
    cases List.mem_singleton.mp listed
    exact other)
  exact ⟨this.1, (congrArg ChainAcct.data this.2.1 :)⟩

#print axioms ledger
#print axioms genesis
#print axioms owner_only
end DeriveHistory
