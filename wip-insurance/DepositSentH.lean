import DepositPromH
set_option autoImplicit false
namespace Percolator.Insurance.New.DepositProof
open LeanSVM LeanSVM.Verify LeanSVM.Verify.Query LeanSVM.Verify.CallRecord LeanSVM.Verify.VerifiedHandler
open LeanSVM.Verify.DslMultiWrite LeanSVM.Verify.ConstructiveChainAuto LeanSVM.Verify.HandlerContract
open Percolator Percolator.InsuranceModule Percolator.InsuranceModule.Rec

variable (d : Deposit)

theorem asks : Deposit.AsksCoreForPayment := fun d ok => by
  obtain ⟨⟨⟨count, _, distinct, _⟩, _⟩, made⟩ := did d ok
  obtain ⟨one, single, is⟩ := made.called
  rw [data_eq] at is
  exact ⟨d.apart_of_distinct (i := InsuranceModule.Deposit.src) (j := InsuranceModule.Deposit.vault) count distinct
    (by decide), one, single, is⟩

/-- `a` with these words written into its data. -/
def withWords (a : ChainAcct) (words : Contract.Words) : ChainAcct :=
  { a with data := DslLifecycle.applyWordsBytes a.data words }

/-- What is written into the receipt. -/
def receiptFields : List Receipt.Put :=
  [.header, .shares (plan d).newShares, .pool d.pool.key, .owner d.owner.key, .lastDepositSlot d.c.slot,
    .startSlot d.c.slot, .minShares (if d.receipt.before.shares == 0 || d.receipt.before.minShares > (plan d).newShares
      then (plan d).newShares else d.receipt.before.minShares)]

/-- The two accounts of the program, after the call: only the written fields are new. -/
theorem records (ok : d.ok) :
    d.pool.new = withWords d.pool.old (Pool.set [.totalShares (plan d).newTotal]).words ∧
    d.receipt.new = withWords d.receipt.old (Receipt.set (receiptFields d)).words := by
  obtain ⟨may, made⟩ := did d ok
  obtain ⟨⟨count, _, distinct, _, ⟨live, _⟩, _, ⟨pool, _⟩, _⟩, _⟩ := may
  have different (i j : Fin 10) (other : i ≠ j) : d.key i ≠ d.key j := d.apart_of_distinct count distinct other
  have free (i : Fin 10) (apart : i ≠ 3 ∧ i ≠ 4 ∧ i ≠ 5 ∧ i ≠ 7) :
      d.key i ∉ [d.key 3, d.key 4, d.key 5, d.key 7] := by
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]
    exact ⟨different _ _ apart.1, different _ _ apart.2.1, different _ _ apart.2.2.1, different _ _ apart.2.2.2⟩
  have first := d.newData ok made.wrote (i := InsuranceModule.Deposit.pool) (List.mem_ofFn.mpr ⟨0, rfl⟩)
    (free 0 (by decide)) pool.1 Pool.readBytes
  have second := d.newData ok made.wrote (i := InsuranceModule.Deposit.receipt) (List.mem_ofFn.mpr ⟨1, rfl⟩)
    (free 1 (by decide)) live Receipt.readBytes
  rw [show afterWrites _ _ = _ from DslLifecycle.contract_words_apply_data ..] at first second
  exact ⟨first, second⟩

theorem pool_has_more : Deposit.PoolHasMore := fun d ok => by
  obtain ⟨⟨⟨_, _, _, _, _, _, ⟨pool, _⟩, _⟩, _, _, _, total, _⟩, _⟩ := did d ok
  have new := (records d ok).1
  have long : Pool.size.toNat ≤ d.pool.old.data.size := Nat.le_of_eq pool.2.2.1.symm
  have after : d.pool.after = { d.pool.before with totalShares := (plan d).newTotal } := by
    change Pool.readBytes d.pool.new.data = _
    rw [new]
    exact Pool.readBytes_set _ _ long
  refine ⟨?_, ?_, ⟨pool.1, ?_, ?_⟩, ?_⟩
  · rw [after]
  · rw [after]
    exact nat total
  · rw [new]
    rfl
  · rw [new]
    exact DslLifecycle.applyWordsBytes_size _ _
  · rw [new]
    exact ⟨pool.1, pool.2.1, (DslLifecycle.applyWordsBytes_size _ _).trans pool.2.2.1, Pool.set_marker _ _ long
      pool.2.2.2⟩

/-- Puts that start with the header leave the mark of a receipt. -/
theorem header_marker (data : ByteArray) (rest : List Receipt.Put) (long : Receipt.size.toNat ≤ data.size) :
    byteArrayReadU32 (DslLifecycle.applyWordsBytes data (Receipt.set (.header :: rest)).words) 0 = Receipt.marker := by
  change byteArrayReadU32 (DslLifecycle.applyWordsBytes data (Receipt.Put.writes .header (Receipt.set rest)).words) 0 = _
  rw [Receipt.writes_words, DslLifecycle.applyWordsBytes_append]
  exact Receipt.set_marker _ _ (by rw [DslLifecycle.applyWordsBytes_size]; exact long) (Receipt.header_marker _ long)

theorem marked {a : ChainAcct} {pid : Pubkey} {rest : List Receipt.Put} (size : a.data.size = Receipt.size.toNat)
    (live : a.lamports ≠ 0) (owned : a.owner = pid) :
    IsRecord (withWords a (Receipt.set (.header :: rest)).words) pid Receipt.size Receipt.marker :=
  ⟨live, owned, (DslLifecycle.applyWordsBytes_size _ _).trans size,
    header_marker _ _ (Nat.le_of_eq size.symm)⟩

theorem receipt_has_more : Deposit.ReceiptHasMore := fun d ok => by
  obtain ⟨⟨⟨_, _, _, _, ⟨live, owned, size⟩, _⟩, _, _, _, _, shares⟩, _⟩ := did d ok
  have new := (records d ok).2
  have long : Receipt.size.toNat ≤ d.receipt.old.data.size := Nat.le_of_eq size.symm
  have after : d.receipt.after = { d.receipt.before with
      pool := d.pool.key, owner := d.owner.key, shares := (plan d).newShares, lastDepositSlot := d.c.slot
      startSlot := d.c.slot, minShares := if d.receipt.before.shares = 0 then (plan d).newShares
        else min d.receipt.before.minShares (plan d).newShares } := by
    change Receipt.readBytes d.receipt.new.data = _
    rw [new, ← Proofs.DepositBooks.min_shares]
    exact Receipt.readBytes_set _ _ long
  refine ⟨?_, ?_, ⟨live, ?_, ?_⟩, ?_⟩
  · rw [after]
  · rw [after]
    exact nat shares
  · rw [new]
    rfl
  · rw [new]
    exact DslLifecycle.applyWordsBytes_size _ _
  · rw [new]
    exact marked size live owned

theorem only_rounding : Deposit.OnlyRoundingIsLost := fun d ok => by
  obtain ⟨⟨_, _, some_, _, total, _⟩, _⟩ := did d ok
  by_cases none : d.total = 0
  · have mint : d.minted = d.amount - 1000 := ite_eq_left none
    have sum : d.newTotal = d.cash + d.amount := ite_eq_left none
    have back : d.worth = d.minted := by
      unfold Deposit.worth
      rw [sum]
      exact Nat.mul_div_cancel _ (by omega)
    exact ⟨by omega, fun _ => by omega, fun other => absurd none other⟩
  · have mint : d.minted = d.amount * d.total / d.cash := ite_eq_right none
    have sum : d.newTotal = d.total + d.minted := ite_eq_right none
    have cash : 0 < d.cash := by
      refine Nat.pos_of_ne_zero fun e => ?_
      rw [mint, e, Nat.div_zero] at some_
      exact Nat.lt_irrefl 0 some_
    obtain ⟨le, loss, price⟩ := Proofs.DepositBooks.back_later cash some_ mint sum
    exact ⟨le, fun zero => absurd zero none, fun _ => ⟨price, loss⟩⟩
end Percolator.Insurance.New.DepositProof
