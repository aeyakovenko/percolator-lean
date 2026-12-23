import OldCall
import LeanSVM.Verify.HandlerMeets
import Percolator.Insurance.Proofs.Records
import OldCancel
set_option autoImplicit false
/-! The seven old promises of `Cancel`, from the new ones only. The called program obeys the Solana rules. -/
namespace Percolator.Insurance.Derive.DeriveCancel
open LeanSVM LeanSVM.Verify LeanSVM.Verify.ConstructiveChainAuto Percolator Percolator.InsuranceModule
open Percolator.Insurance.Audit
open Percolator.Insurance.Audit (insCpiOkL runInsCpiL InsReceiptView)

abbrev Old := Percolator.Insurance.Old.Cancel
theorem view_eq {a b : InsReceiptView} (h1 : a.magic = b.magic) (h2 : a.shares = b.shares) (h3 : a.pool = b.pool)
    (h4 : a.owner = b.owner) (h5 : a.depositSlot = b.depositSlot) (h6 : a.pending = b.pending)
    (h7 : a.unlock = b.unlock) (h8 : a.startSlot = b.startSlot) (h9 : a.requestSlot = b.requestSlot)
    (h10 : a.exitCap = b.exitCap) (h11 : a.minShares = b.minShares) : a = b := by
  cases a
  cases b
  simp_all

/-- `ok_iff` in the words of the old promise. -/
theorem done_iff (d : Old) (policy : CpiPolicyNested d.pid d.cpi) (unlinked : PinnedUnlinked d.linked) :
    (asCall 2 (ms := d.metas) d.bounds (Nat.le_refl 2) d.isCancel policy unlinked).ok ↔ d.ok :=
  ok_iff (ms := d.metas) d.bounds (Nat.le_refl 2) d.isCancel policy unlinked

variable (new : Percolator.Insurance.Audit.Cancel.Promises) (d : Old) (policy : CpiPolicyNested d.pid d.cpi) (unlinked : PinnedUnlinked d.linked)

abbrev call : Percolator.Insurance.Audit.Cancel := asCall 2 (ms := d.metas) d.bounds (Nat.le_refl 2) d.isCancel policy unlinked

include new
theorem nothing_left_out (c pid ms sg ix cpi linked) (bounds : AgaveTxBounds c ms sg ix) (long : 0 < ix.size)
    (op : byteArrayRead ix 0 = 5) (policy : CpiPolicyNested pid cpi) (unlinked : PinnedUnlinked linked)
    (ok : insCpiOkL c pid ms sg ix cpi linked = true) : ms.length = 2 :=
  new.1.1 _ ((ok_iff (n := 0) bounds (Nat.zero_le _) ⟨long, op⟩ policy unlinked).mpr ok)

theorem allowed (ok : d.ok) : (call d policy unlinked).Allowed :=
  (new.1.2 _).mp ((done_iff d policy unlinked).mpr ok)

theorem only_the_owner (ok : d.ok) (policy : CpiPolicyNested d.pid d.cpi) (unlinked : PinnedUnlinked d.linked) :
    d.owner.key ∈ d.sg ∧ Percolator.Insurance.Audit.RecBound d.c d.pid d.receipt.key (d.receiptAt d.c).pool d.owner.key := by
  obtain ⟨_, _, ⟨_, owned, size, tag⟩, _, named, signed, _⟩ := allowed new d policy unlinked ok
  exact ⟨signed, owned, size, tag, rfl, named⟩

/-- The receipt after the call, on the old chain. -/
theorem receipt_now (ok : d.ok) :
    d.after.acctOrEmpty d.receipt.key = (call d policy unlinked).receipt.new := by
  have done := (done_iff d policy unlinked).mpr ok
  obtain ⟨_, _, ⟨live, _⟩, _⟩ := new.2.2.1 _ done
  have same := (call d policy unlinked).after_survivor done live
  have was := (old_after (n := 2) (ms := d.metas) d.bounds (Nat.le_refl 2) d.isCancel policy unlinked done d.receipt.key).2
  change (call d policy unlinked).after.acctOrEmpty d.receipt.key = _ at same
  have live' : ((call d policy unlinked).committed.acctOrEmpty d.receipt.key).lamports ≠ 0 := same ▸ live
  have get := was live'
  change d.after.accts d.receipt.key = _ at get
  change _ = (call d policy unlinked).after.acctOrEmpty d.receipt.key
  rw [same]
  conv => lhs; unfold Chain.acctOrEmpty
  rw [get]
  rfl

theorem request_is_gone (ok : d.ok) (policy : CpiPolicyNested d.pid d.cpi) (unlinked : PinnedUnlinked d.linked) :
    (d.receiptAt d.c).pending ≠ 0 ∧ d.receiptAt d.after = { d.receiptAt d.c with
      pending := 0, requestSlot := 0, unlock := 0, exitCap := 0, startSlot := d.c.slot } := by
  have done := (done_iff d policy unlinked).mpr ok
  have asked := (allowed new d policy unlinked ok).2.2.2.2.2.2
  have gone := new.2.1 _ done
  have stays := (new.2.2.1 _ done).2.2.1.2.2.2
  have was := (allowed new d policy unlinked ok).2.2.1.2.2.2
  refine ⟨asked, ?_⟩
  unfold Percolator.Insurance.Old.Cancel.receiptAt
  rw [receipt_now new d policy unlinked ok]
  have field {β : Type} (f : Rec.Receipt → β) := congrArg f gone
  have marker : (InsReceiptView.readBytes (call d policy unlinked).receipt.new.data).magic =
      (InsReceiptView.readBytes (call d policy unlinked).receipt.old.data).magic := stays.trans was.symm
  exact view_eq marker (field (·.shares)) (field (·.pool)) (field (·.owner)) (field (·.lastDepositSlot))
    (field (·.pendingWithdrawShares)) (field (·.withdrawUnlockSlot)) (field (·.startSlot))
    (field (·.withdrawRequestSlot)) (field (·.exitCapPayout)) (field (·.minShares))

theorem receipt_stays (ok : d.ok) (policy : CpiPolicyNested d.pid d.cpi) (unlinked : PinnedUnlinked d.linked) :
    let old := d.c.acctOrEmpty d.receipt.key
    let new := d.after.acctOrEmpty d.receipt.key
    new = { old with data := new.data } ∧ new.data.size = old.data.size ∧ old.lamports ≠ 0 := by
  have done := (done_iff d policy unlinked).mpr ok
  obtain ⟨_, ⟨live, same, size⟩, _⟩ := new.2.2.1 _ done
  dsimp only
  rw [receipt_now new d policy unlinked ok]
  exact ⟨same, size, live⟩

theorem owner_can_always_cancel (policy : CpiPolicyNested d.pid d.cpi) (unlinked : PinnedUnlinked d.linked)
    (writable : metaIsWritable d.metas d.receipt.key = true) (signed : d.owner.key ∈ d.sg)
    (apart : d.receipt.key ≠ d.owner.key)
    (bound : Percolator.Insurance.Audit.RecBound d.c d.pid d.receipt.key (d.receiptAt d.c).pool d.owner.key)
    (live : (d.c.acctOrEmpty d.receipt.key).lamports ≠ 0) (asked : (d.receiptAt d.c).pending ≠ 0) : d.ok := by
  obtain ⟨owned, size, tag, _, named⟩ := bound
  refine (done_iff d policy unlinked).mp ((new.1.2 _).mpr
    ⟨rfl, ?_, ⟨live, owned, size, tag⟩, writable, named, signed, asked⟩)
  change [d.receipt.key, d.owner.key].Nodup
  simpa using apart

/-- On every other address with lamports before the call. -/
theorem nothing_else_changes (k : Pubkey) (ok : d.ok) (other : k ≠ d.receipt.key)
    (policy : CpiPolicyNested d.pid d.cpi) (unlinked : PinnedUnlinked d.linked) :
    d.after.accts k = d.c.accts k ∨ (d.c.acctOrEmpty k).lamports = 0 ∧ d.after.acctOrEmpty k = d.c.acctOrEmpty k ∨
      (d.c.acctOrEmpty k).lamports = 0 ∧ d.after.accts k = none := by
  have done := (done_iff d policy unlinked).mpr ok
  have only : (call d policy unlinked).committed.acctOrEmpty k = d.c.acctOrEmpty k :=
    (new.2.2.1 _ done).1 k fun listed => other (List.mem_singleton.mp listed)
  obtain ⟨from_, to⟩ := old_after (n := 2) (ms := d.metas) d.bounds (Nat.le_refl 2) d.isCancel policy unlinked done k
  by_cases live : (d.c.acctOrEmpty k).lamports = 0
  · cases get : d.after.accts k with
    | none => exact .inr (.inr ⟨live, rfl⟩)
    | some a =>
      refine .inr (.inl ⟨live, ?_⟩)
      have was := (from_ a get).1
      refine Eq.trans ?_ only
      unfold Chain.acctOrEmpty
      rw [get, was]
  · have now := to (fun none => live ((congrArg ChainAcct.lamports only).symm.trans none))
    replace now := now.trans (congrArg some only)
    refine .inl (now.trans ?_)
    cases get : d.c.accts k with
    | none => simp [Chain.acctOrEmpty, get] at live
    | some a => simp [Chain.acctOrEmpty, get]
end Percolator.Insurance.Derive.DeriveCancel
