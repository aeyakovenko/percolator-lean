import Percolator.Insurance.Proofs.RecordRun
import Percolator.Insurance.Proofs.CancelRun

/-!
# Percolator.Insurance.Proofs.CancelPromises

Op 5 `CancelWithdraw`: each promise of `Audit/InsuranceCancel.lean`, on the deployed dispatcher.
-/
set_option autoImplicit false

namespace Percolator.Insurance.Proofs.CancelPromises

open LeanSVM LeanSVM.Input LeanSVM.Verify LeanSVM.Verify.VerifiedHandler LeanSVM.Verify.HandlerContract
open LeanSVM.Verify.ConstructiveChainAuto
open Percolator Percolator.InsuranceModule Percolator.Insurance.Audit
open CancelRun RecordRun

variable {c : Chain} {ms : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray} {pid : Pubkey}
  {cpi : VerifyCpiHandler} {linked : List (List UInt8)}

/-- What a successful cancellation saw, and the accounts after the transaction. -/
theorem done (bounds : AgaveTxBounds c ms sg ix) (long : 0 < ix.size) (op : byteArrayRead ix 0 = 5)
    (ok : insCpiOkL c pid ms sg ix cpi linked = true) :
    ms.length = 2 ∧ ∃ x : Query.Inputs (Fin 2), Saw x c ms sg ix pid ∧ (∀ p ∈ cancel.specs, p.2.Sat x p.1) ∧
      byteArrayReadPubkey (x.acct 0).data InsRecOff.owner.toNat = x.key 1 ∧
      byteArrayReadU64 (x.acct 0).data InsRecOff.pendingWithdrawShares.toNat ≠ 0 ∧
      ∀ k a, c.accts k = some a → a.lamports ≠ 0 → (runInsCpiL c pid ms sg ix cpi linked).accts k =
        some (if k = x.key 0 then { a with data := afterWrites a (cancelWords c.slot) } else a) := by
  obtain ⟨c', ran, kept⟩ := ran_of_ok bounds long (entry := cancelEntry) (by
    rw [op]
    rfl) ok
  obtain ⟨two, x, saw, sat, owner, asked, wrote⟩ := did bounds ran
  exact ⟨two, x, saw, sat, owner, asked, after_one wrote kept⟩

/-! ### The promises -/

theorem nothing_left_out : Cancel.NothingLeftOut :=
  fun _ _ _ _ _ _ _ bounds long op ok => (done bounds long op ok).1

/-- The five writes, seen as fields of the receipt. -/
theorem read_after (a : ChainAcct) (size : a.data.size = 136) (slot : UInt64) :
    InsReceiptView.readBytes (afterWrites a (cancelWords slot)) = { InsReceiptView.readBytes a.data with
      pending := 0, requestSlot := 0, unlock := 0, exitCap := 0, startSlot := slot } ∧
    (afterWrites a (cancelWords slot)).size = a.data.size := by
  constructor
  · simp (disch := first | omega | (simp [patch_size, size])) [InsReceiptView.readBytes, afterWrites,
      Contract.words, Contract.apply,
      InsRecOff.pendingWithdrawShares, InsRecOff.withdrawRequestSlot, InsRecOff.withdrawUnlockSlot,
      InsRecOff.exitCapPayout, InsRecOff.startSlot, InsReceiptView.magicOff, InsReceiptView.sharesOff,
      InsReceiptView.poolOff, InsReceiptView.ownerOff, InsReceiptView.depositSlotOff, InsReceiptView.pendingOff,
      InsReceiptView.unlockOff, InsReceiptView.startSlotOff, InsReceiptView.requestSlotOff,
      InsReceiptView.exitCapOff, InsReceiptView.minSharesOff, patch_pk_disjoint, patch_u32_disjoint,
      HandlerCpiWriteback.byteArrayReadU64_patch_disjoint, Contract.byteArrayReadU64_patch_u64]
  · simp [afterWrites, Contract.words, Contract.apply, patch_size]

/-- The two accounts are the named ones. -/
theorem keys {d : Cancel} {x : Query.Inputs (Fin 2)} (saw : Saw x d.c d.metas d.sg d.ix d.pid) :
    x.key 0 = d.receipt.key ∧ x.key 1 = d.owner.key := by
  have keys := saw.keys
  simp only [List.ofFn_succ] at keys
  exact ⟨(List.cons.inj keys).1.symm, (List.cons.inj (List.cons.inj keys).2).1.symm⟩

/-- The receipt as the checks of `cancel` saw it. -/
theorem record_ok {x : Query.Inputs (Fin 2)} (saw : Saw x c ms sg ix pid) (sat : ∀ p ∈ cancel.specs, p.2.Sat x p.1)
    (small : (x.acct 0).data.size < 2 ^ 64) : x.key 1 ∈ sg ∧ ∃ a, c.accts (x.key 0) = some a ∧ x.acct 0 = a ∧
      a.owner = pid ∧ a.lamports ≠ 0 ∧ a.data.size = 136 ∧
      byteArrayReadU32 a.data InsRecOff.magic.toNat = MAGIC_INS_RECPT := by
  have record := sat _ (.head _)
  have signer := sat _ (.tail _ (.head _))
  refine ⟨saw.signed signer rfl, ?_⟩
  obtain ⟨a, get, same, owned, funded⟩ := saw.account record rfl
  have size := congrArg UInt64.toNat (record.exactSize _ rfl)
  have tag := record.tag _ _ rfl
  rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt small] at size
  dsimp only at get same size tag
  rw [same] at size tag
  exact ⟨a, get, same, owned, funded, size, tag⟩

/-- What `done` says about the named accounts of `d`. -/
theorem facts (d : Cancel) (ok : d.ok) : d.owner.key ∈ d.sg ∧
    RecBound d.c d.pid d.receipt.key (d.receiptAt d.c).pool d.owner.key ∧ (d.receiptAt d.c).pending ≠ 0 ∧
    ∃ a, d.c.accts d.receipt.key = some a ∧ a.lamports ≠ 0 ∧
      d.after.accts d.receipt.key = some { a with data := afterWrites a (cancelWords d.c.slot) } := by
  obtain ⟨_, x, saw, sat, owner, asked, after⟩ := done d.bounds d.isCancel.1 d.isCancel.2 ok
  obtain ⟨key, ownerKey⟩ := keys saw
  have small : (x.acct 0).data.size < 2 ^ 64 := by
    rw [saw.acct 0, key]
    have := d.bounds.2.1 d.receipt (.head _)
    omega
  obtain ⟨signed, a, get, same, owned, funded, size, tag⟩ := record_ok saw sat small
  have now := after _ a get funded
  rw [ite_eq_left rfl, key] at now
  rw [key] at get
  rw [same, ownerKey] at owner
  rw [same] at asked
  rw [ownerKey] at signed
  have old : d.c.acctOrEmpty d.receipt.key = a := by simp [Chain.acctOrEmpty, get]
  unfold Cancel.receiptAt
  dsimp only [RecBound]
  rw [old]
  exact ⟨signed, ⟨owned, size, tag, rfl, owner⟩, asked, a, get, funded, now⟩

theorem only_the_owner : Cancel.OnlyTheOwner := fun d ok => ⟨(facts d ok).1, (facts d ok).2.1⟩

theorem request_is_gone : Cancel.RequestIsGone := fun d ok => by
  obtain ⟨_, bound, asked, a, get, _, after⟩ := facts d ok
  have old : d.c.acctOrEmpty d.receipt.key = a := by simp [Chain.acctOrEmpty, get]
  have size : a.data.size = 136 := old ▸ bound.2.1
  refine ⟨asked, ?_⟩
  unfold Cancel.receiptAt
  rw [old, show d.after.acctOrEmpty d.receipt.key = { a with data := afterWrites a (cancelWords d.c.slot) } by
    simp only [Chain.acctOrEmpty, after]]
  exact (read_after a size d.c.slot).1

theorem receipt_stays : Cancel.ReceiptStays := fun d ok => by
  obtain ⟨_, bound, _, a, get, funded, after⟩ := facts d ok
  have old : d.c.acctOrEmpty d.receipt.key = a := by simp [Chain.acctOrEmpty, get]
  have size : a.data.size = 136 := old ▸ bound.2.1
  dsimp only
  rw [old, show d.after.acctOrEmpty d.receipt.key = { a with data := afterWrites a (cancelWords d.c.slot) } by
    simp only [Chain.acctOrEmpty, after]]
  exact ⟨rfl, (read_after a size d.c.slot).2, funded⟩

theorem nothing_else_changes : Cancel.NothingElseChanges := fun d k ok other => by
  obtain ⟨_, ran, rest⟩ := every_other_address d.bounds d.isCancel.1 (entry := cancelEntry) (by
    rw [d.isCancel.2]
    rfl) ok
  obtain ⟨_, x, saw, _, _, _, wrote⟩ := did d.bounds ran
  exact rest _ wrote k (by simpa using (keys saw).1 ▸ other)

/-! ### The owner can always cancel -/

theorem owner_can_always_cancel : Cancel.OwnerCanAlwaysCancel := by
  intro d writable signed different bound funded asked
  obtain ⟨owned, size, tag, _, named⟩ := bound
  have two : 2 ≤ d.metas.length := Nat.le_refl 2
  have N : ((d.metas.take 2).map TxAccMeta.key).Nodup := by simpa [Cancel.metas] using different
  let b := DepositRun.slots d.bounds d.pid
  let idx := prefixIndex 2 two
  have full (j : Fin 2) : b.nonDup (idx j) = true :=
    (⟨d.bounds, N⟩ : StrictInput.Prefix 2 d.c d.metas d.sg d.ix d.pid).full _ j.isLt
  let x := Query.inputs d.c d.metas d.sg d.ix d.pid idx
  let st := DepositRun.start d.c d.metas d.sg d.ix d.pid d.cpi d.linked
  have long : (1 : UInt64).toNat ≤ d.ix.size := d.isCancel.1
  have sat : ∀ p ∈ cancel.specs, p.2.Sat x p.1 := by
    intro p member
    simp only [cancel, List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl
    · exact {
        writable := fun _ => writable
        signer := nofun
        owner := owned
        minSize := fun _ => by
          change _ ≤ UInt64.ofNat (d.c.acctOrEmpty d.receipt.key).data.size
          rw [size]
          decide
        magic := nofun
        tag := fun _ _ same => by
          cases same
          exact tag
        lamports := fun _ => funded
        exactSize := fun _ same => by
          cases same
          change UInt64.ofNat (d.c.acctOrEmpty d.receipt.key).data.size = _
          rw [size]
          rfl }
    · exact {
        writable := nofun
        signer := fun _ => decide_eq_true signed
        owner := trivial
        minSize := fun h => absurd h (by decide)
        magic := nofun
        tag := nofun
        lamports := nofun }
  have read : cancel.read.eval x = .ok () := read_iff.mpr ⟨named, asked⟩
  obtain ⟨w, clock, _⟩ := DepositRun.clocked d.bounds d.pid d.cpi d.linked
  have eval : cancel.toUpdateEv.eval x d.c.slot =
      .ok ((cancel.fields () d.c.slot ()).words, cancel.event () d.c.slot ()) :=
    (cancel.toUpdateEv.eval_ok_iff ..).mpr
      ⟨long, (), (guardedRead_eval_ok_iff ..).mpr ⟨sat, nofun, read⟩, (), rfl, rfl, rfl⟩
  have run := cancel.toUpdateEv.performs cancel_bounded (x := x) (p := Query.slotCursor b idx) (s := st)
    b.ixSlice_len_toNat (fun h => Query.decodeSlots b idx full (Query.Update.memStackOr_of_mem_eq rfl) h) clock
  rw [eval] at run
  have entry : cancelEntry ACC_MEM_LO st = cancel.toUpdateEv.run LeanSVM.getClockSlot (Query.slotCursor b idx) st := by
    rw [cancelEntry_eq, CheckedDispatch.exactly_run (pid := d.pid) d.bounds (by exact rfl),
      ite_eq_right (show ¬ [d.receipt, d.owner].length < 2 from Nat.lt_irrefl 2),
      ite_eq_right (show ¬ 2 < [d.receipt, d.owner].length from Nat.lt_irrefl 2)]
    exact CheckedDispatch.bind_ok (parsePrefixStrict_valid_mem 2 PErr.aliasedAccounts b two full
      (by exact rfl))
  change Contract.succeeded (dispatch ACC_MEM_LO st) = true
  rw [dispatch_eq (pid := d.pid) d.bounds (by exact rfl) d.isCancel.1, d.isCancel.2,
    show entryOf 5 = cancelEntry from rfl, entry,
    run.trans (DslPostStage.wordStores_eq ..)]
  rfl

end Percolator.Insurance.Proofs.CancelPromises
