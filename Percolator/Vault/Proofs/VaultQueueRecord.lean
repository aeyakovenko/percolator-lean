import Percolator.Vault.Impl.VaultQueue
import LeanSVM.Verify.DslAuto
import LeanSVM.Verify.TransactionBetween
import LeanSVM.Verify.TransactionTrailing
import LeanSVM.Verify.ExactAccounts

/-!
# Percolator.Vault.Proofs.VaultQueueRecord

What one successful Op 6 did to the chain: the checks it passed and the words of the two records it wrote.
-/
namespace Percolator.PercolatorVault.Queue

open LeanSVM LeanSVM.Verify LeanSVM.Verify.Query LeanSVM.Verify.VerifiedHandler LeanSVM.Verify.HandlerContract
open Percolator Percolator.PercolatorVault

theorem cancel_safe : cancel.toUpdate2.Safe := by dsl_safe cancel

theorem cancel_bounded : cancel.toUpdate2.Bounded := by dsl_bounded cancel

theorem request_safe (now : UInt64) : (request now).toUpdate2.Safe := by
  refine (request now).safe (spec₁ := vaultSpec) (spec₂ := receiptSpec)
    (Or.inl (List.Mem.head _)) (List.Mem.head _) rfl rfl (List.Mem.tail _ (List.Mem.head _)) rfl rfl ?_
  intro x a slot b _ _ _ _ _
  simp only [request, vaultSpec, receiptSpec, Writes.put, Writes.nil, Contract.Fits]
  refine ⟨?_, ?_⟩
  all_goals
    repeat (refine List.forall_mem_cons.2 ⟨by dsimp only; decide, ?_⟩)
    exact fun _ none => nomatch none

theorem exactSize_ok {ι : Type} {l : Nat} {x : Inputs ι} {i : ι} {n : UInt64}
    (ok : (exactSize (l := l) i n).eval x = .ok ()) : UInt64.ofNat (x.acct i).data.size = n := by
  dsl_unpack exactSize at ok
  exact ok

/-- Every field of the eight positions lies inside a portfolio account. -/
theorem legFits {ι : Type} {x : Inputs ι} {a : ι} (size : UInt64.ofNat (x.acct a).data.size = PflOff.size)
    (i : Fin 8) (off width : Nat) (inside : off + width ≤ 104) :
    Query.Fits x a ((legs a).fieldOff i.val off) width := by
  have strideBytes : PflOff.legStride.toNat = 104 := by decide +kernel
  have headerBytes : PflOff.headerSize.toNat = 144 := by decide +kernel
  have stride : (legs a).stride = 104 := strideBytes
  have total : (legs a).totalSize = 976 := by
    change PflOff.headerSize.toNat + 8 * PflOff.legStride.toNat = 976
    rw [strideBytes, headerBytes]
  have bytes : PflOff.size.toNat = 976 := rfl
  have field : off + width ≤ (legs a).stride := by omega
  unfold Query.Fits AccountRegion.fits
  rw [size, bytes, (legs a).fieldOff_toNat i.isLt field, ← total]
  exact (legs a).fieldOffNat_add_le_totalSize i.isLt field

/-- A position's check reads only the eight positions and the market it looks up. -/
theorem freshLeg_bounded (now : UInt64) (i : Fin 8) (x : Inputs (Fin 5))
    (size : UInt64.ofNat (x.acct 3).data.size = PflOff.size) : (freshLeg (l := 17) now i).bounded x := by
  unfold freshLeg
  refine ⟨legFits size i _ 1 (by decide), fun active _ =>
    ⟨legFits size i _ 1 (by decide), fun side _ => ?_⟩⟩
  dsimp only
  split
  case isFalse => trivial
  refine ⟨legFits size i _ 8 (by decide), fun _ _ => ⟨trivial, fun _ _ =>
    ⟨legFits size i _ 1 (by decide), fun _ _ => ⟨trivial, fun _ _ =>
      ⟨legFits size i _ 32 (by decide), fun e _ =>
        ⟨AccountSpec.check_bounded none marketSpec (by decide) _, fun _ _ => ?_⟩⟩⟩⟩⟩⟩
  refine ⟨⟨trivial, fun _ _ => trivial⟩, fun _ sized => ?_⟩
  have market := exactSize_ok sized
  have leg : UInt64.ofNat ((x.extend e).acct (some 3)).data.size = PflOff.size := size
  have fits : ∀ off : UInt64, ∀ w, off.toNat + w ≤ Market.size.toNat → Query.Fits (x.extend e) none off w := by
    intro off w h
    unfold Query.Fits AccountRegion.fits
    rw [market]
    exact h
  refine ⟨fits _ _ (by split <;> decide), fun _ _ => ⟨legFits leg i _ 8 (by decide), fun _ _ =>
    ⟨trivial, fun _ _ => ⟨fits _ _ (by decide), fun _ _ => ⟨fits _ _ (by decide), fun _ _ =>
      ⟨trivial, fun _ _ => ⟨legFits leg i _ 1 (by decide), fun _ _ => trivial⟩⟩⟩⟩⟩⟩⟩

attribute [local irreducible] DslLoop.SlotTable.allSlots in
theorem request_bounded (now : UInt64) : (request now).toUpdate2.Bounded := by
  refine (request now).bounded (by dsl_each decide) (fun x long sat _ => ?_)
  svm_query_bounds [request, ownReceipt, exactSize]
  exact (legs 3).allSlots_bounded _ x (fun i => freshLeg_bounded now i x (by assumption))

theorem cancelEntry_eq :
    cancelEntry = CheckedDispatch.exactly 3 (cancel.entry getClockSlot PErr.aliasedAccounts) :=
  funext fun input =>
    congrFun (congrArg (CheckedDispatch.exactly 3) (funext fun _ => DslEvent.verifiedBody_eq ..)) input

/-- A successful cancel passed exactly three accounts, had the owner's signature on their own receipt of this
    vault, and left exactly these words. Nothing else of the two records, and no other account, was written. -/
theorem cancel_ran {c : Chain} {ms : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray} {pid : Pubkey}
    (bounds : AgaveTxBounds c ms sg ix) {st post : SvmState}
    (same : st.mem = (serializeTx c ms sg ix pid).mem) (stack : st.stackSp = STACK_MEM_HI) (now : st.slot = c.slot)
    (run : cancelEntry ACC_MEM_LO st = .ok () post) :
    ms.length = 3 ∧ ∃ count : 3 ≤ ms.length,
      let x := Query.inputs c ms sg ix pid (prefixIndex 3 count)
      let pending := byteArrayReadU64 (x.acct 1).data PvRecOff.pendingWithdrawShares.toNat
      let queued := byteArrayReadU64 (x.acct 0).data PvOff.totalPendingShares.toNat
      let cum := accrued (byteArrayReadU64 (x.acct 1).data PvRecOff.cumShareSlots.toNat)
        (byteArrayReadU64 (x.acct 1).data PvRecOff.shares.toNat) pending c.slot
        (byteArrayReadU64 (x.acct 1).data PvRecOff.lastAccrualSlot.toNat)
      (∀ p ∈ cancel.specs, p.2.Sat x p.1) ∧ x.signer 2 = true ∧
      UInt64.ofNat (x.acct 0).data.size = PvOff.size ∧ UInt64.ofNat (x.acct 1).data.size = PvRecOff.size ∧
      byteArrayReadPubkey (x.acct 1).data PvRecOff.vault.toNat = x.key 0 ∧
      byteArrayReadPubkey (x.acct 1).data PvRecOff.owner.toNat = x.key 2 ∧
      pending ≤ queued ∧ x.key 0 ≠ x.key 1 ∧
      ∀ k, (commitIx c ms sg post).accts k =
        if metaIsWritable ms k then
          some (((Contract.words (x.key 1) [(PvRecOff.cumShareSlots, cum),
              (PvRecOff.lastAccrualSlot, c.slot), (PvRecOff.pendingWithdrawShares, 0),
              (PvRecOff.withdrawRequestSlot, 0), (PvRecOff.withdrawUnlockSlot, 0),
              (PvRecOff.exitCapPayout, 0), (PvRecOff.startSlot, c.slot)]).apply
            ((Contract.words (x.key 0) [(PvOff.totalPendingShares, queued - pending)]).apply c.acctOrEmpty)) k)
        else c.accts k := by
  rw [cancelEntry_eq] at run
  obtain ⟨three, run⟩ := CheckedDispatch.exactly_ok bounds same run
  obtain ⟨count, v, new, sat, read, compute, distinct, accts⟩ :=
    cancel.ran cancel_safe cancel_bounded _ bounds same stack now run
  refine ⟨three, count, ?_⟩
  dsimp only
  have signed := (sat (2, { signer := true }) (by simp [cancel])).signer rfl
  dsl_unpack cancel at read compute
  obtain ⟨owned, rfl⟩ := read
  obtain ⟨_, ⟨enough, rfl⟩, rfl⟩ := compute
  dsl_unpack ownReceipt at owned
  exact ⟨sat, signed, exactSize_ok owned.1, exactSize_ok owned.2.1, owned.2.2.1, owned.2.2.2, enough, distinct,
    fun k => accts k⟩

theorem requestEntry_eq : requestEntry = VerifiedHandler2.entryTrailingAt request getClockSlot
    PErr.aliasedAccounts := funext fun _ => DslEvent.verifiedBody_eq ..

private theorem add_ok {a b r : UInt64} (ok : (Scalar.add a b).eval = .ok r) :
    a.toNat + b.toNat < 2 ^ 64 ∧ r = a + b := by
  simp only [Scalar.add] at ok
  split at ok
  · exact ⟨‹_›, (Except.ok.inj ok).symm⟩
  · cases ok

private theorem mulDiv_ok {a b d r : UInt64} (ok : (Scalar.mulDiv a b d).eval = .ok r) :
    a.toNat * b.toNat / d.toNat < 2 ^ 64 ∧ r = UInt64.ofNat (a.toNat * b.toNat / d.toNat) := by
  simp only [Scalar.mulDiv] at ok
  split at ok
  next fits => exact ⟨fits.2, (Except.ok.inj ok).symm⟩
  · cases ok

/-- A successful request had the owner's signature on their own receipt, named the vault's Core and portfolio,
    found nothing queued and every open position refreshed. It left exactly these words. -/
theorem request_ran {c : Chain} {ms : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray} {pid : Pubkey}
    (bounds : AgaveTxBounds c ms sg ix) {st post : SvmState}
    (same : st.mem = (serializeTx c ms sg ix pid).mem) (stack : st.stackSp = STACK_MEM_HI) (now : st.slot = c.slot)
    (run : requestEntry ACC_MEM_LO st = .ok () post) :
    ∃ count : 5 ≤ ms.length,
      let x := Query.trailingInputs c ms sg ix pid (prefixIndex 5 count) 5
      let asked := byteArrayReadU64 x.ix 1
      let minCap := byteArrayReadU64 x.ix 9
      let shares := byteArrayReadU64 (x.acct 1).data PvRecOff.shares.toNat
      let total := byteArrayReadU64 (x.acct 0).data PvOff.totalShares.toNat
      let delay := byteArrayReadU64 (x.acct 0).data PvOff.withdrawDelaySlots.toNat
      let queued := byteArrayReadU64 (x.acct 0).data PvOff.totalPendingShares.toNat
      let value := byteArrayReadU64 (x.acct 3).data PflOff.capital.toNat +
        byteArrayReadU64 (x.acct 3).data PflOff.totalLockedMm.toNat
      let cap := asked.toNat * value.toNat / total.toNat
      let cum := accrued (byteArrayReadU64 (x.acct 1).data PvRecOff.cumShareSlots.toNat) shares 0 c.slot
        (byteArrayReadU64 (x.acct 1).data PvRecOff.lastAccrualSlot.toNat)
      (∀ p ∈ (request c.slot).specs, p.2.Sat x p.1) ∧ x.key 2 ∈ sg ∧
      byteArrayReadPubkey (x.acct 1).data PvRecOff.vault.toNat = x.key 0 ∧
      byteArrayReadPubkey (x.acct 1).data PvRecOff.owner.toNat = x.key 2 ∧
      x.key 4 = byteArrayReadPubkey (x.acct 0).data PvOff.percProg.toNat ∧
      x.key 3 = byteArrayReadPubkey (x.acct 0).data PvOff.vaultPortfolio.toNat ∧
      UInt64.ofNat (x.acct 3).data.size = PflOff.size ∧
      UInt64.ofNat (x.acct 0).data.size = PvOff.size ∧ UInt64.ofNat (x.acct 1).data.size = PvRecOff.size ∧
      0 < asked ∧ asked ≤ shares ∧
      byteArrayReadU64 (x.acct 1).data PvRecOff.pendingWithdrawShares.toNat = 0 ∧
      (∀ i : Fin 8, (freshLeg (l := 17) c.slot i).eval x = .ok ()) ∧
      (byteArrayReadU64 (x.acct 3).data PflOff.capital.toNat).toNat +
        (byteArrayReadU64 (x.acct 3).data PflOff.totalLockedMm.toNat).toNat < 2 ^ 64 ∧
      cap < 2 ^ 64 ∧ minCap.toNat ≤ cap ∧ c.slot.toNat + delay.toNat < 2 ^ 64 ∧
      queued.toNat + asked.toNat < 2 ^ 64 ∧
      x.key 0 ≠ x.key 1 ∧
      ∀ k, (commitIx c ms sg post).accts k =
        if metaIsWritable ms k then
          some (((Contract.words (x.key 1) [(PvRecOff.cumShareSlots, cum),
              (PvRecOff.lastAccrualSlot, c.slot), (PvRecOff.pendingWithdrawShares, asked),
              (PvRecOff.withdrawRequestSlot, c.slot), (PvRecOff.withdrawUnlockSlot, c.slot + delay),
              (PvRecOff.exitCapPayout, UInt64.ofNat cap)]).apply
            ((Contract.words (x.key 0) [(PvOff.totalPendingShares, queued + asked)]).apply c.acctOrEmpty)) k)
        else c.accts k := by
  rw [requestEntry_eq] at run
  obtain ⟨count, _, signers, _, _, v, new, sat, read, compute, distinct, accts, _⟩ :=
    VerifiedHandler2.ran_trailing_at request (request_safe _) (request_bounded _) _ bounds same stack now run
  refine ⟨count, ?_⟩
  dsimp only
  have signed := signers (2, { signer := true }) (by simp [request]) rfl
  dsl_unpack request at read compute
  obtain ⟨owned, core, portfolio, sized, amount, pending, fresh, rfl⟩ := read
  obtain ⟨unlock, unlocks, value, values, cap, caps, enough, queued, queues, rfl⟩ := compute
  dsl_unpack ownReceipt at owned
  obtain ⟨unlockFits, rfl⟩ := add_ok unlocks
  obtain ⟨valueFits, rfl⟩ := add_ok values
  obtain ⟨capFits, rfl⟩ := mulDiv_ok caps
  obtain ⟨queuedFits, rfl⟩ := add_ok queues
  simp only [Bool.and_eq_true, decide_eq_true_eq] at amount
  have minimum := UInt64.le_iff_toNat_le.mp enough
  rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt capFits] at minimum
  have each := (DslLoop.SlotTable.allSlots_eval_ok_iff (legs 3) _ _).mp fresh
  have words := fun k => accts k
  simp only [request, pending] at words
  exact ⟨sat, signed, owned.2.2.1, owned.2.2.2, core, portfolio, exactSize_ok sized,
    exactSize_ok owned.1, exactSize_ok owned.2.1, amount.1.1.1, amount.1.1.2,
    pending, each, valueFits, capFits, minimum, unlockFits, queuedFits, distinct, words⟩

end Percolator.PercolatorVault.Queue
