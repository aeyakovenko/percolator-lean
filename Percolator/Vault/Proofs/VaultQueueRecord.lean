import Percolator.Vault.Impl.VaultQueue
import LeanSVM.Verify.DslAuto
import LeanSVM.Verify.TransactionBetween
import LeanSVM.Verify.TransactionStepCpi
import LeanSVM.Verify.ExactAccounts

/-!
# Percolator.Vault.Proofs.VaultQueueRecord

What one successful Op 5 or Op 6 did to the chain: the checks it passed and the words of the two records it wrote.
Neither made a call.
-/
namespace Percolator.PercolatorVault.Queue

open LeanSVM LeanSVM.Verify LeanSVM.Verify.Query LeanSVM.Verify.VerifiedHandler LeanSVM.Verify.HandlerContract
open LeanSVM.Verify.DslMultiWrite
open Percolator Percolator.PercolatorVault

/-- Both operations write the vault (position 0) and the receipt (position 1), which are different accounts. -/
private theorem twoSafe {len : UInt64} {α β : Type} {n : Nat} {v r : Fin n}
    (h : Handler 2 (Fin n) len α β) (targets : ∀ i : Fin 2, h.targets i = if i = 0 then v else r)
    (distinct : (v, r) ∈ h.distinct) (vault : (v, vaultSpec) ∈ h.specs) (receipt : (r, receiptSpec) ∈ h.specs)
    (fits : ∀ a slot b, (∀ i : Fin 2, Contract.Fits (if i = 0 then PvOff.fullSize else PvRecOff.size).toNat
      (h.fields i a slot b).words)) : h.toUpdateN.Safe := by
  refine h.toVerifiedHandlerN.safe (tSpecs := fun i => if i = 0 then vaultSpec else receiptSpec) ?_ ?_ ?_ ?_ ?_
  · intro i j ne
    rw [targets i, targets j]
    match i, j, ne with
    | 0, 0, ne => exact absurd rfl ne
    | 0, 1, _ => exact .inl distinct
    | 1, 0, _ => exact .inr distinct
    | 1, 1, ne => exact absurd rfl ne
  · intro i
    rw [targets i]
    match i with
    | 0 => exact vault
    | 1 => exact receipt
  · intro i
    match i with
    | 0 => rfl
    | 1 => rfl
  · intro i
    match i with
    | 0 => rfl
    | 1 => rfl
  · intro x a slot b _ _ _ _ _ i
    have inside := fits a slot b i
    match i with
    | 0 => exact inside
    | 1 => exact inside

theorem cancel_safe (now : UInt64) : (cancel now).toUpdateN.Safe := by
  refine twoSafe (v := 0) (r := 1) (cancel now) (fun _ => rfl) (List.Mem.head _) (List.Mem.head _)
    (List.Mem.tail _ (List.Mem.head _)) fun a slot b i => ?_
  match i with
  | 0 | 1 =>
    simp only [cancel, Writes.put, Writes.nil, Contract.Fits]
    repeat (refine List.forall_mem_cons.2 ⟨by dsimp only; decide, ?_⟩)
    exact fun _ none => nomatch none

theorem cancel_bounded (now : UInt64) : (cancel now).toUpdateN.Bounded := by
  refine (cancel now).toVerifiedHandlerN.bounded (by dsl_each decide) (fun x long sat _ => ?_)
  svm_query_bounds [cancel, ownReceipt, exactSize]

theorem request_safe (now : UInt64) : (request now).toUpdateN.Safe := by
  refine twoSafe (v := 0) (r := 1) (request now) (fun _ => rfl) (List.Mem.head _) (List.Mem.head _)
    (List.Mem.tail _ (List.Mem.head _)) fun a slot b i => ?_
  match i with
  | 0 | 1 =>
    simp only [request, Writes.put, Writes.nil, Contract.Fits]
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
theorem freshLeg_bounded {l : Nat} (on : Bool) (pfl : Fin 5) (spec : AccountSpec (Option (Fin 5)))
    (owned : Query (Option (Fin 5)) l Unit) (now : UInt64) (i : Fin 8) (x : Inputs (Fin 5))
    (size : UInt64.ofNat (x.acct pfl).data.size = PflOff.size)
    (specBounded : ∀ y, (AccountSpec.check (l := l) none spec).bounded y)
    (ownedBounded : ∀ e, owned.bounded (x.extend e)) : (freshLeg on pfl spec owned now i).bounded x := by
  unfold freshLeg
  refine ⟨legFits size i _ 1 (by decide), fun active _ =>
    ⟨legFits size i _ 1 (by decide), fun side _ => ?_⟩⟩
  dsimp only
  split
  case isFalse => trivial
  refine ⟨legFits size i _ 8 (by decide), fun _ _ => ⟨trivial, fun _ _ =>
    ⟨legFits size i _ 1 (by decide), fun _ _ => ⟨trivial, fun _ _ =>
      ⟨legFits size i _ 32 (by decide), fun e _ =>
        ⟨specBounded _, fun _ _ => ⟨ownedBounded _, fun _ _ => ?_⟩⟩⟩⟩⟩⟩⟩
  refine ⟨⟨trivial, fun _ _ => trivial⟩, fun _ sized => ?_⟩
  have market := exactSize_ok sized
  have leg : UInt64.ofNat ((x.extend e).acct (some pfl)).data.size = PflOff.size := size
  have fits : ∀ off : UInt64, ∀ w, off.toNat + w ≤ Market.size.toNat → Query.Fits (x.extend e) none off w := by
    intro off w h
    unfold Query.Fits AccountRegion.fits
    rw [market]
    exact h
  refine ⟨fits _ _ (by split <;> decide), fun _ _ => ⟨legFits leg i _ 8 (by decide), fun _ _ =>
    ⟨trivial, fun _ _ => ⟨fits _ _ (by decide), fun _ _ => ⟨fits _ _ (by decide), fun _ _ =>
      ⟨trivial, fun _ _ => ⟨legFits leg i _ 1 (by decide), fun _ _ => trivial⟩⟩⟩⟩⟩⟩⟩

attribute [local irreducible] DslLoop.SlotTable.allSlots in
theorem request_bounded (now : UInt64) : (request now).toUpdateN.Bounded := by
  refine (request now).toVerifiedHandlerN.bounded (by dsl_each decide) (fun x long sat _ => ?_)
  svm_query_bounds [request, ownReceipt, exactSize]
  exact (legs 3).allSlots_bounded _ x (fun i => freshLeg_bounded true 3 marketSpec _ now i x (by assumption)
    (fun _ => AccountSpec.check_bounded none marketSpec (by decide) _) (fun _ => trivial))

theorem cancelEntry_eq :
    cancelEntry = CheckedDispatch.exactly 3 (Handler.entry cancel getClockSlot PErr.aliasedAccounts) :=
  funext fun input =>
    congrFun (congrArg (CheckedDispatch.exactly 3) (funext fun _ => DslEvent.verifiedBody_eq ..)) input

theorem requestEntry_eq : requestEntry = Handler.entry request getClockSlot PErr.aliasedAccounts :=
  funext fun _ => DslEvent.verifiedBody_eq ..

/-- A run of a handler that makes no call wrote its declared words and nothing else. -/
private theorem ran_quiet {k n : Nat} {len : UInt64} {α β : Type} (h : UInt64 → Handler k (Fin n) len α β)
    {c c' : Chain} {ms : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray} {pid : Pubkey} {calls : List CpiCall}
    (safe : (h c.slot).toUpdateN.Safe) (bound : (h c.slot).toUpdateN.Bounded) {dupErr : UInt64}
    (quiet : ∀ a slot new p, (h c.slot).after a slot new p = Pure.pure ())
    (bounds : AgaveTxBounds c ms sg ix)
    (success : RanCalling (Handler.entry h getClockSlot dupErr) c ms sg ix pid c' calls)
    (fits : n < 2 ^ 64 := by decide) :
    calls = [] ∧ ∃ count : n ≤ ms.length,
      let x := trailingInputs c ms sg ix pid (prefixIndex n count) n
      ∃ (v : α) (new : β), Saw x c ms sg ix pid ∧ (∀ p ∈ (h c.slot).specs, p.2.Sat x p.1) ∧
        (h c.slot).read.eval x = .ok v ∧ ((h c.slot).compute v c.slot).eval = .ok new ∧
        (∀ i j, i ≠ j → x.key ((h c.slot).targets i) ≠ x.key ((h c.slot).targets j)) ∧
        Wrote c c' pid
          (List.ofFn fun i => (x.key ((h c.slot).targets i), ((h c.slot).fields i v c.slot new).words)) := by
  obtain ⟨count, v, new, _, before, done, saw, sat, read, compute, distinct, _, _, _, _, noCall, _, _, _, _, _,
    wrote, after, agree, slot, made⟩ := Handler.ran h safe bound bounds success fits
  rw [quiet] at after
  obtain rfl : before = done := by injection after
  refine ⟨made.trans noCall, count, v, new, saw, sat, read, compute, distinct, ?_⟩
  have same (k : Pubkey) : c'.acctOrEmpty k = (commitIx c ms sg before).acctOrEmpty k := by
    simp only [Chain.acctOrEmpty, agree]
  exact ⟨wrote.owned, fun p hp a get => (agree _).trans (wrote.written p hp a get),
    fun k a get out => (agree k).trans (wrote.kept k a get out),
    fun k out => (same k).trans (wrote.others k out), slot⟩

/-- A successful cancel passed exactly three accounts, had the owner's signature on their own receipt of this
    vault, and left exactly these words. Nothing else of the two records, and no other account, was written. -/
theorem cancel_ran {c c' : Chain} {ms : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray} {pid : Pubkey}
    {calls : List CpiCall} (bounds : AgaveTxBounds c ms sg ix)
    (run : RanCalling cancelEntry c ms sg ix pid c' calls) :
    calls = [] ∧ ms.length = 3 ∧ ∃ count : 3 ≤ ms.length,
      let x := trailingInputs c ms sg ix pid (prefixIndex 3 count) 3
      let pending := byteArrayReadU64 (x.acct 1).data PvRecOff.pendingWithdrawShares.toNat
      let queued := byteArrayReadU64 (x.acct 0).data PvOff.totalPendingShares.toNat
      let cum := accrued (byteArrayReadU64 (x.acct 1).data PvRecOff.cumShareSlots.toNat)
        (byteArrayReadU64 (x.acct 1).data PvRecOff.shares.toNat) pending c.slot
        (byteArrayReadU64 (x.acct 1).data PvRecOff.lastAccrualSlot.toNat)
      Saw x c ms sg ix pid ∧ (∀ p ∈ (cancel c.slot).specs, p.2.Sat x p.1) ∧ x.signer 2 = true ∧
      UInt64.ofNat (x.acct 0).data.size = PvOff.fullSize ∧ UInt64.ofNat (x.acct 1).data.size = PvRecOff.size ∧
      byteArrayReadPubkey (x.acct 1).data PvRecOff.vault.toNat = x.key 0 ∧
      byteArrayReadPubkey (x.acct 1).data PvRecOff.owner.toNat = x.key 2 ∧
      pending ≤ queued ∧ x.key 0 ≠ x.key 1 ∧
      Wrote c c' pid [(x.key 0, [(PvOff.totalPendingShares, queued - pending)]),
        (x.key 1, [(PvRecOff.cumShareSlots, cum), (PvRecOff.lastAccrualSlot, c.slot),
          (PvRecOff.pendingWithdrawShares, 0), (PvRecOff.withdrawRequestSlot, 0), (PvRecOff.withdrawUnlockSlot, 0),
          (PvRecOff.exitCapPayout, 0), (PvRecOff.startSlot, c.slot)])] := by
  obtain ⟨st, post, same, stack, now, unix, noCalls, caller, privileges, lens, rent, policy, unlinked, exact_, result,
    made⟩ := run
  rw [cancelEntry_eq] at exact_
  obtain ⟨three, inner⟩ := CheckedDispatch.exactly_ok bounds same exact_
  obtain ⟨quiet, count, v, new, saw, sat, read, compute, distinct, wrote⟩ := ran_quiet cancel (calls := calls)
    (cancel_safe _) (cancel_bounded _) (fun _ _ _ _ => rfl) bounds
    ⟨st, post, same, stack, now, unix, noCalls, caller, privileges, lens, rent, policy, unlinked, inner, result, made⟩
  refine ⟨quiet, three, count, ?_⟩
  dsimp only
  have signed := (sat (2, { signer := true }) (by simp [cancel])).signer rfl
  dsl_unpack cancel at read compute
  obtain ⟨owned, rfl⟩ := read
  obtain ⟨_, ⟨enough, rfl⟩, rfl⟩ := compute
  dsl_unpack ownReceipt at owned
  exact ⟨saw, sat, signed, exactSize_ok owned.1, exactSize_ok owned.2.1, owned.2.2.1, owned.2.2.2, enough,
    distinct 0 1 (by decide), wrote⟩

theorem add_ok {a b r : UInt64} (ok : (Scalar.add a b).eval = .ok r) :
    a.toNat + b.toNat < 2 ^ 64 ∧ r = a + b := by
  simp only [Scalar.add] at ok
  split at ok
  · exact ⟨‹_›, (Except.ok.inj ok).symm⟩
  · cases ok

theorem mulDiv_ok {a b d r : UInt64} (ok : (Scalar.mulDiv a b d).eval = .ok r) :
    a.toNat * b.toNat / d.toNat < 2 ^ 64 ∧ r = UInt64.ofNat (a.toNat * b.toNat / d.toNat) := by
  simp only [Scalar.mulDiv] at ok
  split at ok
  next fits => exact ⟨fits.2, (Except.ok.inj ok).symm⟩
  · cases ok

/-- A successful request had the owner's signature on their own receipt, named the vault's Core and portfolio,
    found nothing queued and every open position refreshed. It left exactly these words. -/
theorem request_ran {c c' : Chain} {ms : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray} {pid : Pubkey}
    {calls : List CpiCall} (bounds : AgaveTxBounds c ms sg ix)
    (run : RanCalling requestEntry c ms sg ix pid c' calls) :
    calls = [] ∧ ∃ count : 5 ≤ ms.length,
      let x := trailingInputs c ms sg ix pid (prefixIndex 5 count) 5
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
      Saw x c ms sg ix pid ∧ (∀ p ∈ (request c.slot).specs, p.2.Sat x p.1) ∧ x.key 2 ∈ sg ∧
      byteArrayReadPubkey (x.acct 1).data PvRecOff.vault.toNat = x.key 0 ∧
      byteArrayReadPubkey (x.acct 1).data PvRecOff.owner.toNat = x.key 2 ∧
      x.key 4 = byteArrayReadPubkey (x.acct 0).data PvOff.percProg.toNat ∧
      x.key 3 = byteArrayReadPubkey (x.acct 0).data PvOff.vaultPortfolio.toNat ∧
      UInt64.ofNat (x.acct 3).data.size = PflOff.size ∧
      UInt64.ofNat (x.acct 0).data.size = PvOff.fullSize ∧ UInt64.ofNat (x.acct 1).data.size = PvRecOff.size ∧
      0 < asked ∧ asked ≤ shares ∧ shares ≤ total ∧ DEAD_PV_SHARES ≤ total - asked ∧
      byteArrayReadU64 (x.acct 1).data PvRecOff.pendingWithdrawShares.toNat = 0 ∧
      (∀ i : Fin 8, (freshLeg (l := 17) true 3 marketSpec (Pure.pure ()) c.slot i).eval x = .ok ()) ∧
      (byteArrayReadU64 (x.acct 3).data PflOff.capital.toNat).toNat +
        (byteArrayReadU64 (x.acct 3).data PflOff.totalLockedMm.toNat).toNat < 2 ^ 64 ∧
      cap < 2 ^ 64 ∧ minCap.toNat ≤ cap ∧ c.slot.toNat + delay.toNat < 2 ^ 64 ∧
      queued.toNat + asked.toNat < 2 ^ 64 ∧
      x.key 0 ≠ x.key 1 ∧
      Wrote c c' pid [(x.key 0, [(PvOff.totalPendingShares, queued + asked)]),
        (x.key 1, [(PvRecOff.cumShareSlots, cum), (PvRecOff.lastAccrualSlot, c.slot),
          (PvRecOff.pendingWithdrawShares, asked), (PvRecOff.withdrawRequestSlot, c.slot),
          (PvRecOff.withdrawUnlockSlot, c.slot + delay), (PvRecOff.exitCapPayout, UInt64.ofNat cap)])] := by
  rw [requestEntry_eq] at run
  obtain ⟨quiet, count, v, new, saw, sat, read, compute, distinct, wrote⟩ := ran_quiet request
    (request_safe _) (request_bounded _) (fun _ _ _ _ => rfl) bounds run
  refine ⟨quiet, count, ?_⟩
  dsimp only
  have signed := (sat (2, { signer := true }) (by simp [request])).signer rfl
  rw [saw.signer, decide_eq_true_eq] at signed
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
  have words : Wrote c c' pid _ := wrote
  simp only [request, pending] at words
  exact ⟨saw, sat, signed, owned.2.2.1, owned.2.2.2, core, portfolio, exactSize_ok sized,
    exactSize_ok owned.1, exactSize_ok owned.2.1, amount.1.1.1, amount.1.1.2, amount.1.2, amount.2,
    pending, each, valueFits, capFits, minimum, unlockFits, queuedFits, distinct 0 1 (by decide), words⟩

end Percolator.PercolatorVault.Queue
