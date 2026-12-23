import Percolator.Matchers.Audit.Common
import Percolator.Matchers.Proofs.LimitPromises

/-! # What Percolator relies on after a fill: the reply in the book

The Op 23 reply contract of `Percolator.Matchers.Audit.Common`, from the sentences of the Limit book. -/
set_option autoImplicit false

namespace Percolator.LimitBook.Proofs
open LeanSVM LeanSVM.Verify Percolator Percolator.LimitBook Percolator.LimitBook.Audit
open Percolator.Matchers.Audit (MatcherReturnOk)
open Percolator.Matchers.Impl (MatcherReturnView readMatcherReturn readQuotePrice readQuoteQty)

/-- Every answer names a price Percolator accepts and takes some of the offer, never more. -/
theorem answers_bounds (now : UInt64) : ∀ (offers : List Offer) (answers : List Quote) (s s' : Orders),
    Answers now s offers answers s' → ∀ (j : Nat) (o : Offer) (a : Quote), offers[j]? = some o → answers[j]? = some a →
      0 < a.price ∧ a.price ≤ MAX_PRICE ∧ 0 < a.qty ∧ a.qty ≤ o.maxQty
  | [], [], _, _, _, _, _, _, offer, _ => nomatch offer
  | o :: os, a :: as, s, s', ⟨mid, one, more⟩, j, o', a', offer, answer => by
    cases j with
    | zero =>
      cases Option.some.inj offer
      cases Option.some.inj answer
      obtain ⟨-, -, -, i, -, eligible, -, qty, nonzero, -⟩ := one
      obtain ⟨-, -, -, -, -, -, -, -, -, positive, within, -⟩ := eligible
      refine ⟨?_, ?_, UInt64.pos_iff_ne_zero.mpr nonzero, ?_⟩
      · exact UInt64.lt_iff_toNat_lt.mpr positive
      · exact UInt64.le_iff_toNat_le.mpr within
      · rw [qty]
        show (if o.maxQty ≤ cap (s i) then o.maxQty else cap (s i)) ≤ o.maxQty
        split
        · exact UInt64.le_refl _
        · next more => exact UInt64.le_of_lt (UInt64.not_le.mp more)
    | succ j => exact answers_bounds now os as mid s' more j o' a' offer answer

private theorem quote_at : ∀ j < 8, (16 + 16 * UInt64.ofNat j : UInt64).toNat = 16 + j * 16 ∧
    (16 + 16 * UInt64.ofNat j + 8 : UInt64).toNat = 16 + j * 16 + 8 := by decide

private theorem offer_at : ∀ j < 8, (32 + 48 * UInt64.ofNat j + 16 : UInt64).toNat = 32 + j * 48 + 16 := by decide

/-- After a successful `FillOrders` whose sequence number is `preSeq + 1`, the book holds the reply that Percolator's
`TradeWithMatcher` checks, and no other account changed. -/
theorem limitMatcher_returns_ok (d : Audit.Fill) (ok : d.ok) (preSeq : UInt64)
    (seq : byteArrayReadU64 d.ix 24 = preSeq + 1) : MatcherReturnOk d.c d.committed d.book.key d.ix preSeq := by
  have allowed := onlyIf.2.2.1 d ok
  obtain ⟨effect, data, only⟩ := effects.2.2.1 d ok
  obtain ⟨-, -, -, fits, some, few, writable, isBook, caller, -⟩ := allowed
  obtain ⟨answers, s', told, marker, head, -, quotes, -⟩ := effect
  obtain ⟨live, new, size⟩ := data
  have stays : (d.after.acctOrEmpty d.book.key).lamports ≠ 0 := by
    change d.book.new.lamports ≠ 0
    rw [new]; exact live
  have same : d.book.new = d.committed.acctOrEmpty d.book.key := committed_after d ok _ stays
  have present : ∀ (k : Pubkey) (c : Chain), (c.acctOrEmpty k).data.size ≠ 0 →
      c.accts k = Option.some (c.acctOrEmpty k) := by
    intro k c nonempty
    unfold Chain.acctOrEmpty at nonempty ⊢
    cases found : c.accts k with
    | none => rw [found] at nonempty; exact absurd rfl nonempty
    | some a => rfl
  have long : d.book.new.data.size = 896 := by
    rw [size]; exact isBook.2.2.1
  refine ⟨d.committed.acctOrEmpty d.book.key, present _ _ (by rw [← same, long]; decide), ?_⟩
  rw [← same]
  have count : (byteArrayRead d.ix 1).toNat = d.count := rfl
  dsimp only
  rw [count]
  refine ⟨some, few, fits, ?_, fun j small => ?_, fun k other => ?_⟩
  · have status := congrArg Head.status head
    have number := congrArg Head.seq head
    change byteArrayReadU32 d.book.new.data (0 + 4) = 0 at status
    change byteArrayReadU64 d.book.new.data (0 + 8) = byteArrayReadU64 d.ix 24 at number
    unfold readMatcherReturn
    rw [MatcherReturnView.mk.injEq]
    exact ⟨marker, status, number.trans seq⟩
  · have lt : j < 8 := Nat.lt_of_lt_of_le small few
    have offer : d.offers[j]? = Option.some (Offer.readBytesAt d.ix (32 + 48 * UInt64.ofNat j)) := by
      unfold Fill.offers
      rw [List.getElem?_map, List.getElem?_range small]
      rfl
    obtain ⟨positive, bounded, -, most⟩ := answers_bounds _ _ _ _ _ told j _ _ offer (quotes j small)
    have price : ((view d.book.new.data).quote j).price = readQuotePrice d.book.new.data j :=
      congrArg (byteArrayReadU64 d.book.new.data) (quote_at j lt).1
    have qty : ((view d.book.new.data).quote j).qty = readQuoteQty d.book.new.data j :=
      congrArg (byteArrayReadU64 d.book.new.data) (quote_at j lt).2
    have max : (Offer.readBytesAt d.ix (32 + 48 * UInt64.ofNat j)).maxQty =
        byteArrayReadU64 d.ix (32 + j * 48 + 16) :=
      congrArg (byteArrayReadU64 d.ix) (offer_at j lt)
    rw [price] at positive bounded
    rw [qty, max] at most
    exact ⟨positive, bounded, most⟩
  · have unchanged : d.committed.acctOrEmpty k = d.c.acctOrEmpty k := only k (by simpa using other)
    obtain ⟨post, run⟩ := ok
    have committed : d.committed = commitIx d.c d.metas d.sg post := by
      unfold Attempt.committed; rw [run]
    rcases commitIx_accts_cases d.c d.metas d.sg post k with kept | ⟨i, hi, key, -, -, wrote⟩
    · rw [committed]; exact kept
    rw [← committed] at wrote
    have three : d.metas.length = 3 := by
      exact (onlyIf.2.2.1 d ⟨post, run⟩).1
    have existed : (d.c.acctOrEmpty k).data.size ≠ 0 := by
      match i, hi, key with
      | 0, _, key => exact absurd key.symm other
      | 1, _, key =>
        rw [← key]
        have : 6 ≤ d.sysvar.old.data.size := caller.2.2.2.2.2.1
        exact Nat.ne_of_gt (Nat.lt_of_lt_of_le (by decide) this)
      | 2, _, key =>
        rw [← key]
        have : d.portfolio.old.data.size = PflOff.size.toNat := caller.1.2.2.1
        exact this.symm ▸ by decide
      | n + 3, hi, _ => omega
    have after : d.committed.accts k = Option.some (d.committed.acctOrEmpty k) := by
      unfold Chain.acctOrEmpty
      rw [wrote]
    rw [after, unchanged, present k d.c existed]

end Percolator.LimitBook.Proofs
