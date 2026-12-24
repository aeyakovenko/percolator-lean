import Percolator.Matchers.Proofs.LimitPromises
import Percolator.Oracles.Proofs.AdapterCrankProgram
import Percolator.Reward.Proofs.InitRewardPromises

/-! Open reward-block rows: two adapter helpers, one adapter frame, the trailing order, one reward page sentence.

- limitMatcher_trailing_trigger_direction: trailing_row
- commitBasePublication_preserves_config: record_keeps_setup
- basePublicationId_pure: helper: used only by prepareHybridBase_pure
- prepareHybridBase_pure: frame: a fact about an internal function of the old handler (it writes nothing while it
  reads the feed); of the declared handlers the pages say every write: `AdapterRecordProgram.Recorded` (only the
  words of `written`), `AdapterCrankProgram.Cranked` (no account outside the one call changes)
- MarketPaysThisReward: Percolator.Reward.Proofs.InitReward.marketPaysThisReward
  (the same sentence; only the names of the two Core records and of their markers changed)

Differences:
weaker: commitBasePublication_preserves_config kept every setup byte; recording now moves the smoothed price, which
  is the word at 296 (`Rec.Adapter.averageOff`), inside the setup
  (the old record's first 312 bytes). All other setup bytes are kept, as `record_keeps_setup`
  says. The old handler also wrote that word, in another step, so a user loses nothing. Today's record ends at 432 and
  has no authority word, which nothing read.
trailing order: the old sentence named the order by `Answered`; here it is the one that `Answer` picks for the row,
  with the orders as they stood after the earlier rows. -/
set_option autoImplicit false

namespace OldRewardCompanions
open LeanSVM LeanSVM.Verify Percolator Percolator.LimitBook Percolator.LimitBook.Audit

theorem answers_at (now : UInt64) (rows : List MatcherRow) :
    ∀ (s s' : Orders) (quotes : List Quote) (j : Nat) (a : MatcherRow), Answers now s rows quotes s' →
      rows[j]? = some a → ∃ before mid q, Answers now s (rows.take j) (quotes.take j) before ∧
        quotes[j]? = some q ∧ Answer now before a q mid := by
  induction rows with
  | nil => intro _ _ _ j _ _ found; simp at found
  | cons first others ih =>
    intro s s' quotes j a run found
    cases quotes with
    | nil => exact absurd run (by simp [Answers])
    | cons q more =>
      simp only [Answers] at run
      obtain ⟨mid, one, rest⟩ := run
      cases j with
      | zero =>
        cases Option.some.inj found
        exact ⟨s, mid, q, rfl, rfl, one⟩
      | succ j =>
        obtain ⟨before, after, q', earlier, at_, answered⟩ := ih mid s' more j a rest found
        exact ⟨before, after, q', ⟨mid, one, earlier⟩, at_, answered⟩

/-- `limitMatcher_trailing_trigger_direction`: each row of an accepted quote was answered by an order, and if that is
a trailing order that was not yet triggered, the mark had moved back by its share of the watermark. -/
theorem trailing_row (d : Quoting) (ok : d.ok) (j : Nat) (a : MatcherRow) (row : d.rows[j]? = some a) :
    ∃ before quotes quote i, Answers d.c.slot (view d.book.old.data).order (d.rows.take j) quotes before ∧
      (view d.book.new.data).quote j = quote ∧ i < 8 ∧ CanAnswer d.c.slot (before i) a quote.price.toNat ∧
      quote.qty = min a.qty (mostFor (before i) a) ∧ quote.qty ≠ 0 ∧
      let r := before i
      r.flags &&& FIRED = 0 → r.kind = TRAILING →
        let step := (r.trigger.toNat * r.param.toNat + 9999) / 10000
        (r.buys ≠ 0 → r.trigger.toNat + step ≤ a.mark.toNat) ∧
          (¬r.buys ≠ 0 → step < r.trigger.toNat ∧ a.mark.toNat ≤ r.trigger.toNat - step) := by
  obtain ⟨⟨quotes, s', run, -, -, -, recorded, -⟩, -, -⟩ := Percolator.LimitBook.Proofs.effects.2.2.1 d ok
  obtain ⟨before, mid, q, earlier, at_, answered⟩ := answers_at _ _ _ _ _ j a run row
  have inside : j < d.count := by
    have := (List.getElem?_eq_some_iff.mp row).1
    simpa [Quoting.rows] using this
  have same : (view d.book.new.data).quote j = q :=
    Option.some.inj ((recorded j inside).symm.trans at_)
  obtain ⟨-, -, -, i, small, can, -, amount, some_, -⟩ := answered
  refine ⟨before, _, q, i, earlier, same, small, can, amount, some_, fun unfired trailing => ?_⟩
  have price := can.2.2.2.2.2.2.2.2.1
  have notLimit : (before i).kind ≠ LIMIT := by rw [trailing]; decide
  have notStop : ¬ ((before i).kind = STOP ∨ (before i).kind = TAKE) := by rw [trailing]; decide
  unfold Price at price
  rw [ite_eq_right notLimit, ite_eq_right notStop, ite_eq_left trailing] at price
  obtain ⟨-, -, fired, -⟩ := price
  have one : (before i).kind ≠ STOP := fun h => notStop (.inl h)
  have two : (before i).kind ≠ TAKE := fun h => notStop (.inr h)
  unfold Triggered at fired
  rw [ite_eq_right one, ite_eq_right two] at fired
  rcases fired with old | now
  · exact absurd unfired old
  by_cases buys : (before i).buys ≠ 0
  · rw [ite_eq_left buys] at now
    exact ⟨fun _ => now, fun no => absurd buys no⟩
  · rw [ite_eq_right buys] at now
    exact ⟨fun yes => absurd yes buys, fun _ => now⟩

open LeanSVM.Verify.DslBoundCpiExt LeanSVM.Verify.HandlerContract Percolator.OracleAdapter Percolator.Oracle
open Percolator.Oracles.Audit.AdapterRecordProgram

theorem byte_outside {b : ByteArray} {i off : Nat} {v : UInt64} (inside : off < b.size) (out : off < i ∨ i + 8 ≤ off) :
    byteArrayRead (patch b i (u64ToLeBytes v)) off = byteArrayRead b off := by
  have read : byteArrayRead b off = b[off] := by rw [byteArrayRead, dite_eq_left inside]
  rw [patch_byte inside, read]
  split
  · have eight : (u64ToLeBytes v).length = 8 := rfl
    rw [List.getElem?_eq_none (by omega), Option.getD_none]
  · rfl

/-- `commitBasePublication_preserves_config`: recording keeps every setup byte but the smoothed price (296 to 303). -/
theorem record_keeps_setup (quote : Bool) (a : ChainAcct) (r : Reading) (slot : UInt64)
    (size : a.data.size = Rec.Adapter.size.toNat) (off : Nat) (setup : off < 312)
    (other : off < 296 ∨ 304 ≤ off) :
    byteArrayRead (afterWrites a (written quote a.data r slot).words) off = byteArrayRead a.data off := by
  have long : a.data.size = 432 := size
  cases quote
  all_goals
    simp only [afterWrites, written, Writes.put, Writes.nil, Contract.words, Contract.apply, ↓reduceIte, sideAt,
      Bool.false_eq_true, Bool.not_false, Bool.not_true, Rec.Adapter.averageOff, Rec.Adapter.movedAtOff,
      Rec.Adapter.baseSeenOff, Rec.Adapter.quoteSeenOff, SideOff.seen, SideOff.live, SideOff.id, SideOff.price,
      SideOff.conf, SideOff.time, SideOff.lookedAt, UInt64.reduceAdd]
    simp (disch := ((try simp only [patch_size]); omega)) only [UInt64.reduceToNat, byte_outside]

#print axioms trailing_row
#print axioms record_keeps_setup
end OldRewardCompanions
