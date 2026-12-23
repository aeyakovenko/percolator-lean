import LeanSVM.Verify.WitnessAuto
import Percolator.Matchers.Audit.PropAmm

/-!
The promises of the old PropAMM (`Matchers/Audit/Matcher.lean`, `PropAmmInit.lean`, and the discount theorems of
`Verify/TypedCompanionFixes.lean`), over the declared program's names, proved from its sentences.

Changed with Core's request, so restated on `MatcherRow`: the instruction is read at `16 + 48 j` (was `32 + 48 j`), the
number at 8 (was 24); `takerBuys` replaces `mode` and `side`; `bandBps` replaces `maxMove`. Gone: the fields `mode`
(in {0, 1, 4}) and the request flag "stale or winding down" (Core does not ask then).
-/
set_option autoImplicit false

namespace PropAmmOld
open LeanSVM LeanSVM.Math LeanSVM.Verify Percolator Percolator.PropAmm Percolator.PropAmm.Audit

/-! ### The discount (`TypedCompanionFixes`) -/

/-- What `Quote.half` takes off the half-spread. -/
def discount (h matched side : Nat) : Nat := h / 2 * matched / side

theorem half_is (d : Audit.Quote) (a : MatcherRow) :
    let h := d.settings.halfSpreadBps.toNat
    let mine := d.value (· == a.takerBuys)
    let other := d.value (fun s => !(s == a.takerBuys))
    d.half a = h - discount h (min mine other) mine := by
  intro h mine other
  unfold Audit.Quote.half discount
  change (if mine = 0 ∨ other = 0 then h else h - (if mine ≤ other then h / 2 else h / 2 * other / mine)) = _
  split
  · rename_i zero
    rcases zero with z | z
    · rw [z, Nat.div_zero, Nat.sub_zero]
    · rw [z, Nat.min_zero, Nat.mul_zero, Nat.zero_div, Nat.sub_zero]
  · rename_i nonzero
    have positive : 0 < mine := by omega
    split
    · rename_i le
      rw [Nat.min_eq_left le, Nat.mul_div_cancel _ positive]
    · rename_i le
      rw [Nat.min_eq_right (by omega)]

/-- `matcher_notional_weighted_discount_bound`. -/
theorem notional_weighted_discount_bound (B S h : Nat) (isBuy : Bool) :
    let sideTotal := if isBuy then B else S
    let off := discount h (min B S) sideTotal
    off ≤ h / 2 ∧ (B = S → 0 < B → off = h / 2) ∧ off * sideTotal ≤ (h / 2) * min B S := by
  have bounded : ∀ matched side : Nat, matched ≤ side → h / 2 * matched / side ≤ h / 2 := by
    intro matched side le
    exact Nat.div_le_of_le_mul (by rw [Nat.mul_comm side]; exact Nat.mul_le_mul_left _ le)
  dsimp only [discount]
  cases isBuy
  all_goals simp only [Bool.false_eq_true, ↓reduceIte]
  all_goals refine ⟨bounded _ _ (by omega), fun eq pos => ?_, Nat.div_mul_le_self ..⟩
  all_goals simp only [← eq, Nat.min_self, Nat.mul_div_cancel _ pos]

/-- `matcher_one_atom_opposite`. -/
theorem one_atom_opposite (h : Nat) (hBps : h ≤ 10_000) : discount h (min 1_000_000 1) 1_000_000 = 0 :=
  Nat.div_eq_of_lt (show (h / 2) * 1 < 1_000_000 by omega)

/-- The first two bytes of a word are bytes of its low half. -/
theorem two_bytes (b0 b1 b2 b3 : UInt8) :
    let w := b0.toUInt32 ||| (b1.toUInt32 <<< 8) ||| (b2.toUInt32 <<< 16) ||| (b3.toUInt32 <<< 24)
    w.toUInt8 = b0 ∧ (w >>> 8).toUInt8 = b1 := by
  intro w
  constructor
  all_goals apply UInt8.toBitVec_inj.mp
  all_goals ext i hi
  all_goals simp [w, BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_setWidth, BitVec.getElem_setWidth,
    UInt32.toBitVec_shiftRight]
  all_goals rcases i with _|_|_|_|_|_|_|_|i <;> simp [BitVec.getLsbD_eq_getElem] <;> omega

theorem bytes_kept {a b : ByteArray} {off : Nat} (same : byteArrayReadU64 b off = byteArrayReadU64 a off) :
    byteArrayRead b off = byteArrayRead a off ∧ byteArrayRead b (off + 1) = byteArrayRead a (off + 1) := by
  have low : byteArrayReadU32 b off = byteArrayReadU32 a off := by
    rw [byteArrayReadU32_eq_u64_toUInt32, byteArrayReadU32_eq_u64_toUInt32, same]
  unfold byteArrayReadU32 at low
  constructor
  · have := congrArg UInt32.toUInt8 low
    rwa [(two_bytes _ _ _ _).1, (two_bytes _ _ _ _).1] at this
  · have := congrArg (fun w : UInt32 => (w >>> 8).toUInt8) low
    simpa only [(two_bytes _ _ _ _).2] using this

/-! ### M3: what a successful quote did -/

theorem quote_promise (exactly : QuoteExactlyWhenAllowed) (effect : QuoteEffect) (good : QuoteGood)
    (d : Audit.Quote) (ok : d.ok) :
    let c0 := d.settings
    let c' := view d.context.new.data
    d.context.writable ∧ d.context.old.owner = d.pid ∧ byteArrayReadU32 d.context.old.data 0 = Context.marker ∧
    c0.paused = 0 ∧ 1 ≤ d.count ∧ d.count ≤ 8 ∧ 16 + d.count * 48 ≤ d.ix.size ∧
    1 ≤ c0.allowedCount.toNat ∧ c0.allowedCount.toNat ≤ 8 ∧
    byteArrayReadU32 d.context.new.data 0 = Context.marker ∧ c'.status = 0 ∧ c'.seq = d.number ∧
    (∀ j < d.count,
      let a := d.ask j
      let p := quotePrice d.context.new.data j
      let q := quoteQty d.context.new.data j
      0 < a.qty ∧ 0 < a.mark ∧ a.mark ≤ MAX_PRICE ∧ 0 < p ∧ p ≤ MAX_PRICE ∧ d.Listed a.marketId ∧
      q = min a.qty c0.maxFillQty ∧ q ≤ a.qty ∧ q ≤ c0.maxFillQty ∧
      (if a.takerBuys ≠ 0 then a.mark.toNat ≤ p.toNat ∧ p.toNat - a.mark.toNat ≤
          a.mark.toNat * a.bandBps.toNat / BPS_DEN.toNat
       else p.toNat ≤ a.mark.toNat ∧ a.mark.toNat - p.toNat ≤ a.mark.toNat * a.bandBps.toNat / BPS_DEN.toNat)) ∧
    c'.owner = c0.owner ∧ c'.halfSpreadBps = c0.halfSpreadBps ∧ c'.impactBps = c0.impactBps ∧
    c'.maxFillQty = c0.maxFillQty ∧ c'.paused = c0.paused ∧ c'.allowedCount = c0.allowedCount ∧
    (∀ i < 8, byteArrayReadU64 d.context.new.data (208 + 8 * i) =
      byteArrayReadU64 d.context.old.data (208 + 8 * i)) ∧
    (∀ k, k ≠ d.context.key → d.committed.acctOrEmpty k = d.c.acctOrEmpty k) := by
  intro c0 c'
  obtain ⟨_, _, _, wr, ⟨_, own, _, marker⟩, paused, one, eight, room, _, listed, _, _, asks⟩ := (exactly.2 d).1 ok
  obtain ⟨⟨marker', status, seq, quotes, _, kept⟩, _, only, _⟩ := effect d ok
  have only' : ∀ k, k ≠ d.context.key → d.committed.acctOrEmpty k = d.c.acctOrEmpty k := fun k other =>
    only k (by simpa using other)
  have listedNonEmpty : 1 ≤ c0.allowedCount.toNat := by
    obtain ⟨_, _, _, _, _, _, ⟨k, inside, _⟩, _⟩ := asks 0 (by omega)
    exact Nat.lt_of_le_of_lt (Nat.zero_le k) inside
  have word : ∀ i < 16, byteArrayReadU64 d.context.new.data (144 + 8 * i) =
      byteArrayReadU64 d.context.old.data (144 + 8 * i) := kept
  refine ⟨wr, own, marker, paused, one, eight, room, listedNonEmpty, listed, marker', status, seq, fun j inside => ?_,
    ?_⟩
  · obtain ⟨_, _, qty, mark, markTop, _, market, priceTop⟩ := asks j inside
    obtain ⟨price, filled⟩ := quotes j inside
    obtain ⟨p0, p1, buy, sell, band, _, qa⟩ := good d ok j inside
    refine ⟨qty, mark, markTop, p0, p1, market, filled, qa, ?_, ?_⟩
    · rw [filled]
      exact UInt64.le_iff_toNat_le.mpr (by
        show (min (d.ask j).qty d.settings.maxFillQty).toNat ≤ d.settings.maxFillQty.toNat
        show (if (d.ask j).qty ≤ d.settings.maxFillQty then (d.ask j).qty else d.settings.maxFillQty).toNat ≤ _
        split
        · exact UInt64.le_iff_toNat_le.mp ‹_›
        · exact Nat.le_refl _)
    · split
      · rename_i buys
        have := UInt64.le_iff_toNat_le.mp (buy buys)
        exact ⟨this, by omega⟩
      · rename_i sells
        have := UInt64.le_iff_toNat_le.mp (sell (by simpa using sells))
        exact ⟨this, by omega⟩
  · have at_ : ∀ off, (∃ i < 16, off = 144 + 8 * i) →
        byteArrayReadU64 d.context.new.data off = byteArrayReadU64 d.context.old.data off := by
      rintro off ⟨i, small, rfl⟩
      exact kept i small
    have w200 := at_ 200 ⟨7, by omega, rfl⟩
    refine ⟨?_, at_ 176 ⟨4, by omega, rfl⟩, at_ 184 ⟨5, by omega, rfl⟩, at_ 192 ⟨6, by omega, rfl⟩,
      (bytes_kept w200).1, (bytes_kept w200).2, fun i small => at_ _ ⟨8 + i, by omega, by omega⟩, only'⟩
    show byteArrayReadPubkey d.context.new.data 144 = byteArrayReadPubkey d.context.old.data 144
    unfold byteArrayReadPubkey
    rw [at_ 144 ⟨0, by omega, rfl⟩, at_ (144 + 8) ⟨1, by omega, rfl⟩, at_ (144 + 16) ⟨2, by omega, rfl⟩,
      at_ (144 + 24) ⟨3, by omega, rfl⟩]

/-! ### M2: what a successful update did -/

theorem update_promise (exactly : UpdateExactlyWhenAllowed) (effect : UpdateEffect) (d : Audit.Update) (ok : d.ok) :
    let c0 := view d.context.old.data
    let c' := view d.context.new.data
    d.owner.signed ∧ d.owner.key = c0.owner ∧ d.context.writable ∧ d.context.old.owner = d.pid ∧
    byteArrayReadU32 d.context.old.data 0 = Context.marker ∧ 28 ≤ d.ix.size ∧
    byteArrayReadU64 d.ix 4 ≤ BPS_DEN ∧ 0 < byteArrayReadU64 d.ix 20 ∧
    byteArrayReadU32 d.context.new.data 0 = Context.marker ∧ c'.owner = c0.owner ∧
    c'.paused = byteArrayRead d.ix 1 ∧ c'.halfSpreadBps = byteArrayReadU64 d.ix 4 ∧
    c'.impactBps = byteArrayReadU64 d.ix 12 ∧ c'.maxFillQty = byteArrayReadU64 d.ix 20 ∧
    c'.allowedCount = c0.allowedCount ∧
    (∀ i < 8, byteArrayReadU64 d.context.new.data (208 + 8 * i) =
      byteArrayReadU64 d.context.old.data (208 + 8 * i)) ∧
    (∀ k, k ≠ d.context.key → d.committed.acctOrEmpty k = d.c.acctOrEmpty k) := by
  intro c0 c'
  obtain ⟨_, _, size, wr, ⟨_, own, _, marker⟩, signed, owner, _, half, _, fill, _⟩ := (exactly.2 d).1 ok
  obtain ⟨⟨marker', after, kept⟩, _, only, _⟩ := effect d ok
  refine ⟨signed, owner.symm, wr, own, marker, size, half, fill, marker'.trans marker, ?_, ?_, ?_, ?_, ?_, ?_,
    fun i small => ?_, fun k other => only k (by simpa using other)⟩
  · exact (congrArg Context.owner after).trans rfl
  · exact (congrArg Context.paused after).trans rfl
  · exact (congrArg Context.halfSpreadBps after).trans rfl
  · exact (congrArg Context.impactBps after).trans rfl
  · exact (congrArg Context.maxFillQty after).trans rfl
  · exact (congrArg Context.allowedCount after).trans rfl
  · rcases i with _|_|_|_|_|_|_|_|i
    · exact (congrArg Context.market0 after).trans rfl
    · exact (congrArg Context.market1 after).trans rfl
    · exact (congrArg Context.market2 after).trans rfl
    · exact (congrArg Context.market3 after).trans rfl
    · exact (congrArg Context.market4 after).trans rfl
    · exact (congrArg Context.market5 after).trans rfl
    · exact (congrArg Context.market6 after).trans rfl
    · exact (congrArg Context.market7 after).trans rfl
    · omega

/-! ### M4: refusals. Op 0 and the unknown opcodes need sentences that do not exist yet. -/

theorem update_rejects (exactly : UpdateExactlyWhenAllowed) (d : Audit.Update)
    (bad : ¬ d.owner.signed ∨ d.owner.key ≠ (view d.context.old.data).owner) : ¬ d.ok ∧ d.committed = d.c := by
  have refused : ¬ d.ok := by
    intro ok
    obtain ⟨_, _, _, _, _, signed, owner, _⟩ := (exactly.2 d).1 ok
    exact bad.elim (fun n => n signed) (fun n => n owner.symm)
  refine ⟨refused, ?_⟩
  unfold Attempt.committed
  split
  · rename_i post run
    exact absurd ⟨post, run⟩ refused
  · rfl

theorem paused_rejects (exactly : QuoteExactlyWhenAllowed) (d : Audit.Quote) (bad : d.settings.paused ≠ 0) :
    ¬ d.ok ∧ d.committed = d.c := by
  have refused : ¬ d.ok := by
    intro ok
    obtain ⟨_, _, _, _, _, paused, _⟩ := (exactly.2 d).1 ok
    exact bad paused
  refine ⟨refused, ?_⟩
  unfold Attempt.committed
  split
  · rename_i post run
    exact absurd ⟨post, run⟩ refused
  · rfl

#print axioms quote_promise
#print axioms update_promise
#print axioms update_rejects
#print axioms paused_rejects
end PropAmmOld
