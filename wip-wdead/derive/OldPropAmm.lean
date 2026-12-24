import LeanSVM.Verify.WitnessAuto
import LeanSVM.Verify.Hygiene
import Percolator.Matchers.Proofs.PropAmmHistory
import Percolator.Matchers.Proofs.PropAmmUpdate
import Percolator.Matchers.Audit.PropAmm
import Percolator.Matchers.Proofs.PropAmmSetup
import Percolator.Matchers.Proofs.PropAmmQuote

/-! Old theorems that no page and no certificate uses any more, moved here from the main branch at 80c727bf
(percolator-lean#415): `PromisePropAmm`.
Each follows from the sentences of the pages, or speaks about a model only. -/

/-!
# The old promises of the passive matcher, from the sentences of the PropAMM

The names are the ones that the project's lists use; the statements are about successful calls of the declared handlers
(`Percolator.Matchers.Audit.PropAmm`). What differs from the matcher that was removed: the request has no mode and no
stale flag (the side is `takerBuys`, the band `bandBps`), the answer has its number at byte 8 and the asks from byte 16,
update and setup refuse settings that could overflow, a quote refuses a price above `MAX_PRICE` on both sides, and
extra accounts are refused.
-/
set_option autoImplicit false

namespace Percolator.Verify.PromisePropAmm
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
theorem matcher_notional_weighted_discount_bound (B S h : Nat) (isBuy : Bool) :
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
theorem matcher_one_atom_opposite (h : Nat) (hBps : h ≤ 10_000) : discount h (min 1_000_000 1) 1_000_000 = 0 :=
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

/-- The program's search finds that discount (`Percolator.PropAmm.discounted_nat`). -/
theorem matcher_searchDiscount_exact (halfSpread : UInt64) (mine other : Notional) (spread : halfSpread.toNat ≤ 10_000)
    (small : mine.nat * 5000 < 2 ^ 128) (smallOther : other.nat * 5000 < 2 ^ 128) :
    (discounted halfSpread mine other).toNat =
      if mine.nat = 0 ∨ other.nat = 0 then halfSpread.toNat
      else halfSpread.toNat -
        (if mine.nat ≤ other.nat then halfSpread.toNat / 2 else halfSpread.toNat / 2 * other.nat / mine.nat) :=
  discounted_nat halfSpread mine other spread small smallOther

/-! ### M3: what a successful quote did -/

theorem matcher_match_return_header_and_bounds (d : Audit.Quote) (ok : d.ok) :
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
  have exactly := Percolator.PropAmm.Proofs.quoteExactlyWhenAllowed
  have effect := Percolator.PropAmm.Proofs.quoteEffect
  have good := Percolator.PropAmm.Proofs.quoteGood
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

theorem matcher_config_requires_authority (d : Audit.Update) (ok : d.ok) :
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
  have exactly := Percolator.PropAmm.Proofs.exactlyWhenAllowed
  have effect := Percolator.PropAmm.Proofs.effect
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

/-! ### M4: refusals, for each call with its accounts -/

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

theorem two_of {α : Type} {l : List α} (h : l.length = 2) : ∃ a b, l = [a, b] := by
  match l, h with
  | [a, b], _ => exact ⟨a, b, rfl⟩

theorem three_of {α : Type} {l : List α} (h : l.length = 3) : ∃ a b c, l = [a, b, c] := by
  match l, h with
  | [a, b, c], _ => exact ⟨a, b, c, rfl⟩

/-! ### M1 and `PropAmmInit.Created`: what a successful setup did -/

theorem matcher_init_pins_authorities (d : Audit.Init) (ok : d.ok) :
    d.context.key ≠ d.owner.key ∧ d.context.signed ∧ d.owner.signed ∧ d.context.writable ∧
    d.context.old.owner = d.pid ∧ d.context.old.data.size = 272 ∧ d.context.old.lamports ≠ 0 ∧
    byteArrayReadU32 d.context.old.data 0 = 0 ∧ 92 ≤ d.ix.size ∧ d.paused ≤ 1 ∧ 1 ≤ d.count ∧ d.count ≤ 8 ∧
    d.halfSpread ≤ BPS_DEN ∧ d.impact ≤ BPS_DEN ∧ 0 < d.maxFill ∧
    (∀ i < 8, i < d.count.toNat ↔ d.market i ≠ 0) ∧
    (∀ i < d.count.toNat, byteArrayReadU64 d.context.new.data (208 + 8 * i) = d.market i ∧
      0 < byteArrayReadU64 d.context.new.data (208 + 8 * i)) ∧
    -- the whole context, word by word
    byteArrayReadU32 d.context.new.data 0 = Context.marker ∧
    view d.context.new.data =
      { status := 0, seq := 0, owner := d.owner.key, halfSpreadBps := d.halfSpread, impactBps := d.impact,
        maxFillQty := d.maxFill, paused := d.paused, allowedCount := d.count, unused1 := 0, unused2 := 0,
        unused3 := 0, market0 := d.market 0, market1 := d.market 1, market2 := d.market 2, market3 := d.market 3,
        market4 := d.market 4, market5 := d.market 5, market6 := d.market 6, market7 := d.market 7 } ∧
    (∀ i < 16, byteArrayReadU64 d.context.new.data (16 + 8 * i) = 0) ∧
    d.context.new.data.size = d.context.old.data.size ∧
    (∀ k, k ≠ d.context.key → d.committed.acctOrEmpty k = d.c.acctOrEmpty k) ∧ d.calls = [] := by
  have exactly := Percolator.PropAmm.Proofs.initExactlyWhenAllowed
  have effect := Percolator.PropAmm.Proofs.initEffect
  obtain ⟨count, distinct, long, signs, writes, ⟨live, own, size, tag⟩, ownerSigns, paused, one, eight, half, low,
    fill, _, listed⟩ := (exactly.2 d).1 ok
  obtain ⟨⟨marker, whole, quotes⟩, data, only, silent⟩ := effect d ok
  have apart : d.context.key ≠ d.owner.key := by
    unfold Attempt.Distinct at distinct
    obtain ⟨a, b, is⟩ := two_of count
    intro same
    have first : d.context.key = a.key := by
      obtain ⟨c, pid, sg, ix, metas, cpi, linked, returns, enough, fits, opcode, policy, unlinked⟩ := d
      subst is; rfl
    have second : d.owner.key = b.key := by
      obtain ⟨c, pid, sg, ix, metas, cpi, linked, returns, enough, fits, opcode, policy, unlinked⟩ := d
      subst is; rfl
    rw [is] at distinct
    rw [first, second] at same
    simp [same] at distinct
  refine ⟨apart, signs, ownerSigns, writes, own, size, live, tag, long, paused, one, eight, half, low, fill, listed,
    fun i inside => ?_, marker, whole, quotes, data.2.2, fun k other => only k (by simpa using other), silent⟩
  have small : d.count.toNat ≤ 8 := UInt8.le_iff_toNat_le.mp eight
  have word : byteArrayReadU64 d.context.new.data (208 + 8 * i) = d.market i := by
    rcases i with _|_|_|_|_|_|_|_|i
    · exact (congrArg Context.market0 whole :)
    · exact (congrArg Context.market1 whole :)
    · exact (congrArg Context.market2 whole :)
    · exact (congrArg Context.market3 whole :)
    · exact (congrArg Context.market4 whole :)
    · exact (congrArg Context.market5 whole :)
    · exact (congrArg Context.market6 whole :)
    · exact (congrArg Context.market7 whole :)
    · omega
  refine ⟨word, ?_⟩
  rw [word]
  have nonzero := (listed i (by omega)).mp inside
  exact UInt64.lt_iff_toNat_lt.mpr (Nat.pos_of_ne_zero fun h => nonzero (UInt64.toNat_inj.mp h))

/-! ### M4 as it was: any number of accounts -/

theorem refused_unchanged {op : UInt8} {n : Nat} (d : Attempt entry op n) (no : ¬ d.ok) : d.committed = d.c := by
  unfold Attempt.committed
  split
  · rename_i post run
    exact absurd ⟨post, run⟩ no
  · rfl

theorem rejects (init : InitExactlyWhenAllowed) (update : UpdateExactlyWhenAllowed)
    (quote : QuoteExactlyWhenAllowed) (three : OnlyThreeCalls) (op : UInt8) (d : Attempt entry op 0)
    (bad : (op = 0 ∧ ∀ ctx owner rest, d.metas = ctx :: owner :: rest → ctx.key ∉ d.sg ∨ owner.key ∉ d.sg) ∨
      (op = 1 ∧ ∀ ctx owner rest, d.metas = ctx :: owner :: rest →
        owner.key ∉ d.sg ∨ owner.key ≠ (view (d.c.acctOrEmpty ctx.key).data).owner) ∨
      (op = 2 ∧ ∀ ctx rest, d.metas = ctx :: rest → (view (d.c.acctOrEmpty ctx.key).data).paused ≠ 0) ∨
      3 ≤ op.toNat) :
    ¬ d.ok ∧ d.committed = d.c := by
  have refused : ¬ d.ok := by
    intro ok
    obtain ⟨c, pid, sg, ix, metas, cpi, linked, returns, enough, fits, opcode, policy, unlinked⟩ := d
    rcases bad with ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ | big
    case inr.inr.inr => exact three op _ big ok
    case inl =>
      have len := init.1 _ ok
      obtain ⟨a, b, is⟩ := two_of len
      subst is
      have al := (init.2 ⟨c, pid, sg, ix, [a, b], cpi, linked, returns, Nat.le_refl 2, fits, opcode, policy,
        unlinked⟩).1 ok
      obtain ⟨_, _, _, signs, _, _, ownerSigns, _⟩ := al
      exact (h a b [] rfl).elim (fun n => n signs) (fun n => n ownerSigns)
    case inr.inl =>
      have len := update.1 _ ok
      obtain ⟨a, b, is⟩ := two_of len
      subst is
      have al := (update.2 ⟨c, pid, sg, ix, [a, b], cpi, linked, returns, Nat.le_refl 2, fits, opcode, policy,
        unlinked⟩).1 ok
      obtain ⟨_, _, _, _, _, signs, owner, _⟩ := al
      exact (h a b [] rfl).elim (fun n => n signs) (fun n => n owner.symm)
    case inr.inr.inl =>
      have len := quote.1 _ ok
      obtain ⟨a, b, e, is⟩ := three_of len
      subst is
      have al := (quote.2 ⟨c, pid, sg, ix, [a, b, e], cpi, linked, returns, Nat.le_refl 3, fits, opcode, policy,
        unlinked⟩).1 ok
      obtain ⟨_, _, _, _, _, paused, _⟩ := al
      exact h a [b, e] rfl paused
  exact ⟨refused, refused_unchanged d refused⟩

/-! ### The four witnesses, from the `ExactlyWhenAllowed` sentences and concrete inputs -/

open Percolator.PropAmm.Proofs (setup attempt quoting setup_allowed progKey contextKey ownerKey)

def Live (c : Chain) (ms : List TxAccMeta) : Prop :=
  ∀ k, metaIsWritable ms k = true → ∀ a, c.accts k = some a → a.lamports ≠ 0

theorem live_of (l : List ChainAcct) (all : ∀ a ∈ l, a.lamports ≠ 0) (ms : List TxAccMeta) :
    Live (WitnessAuto.mkChain 10 l) ms := by
  intro k _ a found
  rw [WitnessAuto.mkChain_accts] at found
  exact all a (List.mem_of_find?_eq_some found)

theorem init_nv (init : InitExactlyWhenAllowed) : ∃ d : Audit.Init, Live d.c d.metas ∧ d.ok := by
  refine ⟨setup, live_of _ (fun a m => ?_) _, (init.2 _).2 setup_allowed⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at m
  rcases m with rfl | rfl <;> exact (by decide)

theorem attempt_allowed : attempt.Allowed := by
  unfold Audit.Update.Allowed Attempt.Distinct IsContext IsRecord
  refine ⟨rfl, by decide +kernel, by decide +kernel, rfl, ⟨by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel⟩, .head _, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel⟩

theorem attempt_live : Live attempt.c attempt.metas := by
  refine live_of _ (fun a m => ?_) _
  simp only [List.mem_cons, List.not_mem_nil, or_false] at m
  rcases m with rfl | rfl <;> exact (by decide)

theorem update_nv (update : UpdateExactlyWhenAllowed) : ∃ d : Audit.Update, Live d.c d.metas ∧ d.ok :=
  ⟨attempt, attempt_live, (update.2 _).2 attempt_allowed⟩

theorem rejects_nv (update : UpdateExactlyWhenAllowed) : ∃ good bad : Audit.Update,
    bad.c = good.c ∧ bad.pid = good.pid ∧ bad.metas = good.metas ∧ bad.sg = [] ∧ good.ok ∧ ¬ bad.ok ∧
    bad.committed = bad.c := by
  let bad : Audit.Update :=
    { c := attempt.c, pid := attempt.pid, sg := [], ix := attempt.ix, metas := attempt.metas, cpi := attempt.cpi,
      linked := attempt.linked, returns := attempt.returns, enough := attempt.enough,
      fits := TxBuilderAuto.agaveTxBounds_of_slot_sizes (show 2 ≤ _ by decide) (by decide) fun m member =>
        Nat.le_trans (by
          revert m
          decide +kernel : ((WitnessAuto.mkChain 10 [Percolator.PropAmm.Proofs.contextAcct,
            Percolator.PropAmm.Proofs.ownerAcct]).acctOrEmpty
            m.key).data.size ≤ 10_000) (by decide),
      opcode := attempt.opcode, policy := attempt.policy, unlinked := attempt.unlinked }
  have no := update_rejects update bad (Or.inl (show bad.owner.key ∉ ([] : List Pubkey) from List.not_mem_nil))
  exact ⟨attempt, bad, rfl, rfl, rfl, rfl, (update.2 _).2 attempt_allowed, no.1, no.2⟩

theorem quoting_allowed : quoting.Allowed := by
    unfold Audit.Quote.Allowed Attempt.Distinct IsContext IsRecord
    refine ⟨rfl, by decide +kernel, by decide +kernel, rfl,
      ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩, by decide +kernel,
      by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
      by decide +kernel, by decide +kernel, fun j small => ?_⟩
    have one : quoting.count = 1 := by decide +kernel
    obtain rfl : j = 0 := by omega
    unfold Audit.Quote.Answerable Audit.Quote.Listed
    exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
      by decide +kernel, ⟨0, by decide +kernel, by decide +kernel⟩, by decide +kernel⟩

theorem quote_nv (exactly : QuoteExactlyWhenAllowed) :
    ∃ (d : Audit.Quote) (preSeq : UInt64), Live d.c d.metas ∧ d.ok ∧
      let c' := view d.context.new.data
      1 ≤ d.count ∧ d.count ≤ 8 ∧ 16 + d.count * 48 ≤ d.ix.size ∧
      byteArrayReadU32 d.context.new.data 0 = Context.marker ∧ c'.status = 0 ∧ c'.seq = preSeq + 1 ∧
      (∀ j < d.count, 0 < quotePrice d.context.new.data j ∧ quotePrice d.context.new.data j ≤ MAX_PRICE ∧
        quoteQty d.context.new.data j ≤ (d.ask j).qty) ∧
      0 < quoteQty d.context.new.data 0 ∧ (∀ k, k ≠ d.context.key → d.committed.acctOrEmpty k = d.c.acctOrEmpty k) := by
  have ok : quoting.ok := (exactly.2 _).2 quoting_allowed
  obtain ⟨_, _, _, _, one, eight, room, _, _, marker, status, seq, asks, _, _, _, _, _, _, _, others⟩ :=
    matcher_match_return_header_and_bounds quoting ok
  have live : Live quoting.c quoting.metas := by
    refine live_of _ (fun a m => ?_) _
    simp only [List.mem_cons, List.not_mem_nil, or_false] at m
    rcases m with rfl | rfl <;> exact (by decide)
  refine ⟨quoting, quoting.number - 1, live, ok, one, eight, room, marker, status,
    seq.trans (UInt64.sub_add_cancel _ _).symm, fun j inside => ?_, ?_, others⟩
  · obtain ⟨_, _, _, p0, p1, _, _, qa, _⟩ := asks j inside
    exact ⟨p0, p1, qa⟩
  · obtain ⟨some_, asked, _, _, _, _, filled, _⟩ := asks 0 (by omega)
    obtain ⟨_, _, _, _, _, _, _, _, _, maxFill, _⟩ := (exactly.2 _).1 ok
    rw [filled]
    show (0 : UInt64) < if (quoting.ask 0).qty ≤ quoting.settings.maxFillQty then (quoting.ask 0).qty
      else quoting.settings.maxFillQty
    split
    · exact some_
    · exact maxFill

end Percolator.Verify.PromisePropAmm

#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.PromisePropAmm."
