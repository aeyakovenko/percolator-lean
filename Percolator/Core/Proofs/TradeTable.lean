import Percolator.Core.Impl.TradeRecords
import Percolator.Core.Proofs.PortfolioTable
import Percolator.Core.Proofs.TradeDone
import LeanSVM.Verify.OfferCallTable

/-!
# The position table of a portfolio in Op 11 and Op 23

The program finds a position by its market number, takes a free place for a new one, writes the numbers of a fill, and
erases a record in which nothing is left. Here each of these steps on the bytes is said in the words of the promises:
what stands in place `j` (`positionIn`), and that no other place and no header field changes (`Upd`).
-/
set_option autoImplicit false

namespace Percolator.Core.Proofs.TradeTable

open LeanSVM LeanSVM.Verify LeanSVM.Verify.HandlerContract
open LeanSVM.Verify.OfferCall (OfferCall)
open LeanSVM.Verify.OfferCall.OfferCall (recAt record inUse)
open Percolator Percolator.Core Percolator.Core.Audit
open Percolator.Core.Proofs.Words (positionIn_eq legFrom Clear leg_other byte_other u64_put u64_bytes key_other
  u64_other   put_size last)
open Percolator.Core.Impl (TradeFill.pick)
open Percolator.Core.Impl.TradeFill (Position)
open Percolator.Core.Impl.TradeRecords (holdings positionWords)

/-- Place `j` of the portfolio `d` becomes `l`. Nothing else changes. -/
structure Upd (d d' : ByteArray) (j : Nat) (l : Rec.Leg) : Prop where
  size : d'.size = d.size
  head : ∀ i < 136, byteArrayRead d' i = byteArrayRead d i
  others : ∀ k, k ≠ j → positionIn d' k = positionIn d k
  now : positionIn d' j = l

theorem Upd.trans {d d' d'' : ByteArray} {j : Nat} {l l' : Rec.Leg} (one : Upd d d' j l) (two : Upd d' d'' j l') :
    Upd d d'' j l' :=
  ⟨two.size.trans one.size, fun i h => (two.head i h).trans (one.head i h),
    fun k h => (two.others k h).trans (one.others k h), two.now⟩

/-- Words inside the record at `o`. -/
def InRecord (o : Nat) (ws : Contract.Words) : Prop := ∀ w ∈ ws, o ≤ w.1.toNat ∧ w.1.toNat + 8 ≤ o + 104

theorem upd_words {d : ByteArray} {j : Nat} {ws : Contract.Words} (h : InRecord (136 + j * 104) ws) :
    Upd d (Words.put d ws) j (legFrom (Words.put d ws) (136 + j * 104)) := by
  refine ⟨put_size .., fun i lt => byte_other (fun w m => ?_) d, fun k ne => ?_, positionIn_eq ..⟩
  · have := h w m
    omega
  · rw [positionIn_eq, positionIn_eq]
    refine leg_other (fun w m => ?_) d
    have := h w m
    omega

theorem recAt_eq {n : Nat} (a : Fin n) (j : Nat) : recAt (holdings a) j = 136 + j * 104 := rfl

theorem at_ {j : Nat} (small : j < 8) {k : UInt64} (hk : k.toNat < 2 ^ 32) :
    (k + UInt64.ofNat (136 + j * 104)).toNat = 136 + j * 104 + k.toNat := by
  rw [UInt64.toNat_add, UInt64.toNat_ofNat_of_lt' (show _ < 2 ^ 64 by omega), Nat.mod_eq_of_lt (by omega), Nat.add_comm]

/-! ### Finding a position -/

theorem inUse_iff {n : Nat} {a : Fin n} {d : ByteArray} {j : Nat} :
    inUse (holdings a) d j = true ↔ (positionIn d j).active ≠ 0 := by
  rw [positionIn_eq]
  exact bne_iff_ne

theorem id_eq {n : Nat} {a : Fin n} {d : ByteArray} {j : Nat} :
    byteArrayReadU64 d (recAt (holdings a) j + (holdings a).id.toNat) = (positionIn d j).marketId := by
  rw [positionIn_eq]
  rfl

theorem key_eq {n : Nat} {a : Fin n} {d : ByteArray} {j : Nat} :
    byteArrayReadPubkey d (recAt (holdings a) j + (holdings a).key.toNat) = (positionIn d j).market := by
  rw [positionIn_eq]
  rfl

section Find
variable {n : Nat} {len : UInt64} {la lr lm ll : Nat} {α M P L A γ σ o ρ τ φ π μ κ : Type}
  {h : OfferCall n len la lr lm ll α M P L A γ σ o ρ τ φ π μ κ} {a : Fin n} {d : ByteArray} {id : UInt64} {key : Pubkey}

theorem find_some {j : Nat} (found : h.find (holdings a) d id key = .ok (some j)) :
    j < 8 ∧ (positionIn d j).active ≠ 0 ∧ (positionIn d j).marketId = id ∧ (positionIn d j).market = key := by
  unfold OfferCall.find at found
  split at found
  · cases found
  · next i first =>
    split at found
    · next same =>
      cases found
      have is := List.find?_some first
      rw [Bool.and_eq_true, inUse_iff, beq_iff_eq, id_eq] at is
      rw [beq_iff_eq, key_eq] at same
      exact ⟨List.mem_range.mp (List.mem_of_find?_eq_some first), is.1, is.2, same⟩
    · cases found

theorem find_none (none : h.find (holdings a) d id key = .ok none) :
    ∀ j < 8, (positionIn d j).active ≠ 0 → (positionIn d j).marketId ≠ id := by
  unfold OfferCall.find at none
  split at none
  · next no =>
    intro j lt used same
    have := List.find?_eq_none.mp no j (List.mem_range.mpr lt)
    rw [Bool.and_eq_true, inUse_iff, beq_iff_eq, id_eq] at this
    exact this ⟨used, same⟩
  · split at none <;> cases none
end Find

/-! ### Writing a record -/

theorem put_is (d : ByteArray) (o : Nat) (ws : LeanSVM.Writes) :
    OfferCall.put d o ws = Words.put d (ws.words.map fun p => (p.1 + UInt64.ofNat o, p.2)) :=
  PortfolioTable.applyWords_eq d _

/-- The side in the record of this position. -/
def sideByte (y : Position) : UInt8 := if y.long ≠ 0 then SIDE_LONG else if y.short ≠ 0 then SIDE_SHORT else SIDE_FLAT

/-- The record `l` with the numbers of `y`. -/
def filled (l : Rec.Leg) (y : Position) : Rec.Leg :=
  { l with active := 1, side := sideByte y, reserved := 0, reserved2 := 0, qty := y.long + y.short
           entryK := y.entryK, posPnl := y.unpaid, cachedMm := y.mm, cachedIm := y.im, lockedMm := y.lock }

theorem u64_from {d d' : ByteArray} {o : Nat} {v : UInt64} (h : byteArrayReadU64 d o = v)
    (h' : byteArrayReadU64 d' 0 = v) :
    byteArrayRead d o = byteArrayRead d' 0 ∧ byteArrayRead d (o + 1) = byteArrayRead d' 1 ∧
    byteArrayReadU16 d (o + 2) = byteArrayReadU16 d' 2 ∧ byteArrayReadU32 d (o + 4) = byteArrayReadU32 d' 4 := by
  have b := (u64_bytes d o).symm.trans ((congrArg u64ToLeBytes (h.trans h'.symm)).trans (u64_bytes d' 0))
  simp only [List.cons.injEq, and_true, Nat.zero_add] at b
  obtain ⟨b0, b1, b2, b3, b4, b5, b6, b7⟩ := b
  refine ⟨b0, b1, ?_, ?_⟩
  · simp only [byteArrayReadU16, Nat.add_assoc, Nat.reduceAdd, b2, b3]
  · simp only [byteArrayReadU32, Nat.add_assoc, Nat.reduceAdd, b4, b5, b6, b7]

/-- The first word that the program writes: in use, and the side. -/
theorem first_word {d : ByteArray} {o : Nat} {y : Position}
    (h : byteArrayReadU64 d o = 1 + TradeFill.pick y.long 256 (TradeFill.pick y.short 512 0)) :
    byteArrayRead d o = 1 ∧ byteArrayRead d (o + 1) = sideByte y ∧ byteArrayReadU16 d (o + 2) = 0 ∧
      byteArrayReadU32 d (o + 4) = 0 := by
  simp only [Proofs.TradeFill.pick_eq] at h
  unfold sideByte
  by_cases long : y.long = 0
  · by_cases short : y.short = 0
    · simp only [long, short, ite_true, ne_eq, not_true_eq_false, ite_false] at h ⊢
      exact u64_from h (d' := ⟨#[1, 0, 0, 0, 0, 0, 0, 0]⟩) (by decide)
    · simp only [long, short, ite_true, ne_eq, not_true_eq_false, not_false_eq_true, ite_false] at h ⊢
      exact u64_from h (d' := ⟨#[1, 2, 0, 0, 0, 0, 0, 0]⟩) (by decide)
  · simp only [long, ne_eq, not_false_eq_true, ite_true, ite_false] at h ⊢
    exact u64_from h (d' := ⟨#[1, 1, 0, 0, 0, 0, 0, 0]⟩) (by decide)

/-- What is written of a position, in a record whose offset is `p`. -/
def wordsAt (p : UInt64) (y : Position) : Contract.Words :=
  [(0 + p, 1 + TradeFill.pick y.long 256 (TradeFill.pick y.short 512 0)), (48 + p, y.long + y.short),
    (56 + p, y.entryK), (64 + p, y.unpaid), (72 + p, y.mm), (80 + p, y.im), (88 + p, y.lock)]

/-- **A fill's result is written**: the record holds the new numbers, its market stays. -/
theorem put_position {d : ByteArray} (size : d.size = 968) {j : Nat} (lt : j < 8) (y : Position) :
    Upd d (OfferCall.put d (136 + j * 104) (positionWords y)) j (filled (positionIn d j) y) := by
  rw [put_is]
  change Upd d (Words.put d (wordsAt (UInt64.ofNat (136 + j * 104)) y)) j _
  have a0 := at_ lt (k := 0) (by decide)
  have a1 := at_ lt (k := 48) (by decide)
  have a2 := at_ lt (k := 56) (by decide)
  have a3 := at_ lt (k := 64) (by decide)
  have a4 := at_ lt (k := 72) (by decide)
  have a5 := at_ lt (k := 80) (by decide)
  have a6 := at_ lt (k := 88) (by decide)
  have fit : 136 + j * 104 + 104 ≤ d.size := by omega
  have base := upd_words (d := d) (j := j) (ws := wordsAt (UInt64.ofNat (136 + j * 104)) y)
  rw [positionIn_eq d j]
  generalize 136 + j * 104 = o at *
  generalize UInt64.ofNat o = p at *
  simp only [UInt64.toNat_ofNat, Nat.reducePow, Nat.reduceMod, Nat.add_zero] at a0 a1 a2 a3 a4 a5 a6
  have inside : InRecord o (wordsAt p y) := by
    simp only [InRecord, wordsAt, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true, a0, a1,
      a2, a3, a4, a5, a6]
    omega
  have upd := base inside
  refine ⟨upd.size, upd.head, upd.others, upd.now.trans ?_⟩
  have rd (k : Nat) (hk : k = 0 ∨ k = 48 ∨ k = 56 ∨ k = 64 ∨ k = 72 ∨ k = 80 ∨ k = 88) :=
    u64_put (d := d) (ws := wordsAt p y) (o := o + k) (by
      simp only [wordsAt, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true, a0, a1, a2, a3,
        a4, a5, a6]
      omega) (by omega)
  have r0 := rd 0 (by omega)
  have r1 := rd 48 (by omega)
  have r2 := rd 56 (by omega)
  have r3 := rd 64 (by omega)
  have r4 := rd 72 (by omega)
  have r5 := rd 80 (by omega)
  have r6 := rd 88 (by omega)
  have apart (n : Nat) (hn : n = 8 ∨ n = 32) (k : Nat) (hk : k = n / 32 * 8 + 8) : Clear (wordsAt p y) (o + k) n := by
    simp only [Clear, wordsAt, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true, a0, a1,
      a2, a3, a4, a5, a6]
    omega
  have id_ := u64_other (apart 8 (.inl rfl) 8 rfl) d
  have fac := u64_other (ws := wordsAt p y) (o := o + 96) (by
    simp only [Clear, wordsAt, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true, a0, a1,
      a2, a3, a4, a5, a6]
    omega) d
  have key_ := key_other (apart 32 (.inr rfl) 16 rfl) d
  simp only [last, wordsAt, List.foldl_cons, List.foldl_nil, a0, a1, a2, a3, a4, a5, a6, Nat.add_right_inj,
    Nat.reduceEqDiff, Nat.add_eq_left, Nat.left_eq_add, Nat.add_zero, ite_true, ite_false] at r0 r1 r2 r3 r4 r5 r6
  obtain ⟨b0, b1, b2, b3⟩ := first_word r0
  unfold wordsAt at id_ key_ fac ⊢
  simp only [legFrom, filled, b0, b1, b2, b3, r1, r2, r3, r4, r5, r6, id_, key_, fac]

/-- The record `l` with this lock. -/
def locked (l : Rec.Leg) (lock : UInt64) : Rec.Leg := { l with lockedMm := lock }

theorem put_lock {d : ByteArray} (size : d.size = 968) {j : Nat} (lt : j < 8) (lock : UInt64) :
    Upd d (OfferCall.put d (136 + j * 104) (.put Rec.Leg.lockedMmOff lock .nil)) j (locked (positionIn d j) lock) := by
  rw [put_is]
  change Upd d (Words.put d [(88 + UInt64.ofNat (136 + j * 104), lock)]) j _
  have a := at_ lt (k := 88) (by decide)
  have fit : 136 + j * 104 + 104 ≤ d.size := by omega
  have base := upd_words (d := d) (j := j) (ws := [(88 + UInt64.ofNat (136 + j * 104), lock)])
  rw [positionIn_eq d j]
  generalize 136 + j * 104 = o at *
  generalize UInt64.ofNat o = p at *
  simp only [UInt64.toNat_ofNat, Nat.reducePow, Nat.reduceMod] at a
  have upd := base (fun w m => by
    rw [List.mem_singleton.mp m]
    dsimp only
    omega)
  refine ⟨upd.size, upd.head, upd.others, upd.now.trans ?_⟩
  have clear (k n : Nat) (h : k + n ≤ 88) : Clear [(88 + p, lock)] (o + k) n := fun w m => by
    rw [List.mem_singleton.mp m]
    dsimp only
    omega
  have fac : Clear [(88 + p, lock)] (o + 96) 8 := fun w m => by
    rw [List.mem_singleton.mp m]
    dsimp only
    omega
  have now := u64_put (d := d) (ws := [(88 + p, lock)]) (o := o + 88) (fun w m => by
    rw [List.mem_singleton.mp m]
    exact .inl a) (by omega)
  simp only [last, List.foldl_cons, List.foldl_nil, a, ite_true] at now
  simp only [legFrom, locked, now]
  rw [byte_other (j := o) (clear 0 1 (by omega)), byte_other (clear 1 1 (by omega)),
    Words.u16_other (clear 2 2 (by omega)),
    Words.u32_other (clear 4 4 (by omega)), u64_other (clear 8 8 (by omega)), key_other (clear 16 32 (by omega)),
    u64_other (clear 48 8 (by omega)), u64_other (clear 56 8 (by omega)), u64_other (clear 64 8 (by omega)),
    u64_other (clear 72 8 (by omega)), u64_other (clear 80 8 (by omega)), u64_other fac]

/-! ### Erasing a record -/

theorem zeros_read (o : Nat) : ∀ (n : Nat) (d : ByteArray),
    let d' := (List.range n).foldl (fun d k => d.set! (o + k) 0) d
    d'.size = d.size ∧ ∀ i < d.size, byteArrayRead d' i = if o ≤ i ∧ i < o + n then 0 else byteArrayRead d i := by
  intro n
  induction n with
  | zero => exact fun d => ⟨rfl, fun i _ => (ite_eq_right (by omega)).symm⟩
  | succ n ih =>
    intro d
    obtain ⟨size, bytes⟩ := ih d
    dsimp only at size bytes ⊢
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
    refine ⟨(OfferCall.size_set ..).trans size, fun i lt => ?_⟩
    rw [OfferCall.read_set _ _ _ _ (by omega), bytes i lt]
    by_cases e : o + n = i
    · rw [ite_eq_left e, ite_eq_left (by omega)]
    · rw [ite_eq_right e]
      by_cases inside : o ≤ i ∧ i < o + n
      · rw [ite_eq_left inside, ite_eq_left (by omega)]
      · rw [ite_eq_right inside, ite_eq_right (by omega)]

theorem erased {d : ByteArray} (size : d.size = 968) {j : Nat} (lt : j < 8) :
    Upd d ((List.range 104).foldl (fun d k => d.set! (136 + j * 104 + k) 0) d) j noPosition := by
  obtain ⟨same, bytes⟩ := zeros_read (136 + j * 104) 104 d
  generalize (List.range 104).foldl (fun d k => d.set! (136 + j * 104 + k) 0) d = d' at *
  have out (i : Nat) (h : i < 136 + j * 104 ∨ 136 + j * 104 + 104 ≤ i) : byteArrayRead d' i = byteArrayRead d i := by
    by_cases fit : i < d.size
    · rw [bytes i fit, ite_eq_right (by omega)]
    · rw [byteArrayRead, byteArrayRead, dite_eq_right (by omega), dite_eq_right fit]
  refine ⟨same, fun i h => out i (by omega), fun k ne => ?_, ?_⟩
  · rw [positionIn_eq, positionIn_eq]
    have b (i : Nat) (h : i < 104) : byteArrayRead d' (136 + k * 104 + i) = byteArrayRead d (136 + k * 104 + i) :=
      out _ (by omega)
    generalize 136 + k * 104 = o at *
    have b0 := b 0 (by omega)
    rw [Nat.add_zero] at b0
    simp only [legFrom, byteArrayReadPubkey, byteArrayReadU64, byteArrayReadU32, byteArrayReadU16, Nat.add_assoc,
      Nat.reduceAdd, b0]
    simp (discharger := omega) only [b]
  · rw [positionIn_eq]
    have b (i : Nat) (h : i < 104) : byteArrayRead d' (136 + j * 104 + i) = 0 := by
      rw [bytes _ (by omega), ite_eq_left (by omega)]
    generalize 136 + j * 104 = o at *
    have b0 := b 0 (by omega)
    rw [Nat.add_zero] at b0
    simp only [legFrom, byteArrayReadPubkey, byteArrayReadU64, byteArrayReadU32, byteArrayReadU16, Nat.add_assoc,
      Nat.reduceAdd, b0]
    simp (discharger := omega) only [b]
    rfl

/-! ### Taking a free place -/

/-- The record `l` in use, for this market. -/
def opened (l : Rec.Leg) (id : UInt64) (key : Pubkey) : Rec.Leg := { l with active := 1, marketId := id, market := key }

theorem new_place {n : Nat} {a : Fin n} {d : ByteArray} (size : d.size = 968) {j : Nat} (lt : j < 8) (id : UInt64)
    (key : Pubkey) :
    Upd d (OfferCall.newRecord (holdings a) d (136 + j * 104) id key) j (opened (positionIn d j) id key) := by
  have fit : 136 + j * 104 + 104 ≤ d.size := by omega
  have small : 136 + j * 104 + 104 < 2 ^ 32 := by omega
  have is : OfferCall.newRecord (holdings a) d (136 + j * 104) id key = Words.put (d.set! (136 + j * 104) 1)
      [(UInt64.ofNat (136 + j * 104 + 8), id), (UInt64.ofNat (136 + j * 104 + 16), key.w0),
        (UInt64.ofNat (136 + j * 104 + 24), key.w1), (UInt64.ofNat (136 + j * 104 + 32), key.w2),
        (UInt64.ofNat (136 + j * 104 + 40), key.w3)] := by
    have o (k : Nat) (h : k < 104) : (UInt64.ofNat (136 + j * 104 + k)).toNat = 136 + j * 104 + k :=
      UInt64.toNat_ofNat_of_lt' (show _ < 2 ^ 64 by omega)
    simp only [Words.put, List.foldl_cons, List.foldl_nil, o 8 (by decide), o 16 (by decide), o 24 (by decide),
      o 32 (by decide), o 40 (by decide)]
    rfl
  have others (k : Nat) (ne : k ≠ j) : 136 + k * 104 + 104 ≤ 136 + j * 104 ∨ 136 + j * 104 + 104 ≤ 136 + k * 104 := by omega
  rw [is, positionIn_eq d j]
  have byte (i : Nat) (h : i ≠ 136 + j * 104) : byteArrayRead (d.set! (136 + j * 104) 1) i = byteArrayRead d i := by
    by_cases fit : i < d.size
    · rw [OfferCall.read_set _ _ _ _ fit, ite_eq_right (Ne.symm h)]
    · rw [byteArrayRead, byteArrayRead, dite_eq_right (by rwa [OfferCall.size_set]), dite_eq_right fit]
  have first : byteArrayRead (d.set! (136 + j * 104) 1) (136 + j * 104) = 1 := by
    rw [OfferCall.read_set _ _ _ _ (by omega), ite_eq_left rfl]
  have base := upd_words (d := d.set! (136 + j * 104) 1) (j := j) (ws :=
      [(UInt64.ofNat (136 + j * 104 + 8), id), (UInt64.ofNat (136 + j * 104 + 16), key.w0),
        (UInt64.ofNat (136 + j * 104 + 24), key.w1), (UInt64.ofNat (136 + j * 104 + 32), key.w2),
        (UInt64.ofNat (136 + j * 104 + 40), key.w3)])
  have head : ∀ i < 136, i ≠ 136 + j * 104 := fun i h => by omega
  have size1 : (d.set! (136 + j * 104) 1).size = d.size := OfferCall.size_set ..
  generalize d.set! (136 + j * 104) 1 = d1 at *
  generalize 136 + j * 104 = o at *
  have a8 : (UInt64.ofNat (o + 8)).toNat = o + 8 := UInt64.toNat_ofNat_of_lt' (show _ < 2 ^ 64 by omega)
  have a16 : (UInt64.ofNat (o + 16)).toNat = o + 16 := UInt64.toNat_ofNat_of_lt' (show _ < 2 ^ 64 by omega)
  have a24 : (UInt64.ofNat (o + 24)).toNat = o + 24 := UInt64.toNat_ofNat_of_lt' (show _ < 2 ^ 64 by omega)
  have a32 : (UInt64.ofNat (o + 32)).toNat = o + 32 := UInt64.toNat_ofNat_of_lt' (show _ < 2 ^ 64 by omega)
  have a40 : (UInt64.ofNat (o + 40)).toNat = o + 40 := UInt64.toNat_ofNat_of_lt' (show _ < 2 ^ 64 by omega)
  generalize UInt64.ofNat (o + 8) = p8, UInt64.ofNat (o + 16) = p16, UInt64.ofNat (o + 24) = p24,
    UInt64.ofNat (o + 32) = p32, UInt64.ofNat (o + 40) = p40 at *
  have upd := base (by
    simp only [InRecord, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true, a8, a16, a24,
      a32, a40]
    omega)
  refine ⟨upd.size.trans size1, fun i h => (upd.head i h).trans (byte i (head i h)), fun k ne => ?_, ?_⟩
  · rw [upd.others k ne, positionIn_eq, positionIn_eq]
    have b (i : Nat) (h : i < 104) : byteArrayRead d1 (136 + k * 104 + i) = byteArrayRead d (136 + k * 104 + i) :=
      byte _ (by
        have := others k ne
        omega)
    generalize 136 + k * 104 = q at *
    have b0 := b 0 (by omega)
    rw [Nat.add_zero] at b0
    simp only [legFrom, byteArrayReadPubkey, byteArrayReadU64, byteArrayReadU32, byteArrayReadU16, Nat.add_assoc,
      Nat.reduceAdd, b0]
    simp (discharger := omega) only [b]
  · refine upd.now.trans ?_
    have clear (k n : Nat) (h : k + n ≤ 8 ∨ 48 ≤ k) :
        Clear [(p8, id), (p16, key.w0), (p24, key.w1), (p32, key.w2), (p40, key.w3)] (o + k) n := by
      simp only [Clear, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true, a8, a16, a24,
        a32, a40]
      omega
    have rd (k : Nat) (hk : k = 8 ∨ k = 16 ∨ k = 24 ∨ k = 32 ∨ k = 40) := u64_put (d := d1)
      (ws := [(p8, id), (p16, key.w0), (p24, key.w1), (p32, key.w2), (p40, key.w3)]) (o := o + k) (by
        simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true, a8, a16, a24, a32,
          a40]
        omega) (by omega)
    have r8 := rd 8 (by omega)
    have r16 := rd 16 (by omega)
    have r24 := rd 24 (by omega)
    have r32 := rd 32 (by omega)
    have r40 := rd 40 (by omega)
    simp only [last, List.foldl_cons, List.foldl_nil, a8, a16, a24, a32, a40, Nat.add_right_inj, Nat.reduceEqDiff,
      ite_true, ite_false] at r8 r16 r24 r32 r40
    have key_ : byteArrayReadPubkey (Words.put d1 [(p8, id), (p16, key.w0), (p24, key.w1), (p32, key.w2),
        (p40, key.w3)]) (o + 16) = key := by
      simp only [byteArrayReadPubkey, Nat.add_assoc, Nat.reduceAdd, r16, r24, r32, r40]
    simp only [legFrom, opened, key_, r8]
    rw [byte_other (j := o) (clear 0 1 (by omega)), byte_other (clear 1 1 (by omega)),
    Words.u16_other (clear 2 2 (by omega)),
      Words.u32_other (clear 4 4 (by omega)), u64_other (clear 48 8 (by omega)), u64_other (clear 56 8 (by omega)),
      u64_other (clear 64 8 (by omega)), u64_other (clear 72 8 (by omega)), u64_other (clear 80 8 (by omega)), u64_other (clear 96 8 (by omega)),
      u64_other (clear 88 8 (by omega))]
    have b (i : Nat) (h : 0 < i) : byteArrayRead d1 (o + i) = byteArrayRead d (o + i) := byte _ (by omega)
    simp only [first, byteArrayReadU64, byteArrayReadU32, byteArrayReadU16, Nat.add_assoc, Nat.reduceAdd]
    simp (discharger := omega) only [b]

section Place
variable {n : Nat} {len : UInt64} {la lr lm ll : Nat} {α M P L A γ σ o ρ τ φ π μ κ : Type}
  {h : OfferCall n len la lr lm ll α M P L A γ σ o ρ τ φ π μ κ} {a : Fin n} {d d' : ByteArray} {id : UInt64}
  {key : Pubkey} {j : Nat}

theorem shape (a : Fin n) : OfferCall.Shape (holdings a) := by
  constructor
  all_goals
    simp only [holdings]
    decide

/-- **The record for a market**: the one that is there, or the first free place, which is then in use. -/
theorem placed (size : d.size = 968) (ok : h.place (holdings a) d id key = .ok (j, d')) :
    (h.find (holdings a) d id key = .ok (some j) ∧ d' = d) ∨
    (h.find (holdings a) d id key = .ok none ∧ j < 8 ∧ (positionIn d j).active = 0 ∧
      Upd d d' j (opened (positionIn d j) id key)) := by
  unfold OfferCall.place at ok
  cases found : h.find (holdings a) d id key with
  | error e =>
    rw [found] at ok
    cases ok
  | ok r =>
    rw [found] at ok
    cases r with
    | some i =>
      cases ok
      exact .inl ⟨rfl, rfl⟩
    | none =>
      right
      change (match (List.range (holdings a).count.toNat).find? fun j => !inUse (holdings a) d j with
        | none => _
        | some j => _) = _ at ok
      split at ok
      · cases ok
      · next i first =>
        have lt : i < 8 := List.mem_range.mp (List.mem_of_find?_eq_some first)
        have free := List.find?_some first
        rw [Bool.not_eq_true', ← Bool.not_eq_true, inUse_iff, ne_eq, Decidable.not_not] at free
        have bytes := OfferCall.new_record (shape a) (d := d) (a := recAt (holdings a) i) (by
          rw [recAt_eq]
          change 136 + i * 104 + 104 ≤ _ ∧ _
          omega) id key
        dsimp only at ok
        rw [bytes] at ok
        cases ok
        exact ⟨rfl, lt, free, new_place size lt id key⟩
end Place

end Percolator.Core.Proofs.TradeTable
