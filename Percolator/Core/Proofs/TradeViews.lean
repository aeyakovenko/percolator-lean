import Percolator.Core.Proofs.TradeRows

/-!
# What Op 11 and Op 23 load is what the records say

The program loads words. Here the loaded position is `TradeDone.positionOf` of the record, and the loaded market has the
rules and the numbers of `TradeDone.termsOf` and `TradeDone.bookOf`.
-/
set_option autoImplicit false

namespace Percolator.Core.Proofs.TradeViews

open LeanSVM LeanSVM.Verify
open LeanSVM.Verify.OfferCall.OfferCall (record zeros)
open Percolator Percolator.Core Percolator.Core.Audit
open Percolator.Core.Impl
open Percolator.Core.Proofs.TradeTable
open Percolator.Core.Proofs.Words (u64_bytes)

theorem low_byte (w : UInt64) : w &&& 0xFF = w.toUInt8.toUInt64 := by
  refine UInt64.toNat_inj.mp ?_
  rw [UInt64.toNat_and, UInt8.toNat_toUInt64, UInt64.toNat_toUInt8]
  exact Nat.and_two_pow_sub_one_eq_mod _ 8

/-- The second and the fifth byte of a word. -/
theorem byte1_of (d : ByteArray) (o : Nat) :
    (byteArrayReadU64 d o >>> 8) &&& 0xFF = (byteArrayRead d (o + 1)).toUInt64 := by
  have b := u64_bytes d o
  unfold u64ToLeBytes at b
  simp only [List.cons.injEq] at b
  rw [low_byte, b.2.1]

theorem byte4_of (d : ByteArray) (o : Nat) :
    (byteArrayReadU64 d o >>> 32) &&& 0xFF = (byteArrayRead d (o + 4)).toUInt64 := by
  have b := u64_bytes d o
  unfold u64ToLeBytes at b
  simp only [List.cons.injEq] at b
  rw [low_byte, b.2.2.2.2.1]

/-- The last two bytes of a word. -/
theorem top_of (d : ByteArray) (o : Nat) : byteArrayReadU64 d o >>> 48 = (byteArrayReadU16 d (o + 6)).toUInt64 := by
  have b := u64_bytes d o
  unfold u64ToLeBytes at b
  simp only [List.cons.injEq] at b
  unfold byteArrayReadU16
  rw [Nat.add_assoc, ← b.2.2.2.2.2.2.1, ← b.2.2.2.2.2.2.2.1]
  generalize byteArrayReadU64 d o = w
  refine UInt64.toNat_inj.mp ?_
  have low := (w >>> 48).toUInt8.toNat_lt
  have high := (w >>> 56).toUInt8.toNat_lt
  have bound := w.toNat_lt
  have shift : (8 : UInt16).toNat % 16 = 8 := rfl
  have a48 : (48 : UInt64).toNat % 64 = 48 := rfl
  have a56 : (56 : UInt64).toNat % 64 = 56 := rfl
  rw [UInt16.toNat_toUInt64, UInt16.toNat_or, UInt16.toNat_shiftLeft, UInt8.toNat_toUInt16, UInt8.toNat_toUInt16, shift,
    Nat.mod_eq_of_lt (by
      rw [Nat.shiftLeft_eq]
      omega), Nat.or_comm, ← Nat.shiftLeft_add_eq_or_of_lt low, Nat.shiftLeft_eq, UInt64.toNat_toUInt8,
    UInt64.toNat_toUInt8, UInt64.toNat_shiftRight, UInt64.toNat_shiftRight, a48, a56, Nat.shiftRight_eq_div_pow,
    Nat.shiftRight_eq_div_pow]
  omega

/-! ### A position -/

theorem side_word (s : UInt8) : (s.toUInt64 ^^^ 1 = 0 ↔ s = SIDE_LONG) ∧ (s.toUInt64 ^^^ 2 = 0 ↔ s = SIDE_SHORT) := by
  revert s
  decide

/-- The position that is made of a loaded record. -/
theorem position_of (d : ByteArray) (o : Nat) :
    TradeRecords.positionOf (byteArrayReadU64 d o) (byteArrayReadU64 d (o + 48)) (byteArrayReadU64 d (o + 96)) (byteArrayReadU64 d (o + 56))
      (byteArrayReadU64 d (o + 64)) (byteArrayReadU64 d (o + 72)) (byteArrayReadU64 d (o + 80))
      (byteArrayReadU64 d (o + 88)) = TradeDone.positionOf (Words.legFrom d o) := by
  unfold TradeRecords.positionOf TradeDone.positionOf Words.legFrom
  simp only [byte1_of, Proofs.TradeFill.pick_eq, (side_word _).1, (side_word _).2]

theorem position_eval {n : Nat} (a : Fin n) (d : ByteArray) (j : Nat) :
    TradeRecords.position.eval (record (TradeRecords.holdings a) d j) = TradeDone.positionOf (positionIn d j) := by
  rw [Words.positionIn_eq, ← position_of]
  have e {i : Nat} (h : i + 8 ≤ 104) := PortfolioLegs.extract_u64 (t := d) (a := 136 + j * 104) (n := 104) h
  change TradeRecords.positionOf (byteArrayReadU64 (d.extract (136 + j * 104) (136 + j * 104 + 104)) 0)
    (byteArrayReadU64 (d.extract (136 + j * 104) (136 + j * 104 + 104)) 48) (byteArrayReadU64 (d.extract (136 + j * 104) (136 + j * 104 + 104)) 96)
    (byteArrayReadU64 (d.extract (136 + j * 104) (136 + j * 104 + 104)) 56)
    (byteArrayReadU64 (d.extract (136 + j * 104) (136 + j * 104 + 104)) 64)
    (byteArrayReadU64 (d.extract (136 + j * 104) (136 + j * 104 + 104)) 72)
    (byteArrayReadU64 (d.extract (136 + j * 104) (136 + j * 104 + 104)) 80)
    (byteArrayReadU64 (d.extract (136 + j * 104) (136 + j * 104 + 104)) 88) = _
  rw [e (by decide), e (by decide), e (by decide), e (by decide), e (by decide), e (by decide), e (by decide),
    e (by decide)]
  rfl

theorem position_zeros : TradeRecords.position.eval (zeros 104) = ⟨0, 0, 0, 0, 0, 0, 0, 0⟩ := by
  have byte (i : Nat) : byteArrayRead (zeros 104) i = 0 := by
    unfold byteArrayRead
    split
    · exact Array.getElem_replicate ..
    · rfl
  have word (i : Nat) : byteArrayReadU64 (zeros 104) i = 0 := by
    simp only [byteArrayReadU64, byteArrayReadU32, byte]
    rfl
  change TradeRecords.positionOf (byteArrayReadU64 (zeros 104) 0) (byteArrayReadU64 (zeros 104) 48) (byteArrayReadU64 (zeros 104) 96)
    (byteArrayReadU64 (zeros 104) 56) (byteArrayReadU64 (zeros 104) 64) (byteArrayReadU64 (zeros 104) 72)
    (byteArrayReadU64 (zeros 104) 80) (byteArrayReadU64 (zeros 104) 88) = _
  simp only [word]
  rfl

/-- What the top-up loads. -/
theorem topUp_eval {n : Nat} (a : Fin n) (d : ByteArray) (j : Nat) :
    TradeRecords.topUp.view.eval (record (TradeRecords.holdings a) d j) = ⟨(positionIn d j).lockedMm,
      (positionIn d j).cachedMm, (positionIn d j).qty, (positionIn d j).posPnl⟩ := by
  rw [Words.positionIn_eq]
  have e {i : Nat} (h : i + 8 ≤ 104) := PortfolioLegs.extract_u64 (t := d) (a := 136 + j * 104) (n := 104) h
  change TradeRecords.Held.mk (byteArrayReadU64 (d.extract (136 + j * 104) (136 + j * 104 + 104)) 88)
    (byteArrayReadU64 (d.extract (136 + j * 104) (136 + j * 104 + 104)) 72)
    (byteArrayReadU64 (d.extract (136 + j * 104) (136 + j * 104 + 104)) 48)
    (byteArrayReadU64 (d.extract (136 + j * 104) (136 + j * 104 + 104)) 64) = _
  rw [e (by decide), e (by decide), e (by decide), e (by decide)]
  rfl

/-! ### A market -/

theorem status_is (s : UInt8) : (s.toUInt64 == 0) = (s == STATUS_ACTIVE) := by
  revert s
  decide

theorem active_is (d : ByteArray) :
    TradeRecords.isActive (byteArrayReadU64 d 0) = ((Rec.Market.readBytes d).status == STATUS_ACTIVE) := by
  unfold TradeRecords.isActive
  rw [byte4_of]
  exact status_is _

theorem terms_eval (d : ByteArray) :
    TradeRecords.termsOf (TradeRecords.market.eval d) = TradeDone.termsOf (Rec.Market.readBytes d) := by
  have a := active_is d
  have l := top_of d 0
  have is : TradeRecords.termsOf (TradeRecords.market.eval d) =
      { TradeDone.termsOf (Rec.Market.readBytes d) with
        lendBps := byteArrayReadU64 d 0 >>> 48, active := TradeRecords.isActive (byteArrayReadU64 d 0) } := rfl
  rw [is, a, l]
  rfl

theorem book_eval (d : ByteArray) :
    TradeRecords.bookOf (TradeRecords.market.eval d) = TradeDone.bookOf (Rec.Market.readBytes d) := rfl

end Percolator.Core.Proofs.TradeViews
