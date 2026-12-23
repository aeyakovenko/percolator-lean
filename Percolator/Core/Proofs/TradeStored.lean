import Percolator.Core.Proofs.TradeAfter
import Percolator.Core.Proofs.TradeSide

/-!
# The records after a trade

What Op 11 and Op 23 write at the end, in the words of the promises: a market with the new numbers (`book_put`), a
portfolio header with the new sums (`header_put`), and the positions of a trader (`trader_ok`).
-/
set_option autoImplicit false

namespace Percolator.Core.Proofs.TradeStored

open LeanSVM LeanSVM.Verify LeanSVM.Verify.HandlerContract
open LeanSVM.Verify.OfferCall (OfferCall)
open Percolator Percolator.Core Percolator.Core.Audit Percolator.Core.Audit.Positions Percolator.Core.Audit.TradeText
open Percolator.Core.Impl.TradeFill (Position Book Purse)
open Percolator.Core.Impl.TradeRecords (bookWords)
open Percolator.Core.Proofs.Words (Clear byte_other u16_other u32_other u64_other key_other u64_put put_size last)
open Percolator.Core.Proofs.TradeTable Percolator.Core.Proofs.TradeRows
open Percolator.Core.Proofs.TradeDone (marketWith)

/-! ### A market -/

def bookList (m : Book) : Contract.Words :=
  [(320, m.long.contracts), (336, m.long.units), (328, m.short.contracts), (344, m.short.units), (360, m.pool.cash),
    (368, m.pool.insurance), (376, m.pool.owed), (384, m.pool.lent), (352, m.openLegs), (400, m.fees),
    (296, m.premium)]

theorem book_put {d : ByteArray} (size : d.size = 424) (m : Book) :
    (OfferCall.put d 0 (bookWords m)).size = 424 ∧
    byteArrayReadU32 (OfferCall.put d 0 (bookWords m)) 0 = byteArrayReadU32 d 0 ∧
    Rec.Market.readBytes (OfferCall.put d 0 (bookWords m)) = marketWith (Rec.Market.readBytes d) m := by
  rw [put_is]
  change (Words.put d (bookList m)).size = _ ∧ byteArrayReadU32 (Words.put d (bookList m)) 0 = _ ∧
    Rec.Market.readBytes (Words.put d (bookList m)) = _
  have clear (o n : Nat) (h : ((bookList m).map (·.1.toNat)).all fun k => decide (k + 8 ≤ o ∨ o + n ≤ k)) :
      Clear (bookList m) o n := fun w hw => by
    have := of_decide_eq_true (List.all_eq_true.mp h _ (List.mem_map_of_mem hw))
    omega
  have word (o : Nat) (h : ((bookList m).map (·.1.toNat)).all fun k => decide (k = o ∨ o + 8 ≤ k ∨ k + 8 ≤ o))
      (fit : o + 8 ≤ 424) :=
    u64_put (d := d) (ws := bookList m) (o := o)
      (fun w hw => of_decide_eq_true (List.all_eq_true.mp h _ (List.mem_map_of_mem hw))) (size ▸ fit)
  refine ⟨(put_size ..).trans size, u32_other (clear 0 4 rfl) d, ?_⟩
  have b (o : Nat) (h) := byte_other (clear o 1 h) d
  have k (o : Nat) (h) := key_other (clear o 32 h) d
  have u (o : Nat) (h) := u64_other (clear o 8 h) d
  unfold Rec.Market.readBytes marketWith
  dsimp only
  rw [Rec.Market.mk.injEq]
  exact ⟨b 4 rfl, b 5 rfl, u16_other (clear 6 2 rfl) d, u 8 rfl, k 16 rfl, k 48 rfl, k 80 rfl, k 112 rfl, k 144 rfl,
    k 176 rfl, u 208 rfl, u 216 rfl, u 224 rfl, u 232 rfl, u 240 rfl, u 248 rfl, u 256 rfl, u 264 rfl, u 272 rfl,
    u 280 rfl, u 288 rfl, word 296 rfl (by decide), u 304 rfl, u 312 rfl, word 320 rfl (by decide),
    word 328 rfl (by decide), word 336 rfl (by decide), word 344 rfl (by decide), word 352 rfl (by decide),
    word 360 rfl (by decide), word 368 rfl (by decide), word 376 rfl (by decide), word 384 rfl (by decide), u 392 rfl,
    word 400 rfl (by decide), u 408 rfl, u 416 rfl⟩

/-! ### A portfolio header -/

/-- The header with the free money and the sums of the purse. -/
def headerWith (h : Rec.Portfolio) (w : Purse) : Rec.Portfolio :=
  { h with capital := w.free, totalLockedMm := w.locked, totalMm := w.allMm, totalIm := w.allIm }

theorem header_put {d : ByteArray} (size : d.size = 904) (w : Purse) :
    let d' := OfferCall.put d 0 (.put Rec.Portfolio.capitalOff w.free <|
      .put Rec.Portfolio.totalLockedMmOff w.locked <| .put Rec.Portfolio.totalMmOff w.allMm <|
      .put Rec.Portfolio.totalImOff w.allIm .nil)
    d'.size = 904 ∧ byteArrayReadU32 d' 0 = byteArrayReadU32 d 0 ∧ (∀ j, positionIn d' j = positionIn d j) ∧
      Rec.Portfolio.readBytes d' = headerWith (Rec.Portfolio.readBytes d) w := by
  dsimp only
  rw [put_is]
  let W : Contract.Words := [(104, w.free), (112, w.locked), (120, w.allMm), (128, w.allIm)]
  change (Words.put d W).size = _ ∧ byteArrayReadU32 (Words.put d W) 0 = _ ∧
    (∀ j, positionIn (Words.put d W) j = _) ∧ Rec.Portfolio.readBytes (Words.put d W) = _
  have clear (o n : Nat) (h : (W.map (·.1.toNat)).all fun k => decide (k + 8 ≤ o ∨ o + n ≤ k)) :
      Clear W o n := fun f hf => by
    have := of_decide_eq_true (List.all_eq_true.mp h _ (List.mem_map_of_mem hf))
    omega
  have word (o : Nat) (h : (W.map (·.1.toNat)).all fun k => decide (k = o ∨ o + 8 ≤ k ∨ k + 8 ≤ o))
      (fit : o + 8 ≤ 904) :=
    u64_put (d := d) (ws := W) (o := o)
      (fun f hf => of_decide_eq_true (List.all_eq_true.mp h _ (List.mem_map_of_mem hf))) (size ▸ fit)
  refine ⟨(put_size ..).trans size, u32_other (clear 0 4 rfl) d, fun j => ?_, ?_⟩
  · rw [Words.positionIn_eq, Words.positionIn_eq]
    refine Words.leg_other (fun f hf => ?_) d
    have low : ∀ f ∈ W, f.1.toNat + 8 ≤ 136 := fun f hf => by
      have h : ((W.map (·.1.toNat)).all fun k => decide (k + 8 ≤ 136)) = true := rfl
      exact of_decide_eq_true (List.all_eq_true.mp h _ (List.mem_map_of_mem hf))
    have := low f hf
    omega
  · unfold Rec.Portfolio.readBytes headerWith
    dsimp only
    rw [Rec.Portfolio.mk.injEq]
    and_intros
    all_goals first
      | exact u32_other (clear _ 4 rfl) d
      | exact key_other (clear _ 32 rfl) d
      | exact u64_other (clear _ 8 rfl) d
      | exact word _ rfl (by decide)

/-- Two portfolios with the same first 136 bytes have the same header. -/
theorem head_same {d d' : ByteArray} (same : ∀ i < 136, byteArrayRead d' i = byteArrayRead d i) :
    byteArrayReadU32 d' 0 = byteArrayReadU32 d 0 ∧ Rec.Portfolio.readBytes d' = Rec.Portfolio.readBytes d := by
  have w4 (o : Nat) (h : o + 4 ≤ 136) : byteArrayReadU32 d' o = byteArrayReadU32 d o := by
    unfold byteArrayReadU32
    rw [same _ (by omega), same _ (by omega), same _ (by omega), same _ (by omega)]
  have w8 (o : Nat) (h : o + 8 ≤ 136) : byteArrayReadU64 d' o = byteArrayReadU64 d o := by
    unfold byteArrayReadU64
    rw [w4 _ (by omega), w4 _ (by omega)]
  have w32 (o : Nat) (h : o + 32 ≤ 136) : byteArrayReadPubkey d' o = byteArrayReadPubkey d o := by
    unfold byteArrayReadPubkey
    rw [w8 _ (by omega), w8 _ (by omega), w8 _ (by omega), w8 _ (by omega)]
  refine ⟨w4 0 (by decide), ?_⟩
  unfold Rec.Portfolio.readBytes
  rw [Rec.Portfolio.mk.injEq]
  and_intros
  all_goals first
    | exact w4 _ (by decide)
    | exact w8 _ (by decide)
    | exact w32 _ (by decide)

end Percolator.Core.Proofs.TradeStored
