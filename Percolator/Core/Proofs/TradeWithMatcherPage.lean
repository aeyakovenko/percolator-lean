import Percolator.Core.Proofs.TradeWithMatcherDone

/-!
# The sentences of `Audit/TradeOp23` for every accepted call

`whatItDoes` and `onlyGoodAnswers`, from `TradeWithMatcherDone.done`.
-/
set_option autoImplicit false

namespace Percolator.Core.Proofs.TradeWithMatcherPage

open LeanSVM LeanSVM.Verify LeanSVM.Verify.ConstructiveChainAuto
open Percolator Percolator.Core Percolator.Core.Audit Percolator.Core.Audit.Positions
open Percolator.Core.Audit.TradeText
open Percolator.Core.Audit.TradeOp23
open Percolator.Core.Proofs.TradeWithMatcherDone (QuoteOk done)

variable {t : Call}

/-- The number of orders: one for each fill. -/
theorem few (d : TradeDone.Done t.deal [t.ctx.key]) : t.orders.length ≤ 8 := by
  have := d.few
  change (fillsAt t.taker.key t.maker.key t.orders t.ctx.new.data).length ≤ 8 at this
  unfold fillsAt at this
  rwa [List.length_map, List.length_zipIdx] at this

/-- **No more than was asked.** -/
theorem asked_ok (sane : Sane t.c t.pid t.dex.key) (notToken : NotATokenProgram t.pid) (d : TradeDone.Done t.deal [t.ctx.key])
    (quotes : ∀ p ∈ t.orders.zipIdx, QuoteOk t.ctx.new.data p.1 p.2) : Asked t.deal (asked t.orders) := by
  refine ⟨?_, fun f hf => ?_⟩
  · have apart := d.apart
    change (t.fills.map (·.market)).Nodup at apart
    rw [TradeWithMatcherRun.fills_markets] at apart
    unfold asked
    rw [List.map_map]
    exact apart
  · have fits := ((TradePage.sentences d sane notToken).1 f hf).1
    change f ∈ fillsAt t.taker.key t.maker.key t.orders t.ctx.new.data at hf
    obtain ⟨⟨o, j⟩, ho, rfl⟩ := List.mem_map.mp hf
    obtain ⟨p0, pMax, q0, qMax, within⟩ := quotes _ ho
    have p0 := UInt64.lt_iff_toNat_lt.mp p0
    have q0 := UInt64.lt_iff_toNat_lt.mp q0
    obtain ⟨-, -, -, -, buyer, seller, -⟩ := fits
    refine ⟨⟨o.market, o.flag2, o.flag1, o.qty.toNat, o.price.toNat⟩,
      List.mem_map_of_mem (List.fst_mem_of_mem_zipIdx ho), rfl, ?_, q0, UInt64.le_iff_toNat_le.mp qMax, p0,
      UInt64.le_iff_toNat_le.mp pMax, ?_, fun only => ?_⟩
    · by_cases buys : o.flag2 = true
      · exact (ite_eq_left buys).mpr (ite_eq_left buys)
      · exact (ite_eq_right buys).mpr (ite_eq_right buys)
    · dsimp only at within ⊢
      split
      · next buys =>
        rw [ite_eq_left buys] at within
        exact UInt64.le_iff_toNat_le.mp within
      · next sells =>
        rw [ite_eq_right sells] at within
        exact UInt64.le_iff_toNat_le.mp within
    · by_cases buys : o.flag2 = true
      · have most := buyer (Bool.and_eq_true_iff.mpr ⟨buys, only⟩)
        have isA : (if o.flag2 then t.taker.key else t.maker.key) = t.taker.key := ite_eq_left buys
        dsimp only at most
        rw [isA] at most
        change _ ≤ (if o.flag2 = true then -position t.c t.taker.key o.market else position t.c t.taker.key o.market)
        rw [ite_eq_left buys]
        exact Int.le_neg_of_le_neg most
      · have most := seller (Bool.and_eq_true_iff.mpr ⟨by simp [buys], only⟩)
        have isA : (if o.flag2 then t.maker.key else t.taker.key) = t.taker.key := ite_eq_right buys
        dsimp only at most
        rw [isA] at most
        change _ ≤ (if o.flag2 = true then -position t.c t.taker.key o.market else position t.c t.taker.key o.market)
        rw [ite_eq_right buys]
        exact most

/-- The status of an answer is the second half of its first word. -/
theorem status_zero {d : ByteArray} (first : byteArrayReadU64 d 0 = MAGIC_MRET.toUInt64) :
    byteArrayReadU32 d 0 = MAGIC_MRET ∧ byteArrayReadU32 d MatcherAnswerAt.status = 0 := by
  have low : byteArrayReadU32 d 0 = MAGIC_MRET := by
    rw [byteArrayReadU32_eq_u64_toUInt32, first]
    rfl
  refine ⟨low, ?_⟩
  have bytes := Words.u64_bytes d 0
  rw [first] at bytes
  change [_, _, _, _, 0, 0, 0, 0] = _ at bytes
  simp only [List.cons.injEq] at bytes
  obtain ⟨-, -, -, -, b4, b5, b6, b7, -⟩ := bytes
  unfold byteArrayReadU32
  change (byteArrayRead d 4).toUInt32 ||| (byteArrayRead d 5).toUInt32 <<< 8 |||
    (byteArrayRead d 6).toUInt32 <<< 16 ||| (byteArrayRead d 7).toUInt32 <<< 24 = 0
  rw [← b4, ← b5, ← b6, ← b7]
  rfl

/-- **Only a good answer to this very call counts.** -/
theorem good_answer (size : MatcherAnswerAt.size ≤ t.ctx.new.data.size)
    (first : byteArrayReadU64 t.ctx.new.data 0 = MAGIC_MRET.toUInt64)
    (number_ : byteArrayReadU64 t.ctx.new.data MatcherAnswerAt.number = number t.c t.ctx.key)
    (quotes : ∀ p ∈ t.orders.zipIdx, QuoteOk t.ctx.new.data p.1 p.2) :
    Answered t.c t.maker.key t.ctx.key t.orders t.ctx.new.data ∧ WithinLimits t.orders t.ctx.new.data := by
  have marks := status_zero first
  refine ⟨⟨size, marks.1, marks.2, number_, fun j lt => ?_⟩, fun o ho => (quotes o ho).2.2.2.2⟩
  obtain ⟨p0, pMax, q0, qMax, -⟩ := quotes (t.orders[j], j)
    (List.mk_mem_zipIdx_iff_getElem?.mpr (List.getElem?_eq_getElem lt))
  have here : j < (request t.c t.maker.key t.ctx.key t.orders).asks.length := by
    change j < (t.orders.map _).length
    rwa [List.length_map]
  have row_ : MatcherRequest.row ⟨(request t.c t.maker.key t.ctx.key t.orders).bytes.toArray⟩ j =
      (row t.c t.maker.key t.orders[j]).asRow := by
    rw [MatcherRequest.row_bytes _ j here]
    exact congrArg MatcherAsk.asRow (List.getElem_map ..)
  refine ⟨p0, pMax, q0, ?_⟩
  rw [row_]
  exact qMax

theorem whatItDoes : WhatItDoes := fun t h => by
  obtain ⟨d, -, -, -, quotes⟩ := done t h.1 h.2.1
  exact ⟨TradePage.sentences d h.2.1 h.2.2, asked_ok h.2.1 h.2.2 d quotes, TradeWithMatcherRun.signed t h.1 h.2.1,
    d.maker (List.cons_ne_nil _ _)⟩

theorem onlyGoodAnswers : OnlyGoodAnswers := fun t h => by
  obtain ⟨-, size, first, number_, quotes⟩ := done t h.1 h.2.1
  exact good_answer size first number_ quotes

theorem onlyIf : OnlyIf := fun t h => TradeWithMatcherRun.onlyIf t h (done t h.1 h.2.1).1

end Percolator.Core.Proofs.TradeWithMatcherPage

#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Core.Proofs.TradeWithMatcherPage."
