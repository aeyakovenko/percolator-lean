import Percolator.Core.Proofs.StoryCrashEnd
import Percolator.Core.Proofs.StoryTrades

/-!
# A side that a bankruptcy cut

A branch of the history after the takeover, where Bob and Cleo are both short. The price climbs to 1.70 and Bob is
broke. The bankruptcy buffer pays what he cannot, so the market stays active, and the longs are cut to what is left
on the other side. Ann and Cleo are refreshed, and Cleo buys half of it back from Ann. It shows that a side that was
cut works as before.
-/
set_option autoImplicit false

namespace Percolator.Core.Proofs.Story

open LeanSVM LeanSVM.Verify Percolator Percolator.Core Percolator.Core.Audit

/-! ### The prices -/

/-- The market at this price, with the positions of `taken`: 1000 coins on each side, held by Ann, Bob and Cleo. -/
def cutPriced (slot price : Nat) : Body := marketOf 1 [(512, 2), (280, price), (288, slot), (296, 2 ^ 62),
  (304, 2 ^ 62 + price * 10000), (312, 2 ^ 62 - price * 10000), (320, 1000000000), (328, 1000000000),
  (336, 1), (344, 2), (352, 3), (368, 1600000000), (392, 100000000), (400, 2000000), (440, 1001)]

/-- In slot `now`, with the price of slot `slot`. -/
def cutAt (now : UInt64) (slot price : Nat) : World := { taken with slot := now, market := cutPriced slot price }

theorem cut_first : taken = cutAt 1011 1011 1090000 := rfl

def cutTop : World := cutAt 1023 1023 1700000

/-! ### Bob is broke, then Ann and Cleo are refreshed -/

/-- The market after Bob. Of the 1000 coins of the longs 11.12 are left, as many as Cleo is short: their factor is
0.0111. -/
def cutMarket (pool buffer lent : Nat) (oi : Nat) : Body := marketOf 1 [(512, 2), (280, 1700000), (288, 1023),
  (296, 2 ^ 62), (304, 2 ^ 62 + 17000000000), (312, 2 ^ 62 - 17000000000), (320, oi), (328, oi), (336, 1), (344, 1),
  (352, 2), (360, pool), (368, buffer), (384, lent), (392, 35722831), (400, 2000000), (440, 1001),
  (472, 11120390000000000)]

/-- Op 12: Bob is broke. The bankruptcy buffer pays 64 for him. -/
def cutBroke : World := { cutTop with
    market := cutMarket 603216563 1600000000 0 11120390
    bob := ⟨program, 10000000, words 968 [(0, 5625366096), (8, 10), (40, 29)]⟩ }

/-- Op 10: Ann is paid. Her position now counts 11.12 coins. -/
def cutAnn : World := { cutBroke with
    market := cutMarket 0 1593216563 6783437 11120390
    ann := portfolioOf 21 [(104, 1689547668), (112, 9452332), (120, 9452332), (128, 11720892), (136, 257),
      (144, 1), (152, 18), (184, 1000000000000000), (192, 2 ^ 62 + 17000000000), (208, 9452332), (216, 11720892),
      (224, 9452332), (232, 10 ^ 18)] }

/-- Op 10: Cleo pays. -/
def cutCleo : World := { cutAnn with
    market := cutMarket 1 1600000000 0 11120390
    cleo := portfolioOf 23 [(104, 1983824836), (112, 9452332), (120, 9452332), (128, 11720892), (136, 513),
      (144, 1), (152, 18), (184, 11120390000000), (192, 2 ^ 62 - 17000000000), (208, 9452332), (216, 11720892),
      (224, 9452332), (232, 10 ^ 18)] }

/-- Op 11: Cleo buys 5 coins from Ann. Both have less, and Ann's position is written at her side's factor. -/
def reduced : World := { cutCleo with
    market := cutMarket 1 1600000000 0 6120390
    ann := portfolioOf 21 [(104, 1693797668), (112, 5202332), (120, 5202332), (128, 6450892), (136, 257),
      (144, 1), (152, 18), (184, 6120390000000), (192, 2 ^ 62 + 17000000000), (208, 5202332), (216, 6450892),
      (224, 5202332), (232, 11120390000000000)]
    cleo := portfolioOf 23 [(104, 1988074836), (112, 5202332), (120, 5202332), (128, 6450892), (136, 513),
      (144, 1), (152, 18), (184, 6120390000000), (192, 2 ^ 62 - 17000000000), (208, 5202332), (216, 6450892),
      (224, 5202332), (232, 10 ^ 18)] }

/-! ## The calls -/

theorem small_cut (now : UInt64) (slot price : Nat) : Small (cutAt now slot price) := by
  have rest : Small taken := small_of (by decide +kernel)
  intro a member
  have others_ : a ∈ allAccounts taken ∨ a = (cutPriced slot price).at_ market := by
    have all (w : World) (now : UInt64) (b : Body) : ∀ a ∈ allAccounts { w with slot := now, market := b },
        a ∈ allAccounts w ∨ a ∈ [b.at_ market] := by others
    simpa using all taken now _ a member
  rcases others_ with old | rfl
  · exact rest a old
  · have long (l : List (Nat × Nat)) : (words Rec.Market.size.toNat l).size = Rec.Market.size.toNat := by
      simp [words, ByteArray.size]
    exact Nat.le_trans (Nat.le_of_eq (long _)) (by decide)

open Percolator.Core.Audit.Cranks in
/-- One price, from its numbers. -/
theorem cut_price (now : UInt64) (slot price next : Nat) (new long short : UInt64)
    (will : IsBody (cutPriced now.toNat next) Rec.Market.size Rec.Market.marker)
    (lim : Positions.Limits (priceCall (small_cut now slot price) .one new).mkt.before)
    (allowed : (priceCall (small_cut now slot price) .one new).Allowed)
    (owed : UInt64.ofNat (PREM_ZERO.toNat + (priceCall (small_cut now slot price) .one new).left).toNat =
      4611686018427387904)
    (up : UInt64.ofNat (priceCall (small_cut now slot price) .one new).kLong.toNat = long)
    (down : UInt64.ofNat (priceCall (small_cut now slot price) .one new).kShort.toNat = short)
    (is : (priceCall (small_cut now slot price) .one new).new = new)
    (leftUp : UInt64.ofNat (priceCall (small_cut now slot price) .one new).remLong.toNat = 0)
    (leftDown : UInt64.ofNat (priceCall (small_cut now slot price) .one new).remShort.toNat = 0)
    (record : repriced (Audit.Positions.hourOf (chain (cutAt now slot price))) now new 4611686018427387904 long short
        (Rec.Market.readBytes (cutPriced slot price).data) =
      Rec.Market.readBytes (cutPriced now.toNat next).data) :
    Leads (cutAt now slot price) (priceMetas .one) [priceKey] (priceData new) (cutAt now now.toNat next) :=
  price_step (small_cut now slot price) .one (cutPriced now.toNat next) will
    ⟨rfl, rfl, show (10000000 : UInt64) ≠ 0 by decide⟩ new lim allowed
    (price_numbers _ _ _ owed up down is leftUp leftDown record)

macro "cut_facts" : tactic => `(tactic| (
  price_words [cutAt, cutPriced]
  repeat' apply And.intro
  all_goals decide +kernel))

macro "cuts" : tactic => `(tactic| (
  refine cut_price _ _ _ _ _ _ _ ⟨by decide +kernel, by decide +kernel⟩ ?_ ?_ (by cut_facts) rfl rfl
    (by decide +kernel) (by cut_facts) (by cut_facts) ?_
  · cut_facts
  · refine ⟨rfl, ?_, rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    all_goals first
      | cut_facts
      | decided
  · unfold repriced
    price_words [cutAt, cutPriced]
    exact of_numbers (by decide +kernel)))

theorem to_cut1 : Leads (cutAt 1013 1011 1090000) (priceMetas .one) [priceKey] (priceData 1177200)
    (cutAt 1013 (UInt64.toNat 1013) 1177200) := by cuts
theorem to_cut2 : Leads (cutAt 1015 1013 1177200) (priceMetas .one) [priceKey] (priceData 1271376)
    (cutAt 1015 (UInt64.toNat 1015) 1271376) := by cuts
theorem to_cut3 : Leads (cutAt 1017 1015 1271376) (priceMetas .one) [priceKey] (priceData 1373086)
    (cutAt 1017 (UInt64.toNat 1017) 1373086) := by cuts
theorem to_cut4 : Leads (cutAt 1019 1017 1373086) (priceMetas .one) [priceKey] (priceData 1482932)
    (cutAt 1019 (UInt64.toNat 1019) 1482932) := by cuts
theorem to_cut5 : Leads (cutAt 1021 1019 1482932) (priceMetas .one) [priceKey] (priceData 1601566)
    (cutAt 1021 (UInt64.toNat 1021) 1601566) := by cuts
theorem to_cut6 : Leads (cutAt 1023 1021 1601566) (priceMetas .one) [priceKey] (priceData 1700000)
    (cutAt 1023 (UInt64.toNat 1023) 1700000) := by cuts

/-! ### Bob is broke -/

theorem small_cutTop : Small cutTop := small_cut _ _ _
theorem small_cutBroke : Small cutBroke := small_of (by decide +kernel)
theorem small_cutAnn : Small cutAnn := small_of (by decide +kernel)
theorem small_cutCleo : Small cutCleo := small_of (by decide +kernel)

def cutBrokeMoves : List Move := [⟨market, cutTop.market, cutBroke.market⟩, ⟨bob, cutTop.bob, cutBroke.bob⟩]

theorem cutBroke_words : (Settling.walk .close).eval (seenBy .close cutTop .two) cutTop.slot = .ok [
    (market, [(360, 603216563), (368, 1600000000), (376, 0), (384, 0), (0, 1407374884900981581), (456, 0),
      (392, 35722831), (352, 2), (328, 11120390), (344, 1), (320, 11120390), (480, 1000000000000000000),
      (472, 11120390000000000)]),
    (bob, [(192, 0), (200, 0), (208, 0), (216, 0), (224, 0), (136, 0), (144, 0), (152, 0), (160, 0), (168, 0),
      (176, 0), (184, 0), (192, 0), (200, 0), (208, 0), (216, 0), (224, 0), (232, 0),
      (0, 5625366096), (104, 0), (112, 0), (120, 0), (128, 0)])] :=
  (settle_pieces .close cutTop .two (cash := 6) (s := ⟨6, 64277175, 0, 1023⟩) (s' := ⟨6, 64277175, 0, 1023⟩)
    (g := ⟨0, 64277175, 1, 1023⟩)
    (av := [(360, 603216563), (368, 1600000000), (376, 0), (384, 0), (0, 1407374884900981581), (456, 0),
      (392, 35722831), (352, 2), (328, 11120390), (344, 1), (320, 11120390), (480, 1000000000000000000),
      (472, 11120390000000000)])
    (rv := [(56, 0), (64, 0), (72, 0), (80, 0), (88, 0), (0, 0), (8, 0), (16, 0), (24, 0), (32, 0), (40, 0), (48, 0),
      (56, 0), (64, 0), (72, 0), (80, 0), (88, 0), (96, 0)])
    (sums := [0, 0, 0])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)).trans
    (congrArg Except.ok (by decide +kernel))

theorem cutBroke_computed : settleOut .close cutTop .two = some (cutBrokeMoves.map fun m => (m.key, m.new.data)) := by
  apply computed_is
  rw [settleOut_of _ _ _ cutBroke_words]
  decide +kernel

theorem to_cutBroke : Leads cutTop (refreshMetas .two) [] (settleData .close) cutBroke := by
  have p := put_bobFresh cutTop cutBroke.bob cutBroke.market
  refine settle_step .close small_cutTop .two cutBrokeMoves cutBroke_computed
    (List.forall_mem_cons.mpr ⟨⟨market_in, rfl, rfl⟩,
      List.forall_mem_singleton.mpr ⟨of_in (w := cutTop) .two, rfl, rfl⟩⟩) rfl p.1 p.2

/-! ### Ann and Cleo are refreshed -/

def cutAnnMoves : List Move := [⟨market, cutBroke.market, cutAnn.market⟩, ⟨ann, cutBroke.ann, cutAnn.ann⟩]
def cutCleoMoves : List Move := [⟨market, cutAnn.market, cutCleo.market⟩, ⟨cleo, cutAnn.cleo, cutCleo.cleo⟩]

theorem cutAnn_words : (Settling.walk .refresh).eval (seenBy .refresh cutBroke .one) cutBroke.slot = .ok [
    (market, [(360, 0), (368, 1593216563), (376, 0), (384, 6783437)]),
    (ann, [(192, 4611686035427387904), (200, 0), (208, 9452332), (216, 11720892), (224, 9452332),
      (104, 1689547668), (112, 9452332), (120, 9452332), (128, 11720892)])] :=
  (settle_pieces .refresh cutBroke .one (cash := 544000000) (s := ⟨1689547668, 0, 0, 1023⟩)
    (s' := ⟨1689547668, 0, 1689547668, 1023⟩) (g := ⟨1689547668, 0, 1689547668, 1023⟩)
    (av := [(360, 0), (368, 1593216563), (376, 0), (384, 6783437)])
    (rv := [(56, 4611686035427387904), (64, 0), (72, 9452332), (80, 11720892), (88, 9452332)])
    (sums := [9452332, 9452332, 11720892])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)).trans
    (congrArg Except.ok (by decide +kernel))

theorem cutCleo_words : (Settling.walk .refresh).eval (seenBy .refresh cutAnn .three) cutAnn.slot = .ok [
    (market, [(360, 1), (368, 1600000000), (376, 0), (384, 0)]),
    (cleo, [(192, 4611686001427387904), (200, 0), (208, 9452332), (216, 11720892), (224, 9452332),
      (104, 1983824836), (112, 9452332), (120, 9452332), (128, 11720892)])] :=
  (settle_pieces .refresh cutAnn .three (cash := 1993999993) (s := ⟨1993999993, 722825, 0, 1023⟩)
    (s' := ⟨1993999993, 722825, 1993277168, 1023⟩) (g := ⟨1993277168, 722825, 1983824836, 1023⟩)
    (av := [(360, 1), (368, 1600000000), (376, 0), (384, 0)])
    (rv := [(56, 4611686001427387904), (64, 0), (72, 9452332), (80, 11720892), (88, 9452332)])
    (sums := [9452332, 9452332, 11720892])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)).trans
    (congrArg Except.ok (by decide +kernel))

theorem cutAnn_computed : settleOut .refresh cutBroke .one = some (cutAnnMoves.map fun m => (m.key, m.new.data)) := by
  apply computed_is
  rw [settleOut_of _ _ _ cutAnn_words]
  decide +kernel

theorem cutCleo_computed : settleOut .refresh cutAnn .three =
    some (cutCleoMoves.map fun m => (m.key, m.new.data)) := by
  apply computed_is
  rw [settleOut_of _ _ _ cutCleo_words]
  decide +kernel

theorem put_cutCleo (w : World) (m b : Body) : Puts w { w with market := m, cleo := b }
    [m.at_ market, b.at_ cleo] := by puts2

theorem to_cutAnn : Leads cutBroke (refreshMetas .one) [] (settleData .refresh) cutAnn := by
  have p := put_annFresh cutBroke cutAnn.ann cutAnn.market
  refine settle_step .refresh small_cutBroke .one cutAnnMoves cutAnn_computed
    (List.forall_mem_cons.mpr ⟨⟨market_in, rfl, rfl⟩,
      List.forall_mem_singleton.mpr ⟨of_in (w := cutBroke) .one, rfl, rfl⟩⟩) rfl p.1 p.2

theorem to_cutCleo : Leads cutAnn (refreshMetas .three) [] (settleData .refresh) cutCleo := by
  have p := put_cutCleo cutAnn cutCleo.market cutCleo.cleo
  refine settle_step .refresh small_cutAnn .three cutCleoMoves cutCleo_computed
    (List.forall_mem_cons.mpr ⟨⟨market_in, rfl, rfl⟩,
      List.forall_mem_singleton.mpr ⟨of_in (w := cutAnn) .three, rfl, rfl⟩⟩) rfl p.1 p.2

/-! ### Cleo buys 5 coins from Ann -/

def reducedMoves : List Move := [⟨market, cutCleo.market, reduced.market⟩, ⟨cleo, cutCleo.cleo, reduced.cleo⟩,
  ⟨ann, cutCleo.ann, reduced.ann⟩]

theorem reduced_computed : tradeOut cutCleo .three .one [.one] [5000000] =
    some (reducedMoves.map fun m => (m.key, m.new.data)) := by
  apply computed_is
  unfold tradeOut outOf
  simp only [TradeOp11.Example.beforeFast.2, TradeOp11.Example.afterFast.2]
  decide +kernel

theorem put_reduced (w : World) (m a b : Body) : Puts w { w with market := m, ann := a, cleo := b }
    [m.at_ market, b.at_ cleo, a.at_ ann] := by puts

theorem to_reduced : Leads cutCleo (tradeMetas .three .one [.one]) [cleoKey, annKey] (tradeData [5000000])
    reduced := by
  have p := put_reduced cutCleo reduced.market reduced.ann reduced.cleo
  refine trade_step small_cutCleo .three .one [.one] [5000000] (by decide +kernel) (by decide) (by decide)
    reducedMoves reduced_computed
    (List.forall_mem_cons.mpr ⟨⟨market_in, rfl, rfl⟩, List.forall_mem_cons.mpr
      ⟨⟨of_in (w := cutCleo) .three, rfl, rfl⟩,
        List.forall_mem_singleton.mpr ⟨of_in (w := cutCleo) .one, rfl, rfl⟩⟩⟩) rfl p.1 p.2

/-! ## The way -/

theorem goes_taken : Goes dep nothingYet (cutAt 1011 1011 1090000) :=
  let ⟨_, path⟩ := way_withMarket.trans way_taken
  cut_first ▸ ⟨_, path_mono (fun _ _ _ good => good.2) path⟩

theorem goes_cutTop : Goes dep nothingYet cutTop := by
  have a := (goes_taken.wait (c := cutAt 1013 1011 1090000) (by decide) rfl).leads to_cut1
  have b := (a.wait (c := cutAt 1015 1013 1177200) (by decide) rfl).leads to_cut2
  have c := (b.wait (c := cutAt 1017 1015 1271376) (by decide) rfl).leads to_cut3
  have d := (c.wait (c := cutAt 1019 1017 1373086) (by decide) rfl).leads to_cut4
  have e := (d.wait (c := cutAt 1021 1019 1482932) (by decide) rfl).leads to_cut5
  exact (e.wait (c := cutAt 1023 1021 1601566) (by decide) rfl).leads to_cut6

theorem goes_reduced : Goes dep nothingYet reduced :=
  (((goes_cutTop.leads to_cutBroke).leads to_cutAnn).leads to_cutCleo).leads to_reduced

/-- The side that a bankruptcy cut: the market is active, the longs have a factor below one, and a refresh and a
reducing trade have gone through on it. -/
theorem cut_side_works : Reached Percolator.Core.program dep (chain reduced) ∧
    (marketAt (chain reduced) market).status = STATUS_ACTIVE ∧
    (marketAt (chain reduced) market).factorLong < FACTOR_ONE ∧
    (marketAt (chain reduced) market).oiLong = 6120390 := by
  refine ⟨goes_reduced.reached, ?_⟩
  rw [market_of reduced]
  simp only [reduced, cutMarket, marketOf, marketWith, poolWords, market_read]
  decide +kernel

end Percolator.Core.Proofs.Story

#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Core.Proofs.Story."
