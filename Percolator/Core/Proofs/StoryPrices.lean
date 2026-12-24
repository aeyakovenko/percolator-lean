import Percolator.Core.Proofs.StoryPaid

/-!
# One history of Core: the two prices
-/
set_option autoImplicit false

namespace Percolator.Core.Proofs.Story

open LeanSVM LeanSVM.Verify Percolator Percolator.Core Percolator.Core.Audit

theorem small_nextSlot : Small nextSlot := small_of (by decide +kernel)
theorem small_later : Small later := small_of (by decide +kernel)

/-- The market with a new price, and what follows from it. -/
def repriced (slot price owed long short : UInt64) (m : Rec.Market) : Rec.Market :=
  { m with
    markPrice := price, lastOracleSlot := slot, fundingOwed := owed, kLong := long, kShort := short,
    remLong := 0, remShort := 0 }

theorem first_record : repriced 1001 1000000 4611686018427387904 4611686028427387904 4611686008427387904
    (Rec.Market.readBytes nextSlot.market.data) = Rec.Market.readBytes priced.market.data := by market_record

theorem second_record : repriced 1010 1080000 4611686018427387904 4611686029227387904 4611686007627387904
    (Rec.Market.readBytes later.market.data) = Rec.Market.readBytes moved.market.data := by market_record

theorem price_numbers {w : World} (small : Small w) (x : Which) (new : UInt64) {owed long short : UInt64}
    (h1 : UInt64.ofNat (PREM_ZERO.toNat + (priceCall small x new).left).toNat = owed)
    (h2 : UInt64.ofNat (priceCall small x new).kLong.toNat = long)
    (h3 : UInt64.ofNat (priceCall small x new).kShort.toNat = short)
    (h4 : (priceCall small x new).new = new)
    (h5 : UInt64.ofNat (priceCall small x new).remLong.toNat = 0)
    (h6 : UInt64.ofNat (priceCall small x new).remShort.toNat = 0) {b : Body}
    (record : repriced w.slot new owed long short (Rec.Market.readBytes (w.mkt x).data) =
      Rec.Market.readBytes b.data) : let d := priceCall small x new
    { d.mkt.before with
      markPrice := d.new, lastOracleSlot := d.c.slot
      fundingOwed := UInt64.ofNat (PREM_ZERO.toNat + d.left).toNat
      kLong := UInt64.ofNat d.kLong.toNat, kShort := UInt64.ofNat d.kShort.toNat
      remLong := UInt64.ofNat d.remLong.toNat, remShort := UInt64.ofNat d.remShort.toNat } =
      Rec.Market.readBytes b.data := by
  subst h1 h2 h3
  dsimp only
  rw [h4, h5, h6]
  have was : (priceCall small x new).mkt.before = Rec.Market.readBytes (w.mkt x).data :=
    congrArg (fun a : ChainAcct => Rec.Market.readBytes a.data) (holds (mkt_in x))
  rw [was]
  exact record

instance (n : Nat) : Decidable (Audit.Fits n) := inferInstanceAs (Decidable (n < 2 ^ 64))

/-- A story's market is within the program's limits. -/
macro "limits" : tactic => `(tactic| (unfold Positions.Limits Positions.Lending; decide +kernel))

theorem first_allowed : (priceCall small_nextSlot .one 1000000).Allowed := by
  refine ⟨rfl, ?_, rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals decided

theorem second_allowed : (priceCall small_later .one 1080000).Allowed := by
  refine ⟨rfl, ?_, rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals decided

theorem to_priced : Leads nextSlot (priceMetas .one) [priceKey] (priceData 1000000) priced :=
  price_step small_nextSlot .one priced.market ⟨by decide +kernel, by decide +kernel⟩ ⟨rfl, rfl, by decide⟩ 1000000
    (by limits) first_allowed (price_numbers _ _ _ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) first_record)

theorem to_moved : Leads later (priceMetas .one) [priceKey] (priceData 1080000) moved :=
  price_step small_later .one moved.market ⟨by decide +kernel, by decide +kernel⟩ ⟨rfl, rfl, by decide⟩ 1080000
    (by limits) second_allowed (price_numbers _ _ _ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) second_record)

end Percolator.Core.Proofs.Story

#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Core.Proofs.Story."
