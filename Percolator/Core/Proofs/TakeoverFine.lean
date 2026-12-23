import Percolator.Core.Proofs.TakeoverFilled

/-!
# The records give the calculation what `TakeoverMoney.facts` asks for

So an accepted takeover has all of its facts.
-/
set_option autoImplicit false

namespace Percolator.Core.Proofs.TakeoverDone

open LeanSVM LeanSVM.Verify LeanSVM.Verify.Query LeanSVM.Verify.DslArith Percolator Percolator.Core
open Percolator.Core.Audit Percolator.Core.Audit.Positions Percolator.Core.Audit.TradeText
open Percolator.Core.Audit.TakeoverText (Hit)
open Percolator.Core.Impl.TradeFill
open Percolator.Core.Proofs.TradeDone (termsOf bookOf read purseOf one_record positionOf)
open Percolator.Core.Proofs.TradeReduces (asTrader)
open Percolator.Core.Proofs.TradeEffects (Sound heldOf)
open Percolator.Core.Proofs.TakeoverSteps (Input Output Between Steps)

/-- The two parties are portfolios of the dex, and they differ. -/
theorem Done.parties {h : Hit} (done : Done h) {p : Pubkey} (is : p = h.loser ∨ p = h.taker) :
    PortfolioOf h.before h.pid h.dex p ∧ UpToDate h.before p := by
  rcases is with rfl | rfl
  · exact ⟨done.records.1, done.upToDate.1⟩
  · exact ⟨done.records.2.1, done.upToDate.2⟩

theorem buyer_is (h : Hit) : h.buyer = h.loser ∨ h.buyer = h.taker := by
  unfold Hit.buyer
  split
  · exact .inl rfl
  · exact .inr rfl

theorem seller_is (h : Hit) : h.seller = h.loser ∨ h.seller = h.taker := by
  unfold Hit.seller
  split
  · exact .inr rfl
  · exact .inl rfl

theorem buyer_seller {h : Hit} (done : Done h) : h.buyer ≠ h.seller ∧
    (h.buyer = h.loser ∧ h.seller = h.taker ∨ h.buyer = h.taker ∧ h.seller = h.loser) := by
  unfold Hit.buyer Hit.seller
  split
  · exact ⟨done.two, .inl ⟨rfl, rfl⟩⟩
  · exact ⟨done.two.symm, .inr ⟨rfl, rfl⟩⟩

/-- The fill's positions are the records' but for the lock. -/
theorem start_eq (h : Hit) (fee : UInt64) {p : Pubkey} (is : p = h.loser ∨ p = h.taker) (ne : h.loser ≠ h.taker) :
    ∃ lock, h.start fee p = { read h.before p h.market with lock := lock } := by
  by_cases c : p = h.loser
  · refine ⟨(read h.before h.loser h.market).lock - fee, ?_⟩
    rw [c]
    unfold Hit.start Hit.pos
    rw [ite_eq_left rfl]
  · have t : p = h.taker := is.resolve_left c
    refine ⟨(read h.before h.taker h.market).lock, ?_⟩
    rw [t]
    unfold Hit.start Hit.tpos
    rw [ite_eq_right ne.symm]

theorem numbers_of {h : Hit} (done : Done h) (sane : Sane h.before h.pid h.dex) {p : Pubkey}
    (is : p = h.loser ∨ p = h.taker) : Numbers (termsOf h.m) (bookOf h.m) (read h.before p h.market) :=
  numbers sane (done.parties is).1 done.records.2.2 (done.parties is).2

theorem sound {h : Hit} (done : Done h) (sane : Sane h.before h.pid h.dex) (fee : UInt64) :
    Sound (bookOf h.m) (h.start fee h.buyer) (h.start fee h.seller) := by
  have isM := done.records.2.2
  have limits := sane.2.2.1 h.market isM
  obtain ⟨-, -, -, longCut, shortCut, -⟩ := limits
  have b := buyer_is h
  have s := seller_is h
  have one (p : Pubkey) (is : p = h.loser ∨ p = h.taker) := (numbers_of done sane is).oneSide
  obtain ⟨lb, eb⟩ := start_eq h fee b done.two
  obtain ⟨ls, es⟩ := start_eq h fee s done.two
  rw [eb, es]
  have two := (buyer_seller done).1
  have pb := (done.parties b).1
  have ps := (done.parties s).1
  have ob := one h.buyer b
  have os := one h.seller s
  generalize h.buyer = u at two pb ps ob os ⊢
  generalize h.seller = v at two ps os ⊢
  have nodup : [u, v].Nodup :=
    List.nodup_cons.mpr ⟨fun has => two (List.mem_singleton.mp has),
      List.nodup_cons.mpr ⟨List.not_mem_nil, List.nodup_nil⟩⟩
  have sums := sane.1 [u, v] nodup (fun q hq => by
    rcases List.mem_cons.mp hq with rfl | hq
    · exact pb
    · rw [List.mem_singleton.mp hq]
      exact ps) h.market isM
  have held (p : Pubkey) (is : PortfolioOf h.before h.pid h.dex p) :
      (TradeDone.read h.before p h.market).long.toNat =
        (((positions h.before p).filter (·.market = h.market)).map (Positions.units SIDE_LONG)).sum ∧
      (TradeDone.read h.before p h.market).short.toNat =
        (((positions h.before p).filter (·.market = h.market)).map (Positions.units SIDE_SHORT)).sum := by
    have e : (positions h.before p).filter (·.market = h.market) = legsIn h.before p h.market := rfl
    rw [e]
    unfold TradeDone.read
    rcases one_record (k := h.market) sane is with e | ⟨l, e, -, -⟩
    · simp only [e, List.map_nil, List.sum_nil]
      exact ⟨rfl, rfl⟩
    · simp only [e, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero, Positions.units,
        TradeDone.positionOf]
      exact ⟨by split <;> rfl, by split <;> rfl⟩
  have x := held u pb
  have y := held v ps
  unfold heldIn at sums
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero] at sums
  have l := sums.1
  have r := sums.2.1
  rw [← x.1, ← y.1] at l
  rw [← x.2, ← y.2] at r
  unfold Hit.m
  generalize TradeDone.read h.before u h.market = ru at l r ob os ⊢
  generalize TradeDone.read h.before v h.market = rv at l r os ⊢
  generalize marketAt h.before h.market = m at l r longCut shortCut ⊢
  exact ⟨⟨longCut, shortCut⟩, ⟨ob, os⟩, l, r⟩

/-- A market in which a position can be taken over has a price: without one nobody has a position there. -/
theorem priced {h : Hit} (done : Done h) (sane : Sane h.before h.pid h.dex) {gains other : UInt64} {o : Output}
    {b : Between} (f : Filled h gains other o b) (zero : h.m.markPrice = 0) : False := by
  have limits := sane.2.2.1 h.market done.records.2.2
  change Limits h.m at limits
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, none_, -⟩ := limits
  obtain ⟨-, -, long, short, -⟩ := none_ zero
  have part := UInt64.le_iff_toNat_le.mp (numbers_of done sane (.inl rfl)).part
  have held := f.steps.held
  have some := held.2
  have worth_ := TradeFill.worth_ok held.1
  have side : (TakeoverPiece.sideAt (bookOf h.m) h.pos).units = 0 := by
    unfold TakeoverPiece.sideAt
    split
    · exact long
    · exact short
  have empty : (h.pos.long + h.pos.short).toNat = 0 := by
    unfold Hit.pos at side ⊢
    rw [side] at part
    exact Nat.le_zero.mp part
  have z : (0 : UInt64).toNat = 0 := rfl
  change b.held.toNat = TradeSides.worth _ _ (h.pos.long + h.pos.short).toNat at worth_
  rw [empty, TakeoverPiece.worth_zero] at worth_
  rw [UInt64.lt_iff_toNat_lt, z, worth_] at some
  exact Nat.lt_irrefl 0 some

theorem fine {h : Hit} (done : Done h) (sane : Sane h.before h.pid h.dex) {gains other : UInt64} {o : Output}
    {b : Between} (f : Filled h gains other o b) : TakeoverMoney.Fine (inputOf h gains other) :=
  fine_of done sane (priced done sane f) gains other

/-- **The facts of the calculation, of an accepted takeover.** -/
theorem facts {h : Hit} (done : Done h) (sane : Sane h.before h.pid h.dex) {gains other : UInt64} {o : Output}
    {b : Between} (f : Filled h gains other o b) : TakeoverMoney.Facts (inputOf h gains other) o b :=
  TakeoverMoney.facts (fine done sane f) f.steps

end Percolator.Core.Proofs.TakeoverDone
