import Percolator.Core.Proofs.TakeoverFilled
import Percolator.Core.Proofs.TakeoverMoney

/-!
# The records give the calculation what `TakeoverMoney.facts` asks for

So an accepted takeover has all of its facts.
-/
set_option autoImplicit false

namespace Percolator.Core.Proofs.TakeoverDone

open LeanSVM LeanSVM.Verify LeanSVM.Verify.Query LeanSVM.Verify.DslArith Percolator Percolator.Core
open Percolator.Core.Audit Percolator.Core.Audit.Positions Percolator.Core.Audit.TradeText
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
    unfold Hit.start Hit.x
    rw [ite_eq_left rfl]
  · have t : p = h.taker := is.resolve_left c
    refine ⟨(read h.before h.taker h.market).lock, ?_⟩
    rw [t]
    unfold Hit.start Hit.y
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
  have side : (TakeoverPiece.sideAt (bookOf h.m) h.x).units = 0 := by
    unfold TakeoverPiece.sideAt
    split
    · exact long
    · exact short
  have empty : (h.x.long + h.x.short).toNat = 0 := by
    unfold Hit.x at side ⊢
    rw [side] at part
    exact Nat.le_zero.mp part
  have z : (0 : UInt64).toNat = 0 := rfl
  change b.held.toNat = TradeSides.worth _ _ (h.x.long + h.x.short).toNat at worth_
  rw [empty, TakeoverPiece.worth_zero] at worth_
  rw [UInt64.lt_iff_toNat_lt, z, worth_] at some
  exact Nat.lt_irrefl 0 some

/-- The portfolio has this position of an up to date market in its sums, and the other locks are within their
    margins. -/
theorem holds_of {c : Chain} {pid dex p : Pubkey} (sane : Sane c pid dex) (is : PortfolioOf c pid dex p)
    (up : UpToDate c p) (k : Pubkey) : TakeoverMoney.Holds (purseOf c p) (read c p k) := by
  have sums := (sane.2.1 p is).1
  have part (f : Rec.Leg → UInt64) : sumOf f (c.acctOrEmpty p).data = ((positions c p).map fun l => (f l).toNat).sum :=
    Proofs.PortfolioThen.active_sum f _
  obtain ⟨locked, mm, im, -⟩ := sums
  rw [part] at locked mm im
  have under : ∀ l ∈ positions c p, l.lockedMm.toNat ≤ l.cachedMm.toNat := fun l mem =>
    UInt64.le_iff_toNat_le.mp (up.2.1 l mem).2
  have split : ∀ (l : List Rec.Leg), (∀ x ∈ l, x.lockedMm.toNat ≤ x.cachedMm.toNat) → ∀ x ∈ l,
      (l.map fun y => y.lockedMm.toNat).sum + x.cachedMm.toNat ≤
        (l.map fun y => y.cachedMm.toNat).sum + x.lockedMm.toNat ∧
      x.lockedMm.toNat ≤ (l.map fun y => y.lockedMm.toNat).sum ∧
      x.cachedMm.toNat ≤ (l.map fun y => y.cachedMm.toNat).sum ∧
      x.cachedIm.toNat ≤ (l.map fun y => y.cachedIm.toNat).sum := by
    intro l all x mem
    induction l with
    | nil => cases mem
    | cons a l ih =>
      have le : (l.map fun y => y.lockedMm.toNat).sum ≤ (l.map fun y => y.cachedMm.toNat).sum := by
        have rest : ∀ y ∈ l, y.lockedMm.toNat ≤ y.cachedMm.toNat := fun y h => all y (List.mem_cons_of_mem _ h)
        clear ih mem all
        induction l with
        | nil => exact Nat.le_refl _
        | cons b l ih =>
          have h := rest b List.mem_cons_self
          have := ih fun y m => rest y (List.mem_cons_of_mem _ m)
          simp only [List.map_cons, List.sum_cons]
          omega
      have ha := all a List.mem_cons_self
      simp only [List.map_cons, List.sum_cons]
      rcases List.mem_cons.mp mem with rfl | mem
      · omega
      · obtain ⟨h1, h2, h3, h4⟩ := ih (fun y h => all y (List.mem_cons_of_mem _ h)) mem
        omega
  unfold TradeDone.read
  rcases one_record (k := k) sane is with e | ⟨l, e, mem, -⟩
  · rw [e]
    have z : (0 : UInt64).toNat = 0 := rfl
    refine ⟨rfl, ?_, ?_, ?_, ?_⟩
    · exact Nat.zero_le _
    · exact Nat.zero_le _
    · exact Nat.zero_le _
    · change (portfolioAt c p).totalLockedMm.toNat + 0 ≤ (portfolioAt c p).totalMm.toNat + 0
      rw [show (portfolioAt c p).totalLockedMm.toNat = _ from locked,
        show (portfolioAt c p).totalMm.toNat = _ from mm]
      have le : ∀ (l : List Rec.Leg), (∀ x ∈ l, x.lockedMm.toNat ≤ x.cachedMm.toNat) →
          (l.map fun y => y.lockedMm.toNat).sum ≤ (l.map fun y => y.cachedMm.toNat).sum := by
        intro l all
        induction l with
        | nil => exact Nat.le_refl _
        | cons b l ih =>
          have h := all b List.mem_cons_self
          have := ih fun y m => all y (List.mem_cons_of_mem _ m)
          simp only [List.map_cons, List.sum_cons]
          omega
      have := le _ under
      omega
  · rw [e]
    obtain ⟨h1, h2, h3, h4⟩ := split _ under l mem
    refine ⟨rfl, ?_, ?_, ?_, ?_⟩
    · change l.lockedMm.toNat ≤ (portfolioAt c p).totalLockedMm.toNat
      rw [show (portfolioAt c p).totalLockedMm.toNat = _ from locked]
      exact h2
    · change l.cachedMm.toNat ≤ (portfolioAt c p).totalMm.toNat
      rw [show (portfolioAt c p).totalMm.toNat = _ from mm]
      exact h3
    · change l.cachedIm.toNat ≤ (portfolioAt c p).totalIm.toNat
      rw [show (portfolioAt c p).totalIm.toNat = _ from im]
      exact h4
    · change (portfolioAt c p).totalLockedMm.toNat + l.cachedMm.toNat ≤
        (portfolioAt c p).totalMm.toNat + l.lockedMm.toNat
      rw [show (portfolioAt c p).totalLockedMm.toNat = _ from locked,
        show (portfolioAt c p).totalMm.toNat = _ from mm]
      exact h1

theorem fine_mk {t : Impl.TradeStep.Terms} {feeBps asks gains other : UInt64} {young : Bool} {m : Book}
    {x y : Position} {p q : Purse} (limits : Proofs.TradeReduces.InLimits t m) (mark : 0 < t.mark)
    (loser : Numbers t m x) (taker : Numbers t m y) (ph : TakeoverMoney.Holds p x) (qh : TakeoverMoney.Holds q y) :
    TakeoverMoney.Fine ⟨t, feeBps, asks, gains, young, other, m, x, y, p, q⟩ :=
  ⟨limits, mark, loser, taker, ph, qh⟩

/-- What `takeOver` was called with is what `TakeoverMoney.facts` asks for. -/
theorem fine {h : Hit} (done : Done h) (sane : Sane h.before h.pid h.dex) {gains other : UInt64} {o : Output}
    {b : Between} (f : Filled h gains other o b) : TakeoverMoney.Fine (h.input gains other) := by
  have nl := numbers_of done sane (.inl rfl)
  have nt := numbers_of done sane (.inr rfl)
  have price : 0 < h.m.markPrice := by
    refine UInt64.pos_iff_ne_zero.mpr fun zero => priced done sane f zero
  have limits : Limits h.m := sane.2.2.1 h.market done.records.2.2
  have hp : TakeoverMoney.Holds (purseOf h.before h.loser) h.x :=
    holds_of sane done.records.1 done.upToDate.1 h.market
  have hq : TakeoverMoney.Holds (purseOf h.before h.taker) h.y :=
    holds_of sane done.records.2.1 done.upToDate.2 h.market
  have nx : Numbers (termsOf h.m) (bookOf h.m) h.x := nl
  have ny : Numbers (termsOf h.m) (bookOf h.m) h.y := nt
  exact fine_mk (limits_of limits) price nx ny hp hq

/-- **The facts of the calculation, of an accepted takeover.** -/
theorem facts {h : Hit} (done : Done h) (sane : Sane h.before h.pid h.dex) {gains other : UInt64} {o : Output}
    {b : Between} (f : Filled h gains other o b) : TakeoverMoney.Facts (h.input gains other) o b :=
  TakeoverMoney.facts (fine done sane f) f.steps

end Percolator.Core.Proofs.TakeoverDone
