import Percolator.Core.Proofs.SaneLimits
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

attribute [local irreducible] TradeDone.read bookOf marketAt in
theorem sound {h : Hit} (done : Done h) (sane : Sane h.before h.pid h.dex) (fee : UInt64) :
    Sound (bookOf h.m) (h.start fee h.buyer) (h.start fee h.seller) := by
  have b := buyer_is h
  have s := seller_is h
  obtain ⟨lb, eb⟩ := start_eq h fee b done.two
  obtain ⟨ls, es⟩ := start_eq h fee s done.two
  rw [eb, es]
  have u := numbers_of done sane b
  have v := numbers_of done sane s
  have bu := TakeoverMoney.both_within u.oneSide u.fit
  have bv := TakeoverMoney.both_within v.oneSide v.fit
  generalize read h.before h.buyer h.market = x at u v bu bv ⊢
  generalize read h.before h.seller h.market = y at u v bu bv ⊢
  generalize bookOf h.m = m at u v bu bv ⊢
  exact ⟨⟨u.oneSide, v.oneSide⟩, bu.1, bu.2, bv.1, bv.2⟩

end Percolator.Core.Proofs.TakeoverDone
