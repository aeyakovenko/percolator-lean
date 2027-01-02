import Percolator.Core.Proofs.HeldTrade
import Percolator.Core.Proofs.TakeoverFine
import Percolator.Core.Proofs.TakeoverTable

/-!
# In a market that was never cut a takeover leaves every contract with a holder

A takeover is a fill between the loser and the taker, and the top-ups after it move only locks.
-/
set_option autoImplicit false

namespace Percolator.Core.Proofs.Lent

open LeanSVM LeanSVM.Verify Percolator Percolator.Core
open Percolator.Core.Audit Percolator.Core.Audit.Positions Percolator.Core.Audit.Headline
open Percolator.Core.Audit.TradeText
open Percolator.Core.Audit.TakeoverText (Hit)
open Percolator.Core.Impl.TradeFill
open Percolator.Core.Proofs.TradeDone
open Percolator.Core.Proofs.TakeoverDone
open Percolator.Core.Proofs.TradeEffects (Whole)

private theorem factor_one {f : UInt64} (h : f.toNat = Audit.FACTOR_ONE) : f = FACTOR_ONE := UInt64.toNat_inj.mp h

attribute [local irreducible] exactOn TradeDone.read TradeDone.bookOf marketAt

/-- **A takeover keeps every contract with a holder** in a market that stays uncut. -/
theorem held_taken {h : Hit} (done : TakeoverDone.Done h) (sane : Sane h.before h.pid h.dex)
    (saneAfter : Sane h.after h.pid h.dex) (k : Pubkey)
    (old : MarketOf h.before h.pid h.dex k → Uncut (marketAt h.before k))
    (new : MarketOf h.after h.pid h.dex k → Uncut (marketAt h.after k))
    (was : Held h.before h.pid h.dex k) : Held h.after h.pid h.dex k := by
  intro is
  have before : MarketOf h.before h.pid h.dex k := (TakeoverDone.kinds_after done sane k).1.mp is
  have sizesApart : Rec.Portfolio.accountSize.toNat ≠ Rec.Market.size.toNat := by decide
  have other (p : Pubkey) (pfl : PortfolioOf h.before h.pid h.dex p) (a : p ≠ h.loser) (b : p ≠ h.taker) :
      h.after.acctOrEmpty p = h.before.acctOrEmpty p := by
    refine TakeoverDone.stranger done a b fun e => ?_
    have isM := done.records.2.2
    rw [← e] at isM
    exact sizesApart (pfl.2.1.symm.trans isM.2.1)
  by_cases traded : k = h.market
  rotate_left
  · have marketSame : h.after.acctOrEmpty k = h.before.acctOrEmpty k := by
      refine TakeoverDone.stranger done (fun e => ?_) (fun e => ?_) traded
      · exact sizesApart ((e ▸ done.records.1).2.1.symm.trans before.2.1)
      · exact sizesApart ((e ▸ done.records.2.1).2.1.symm.trans before.2.1)
    refine held_keeps was (fun _ => ⟨before, ?_, ?_⟩) old new (fun p => ?_) is
    · unfold marketAt
      rw [marketSame]
    · unfold marketAt
      rw [marketSame]
    have pfl := (TakeoverDone.kinds_after done sane p).2.1
    have same (isP : PortfolioOf h.before h.pid h.dex p) : held h.after p k = held h.before p k := by
      have positionsOf (c : Chain) : held c p k = (legsIn c p k).filter (·.side ≠ SIDE_FLAT) := by
        unfold held sided legsIn
        rw [List.filter_filter, List.filter_filter]
        exact List.filter_congr fun x _ => Bool.and_comm _ _
      by_cases two : p = h.loser ∨ p = h.taker
      · rw [positionsOf, positionsOf, (TakeoverDone.party done two).2.2.1 k traded]
      · have acct := other p isP (fun e => two (.inl e)) fun e => two (.inr e)
        unfold held sided positions
        rw [acct]
    exact ⟨fun isP _ => ⟨pfl.mpr isP, same isP⟩, fun isP _ => ⟨pfl.mp isP, same (pfl.mp isP)⟩⟩
  subst traded
  obtain ⟨gains, other_, o, b, fd⟩ := TakeoverDone.filled done sane
  obtain ⟨two, who⟩ := TakeoverDone.buyer_seller done
  have isB : PortfolioOf h.before h.pid h.dex h.buyer ∧ PortfolioOf h.before h.pid h.dex h.seller := by
    rcases who with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [h1, h2]
    · exact ⟨done.records.1, done.records.2.1⟩
    · exact ⟨done.records.2.1, done.records.1⟩
  have u := old before
  have u' := new is
  have so := TakeoverDone.sound done sane b.fee
  have start (p : Pubkey) (one : p = h.loser ∨ p = h.taker) (w : Whole (TradeDone.read h.before p h.market)) :
      Whole (h.start b.fee p) ∧ (h.start b.fee p).long = (TradeDone.read h.before p h.market).long ∧
        (h.start b.fee p).short = (TradeDone.read h.before p h.market).short := by
    obtain ⟨lock, e⟩ := TakeoverDone.start_eq h b.fee one done.two
    rw [e]
    exact ⟨w, rfl, rfl⟩
  have result := held_pair sane saneAfter two isB (fun p => (TakeoverDone.kinds_after done sane p).2.1)
    (fun p isP n m => by
      rcases who with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact other p isP (h1 ▸ n) (h2 ▸ m)
      · exact other p isP (h2 ▸ m) (h1 ▸ n)) u u' (fun wa wb => by
      have oneB : h.buyer = h.loser ∨ h.buyer = h.taker := TakeoverDone.buyer_is h
      have oneS : h.seller = h.loser ∨ h.seller = h.taker := TakeoverDone.seller_is h
      obtain ⟨sa, la, sha⟩ := start _ oneB wa
      obtain ⟨sb, lb, shb⟩ := start _ oneS wb
      have bookFactors : (TradeDone.bookOf h.m).long.factor = FACTOR_ONE ∧
          (TradeDone.bookOf h.m).short.factor = FACTOR_ONE := by
        unfold TradeDone.bookOf
        exact ⟨factor_one u.1, factor_one u.2⟩
      obtain ⟨wa', wb', long, short⟩ :=
        Proofs.TradeEffects.fill_whole fd.run so bookFactors.1 bookFactors.2 sa sb
      have parts_ : Percolator.PARTS.toNat = Audit.PARTS := rfl
      rw [parts_, la, lb] at long
      rw [parts_, sha, shb] at short
      have sides := Proofs.TradeEffects.one_side_after fd.run so
      have market : marketAt h.after h.market = marketWith h.m o.m := fd.market.2
      have oiL : (marketAt h.after h.market).oiLong = o.m.long.contracts := by rw [market]; rfl
      have oiS : (marketAt h.after h.market).oiShort = o.m.short.contracts := by rw [market]; rfl
      have booked : (TradeDone.bookOf h.m).long.contracts = (marketAt h.before h.market).oiLong ∧
          (TradeDone.bookOf h.m).short.contracts = (marketAt h.before h.market).oiShort := by
        unfold TradeDone.bookOf
        exact ⟨rfl, rfl⟩
      rw [booked.1, ← oiL] at long
      rw [booked.2, ← oiS] at short
      -- the top-ups move only locks
      have topX : o.x.long = b.x.long ∧ o.x.short = b.x.short ∧ o.x.factor = b.x.factor := by
        have e := fd.steps.loser.2.2
        rw [(Prod.mk.inj e).2]
        exact ⟨rfl, rfl, rfl⟩
      have topY : o.y.long = b.y.long ∧ o.y.short = b.y.short ∧ o.y.factor = b.y.factor := by
        have e := fd.steps.taker.2.2
        rw [(Prod.mk.inj e).2]
        exact ⟨rfl, rfl, rfl⟩
      have after (p : Pubkey) (one : p = h.loser ∨ p = h.taker) (z : Position)
          (is_ : z = if p = h.loser then b.x else b.y) (oneSide : z.long = 0 ∨ z.short = 0) (w : Whole z) :
          (TradeDone.read h.after p h.market).long = z.long ∧ (TradeDone.read h.after p h.market).short = z.short ∧
            WholeAt h.after p h.market := by
        have kept (v : Position) (long : v.long = z.long) (short : v.short = z.short) (factor : v.factor = z.factor)
            (stored : Stored h.after p h.market h.m.marketId v) :
            (TradeDone.read h.after p h.market).long = z.long ∧ (TradeDone.read h.after p h.market).short = z.short ∧
              WholeAt h.after p h.market := by
          have whole : Whole v := by
            unfold Whole
            rw [long, short, factor]
            exact w
          have := read_stored stored (by rwa [long, short]) whole
          rwa [long, short] at this
        by_cases loser : p = h.loser
        · rw [ite_eq_left loser] at is_
          subst is_
          exact kept o.x topX.1 topX.2.1 topX.2.2 (loser ▸ fd.loser.here)
        · rw [ite_eq_right loser] at is_
          subst is_
          exact kept o.y topY.1 topY.2.1 topY.2.2 (one.resolve_left loser ▸ fd.taker.here)
      have ends : (if h.pos.long = 0 then b.x else b.y) = (if h.buyer = h.loser then b.x else b.y) ∧
          (if h.pos.long = 0 then b.y else b.x) = (if h.seller = h.loser then b.x else b.y) := by
        have n : h.taker ≠ h.loser := done.two.symm
        unfold Hit.buyer Hit.seller
        by_cases c : h.pos.long = 0
        · simp only [c, ↓reduceIte, n, and_self]
        · simp only [c, ↓reduceIte, n, and_self]
      have a1 := after _ oneB _ ends.1 sides.1 wa'
      have a2 := after _ oneS _ ends.2 sides.2 wb'
      refine ⟨a1.2.2, a2.2.2, ?_, ?_⟩
      · rw [a1.1, a2.1]
        exact long
      · rw [a1.2.1, a2.2.1]
        exact short) is was before
  exact ⟨fun p pfl l inside here => result.1 p pfl l inside here, result.2⟩

end Percolator.Core.Proofs.Lent
