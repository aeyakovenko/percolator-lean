import Percolator.Core.Proofs.DexSol
import Percolator.Core.Proofs.Claim
import Percolator.Core.Proofs.SaneStep
import Percolator.Core.Proofs.Words

/-! # Ops 16 and 17 keep `Sane` -/
set_option autoImplicit false

namespace Percolator.Core.Proofs.EndSane
open LeanSVM LeanSVM.Verify
open Percolator Percolator.Core Percolator.Core.Audit Percolator.Core.Audit.Positions
open Percolator.Core.Audit.Resolve Percolator.Core.Proofs.SaneStep
open Percolator.Core.Audit (positionIn)

theorem same_places {c c' : Chain} {p : Pubkey}
    (h : ∀ j < 8, positionIn (c'.acctOrEmpty p).data j = positionIn (c.acctOrEmpty p).data j) :
    positions c' p = positions c p := by
  unfold positions
  exact congrArg (List.filter _) (List.map_congr_left fun j hj => h j (List.mem_range.mp hj))

/-- A market is never a portfolio: the lengths differ. -/
theorem not_portfolio {c : Chain} {pid dex k : Pubkey} (size : (c.acctOrEmpty k).data.size = Rec.Market.size.toNat) :
    ¬ PortfolioOf c pid dex k := fun p => absurd (size.symm.trans p.2.1) (by decide)

theorem not_market {c : Chain} {pid dex k : Pubkey} (size : (c.acctOrEmpty k).data.size =
    Rec.Portfolio.accountSize.toNat) :
    ¬ MarketOf c pid dex k := fun p => absurd (size.symm.trans p.2.1) (by decide)

theorem le_sum_mem {n : Nat} {l : List Nat} (h : n ∈ l) : n ≤ l.sum := by
  induction l with
  | nil => exact absurd h List.not_mem_nil
  | cons a l ih =>
    rw [List.sum_cons]
    rcases List.mem_cons.mp h with rfl | h
    · exact Nat.le_add_right _ _
    · exact Nat.le_trans (ih h) (Nat.le_add_left _ _)

/-- A position of one portfolio counts in what that portfolio holds. -/
theorem open_counts {c : Chain} {p k : Pubkey} {l : Rec.Leg} (mem : l ∈ positions c p) (at_ : l.market = k)
    (notFlat : l.side ≠ SIDE_FLAT) : 1 ≤ heldIn c [p] k (fun l => if l.side = SIDE_FLAT then 0 else 1) := by
  have listed : 1 ∈ ((positions c p).filter (·.market = k)).map fun l => if l.side = SIDE_FLAT then 0 else 1 :=
    List.mem_map.mpr ⟨l, List.mem_filter.mpr ⟨mem, by simpa using at_⟩, by rw [ite_eq_right notFlat]⟩
  have le := le_sum_mem listed
  simpa [heldIn] using le

/-! ## Op 16 -/

theorem resolve_sane (d : ResolveCall) (ok : d.ok) (dex : Pubkey) (sane : Sane d.c d.pid dex) :
    Sane d.after d.pid dex := by
  obtain ⟨_, _, _, record, winding, _, _, _, _, noLegs, _⟩ := resolve_onlyIf d ok
  obtain ⟨after, data, record', only⟩ := resolve_effect d ok
  obtain ⟨sums, shapes, limits, rich⟩ := sane
  have same : ∀ k, k ≠ d.mkt.key → d.after.acctOrEmpty k = d.c.acctOrEmpty k := fun k ne =>
    d.after_of_onlyChanges ok only (by simpa using ne)
  have size : (d.c.acctOrEmpty d.mkt.key).data.size = Rec.Market.size.toNat := record.2.2.1
  have size' : (d.after.acctOrEmpty d.mkt.key).data.size = Rec.Market.size.toNat := record'.2.2.1
  have now : Rec.Market.readBytes (d.after.acctOrEmpty d.mkt.key).data = settled d.resolved := after
  have kept : (settled d.resolved).dex = d.mkt.before.dex ∧ (settled d.resolved).marketId = d.mkt.before.marketId ∧
      (settled d.resolved).holdersLong = d.mkt.before.holdersLong ∧
      (settled d.resolved).holdersShort = d.mkt.before.holdersShort ∧
      (settled d.resolved).totalPosPnl = d.mkt.before.totalPosPnl ∧
      (settled d.resolved).activeLegs = d.mkt.before.activeLegs ∧
      (settled d.resolved).oiLong = d.mkt.before.oiLong ∧ (settled d.resolved).oiShort = d.mkt.before.oiShort ∧
      (settled d.resolved).factorLong = d.mkt.before.factorLong ∧
      (settled d.resolved).factorShort = d.mkt.before.factorShort := by
    unfold settled Percolator.Core.Audit.Resolve.handOn
    split
    · split <;> exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    · exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  have marker : byteArrayReadU32 (d.after.acctOrEmpty d.mkt.key).data 0 =
      byteArrayReadU32 (d.c.acctOrEmpty d.mkt.key).data 0 := record'.2.2.2.trans record.2.2.2.symm
  -- which accounts are markets and portfolios does not change
  have markets : ∀ k, MarketOf d.after d.pid dex k ↔ MarketOf d.c d.pid dex k := fun k => by
    by_cases e : k = d.mkt.key
    · subst e
      have dexSame : (marketAt d.after d.mkt.key).dex = (marketAt d.c d.mkt.key).dex := by
        rw [show marketAt d.after d.mkt.key = _ from now]
        exact kept.1
      have owner : (d.after.acctOrEmpty d.mkt.key).owner = (d.c.acctOrEmpty d.mkt.key).owner :=
        record'.2.1.trans record.2.1.symm
      unfold MarketOf
      rw [dexSame, marker, owner, size', size]
    · simp only [MarketOf, marketAt, same k e]
  have portfolios : ∀ p, PortfolioOf d.after d.pid dex p ↔ PortfolioOf d.c d.pid dex p := fun p => by
    by_cases e : p = d.mkt.key
    · subst e
      exact ⟨fun h => absurd h (not_portfolio size'), fun h => absurd h (not_portfolio size)⟩
    · simp only [PortfolioOf, portfolioAt, same p e]
  have data_ : ∀ p, PortfolioOf d.c d.pid dex p → d.after.acctOrEmpty p = d.c.acctOrEmpty p := fun p h =>
    same p fun e => not_portfolio size (e ▸ h)
  have places : ∀ p, PortfolioOf d.c d.pid dex p → positions d.after p = positions d.c p := fun p h =>
    same_places fun j _ => by rw [data_ p h]
  have other : ∀ k, k ≠ d.mkt.key → marketAt d.after k = marketAt d.c k := fun k ne => by
    simp only [marketAt, same k ne]
  -- what a position needs of its market
  have rules : ∀ k, (marketAt d.after k).marketId = (marketAt d.c k).marketId := fun k => by
    by_cases e : k = d.mkt.key
    · subst e
      rw [show marketAt d.after d.mkt.key = _ from now]
      exact kept.2.1
    · rw [other k e]
  have sizes : ∀ k, (marketAt d.after k).oiLong = (marketAt d.c k).oiLong ∧
      (marketAt d.after k).oiShort = (marketAt d.c k).oiShort ∧
      (marketAt d.after k).factorLong = (marketAt d.c k).factorLong ∧
      (marketAt d.after k).factorShort = (marketAt d.c k).factorShort := fun k => by
    by_cases e : k = d.mkt.key
    · subst e
      rw [show marketAt d.after d.mkt.key = _ from now]
      exact kept.2.2.2.2.2.2
    · rw [other k e]
      exact ⟨rfl, rfl, rfl, rfl⟩
  refine ⟨fun ps once all k hk => ?_, fun p hp => ?_, fun k hk => ?_, fun k hk => ?_⟩
  · have all' := fun p hp => (portfolios p).mp (all p hp)
    have unheld : ∀ side, withoutHolder d.after ps k side = withoutHolder d.c ps k side := fun side =>
      unheld_same side (fun p hp => places p (all' p hp)) (sizes k)
    have held : ∀ f, heldIn d.after ps k f = heldIn d.c ps k f := fun f => by
      unfold heldIn
      exact congrArg List.sum (List.map_congr_left fun p hp => by rw [places p (all' p hp)])
    have old := sums ps once all' k ((markets k).mp hk)
    simp only [held, unheld]
    by_cases e : k = d.mkt.key
    · subst e
      have l : (marketAt d.after d.mkt.key).holdersLong = (marketAt d.c d.mkt.key).holdersLong ∧
          (marketAt d.after d.mkt.key).holdersShort = (marketAt d.c d.mkt.key).holdersShort ∧
          (marketAt d.after d.mkt.key).totalPosPnl = (marketAt d.c d.mkt.key).totalPosPnl ∧
          (marketAt d.after d.mkt.key).activeLegs = (marketAt d.c d.mkt.key).activeLegs := by
        rw [show marketAt d.after d.mkt.key = _ from now]
        exact ⟨kept.2.2.1, kept.2.2.2.1, kept.2.2.2.2.1, kept.2.2.2.2.2.1⟩
      rw [l.1, l.2.1, l.2.2.1, l.2.2.2]
      exact old
    · rw [other k e]
      exact old
  · have hp' := (portfolios p).mp hp
    obtain ⟨totals, free, once, each⟩ := shapes p hp'
    rw [data_ p hp', places p hp']
    refine ⟨totals, free, once, fun x hx => ?_⟩
    obtain ⟨a, b, c1, c2, c3, c4, c5, c6⟩ := each x hx
    have factor : sideFactor x (marketAt d.after x.market) = sideFactor x (marketAt d.c x.market) := by
      unfold sideFactor
      rw [(sizes _).2.2.1, (sizes _).2.2.2]
    refine ⟨(markets _).mpr a, b.trans (rules _).symm, c1, c2, c3, fun ne => factor ▸ c4 ne, fun notFlat => ?_, c6⟩
    by_cases e : x.market = d.mkt.key
    · exfalso
      have held := (sums [p] (by simp) (fun q hq => (List.mem_singleton.mp hq) ▸ hp') d.mkt.key (e ▸ a)).2.2.2.2.2
      have one := open_counts hx e notFlat
      have zero : (marketAt d.c d.mkt.key).activeLegs = 0 := noLegs
      rw [zero] at held
      exact absurd (Nat.le_trans one held) (by decide)
    · rw [other _ e]
      exact c5 notFlat
  · by_cases e : k = d.mkt.key
    · subst e
      have old := (limits d.mkt.key ((markets _).mp hk)).1
      have started : (marketAt d.after d.mkt.key).premiumSlot.toNat ≤ d.after.slot.toNat := by
        have s := (limits d.mkt.key ((markets _).mp hk)).2
        rw [show marketAt d.after d.mkt.key = _ from now]
        unfold settled Percolator.Core.Audit.Resolve.handOn
        split
        · split <;> exact Nat.le_trans s (Percolator.DexSol.later d ok)
        · exact Nat.le_trans s (Percolator.DexSol.later d ok)
      refine ⟨?_, started⟩
      rw [show marketAt d.after d.mkt.key = _ from now]
      have was : marketAt d.c d.mkt.key = d.mkt.before := rfl
      rw [was] at old
      have ratio : min d.mkt.before.realizedPool d.mkt.before.totalPosPnl ≤ d.mkt.before.totalPosPnl := by
        change (if d.mkt.before.realizedPool ≤ d.mkt.before.totalPosPnl then d.mkt.before.realizedPool
          else d.mkt.before.totalPosPnl) ≤ d.mkt.before.totalPosPnl
        split
        · assumption
        · exact UInt64.le_refl _
      unfold settled Percolator.Core.Audit.Resolve.handOn
      unfold ResolveCall.resolved
      obtain ⟨_, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12, c13, c14, c15, c16, c17, c18, c19, c20, c21, c22, -, -,
        keys⟩ := old
      have idle : STATUS_RESOLVED ≠ STATUS_ACTIVE := by decide
      split
      · split
        all_goals exact ⟨fun h => absurd h idle,
          c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12, c13, c14, c15, c16, c17, c18, c19, c20, c21, c22,
          fun _ => rfl, fun h => absurd h idle, keys.1, keys.2.1, .inr rfl, fun _ => rfl, ratio⟩
      · exact ⟨fun h => absurd h idle,
          c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12, c13, c14, c15, c16, c17, c18, c19, c20, c21, c22,
          fun _ => rfl, fun h => absurd h idle, keys.1, keys.2.1, .inr rfl, fun _ => rfl, ratio⟩
    · rw [other k e]
      exact ⟨(limits k ((markets k).mp hk)).1, Nat.le_trans (limits k ((markets k).mp hk)).2
          (Percolator.DexSol.later d ok)⟩
  · rcases hk with ⟨eDex, isDex⟩ | hk
    · exact dex_rich (rich k) eDex isDex (same k (ne_dex_size isDex size' (by decide)))
    have before := rich k (.inr (hk.imp (markets k).mp (portfolios k).mp))
    by_cases e : k = d.mkt.key
    · subst e
      change d.mkt.new.lamports ≠ 0
      rw [data.2.1]
      exact data.1
    · rw [same k e]
      exact before

/-! ## Op 17 -/

/-- Emptying one place leaves a part of the list of positions. -/
theorem filter_emptied (keep : Rec.Leg → Bool) (f g : Nat → Rec.Leg) (xs : List Nat)
    (h : ∀ j ∈ xs, g j = f j ∨ keep (g j) = false) :
    List.Sublist ((xs.map g).filter keep) ((xs.map f).filter keep) := by
  induction xs with
  | nil => exact List.Sublist.refl _
  | cons j xs ih =>
    have rest := ih fun k hk => h k (List.mem_cons_of_mem _ hk)
    simp only [List.map_cons, List.filter_cons]
    rcases h j List.mem_cons_self with same | gone
    · rw [same]
      split
      · exact rest.cons_cons _
      · exact rest
    · rw [gone, ite_eq_right Bool.false_ne_true]
      split
      · exact rest.cons _
      · exact rest

theorem claim_sane (d : ClaimCall) (ok : d.ok) (dex : Pubkey) (sane : Sane d.c d.pid dex) :
    Sane d.after d.pid dex := by
  obtain ⟨_, _, _, _, _, mktRec, pflRec, _, _, small, used, here, flat, raw, locked, _, gains, _, _⟩ :=
    claim_onlyIf d ok
  obtain ⟨pflAfter, mktAfter, emptied, others, mktData, pflData, mktRec', pflRec', only⟩ := claim_effect d ok
  obtain ⟨sums, shapes, limits, rich⟩ := sane
  have small : d.index < 8 := small
  have same : ∀ k, k ≠ d.mkt.key → k ≠ d.pfl.key → d.after.acctOrEmpty k = d.c.acctOrEmpty k := fun k a b =>
    d.after_of_onlyChanges ok only (by simp [a, b])
  have mSize : (d.c.acctOrEmpty d.mkt.key).data.size = Rec.Market.size.toNat := mktRec.2.2.1
  have mSize' : (d.after.acctOrEmpty d.mkt.key).data.size = Rec.Market.size.toNat := mktRec'.2.2.1
  have pSize : (d.c.acctOrEmpty d.pfl.key).data.size = Rec.Portfolio.accountSize.toNat := pflRec.2.2.1
  have pSize' : (d.after.acctOrEmpty d.pfl.key).data.size = Rec.Portfolio.accountSize.toNat := pflRec'.2.2.1
  have apart : d.pfl.key ≠ d.mkt.key := fun e => by
    rw [e] at pSize
    exact absurd (mSize.symm.trans pSize) (by decide)
  have now : Rec.Market.readBytes (d.after.acctOrEmpty d.mkt.key).data = settled d.paid := mktAfter
  have was : Rec.Market.readBytes (d.c.acctOrEmpty d.mkt.key).data = d.mkt.before := rfl
  have kept : (settled d.paid).dex = d.mkt.before.dex ∧ (settled d.paid).marketId = d.mkt.before.marketId ∧
      (settled d.paid).status = d.mkt.before.status ∧
      (settled d.paid).holdersLong = d.mkt.before.holdersLong ∧
      (settled d.paid).holdersShort = d.mkt.before.holdersShort ∧
      (settled d.paid).activeLegs = d.mkt.before.activeLegs ∧
      (settled d.paid).totalPosPnl = d.mkt.before.totalPosPnl - d.leg.posPnl ∧
      (settled d.paid).oiLong = d.mkt.before.oiLong ∧ (settled d.paid).oiShort = d.mkt.before.oiShort ∧
      (settled d.paid).factorLong = d.mkt.before.factorLong ∧
      (settled d.paid).factorShort = d.mkt.before.factorShort := by
    unfold settled Percolator.Core.Audit.Resolve.handOn
    split
    · split <;> exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    · exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  have marker : byteArrayReadU32 (d.after.acctOrEmpty d.mkt.key).data 0 =
      byteArrayReadU32 (d.c.acctOrEmpty d.mkt.key).data 0 := mktRec'.2.2.2.trans mktRec.2.2.2.symm
  -- the portfolio that was paid
  have head : portfolioAt d.after d.pfl.key =
      { portfolioAt d.c d.pfl.key with capital := d.pfl.before.capital + UInt64.ofNat d.pay } := pflAfter
  have pMarker : byteArrayReadU32 (d.after.acctOrEmpty d.pfl.key).data 0 =
      byteArrayReadU32 (d.c.acctOrEmpty d.pfl.key).data 0 := pflRec'.2.2.2.trans pflRec.2.2.2.symm
  have legHere : positionIn (d.c.acctOrEmpty d.pfl.key).data d.index = d.leg := rfl
  have legGone : positionIn (d.after.acctOrEmpty d.pfl.key).data d.index = noPosition := emptied
  have legKept : ∀ j < 8, j ≠ d.index →
      positionIn (d.after.acctOrEmpty d.pfl.key).data j = positionIn (d.c.acctOrEmpty d.pfl.key).data j := others
  -- which accounts are markets and portfolios does not change
  have markets : ∀ k, MarketOf d.after d.pid dex k ↔ MarketOf d.c d.pid dex k := fun k => by
    by_cases e : k = d.mkt.key
    · subst e
      have dexSame : (marketAt d.after d.mkt.key).dex = (marketAt d.c d.mkt.key).dex := by
        rw [show marketAt d.after d.mkt.key = _ from now]
        exact kept.1
      have owner : (d.after.acctOrEmpty d.mkt.key).owner = (d.c.acctOrEmpty d.mkt.key).owner :=
        mktRec'.2.1.trans mktRec.2.1.symm
      unfold MarketOf
      rw [dexSame, marker, owner, mSize', mSize]
    by_cases e' : k = d.pfl.key
    · subst e'
      exact ⟨fun h => absurd h (not_market pSize'), fun h => absurd h (not_market pSize)⟩
    · simp only [MarketOf, marketAt, same k e e']
  have portfolios : ∀ p, PortfolioOf d.after d.pid dex p ↔ PortfolioOf d.c d.pid dex p := fun p => by
    by_cases e : p = d.mkt.key
    · subst e
      exact ⟨fun h => absurd h (not_portfolio mSize'), fun h => absurd h (not_portfolio mSize)⟩
    by_cases e' : p = d.pfl.key
    · subst e'
      have owner : (d.after.acctOrEmpty d.pfl.key).owner = (d.c.acctOrEmpty d.pfl.key).owner :=
        pflRec'.2.1.trans pflRec.2.1.symm
      unfold PortfolioOf
      rw [head, pMarker, owner, pSize', pSize]
    · simp only [PortfolioOf, portfolioAt, same p e e']
  have market : ∀ k, MarketOf d.c d.pid dex k → (marketAt d.after k).marketId = (marketAt d.c k).marketId ∧
      (marketAt d.after k).status = (marketAt d.c k).status ∧
      (marketAt d.after k).holdersLong = (marketAt d.c k).holdersLong ∧
      (marketAt d.after k).holdersShort = (marketAt d.c k).holdersShort ∧
      (marketAt d.after k).activeLegs = (marketAt d.c k).activeLegs ∧
      ((marketAt d.after k).oiLong = (marketAt d.c k).oiLong ∧ (marketAt d.after k).oiShort = (marketAt d.c k).oiShort ∧
        (marketAt d.after k).factorLong = (marketAt d.c k).factorLong ∧
        (marketAt d.after k).factorShort = (marketAt d.c k).factorShort) := fun k hk => by
    by_cases e : k = d.mkt.key
    · subst e
      rw [show marketAt d.after d.mkt.key = _ from now]
      exact ⟨kept.2.1, kept.2.2.1, kept.2.2.2.1, kept.2.2.2.2.1, kept.2.2.2.2.2.1, kept.2.2.2.2.2.2.2⟩
    have e' : k ≠ d.pfl.key := fun h => not_market pSize (h ▸ hk)
    simp only [marketAt, same k e e', and_self]
  have others_ : ∀ q, q ≠ d.pfl.key → PortfolioOf d.c d.pid dex q → d.after.acctOrEmpty q = d.c.acctOrEmpty q :=
    fun q ne h => same q (fun e => not_portfolio mSize (e ▸ h)) ne
  have otherPositions : ∀ q, q ≠ d.pfl.key → PortfolioOf d.c d.pid dex q → positions d.after q = positions d.c q :=
    fun q ne h => same_places fun j _ => by rw [others_ q ne h]
  -- the sums of the paid portfolio
  have part_ : ∀ (k : Pubkey) (f : Rec.Leg → Nat), own d.after d.pfl.key k f + (if d.mkt.key = k then
      f d.leg else 0) = own d.c d.pfl.key k f := fun k f => by
    let before := part (d.c.acctOrEmpty d.pfl.key).data k f
    let after_ := fun j => if j = d.index then part (d.after.acctOrEmpty d.pfl.key).data k f j else before j
    have h := sum_change (a := before) (b := after_) small fun j ne => ite_eq_right ne
    have eq : (List.range 8).map (part (d.after.acctOrEmpty d.pfl.key).data k f) = (List.range 8).map after_ :=
      List.map_congr_left fun j hj => by
        by_cases e : j = d.index
        · exact (ite_eq_left e).symm
        · rw [show after_ j = before j from ite_eq_right e]
          simp only [before, part, legKept j (List.mem_range.mp hj) e]
    have a : before d.index = (if d.mkt.key = k then f d.leg else 0) := by
      simp only [before]
      unfold part
      rw [legHere]
      have u : d.leg.active ≠ 0 := used
      have m : d.leg.market = d.mkt.key := here
      simp only [ne_eq, u, not_false_eq_true, true_and, m]
    have b : after_ d.index = 0 := by
      simp only [after_, ite_eq_left]
      unfold part
      rw [legGone]
      exact ite_eq_right fun h => h.1 rfl
    rw [own_eq, own_eq, eq]
    rw [a, b] at h
    simp only [before] at h ⊢
    omega
  have isFlat : d.leg.side = SIDE_FLAT := flat
  refine ⟨fun ps once all k hk => ?_, fun p hp => ?_, fun k hk => ?_, fun k hk => ?_⟩
  · have hk' := (markets k).mp hk
    have all' := fun q hq => (portfolios q).mp (all q hq)
    have m := market k hk'
    have bound : ∀ (f : Rec.Leg → Nat) (T T' : Nat),
        (∀ qs : List Pubkey, qs.Nodup → (∀ q ∈ qs, PortfolioOf d.c d.pid dex q) → heldIn d.c qs k f ≤ T) →
        T ≤ (if d.mkt.key = k then f d.leg else 0) + T' → heldIn d.after ps k f ≤ T' := by
      intro f T T' before le
      by_cases isP : PortfolioOf d.c d.pid dex d.pfl.key
      · refine held_le (P := PortfolioOf d.c d.pid dex) (p := d.pfl.key) isP before otherPositions ?_ ps once all'
        have h := part_ k f
        omega
      have out : ¬ d.mkt.key = k := fun e => by
        subst e
        have dx : d.mkt.before.dex = dex := hk'.2.2.2
        have h : d.pfl.before.dex = d.mkt.before.dex := (claim_onlyIf d ok).2.2.2.2.2.2.2.1
        exact isP ⟨pflRec.2.1, pSize, pflRec.2.2.2, h.trans dx⟩
      have held : heldIn d.after ps k f = heldIn d.c ps k f := by
        unfold heldIn
        refine congrArg List.sum (List.map_congr_left fun q hq => ?_)
        rw [otherPositions q (fun e => isP (e ▸ all' q hq)) (all' q hq)]
      rw [ite_eq_right out, Nat.zero_add] at le
      rw [held]
      exact Nat.le_trans (before ps once all') le
    have zero : ∀ f : Rec.Leg → Nat, f d.leg = 0 →
        (if d.mkt.key = k then f d.leg else 0) = 0 := fun f h => by rw [h, ite_self]
    have flatUnits : ∀ side, side ≠ SIDE_FLAT → holds side d.leg = 0 := fun side ne => by
      unfold holds
      rw [isFlat]
      exact ite_eq_right (Ne.symm ne)
    -- the place that is emptied held no contract
    have unheld : ∀ side, side ≠ SIDE_FLAT → withoutHolder d.after ps k side = withoutHolder d.c ps k side :=
      fun side ne => by
        have whole : exactOn side (marketAt d.after k) = exactOn side (marketAt d.c k) := funext fun l => by
          unfold exactOn sideFactor
          rw [m.2.2.2.2.2.2.2.1, m.2.2.2.2.2.2.2.2]
        have flat0 : exactOn side (marketAt d.c k) d.leg = 0 := by
          unfold exactOn
          rw [isFlat]
          exact ite_eq_right (Ne.symm ne)
        have sum : ∀ p ∈ ps, (((positions d.after p).filter (·.market = k)).map (exactOn side (marketAt d.c k))).sum =
            (((positions d.c p).filter (·.market = k)).map (exactOn side (marketAt d.c k))).sum := fun p hp => by
          by_cases e : p = d.pfl.key
          rotate_left
          · rw [otherPositions p e (all' p hp)]
          subst e
          rw [exact_eq, exact_eq]
          refine congrArg List.sum (List.map_congr_left fun j hj => ?_)
          by_cases e : j = d.index
          · subst e
            dsimp only
            rw [legGone, legHere, ite_eq_right (fun h => h.1 rfl), flat0, ite_self]
          · dsimp only
            rw [legKept j (List.mem_range.mp hj) e]
        unfold withoutHolder
        dsimp only
        rw [m.2.2.2.2.2.1, m.2.2.2.2.2.2.1, whole, List.map_congr_left sum]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [m.2.2.1]
      exact bound _ _ _ (fun qs o a => (sums qs o a k hk').1) (by rw [zero _ (flatUnits _ (by decide))]; omega)
    · rw [m.2.2.2.1]
      exact bound _ _ _ (fun qs o a => (sums qs o a k hk').2.1) (by rw [zero _ (flatUnits _ (by decide))]; omega)
    · rw [unheld _ (by decide)]
      exact (sums ps once all' k hk').2.2.1
    · rw [unheld _ (by decide)]
      exact (sums ps once all' k hk').2.2.2.1
    · refine bound _ (marketAt d.c k).totalPosPnl.toNat _ (fun qs o a => (sums qs o a k hk').2.2.2.2.1) ?_
      by_cases e : d.mkt.key = k
      · subst e
        have t : (marketAt d.after d.mkt.key).totalPosPnl = d.mkt.before.totalPosPnl - d.leg.posPnl := by
          rw [show marketAt d.after d.mkt.key = _ from now]
          exact kept.2.2.2.2.2.2.1
        have t0 : (marketAt d.c d.mkt.key).totalPosPnl = d.mkt.before.totalPosPnl := rfl
        rw [ite_eq_left rfl, t, t0, UInt64.toNat_sub_of_le _ _ gains]
        omega
      · have e' : k ≠ d.pfl.key := fun h => not_market pSize (h ▸ hk')
        have r : marketAt d.after k = marketAt d.c k := by simp only [marketAt, same k (Ne.symm e) e']
        rw [r]
        omega
    · rw [m.2.2.2.2.1]
      refine bound _ _ _ (fun qs o a => (sums qs o a k hk').2.2.2.2.2) ?_
      rw [zero (fun l => if l.side = SIDE_FLAT then 0 else 1) (ite_eq_left isFlat)]
      omega
  · have hp' := (portfolios p).mp hp
    obtain ⟨exact_, free, once, each⟩ := shapes p hp'
    have old : ∀ x ∈ positions d.c p, MarketOf d.after d.pid dex x.market ∧
        x.marketId = (marketAt d.after x.market).marketId ∧ (x.side ≠ SIDE_FLAT ∨ 0 < x.posPnl) ∧
        (x.side = SIDE_FLAT ∨ x.side = SIDE_LONG ∨ x.side = SIDE_SHORT) ∧ (x.side = SIDE_FLAT ↔ x.qty = 0) ∧
        (x.side ≠ SIDE_FLAT → 0 < x.factor ∧ sideFactor x (marketAt d.after x.market) ≤ x.factor) ∧
        (x.side ≠ SIDE_FLAT → (marketAt d.after x.market).status ≠ STATUS_RESOLVED) ∧
        x.cachedMm.toNat ≤ 2 ^ 57 ∧ x.cachedIm.toNat ≤ 2 ^ 57 := fun x hx => by
      obtain ⟨a, b, c1, c2, c3, c4, c5, c6⟩ := each x hx
      have m := market _ a
      have factor : sideFactor x (marketAt d.after x.market) = sideFactor x (marketAt d.c x.market) := by
        unfold sideFactor
        rw [m.2.2.2.2.2.2.2.1, m.2.2.2.2.2.2.2.2]
      rw [m.1, m.2.1, factor]
      exact ⟨(markets _).mpr a, b, c1, c2, c3, c4, c5, c6⟩
    by_cases e : p = d.pfl.key
    · subst e
      have lockedGone : ∀ g : Rec.Leg → UInt64, g noPosition = 0 →
          g d.leg = 0 → sumOf g (d.after.acctOrEmpty d.pfl.key).data =
            sumOf g (d.c.acctOrEmpty d.pfl.key).data := fun g _ here0 => by
        rw [header_sum, header_sum]
        refine congrArg List.sum (List.map_congr_left fun j hj => ?_)
        unfold active
        by_cases e : j = d.index
        · subst e
          rw [legGone, legHere, ite_eq_left (show noPosition.active = 0 from rfl), here0]
          split <;> rfl
        · rw [legKept j (List.mem_range.mp hj) e]
      obtain ⟨t1, t2, t3, t4⟩ := exact_
      have zeros := t4 d.index small
      rw [legHere] at zeros
      obtain ⟨z1, z2, z3⟩ := zeros (.inr isFlat)
      have h1 : (Rec.Portfolio.readBytes (d.after.acctOrEmpty d.pfl.key).data).totalLockedMm =
          (Rec.Portfolio.readBytes (d.c.acctOrEmpty d.pfl.key).data).totalLockedMm := by
        have h := congrArg Rec.Portfolio.totalLockedMm head
        exact h
      have h2 : (Rec.Portfolio.readBytes (d.after.acctOrEmpty d.pfl.key).data).totalMm =
          (Rec.Portfolio.readBytes (d.c.acctOrEmpty d.pfl.key).data).totalMm := by
        have h := congrArg Rec.Portfolio.totalMm head
        exact h
      have h3 : (Rec.Portfolio.readBytes (d.after.acctOrEmpty d.pfl.key).data).totalIm =
          (Rec.Portfolio.readBytes (d.c.acctOrEmpty d.pfl.key).data).totalIm := by
        have h := congrArg Rec.Portfolio.totalIm head
        exact h
      refine ⟨⟨?_, ?_, ?_, fun j hj => ?_⟩, fun j hj z => ?_, ?_, fun x hx => ?_⟩
      · rw [h1, lockedGone _ rfl z1]
        exact t1
      · rw [h2, lockedGone _ rfl z2]
        exact t2
      · rw [h3, lockedGone _ rfl z3]
        exact t3
      · by_cases e : j = d.index
        · subst e
          rw [legGone]
          exact fun _ => ⟨rfl, rfl, rfl⟩
        · rw [legKept j hj e]
          exact t4 j hj
      · by_cases e : j = d.index
        · subst e
          exact legGone
        · rw [legKept j hj e] at z ⊢
          exact free j hj z
      all_goals
        have sub : List.Sublist (positions d.after d.pfl.key) (positions d.c d.pfl.key) := by
          unfold positions
          refine filter_emptied _ _ _ _ fun j hj => ?_
          by_cases e : j = d.index
          · subst e
            rw [legGone]
            exact .inr rfl
          · exact .inl (legKept j (List.mem_range.mp hj) e)
      · exact (sub.map _).nodup once
      · exact old x (sub.subset hx)
    · rw [others_ p e hp', otherPositions p e hp']
      exact ⟨exact_, free, once, old⟩
  · have hk' := (markets k).mp hk
    have old := (limits k hk').1
    have s := (limits k hk').2
    by_cases e : k = d.mkt.key
    · subst e
      have started : (marketAt d.after d.mkt.key).premiumSlot.toNat ≤ d.after.slot.toNat := by
        rw [show marketAt d.after d.mkt.key = _ from now]
        unfold settled Percolator.Core.Audit.Resolve.handOn
        split
        · split <;> exact Nat.le_trans s (Percolator.DexSol.later d ok)
        · exact Nat.le_trans s (Percolator.DexSol.later d ok)
      refine ⟨?_, started⟩
      rw [show marketAt d.after d.mkt.key = _ from now]
      rw [show marketAt d.c d.mkt.key = d.mkt.before from was] at old
      have resolved : d.mkt.before.status = STATUS_RESOLVED := (claim_onlyIf d ok).2.2.2.2.2.2.2.2.1
      have active : ¬ d.mkt.before.status = STATUS_ACTIVE := by
        rw [resolved]
        decide
      unfold settled Percolator.Core.Audit.Resolve.handOn
      unfold ClaimCall.paid
      obtain ⟨_, a2, a3, a4, a5, a6, a7, a8, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, stood_, none_, lent, -, keys⟩ := old
      -- without a price the market owes nothing, and nothing was paid
      have none_ : d.mkt.before.markPrice = 0 → d.mkt.before.oiLong = 0 ∧ d.mkt.before.oiShort = 0 ∧
          d.mkt.before.holdersLong = 0 ∧ d.mkt.before.holdersShort = 0 ∧ d.mkt.before.activeLegs = 0 ∧
          d.mkt.before.totalPosPnl - d.leg.posPnl = 0 := fun z => by
        obtain ⟨n1, n2, n3, n4, n5, n6⟩ := none_ z
        change d.mkt.before.totalPosPnl = 0 at n6
        have gain : d.leg.posPnl = 0 := UInt64.le_zero_iff.mp (n6 ▸ gains)
        exact ⟨n1, n2, n3, n4, n5, by rw [n6, gain]; rfl⟩
      split
      · split
        all_goals exact ⟨fun h => absurd h active, a2, a3, a4, a5, a6, a7, a8, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11,
          b12, stood_, none_, fun _ => lent resolved, fun h => absurd h active, keys.1, keys.2.1, .inr (lent resolved),
          fun _ => lent resolved, keys.2.2.2.2⟩
      · exact ⟨fun h => absurd h active, a2, a3, a4, a5, a6, a7, a8, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12,
          stood_, none_, fun _ => lent resolved, fun h => absurd h active, keys.1, keys.2.1, .inr (lent resolved),
          fun _ => lent resolved, keys.2.2.2.2⟩
    · have e' : k ≠ d.pfl.key := fun h => not_market pSize (h ▸ hk')
      have r : marketAt d.after k = marketAt d.c k := by simp only [marketAt, same k e e']
      rw [r]
      exact ⟨old, Nat.le_trans s (Percolator.DexSol.later d ok)⟩
  · rcases hk with ⟨eDex, isDex⟩ | hk
    · exact dex_rich (rich k) eDex isDex
        (same k (ne_dex_size isDex mSize' (by decide)) (ne_dex_size isDex pSize' (by decide)))
    have before := rich k (.inr (hk.imp (markets k).mp (portfolios k).mp))
    by_cases e : k = d.mkt.key
    · subst e
      change d.mkt.new.lamports ≠ 0
      rw [mktData.2.1]
      exact mktData.1
    by_cases e' : k = d.pfl.key
    · subst e'
      change d.pfl.new.lamports ≠ 0
      rw [pflData.2.1]
      exact pflData.1
    · rw [same k e e']
      exact before

end Percolator.Core.Proofs.EndSane
