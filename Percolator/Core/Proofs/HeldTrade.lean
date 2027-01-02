import Percolator.Core.Proofs.HeldStep
import Percolator.Core.Proofs.HeldFill
import Percolator.Core.Proofs.TradeSentence11

/-!
# In a market that was never cut a trade leaves every contract with a holder

Both traders hold whole contracts before, and so after. The market counts on each side no more than before, less what the
two held and plus what they hold now. No side ever counts less than its holders have.
-/
set_option autoImplicit false

namespace Percolator.Core.Proofs.Lent

open LeanSVM LeanSVM.Verify Percolator Percolator.Core
open Percolator.Core.Audit Percolator.Core.Audit.Positions Percolator.Core.Audit.Headline
open Percolator.Core.Audit.TradeText
open Percolator.Core.Impl.TradeFill
open Percolator.Core.Proofs.TradeDone
open Percolator.Core.Proofs.TradeEffects (Whole)

/-- The exact sizes of `p` on one side of market `k`. -/
private def sizes (c : Chain) (k p : Pubkey) (side : UInt8) : Rat :=
  (((positions c p).filter (·.market = k)).map (exactOn side (marketAt c k))).sum

/-- The positions of `p` in market `k` are in whole contracts at factor one. -/
def WholeAt (c : Chain) (p k : Pubkey) : Prop :=
  ∀ l ∈ sided c p, l.market = k → l.factor.toNat = Audit.FACTOR_ONE ∧ Audit.PARTS ∣ l.qty.toNat

private theorem factor_eq {f : UInt64} (h : f.toNat = Audit.FACTOR_ONE) : f = FACTOR_ONE := UInt64.toNat_inj.mp h

/-- A position in whole contracts at factor one is worth its written size. -/
private theorem read_whole {c : Chain} {pid dex p k : Pubkey} (sane : Sane c pid dex) (is : PortfolioOf c pid dex p)
    (uncut : Uncut (marketAt c k)) (whole : WholeAt c p k) :
    Whole (TradeDone.read c p k) ∧ sizes c k p SIDE_LONG = ((TradeDone.read c p k).long.toNat : Rat) / (Audit.PARTS : Rat) ∧
      sizes c k p SIDE_SHORT = ((TradeDone.read c p k).short.toNat : Rat) / (Audit.PARTS : Rat) := by
  have d : SIDE_FLAT ≠ SIDE_LONG ∧ SIDE_FLAT ≠ SIDE_SHORT ∧ SIDE_SHORT ≠ SIDE_LONG ∧ SIDE_LONG ≠ SIDE_SHORT := by
    decide
  have nothing : ((0 : UInt64).toNat : Rat) / (Audit.PARTS : Rat) = 0 := by decide +kernel
  have legs : (positions c p).filter (·.market = k) = legsIn c p k := rfl
  unfold sizes TradeDone.read
  rcases one_record (k := k) sane is with e | ⟨l, e, mem, at_⟩
  · rw [legs, e]
    exact ⟨⟨fun h => h.elim (absurd rfl) (absurd rfl), Nat.dvd_zero _, Nat.dvd_zero _⟩, nothing.symm, nothing.symm⟩
  rw [legs, e]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Rat.add_zero]
  have values := ((sane.2.1 p is).2.2.2 l mem).2.2.2.1
  by_cases flat : l.side = SIDE_FLAT
  · have long : l.side ≠ SIDE_LONG := flat ▸ d.1
    have short : l.side ≠ SIDE_SHORT := flat ▸ d.2.1
    have pl : (positionOf l).long = 0 := ite_eq_right long
    have ps : (positionOf l).short = 0 := ite_eq_right short
    refine ⟨⟨fun h => ?_, by rw [pl]; exact Nat.dvd_zero _, by rw [ps]; exact Nat.dvd_zero _⟩, ?_, ?_⟩
    · rw [pl, ps] at h
      exact h.elim (absurd rfl) (absurd rfl)
    · rw [pl, nothing]
      exact ite_eq_right long
    · rw [ps, nothing]
      exact ite_eq_right short
  have inSided : l ∈ sided c p := List.mem_filter.mpr ⟨mem, decide_eq_true flat⟩
  obtain ⟨one, dvd⟩ := whole l inSided at_
  have exact_ (side : UInt8) (which : l.side = side) (f : sideFactor l (marketAt c k) = l.factor) :
      exactOn side (marketAt c k) l = (l.qty.toNat : Rat) / (Audit.PARTS : Rat) := by
    unfold exactOn
    rw [ite_eq_left which, f, factor_eq one]
    have live : (FACTOR_ONE.toNat : Rat) ≠ 0 := Rat.ne_of_gt (Rat.natCast_pos.mpr (by decide))
    have million : (Audit.PARTS : Rat) ≠ 0 := Rat.ne_of_gt (Rat.natCast_pos.mpr (by decide))
    rw [Rat.natCast_mul]
    grind
  have same : sideFactor l (marketAt c k) = l.factor := by
    unfold sideFactor
    split
    · exact (factor_eq uncut.1).trans (factor_eq one).symm
    · exact (factor_eq uncut.2).trans (factor_eq one).symm
  have whole_ : Whole (positionOf l) := by
    refine ⟨fun _ => factor_eq one, ?_, ?_⟩
    · change Audit.PARTS ∣ (if l.side = SIDE_LONG then l.qty else 0).toNat
      split
      · exact dvd
      · exact Nat.dvd_zero _
    · change Audit.PARTS ∣ (if l.side = SIDE_SHORT then l.qty else 0).toNat
      split
      · exact dvd
      · exact Nat.dvd_zero _
  refine ⟨whole_, ?_, ?_⟩
  · by_cases long : l.side = SIDE_LONG
    · rw [show (positionOf l).long = l.qty from ite_eq_left long]
      exact exact_ _ long same
    · rw [show (positionOf l).long = 0 from ite_eq_right long, nothing]
      exact ite_eq_right long
  · by_cases short : l.side = SIDE_SHORT
    · rw [show (positionOf l).short = l.qty from ite_eq_left short]
      exact exact_ _ short same
    · rw [show (positionOf l).short = 0 from ite_eq_right short, nothing]
      exact ite_eq_right short

attribute [local irreducible] exactOn

/-- What a trader holds after the trade is what the calculation gave, and whole if that is. -/
theorem read_stored {c : Chain} {p k : Pubkey} {id : UInt64} {y : Position} (stored : Stored c p k id y)
    (oneSide : y.long = 0 ∨ y.short = 0) (whole : Whole y) :
    (TradeDone.read c p k).long = y.long ∧ (TradeDone.read c p k).short = y.short ∧ WholeAt c p k := by
  have legs : legsIn c p k = (positions c p).filter (·.market = k) := rfl
  have place (l : Rec.Leg) (inside : l ∈ sided c p) (at_ : l.market = k) : l ∈ legsIn c p k ∧ l.side ≠ SIDE_FLAT := by
    obtain ⟨mem, side⟩ := List.mem_filter.mp inside
    exact ⟨List.mem_filter.mpr ⟨mem, decide_eq_true at_⟩, of_decide_eq_true side⟩
  unfold Stored at stored
  unfold TradeDone.read
  split at stored
  · rename_i gone
    rw [stored]
    exact ⟨gone.1.symm, gone.2.1.symm, fun l inside at_ => absurd (stored ▸ (place l inside at_).1) List.not_mem_nil⟩
  obtain ⟨l, e, holds_⟩ := stored
  obtain ⟨-, long, short, -⟩ := stored_record holds_ oneSide
  rw [e]
  refine ⟨long, short, fun x inside at_ => ?_⟩
  obtain ⟨mem, side⟩ := place x inside at_
  rw [e, List.mem_singleton] at mem
  subst mem
  have full : y.long ≠ 0 ∨ y.short ≠ 0 := by
    by_cases a : y.long = 0
    · by_cases b : y.short = 0
      · refine absurd ?_ side
        rw [holds_.side, a, b]
        rfl
      · exact .inr b
    · exact .inl a
  refine ⟨?_, ?_⟩
  · rw [holds_.numbers.2.1, whole.1 full]
    rfl
  · rw [holds_.numbers.1]
    rcases oneSide with z | z
    · rw [z, UInt64.zero_add]
      exact whole.2.2
    · rw [z, UInt64.add_zero]
      exact whole.2.1

/-- One entry of a list without repeats can be taken out of a sum. -/
private theorem sum_out {l : List Pubkey} (once : l.Nodup) (a : Pubkey) (w : Pubkey → Rat) (there : a ∈ l ∨ w a = 0) :
    (l.map w).sum = ((l.filter (· != a)).map w).sum + w a := by
  induction l with
  | nil =>
    have z := there.resolve_left List.not_mem_nil
    rw [z, List.filter_nil, List.map_nil, List.sum_nil, Rat.add_zero]
  | cons x l ih =>
    rw [List.nodup_cons] at once
    rw [List.map_cons, List.sum_cons, List.filter_cons]
    by_cases h : x = a
    · have keep : l.filter (· != a) = l :=
        List.filter_eq_self.mpr fun y hy => bne_iff_ne.mpr fun e => once.1 (by rw [h, ← e]; exact hy)
      rw [ite_eq_right (by rw [h, bne_self_eq_false]; exact Bool.false_ne_true), keep, h]
      grind
    · rw [ite_eq_left (bne_iff_ne.mpr h), List.map_cons, List.sum_cons]
      have := ih once.2 (there.imp (fun m => (List.mem_cons.mp m).resolve_left (Ne.symm h)) id)
      grind

private theorem same_sizes {c c' : Chain} {k p : Pubkey} (acct : c'.acctOrEmpty p = c.acctOrEmpty p)
    (old : Uncut (marketAt c k)) (new : Uncut (marketAt c' k)) (side : UInt8) :
    sizes c' k p side = sizes c k p side := by
  have long : (marketAt c' k).factorLong = (marketAt c k).factorLong :=
    UInt64.toNat_inj.mp (new.1.trans old.1.symm)
  have short : (marketAt c' k).factorShort = (marketAt c k).factorShort :=
    UInt64.toNat_inj.mp (new.2.trans old.2.symm)
  have e : exactOn side (marketAt c' k) = exactOn side (marketAt c k) := funext fun l => by
    unfold exactOn sideFactor
    rw [long, short]
  unfold sizes positions
  rw [acct, e]

private theorem sizes_none {c : Chain} {p k : Pubkey} (none : held c p k = []) (side : UInt8)
    (notFlat : SIDE_FLAT ≠ side) : sizes c k p side = 0 := by
  unfold sizes
  rw [sum_held c p k side notFlat, none]
  rfl

/-- **Two portfolios change a market's positions and stay in whole contracts.** Nobody else's portfolio changes, and
the market counts no more than before, less what the two held and plus what they hold now. -/
theorem held_pair {c c' : Chain} {pid dex k p1 p2 : Pubkey} (sane : Sane c pid dex) (saneAfter : Sane c' pid dex)
    (two : p1 ≠ p2) (isB : PortfolioOf c pid dex p1 ∧ PortfolioOf c pid dex p2)
    (kinds : ∀ p, PortfolioOf c' pid dex p ↔ PortfolioOf c pid dex p)
    (other : ∀ p, PortfolioOf c pid dex p → p ≠ p1 → p ≠ p2 → c'.acctOrEmpty p = c.acctOrEmpty p)
    (u : Uncut (marketAt c k)) (u' : Uncut (marketAt c' k))
    (filled : Whole (TradeDone.read c p1 k) → Whole (TradeDone.read c p2 k) → WholeAt c' p1 k ∧ WholeAt c' p2 k ∧
      (marketAt c' k).oiLong.toNat * Audit.PARTS + (TradeDone.read c p1 k).long.toNat + (TradeDone.read c p2 k).long.toNat ≤
        (marketAt c k).oiLong.toNat * Audit.PARTS + (TradeDone.read c' p1 k).long.toNat +
          (TradeDone.read c' p2 k).long.toNat ∧
      (marketAt c' k).oiShort.toNat * Audit.PARTS + (TradeDone.read c p1 k).short.toNat +
          (TradeDone.read c p2 k).short.toNat ≤
        (marketAt c k).oiShort.toNat * Audit.PARTS + (TradeDone.read c' p1 k).short.toNat +
          (TradeDone.read c' p2 k).short.toNat)
    (is : MarketOf c' pid dex k) (was : Held c pid dex k) (before : MarketOf c pid dex k) :
    (∀ p, PortfolioOf c' pid dex p → WholeAt c' p k) ∧
    ∀ ps : List Pubkey, ps.Nodup → (∀ p ∈ ps, PortfolioOf c' pid dex p) →
      (∀ p, PortfolioOf c' pid dex p → held c' p k ≠ [] → p ∈ ps) →
      withoutHolder c' ps k SIDE_LONG = 0 ∧ withoutHolder c' ps k SIDE_SHORT = 0 := by
  obtain ⟨one, sums⟩ := was before
  have wa := read_whole sane isB.1 u (one _ isB.1)
  have wb := read_whole sane isB.2 u (one _ isB.2)
  obtain ⟨wa', wb', long, short⟩ := filled wa.1 wb.1
  have pflB : PortfolioOf c' pid dex p1 := (kinds _).mpr isB.1
  have pflS : PortfolioOf c' pid dex p2 := (kinds _).mpr isB.2
  have ra := read_whole saneAfter pflB u' wa'
  have rb := read_whole saneAfter pflS u' wb'
  refine ⟨fun p pfl l inside here => ?_, fun ps once all complete => ?_⟩
  · by_cases hb : p = p1
    · subst hb
      exact wa' l inside here
    by_cases hs : p = p2
    · subst hs
      exact wb' l inside here
    have isP := (kinds p).mp pfl
    have acct := other p isP hb hs
    refine one p isP l ?_ here
    unfold sided positions at inside ⊢
    rwa [acct] at inside
  obtain ⟨qs, hqs⟩ : ∃ qs, qs = (ps.filter (· != p1)).filter (· != p2) := ⟨_, rfl⟩
  have members : ∀ q ∈ qs, q ∈ ps ∧ q ≠ p1 ∧ q ≠ p2 := fun q h => by
    rw [hqs, List.mem_filter, List.mem_filter] at h
    exact ⟨h.1.1, bne_iff_ne.mp h.1.2, bne_iff_ne.mp h.2⟩
  have nodup : qs.Nodup := hqs ▸ (once.filter _).filter _
  have olds : ∀ q ∈ p1 :: p2 :: qs, PortfolioOf c pid dex q := fun q hq => by
    rcases List.mem_cons.mp hq with rfl | hq
    · exact isB.1
    rcases List.mem_cons.mp hq with rfl | hq
    · exact isB.2
    exact (kinds q).mp (all q (members q hq).1)
  have zero := sums (p1 :: p2 :: qs) (by
      rw [List.nodup_cons, List.nodup_cons, List.mem_cons]
      exact ⟨fun h => h.elim two fun h => (members _ h).2.1 rfl, fun h => (members _ h).2.2 rfl, nodup⟩) olds
    fun p isP full => by
      by_cases hb : p = p1
      · exact List.mem_cons.mpr (.inl hb)
      by_cases hs : p = p2
      · exact List.mem_cons_of_mem _ (List.mem_cons.mpr (.inl hs))
      have acct := other p isP hb hs
      have same : held c' p k = held c p k := by
        unfold held sided positions
        rw [acct]
      have listed : p ∈ ps := complete p ((kinds p).mpr isP) (by rw [same]; exact full)
      refine List.mem_cons_of_mem _ (List.mem_cons_of_mem _ ?_)
      rw [hqs, List.mem_filter, List.mem_filter]
      exact ⟨⟨listed, bne_iff_ne.mpr hb⟩, bne_iff_ne.mpr hs⟩
  have total (c : Chain) (l : List Pubkey) (side : UInt8) : withoutHolder c l k side =
      (((if side = SIDE_LONG then (marketAt c k).oiLong else (marketAt c k).oiShort).toNat : Nat) : Rat) -
        (l.map fun p => sizes c k p side).sum := rfl
  have bound := (saneAfter.1 ps once all k is).2.2
  have side (side : UInt8) (notFlat : SIDE_FLAT ≠ side) (oi oi' x y x' y' : Nat)
      (count : oi' * Audit.PARTS + x + y ≤ oi * Audit.PARTS + x' + y')
      (isOi : (if side = SIDE_LONG then (marketAt c k).oiLong
        else (marketAt c k).oiShort).toNat = oi)
      (isOi' : (if side = SIDE_LONG then (marketAt c' k).oiLong
        else (marketAt c' k).oiShort).toNat = oi')
      (bx : sizes c k p1 side = (x : Rat) / (Audit.PARTS : Rat))
      (sy : sizes c k p2 side = (y : Rat) / (Audit.PARTS : Rat))
      (bx' : sizes c' k p1 side = (x' : Rat) / (Audit.PARTS : Rat))
      (sy' : sizes c' k p2 side = (y' : Rat) / (Audit.PARTS : Rat))
      (was0 : withoutHolder c (p1 :: p2 :: qs) k side = 0)
      (ge : 0 ≤ withoutHolder c' ps k side) : withoutHolder c' ps k side = 0 := by
    rw [total, isOi] at was0
    rw [total, isOi'] at ge ⊢
    rw [List.map_cons, List.map_cons, List.sum_cons, List.sum_cons, bx, sy] at was0
    have out (t : Pubkey) (pfl : PortfolioOf c' pid dex t) :
        t ∈ ps ∨ sizes c' k t side = 0 := by
      by_cases none : held c' t k = []
      · exact .inr (sizes_none none side notFlat)
      · exact .inl (complete t pfl none)
    have first := sum_out once p1 (fun p => sizes c' k p side) (out _ pflB)
    have second := sum_out (once.filter (· != p1)) p2 (fun p => sizes c' k p side) (by
      refine (out _ pflS).imp (fun m => ?_) id
      exact List.mem_filter.mpr ⟨m, bne_iff_ne.mpr two.symm⟩)
    rw [← hqs] at second
    have same : (qs.map fun p => sizes c' k p side) = qs.map fun p => sizes c k p side := by
      refine List.map_congr_left fun q hq => ?_
      have isQ := (kinds q).mp (all q (members q hq).1)
      exact same_sizes (other q isQ (members q hq).2.1 (members q hq).2.2) u u' side
    rw [bx'] at first
    rw [same, sy'] at second
    have cast : ((oi' : Nat) : Rat) + (x : Rat) / (Audit.PARTS : Rat) + (y : Rat) / (Audit.PARTS : Rat) ≤
        (oi : Rat) + (x' : Rat) / (Audit.PARTS : Rat) + (y' : Rat) / (Audit.PARTS : Rat) := by
      have c : ((oi' * Audit.PARTS + x + y : Nat) : Rat) ≤ ((oi * Audit.PARTS + x' + y' : Nat) : Rat) :=
        Rat.natCast_le_natCast.mpr count
      simp only [Rat.natCast_add, Rat.natCast_mul] at c
      have million : (0 : Rat) < (Audit.PARTS : Rat) := Rat.natCast_pos.mpr (by decide)
      have parts : (Audit.PARTS : Rat) = 1000000 := by decide +kernel
      rw [parts] at c ⊢
      grind
    grind
  have longs := side SIDE_LONG (by decide) (marketAt c k).oiLong.toNat (marketAt c' k).oiLong.toNat
    (TradeDone.read c p1 k).long.toNat (TradeDone.read c p2 k).long.toNat
    (TradeDone.read c' p1 k).long.toNat (TradeDone.read c' p2 k).long.toNat long rfl (by rw [ite_eq_left rfl])
    wa.2.1 wb.2.1 ra.2.1 rb.2.1 zero.1 bound.1
  have shorts := side SIDE_SHORT (by decide) (marketAt c k).oiShort.toNat (marketAt c' k).oiShort.toNat
    (TradeDone.read c p1 k).short.toNat (TradeDone.read c p2 k).short.toNat
    (TradeDone.read c' p1 k).short.toNat (TradeDone.read c' p2 k).short.toNat short (by rw [ite_eq_right (by decide)])
    (by rw [ite_eq_right (by decide)]) wa.2.2 wb.2.2 ra.2.2 rb.2.2 zero.2 bound.2.1
  exact ⟨longs, shorts⟩

/-- **A trade keeps every contract with a holder** in a market that stays uncut. -/
theorem held_traded {d : Deal} {matcher : List Pubkey} (done : TradeDone.Done d matcher)
    (sane : Sane d.before d.pid d.dex) (k : Pubkey)
    (old : MarketOf d.before d.pid d.dex k → Uncut (marketAt d.before k))
    (new : MarketOf d.after d.pid d.dex k → Uncut (marketAt d.after k))
    (was : Held d.before d.pid d.dex k) : Held d.after d.pid d.dex k := by
  intro is
  have before : MarketOf d.before d.pid d.dex k := (kinds_after done k).1.mp is
  have sizesApart : Rec.Portfolio.accountSize.toNat ≠ Rec.Market.size.toNat := by decide
  have notMarket {c : Chain} {p : Pubkey} (pfl : PortfolioOf c d.pid d.dex p) (market : p ∈ d.fills.map (·.market))
      (same : PortfolioOf d.before d.pid d.dex p) : False := by
    obtain ⟨f, hf, e⟩ := List.mem_map.mp market
    have isM := (done.markets f hf).1
    rw [e] at isM
    exact sizesApart (same.2.1.symm.trans isM.2.1)
  -- a portfolio of neither trader is as it was
  have other (p : Pubkey) (pfl : PortfolioOf d.before d.pid d.dex p) (a : p ≠ d.a) (b : p ≠ d.b) :
      d.after.acctOrEmpty p = d.before.acctOrEmpty p := by
    rcases stranger_of done a b (fun m => notMarket pfl m pfl) with h | ⟨h, -⟩
    · exact h
    · exact absurd pfl.1 h
  by_cases traded : k ∈ d.fills.map (·.market)
  rotate_left
  · have marketSame : d.after.acctOrEmpty k = d.before.acctOrEmpty k := by
      have a : k ≠ d.a := fun e => sizesApart ((e ▸ done.records.1).2.1.symm.trans before.2.1)
      have b : k ≠ d.b := fun e => sizesApart ((e ▸ done.records.2).2.1.symm.trans before.2.1)
      rcases stranger_of done a b traded with h | ⟨h, -⟩
      · exact h
      · exact absurd before.1 h
    refine held_keeps was (fun _ => ⟨before, ?_, ?_⟩) old new (fun p => ?_) is
    · unfold marketAt
      rw [marketSame]
    · unfold marketAt
      rw [marketSame]
    have pfl := (kinds_after done p).2.1
    have same (isP : PortfolioOf d.before d.pid d.dex p) : held d.after p k = held d.before p k := by
      have positionsOf (c : Chain) : held c p k = (legsIn c p k).filter (·.side ≠ SIDE_FLAT) := by
        unfold held sided legsIn
        rw [List.filter_filter, List.filter_filter]
        exact List.filter_congr fun x _ => Bool.and_comm _ _
      by_cases two : p = d.a ∨ p = d.b
      · rw [positionsOf, positionsOf, (trader_of done two).2.2.1 k traded]
      · have acct := other p isP (fun e => two (.inl e)) fun e => two (.inr e)
        unfold held sided positions
        rw [acct]
    exact ⟨fun isP _ => ⟨pfl.mpr isP, same isP⟩, fun isP _ => ⟨pfl.mp isP, same (pfl.mp isP)⟩⟩
  obtain ⟨f, mem, rfl⟩ := List.mem_map.mp traded
  obtain ⟨m', a', b', ta, tb, lockB, lockS, fd⟩ := filled done mem
  have who := (done.markets f mem).2
  have isB : PortfolioOf d.before d.pid d.dex f.buyer ∧ PortfolioOf d.before d.pid d.dex f.seller := by
    rcases who with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [h1, h2]
    · exact done.records
    · exact done.records.symm
  have two : f.buyer ≠ f.seller := by
    rcases who with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [h1, h2]
    · exact done.two
    · exact done.two.symm
  have u := old before
  have u' := new is
  have so := sound done sane mem
  have trader (p : Pubkey) (n : p ≠ f.buyer) (m : p ≠ f.seller) : p ≠ d.a ∧ p ≠ d.b := by
    rcases who with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact ⟨h1 ▸ n, h2 ▸ m⟩
    · exact ⟨h2 ▸ m, h1 ▸ n⟩
  have saneAfter := sane_after done sane
  have result := held_pair sane saneAfter two isB (fun p => (kinds_after done p).2.1)
    (fun p isP n m => other p isP (trader p n m).1 (trader p n m).2) u u' (fun wa wb => by
      have counted := Proofs.TradeEffects.fill_whole fd.run so (factor_eq u.1) (factor_eq u.2) wa wb
      obtain ⟨wa', wb', long, short⟩ := counted
      have parts_ : Percolator.PARTS.toNat = Audit.PARTS := rfl
      rw [parts_] at long short
      have sides := Proofs.TradeEffects.one_side_after fd.run so
      have afterB := read_stored (y := { a' with lock := lockB }) fd.buyer sides.1 wa'
      have afterS := read_stored (y := { b' with lock := lockS }) fd.seller sides.2 wb'
      have market : marketAt d.after f.market = marketWith (f.m d.before) m' := fd.market
      have oiL : (marketAt d.after f.market).oiLong = m'.long.contracts := by rw [market]; rfl
      have oiS : (marketAt d.after f.market).oiShort = m'.short.contracts := by rw [market]; rfl
      refine ⟨afterB.2.2, afterS.2.2, ?_, ?_⟩
      · rw [oiL, afterB.1, afterS.1]
        exact long
      · rw [oiS, afterB.2.1, afterS.2.1]
        exact short) is was before
  exact ⟨fun p pfl l inside here => result.1 p pfl l inside here, result.2⟩

end Percolator.Core.Proofs.Lent
