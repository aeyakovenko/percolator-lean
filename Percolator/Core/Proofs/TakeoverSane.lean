import Percolator.Core.Proofs.SaneLimits
import Percolator.Core.Proofs.TakeoverKeeps
import Percolator.Core.Proofs.TakeoverSentences
import Percolator.Core.Proofs.TradeTotals
import Percolator.Core.Proofs.ExactSums

/-!
# A takeover keeps `Sane` in every DEX and the rules of lent cross-margin buffer
-/
set_option autoImplicit false

namespace Percolator.Core.Proofs.TakeoverDone

open LeanSVM LeanSVM.Verify LeanSVM.Verify.Query LeanSVM.Verify.DslArith Percolator Percolator.Core
open Percolator.Core.Audit Percolator.Core.Audit.Positions Percolator.Core.Audit.TradeText
open Percolator.Core.Audit.TakeoverText (Hit positionAt)
open Percolator.Core.Impl.TradeFill
open Percolator.Core.Proofs.TradeDone (termsOf bookOf marketWith read Stored SameAccount own open1 Counts counts_of
  counts_before counts_after)
open Percolator.Core.Proofs.TradeEffects (Sound)
open Percolator.Core.Proofs.TakeoverSteps (Input Output Between Steps)

/-! ### The accounts -/

/-- What one of the two portfolios was and is. -/
theorem party {h : Hit} (done : Done h) {p : Pubkey} (is : p = h.loser ∨ p = h.taker) :
    SameAccount h.before h.after p ∧ OnlySums (portfolioAt h.before p) (portfolioAt h.after p) ∧
    (∀ k, k ≠ h.market → legsIn h.after p k = legsIn h.before p k) ∧
    (∀ j < 8, (positionIn (h.after.acctOrEmpty p).data j).active = 0 →
      positionIn (h.after.acctOrEmpty p).data j = noPosition) ∧ SumsExact (h.after.acctOrEmpty p).data ∧
    PortfolioOf h.before h.pid h.dex p := by
  obtain ⟨_, _, m', x', y', p', q', -, -, -, -, -, first, second, -⟩ := done.calculation
  have of (w : Purse) (y : Position) (s : Side h p w y) (rec_ : PortfolioOf h.before h.pid h.dex p) :
      SameAccount h.before h.after p ∧ OnlySums (portfolioAt h.before p) (portfolioAt h.after p) ∧
      (∀ k, k ≠ h.market → legsIn h.after p k = legsIn h.before p k) ∧
      (∀ j < 8, (positionIn (h.after.acctOrEmpty p).data j).active = 0 →
        positionIn (h.after.acctOrEmpty p).data j = noPosition) ∧ SumsExact (h.after.acctOrEmpty p).data ∧
      PortfolioOf h.before h.pid h.dex p := by
    refine ⟨s.account, ?_, s.others, s.sound.1, s.sound.2, rec_⟩
    unfold OnlySums
    rw [s.header]
  rcases is with rfl | rfl
  · exact of _ _ first done.records.1
  · exact of _ _ second done.records.2.1

theorem stranger {h : Hit} (done : Done h) {k : Pubkey} (a : k ≠ h.loser) (b : k ≠ h.taker) (m : k ≠ h.market) :
    h.after.acctOrEmpty k = h.before.acctOrEmpty k := by
  obtain ⟨_, _, _, _, _, _, _, -, -, -, -, -, -, -, only⟩ := done.calculation
  refine only k fun has => ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false] at has
  rcases has with e | e | e
  · exact m e
  · exact a e
  · exact b e

/-- The market's account stays a market account; of its record only the counts of positions change. -/
theorem market_after {h : Hit} (done : Done h) (sane : Sane h.before h.pid h.dex) :
    SameAccount h.before h.after h.market ∧ ∃ rawLong rawShort legs : UInt64, marketAt h.after h.market =
      { h.m with holdersLong := rawLong, holdersShort := rawShort, activeLegs := legs } := by
  obtain ⟨gains, other, o, b, f⟩ := filled done sane
  exact ⟨f.market.1, market_counts done sane⟩

/-- The takeover does not change an account that is a DEX afterwards: it writes only a market and two portfolios. -/
theorem dex_after {h : Hit} (done : Done h) (sane : Sane h.before h.pid h.dex) {k : Pubkey}
    (isDex : DexOf h.after h.pid k) : h.after.acctOrEmpty k = h.before.acctOrEmpty k := by
  have no {n : Nat} (size : (h.after.acctOrEmpty k).data.size = n) (other : n ≠ Rec.Dex.size.toNat) : False :=
    other (size.symm.trans isDex.2.1)
  have two : ¬ (k = h.loser ∨ k = h.taker) := fun x => by
    obtain ⟨same, -, -, -, -, isP⟩ := party done x
    exact no (same.2.2.1.trans isP.2.1) (by decide)
  have market : k ≠ h.market := fun e => by
    subst e
    exact no ((market_after done sane).1.2.2.1.trans done.records.2.2.2.1) (by decide)
  exact stranger done (fun e => two (.inl e)) (fun e => two (.inr e)) market

/-- Records stay records of the same kind, in the same DEX, and markets keep their number and status. -/
theorem kinds_after {h : Hit} (done : Done h) (sane : Sane h.before h.pid h.dex) (k : Pubkey) :
    (MarketOf h.after h.pid h.dex k ↔ MarketOf h.before h.pid h.dex k) ∧
    (PortfolioOf h.after h.pid h.dex k ↔ PortfolioOf h.before h.pid h.dex k) ∧
    (MarketOf h.before h.pid h.dex k ∨ PortfolioOf h.before h.pid h.dex k →
      (h.after.acctOrEmpty k).lamports = (h.before.acctOrEmpty k).lamports) ∧
    (MarketOf h.before h.pid h.dex k → (marketAt h.after k).marketId = (marketAt h.before k).marketId ∧
      (marketAt h.after k).status = (marketAt h.before k).status) := by
  have sizes : Rec.Portfolio.accountSize.toNat ≠ Rec.Market.size.toNat := by decide
  by_cases traded : k = h.market
  · subst traded
    have isM := done.records.2.2
    obtain ⟨same, rl, rs, legs, now⟩ := market_after done sane
    have dex : (marketAt h.after h.market).dex = (marketAt h.before h.market).dex := by rw [now]; rfl
    have number : (marketAt h.after h.market).marketId = (marketAt h.before h.market).marketId := by rw [now]; rfl
    have status : (marketAt h.after h.market).status = (marketAt h.before h.market).status := by rw [now]; rfl
    have after : MarketOf h.after h.pid h.dex h.market :=
      ⟨same.1.trans isM.1, same.2.2.1.trans isM.2.1, same.2.2.2.trans isM.2.2.1, dex.trans isM.2.2.2⟩
    have noB : ¬ PortfolioOf h.before h.pid h.dex h.market := fun x => sizes (x.2.1.symm.trans isM.2.1)
    have noA : ¬ PortfolioOf h.after h.pid h.dex h.market := fun x => sizes (x.2.1.symm.trans after.2.1)
    exact ⟨⟨fun _ => isM, fun _ => after⟩, ⟨fun x => absurd x noA, fun x => absurd x noB⟩, fun _ => same.2.1,
      fun _ => ⟨number, status⟩⟩
  by_cases two : k = h.loser ∨ k = h.taker
  · obtain ⟨same, sums, -, -, -, isP⟩ := party done two
    have dex : (portfolioAt h.after k).dex = (portfolioAt h.before k).dex := by
      unfold OnlySums at sums
      rw [sums]
    have after : PortfolioOf h.after h.pid h.dex k :=
      ⟨same.1.trans isP.1, same.2.2.1.trans isP.2.1, same.2.2.2.trans isP.2.2.1, dex.trans isP.2.2.2⟩
    have noB : ¬ MarketOf h.before h.pid h.dex k := fun x => sizes (isP.2.1.symm.trans x.2.1)
    have noA : ¬ MarketOf h.after h.pid h.dex k := fun x => sizes (after.2.1.symm.trans x.2.1)
    exact ⟨⟨fun x => absurd x noA, fun x => absurd x noB⟩, ⟨fun _ => isP, fun _ => after⟩, fun _ => same.2.1,
      fun x => absurd x noB⟩
  have same := stranger done (fun e => two (.inl e)) (fun e => two (.inr e)) traded
  have m : marketAt h.after k = marketAt h.before k := by unfold marketAt; rw [same]
  have p : portfolioAt h.after k = portfolioAt h.before k := by unfold portfolioAt; rw [same]
  refine ⟨?_, ?_, fun _ => by rw [same], fun _ => by rw [m]; exact ⟨rfl, rfl⟩⟩
  · unfold MarketOf
    rw [same, m]
  · unfold PortfolioOf
    rw [same, p]

/-! ### What is stored in the traded market -/

/-- The two positions after the takeover are those of the fill, but for the lock. -/
theorem stored {h : Hit} (done : Done h) (sane : Sane h.before h.pid h.dex) {gains other : UInt64} {o : Output}
    {b : Between} (f : Filled h gains other o b) {p : Pubkey} (is : p = h.loser ∨ p = h.taker) :
    ∃ y : Position, (y.long = 0 ∨ y.short = 0) ∧ Stored h.after p h.market h.m.marketId y ∧
      y.long = (if p = h.loser then b.x else b.y).long ∧ y.short = (if p = h.loser then b.x else b.y).short ∧
      y.unpaid = (if p = h.loser then b.x else b.y).unpaid := by
  have so := sound done sane b.fee
  have sides := Proofs.TradeEffects.one_side_after f.run so
  have both : (b.x.long = 0 ∨ b.x.short = 0) ∧ (b.y.long = 0 ∨ b.y.short = 0) := by
    by_cases c : h.pos.long = 0
    · simp only [c, ↓reduceIte] at sides
      exact sides
    · simp only [c, ↓reduceIte] at sides
      exact sides.symm
  have lx : o.x = { b.x with lock := o.x.lock } := by
    have e : o.x = (topUp b.p2 b.x).2 := congrArg Prod.snd f.steps.loser.2.2
    rw [e]
    rfl
  have ly : o.y = { b.y with lock := o.y.lock } := by
    have e : o.y = (topUp b.q2 b.y).2 := congrArg Prod.snd f.steps.taker.2.2
    rw [e]
    rfl
  by_cases c : p = h.loser
  · subst c
    rw [ite_eq_left rfl]
    refine ⟨o.x, ?_, f.loser.here, ?_, ?_, ?_⟩
    all_goals rw [lx]
    exact both.1
  · have t : p = h.taker := is.resolve_left c
    subst t
    rw [ite_eq_right c]
    refine ⟨o.y, ?_, f.taker.here, ?_, ?_, ?_⟩
    all_goals rw [ly]
    exact both.2

/-- Taking one portfolio out of a sum of numbers that are not negative. -/
theorem drop_one {l : List Pubkey} (once : l.Nodup) (a : Pubkey) (w : Pubkey → Rat) (pos : ∀ x, 0 ≤ w x) :
    (l.map w).sum ≤ ((l.filter (· != a)).map w).sum + w a := by
  induction l with
  | nil =>
    simp only [List.filter_nil, List.map_nil, List.sum_nil, Rat.zero_add]
    exact pos a
  | cons x l ih =>
    rw [List.nodup_cons] at once
    rw [List.map_cons, List.sum_cons, List.filter_cons]
    by_cases h : x = a
    · have keep : l.filter (· != a) = l :=
        List.filter_eq_self.mpr fun y hy => bne_iff_ne.mpr fun e => once.1 (by rw [h, ← e]; exact hy)
      rw [ite_eq_right (by rw [h, bne_self_eq_false]; exact Bool.false_ne_true), keep, h]
      grind
    · rw [ite_eq_left (bne_iff_ne.mpr h), List.map_cons, List.sum_cons]
      have := ih once.2
      grind

/-- A total of a market follows what the two hold in it. -/
structure Follows (h : Hit) (g : Rec.Leg → Nat) (old new : Nat) : Prop where
  eq : new + own h.before h.loser h.market g + own h.before h.taker h.market g =
    old + own h.after h.loser h.market g + own h.after h.taker h.market g

/-- A number of the two positions that the fill starts from, added up, is that of the two records. -/
theorem of_starts {h : Hit} (done : Done h) (fee : UInt64) (g : Position → Nat)
    (free : ∀ (p : Position) (l : UInt64), g { p with lock := l } = g p) :
    g (h.start fee h.buyer) + g (h.start fee h.seller) = g h.pos + g h.tpos := by
  have l : g (h.start fee h.loser) = g h.pos := by
    unfold Hit.start
    rw [ite_eq_left rfl, free]
  have t : g (h.start fee h.taker) = g h.tpos := by
    unfold Hit.start
    rw [ite_eq_right done.two.symm]
  rcases (buyer_seller done).2 with ⟨e1, e2⟩ | ⟨e1, e2⟩ <;> rw [e1, e2, l, t]
  exact Nat.add_comm _ _

theorem of_ends (c : Prop) [Decidable c] (u v : Position) (g : Position → Nat) :
    g (if c then u else v) + g (if c then v else u) = g u + g v := by
  split
  · rfl
  · exact Nat.add_comm _ _

theorem add_eq {a b c d a' b' c' d' n m : Nat} (fill_ : n + a + b = m + c + d) (starts : a + b = a' + b')
    (ends : c + d = c' + d') : n + a' + b' = m + c' + d' := by
  omega

/-- The four totals of the market. -/
theorem counted {h : Hit} (done : Done h) (sane : Sane h.before h.pid h.dex) :
    Follows h (holds SIDE_LONG) h.m.holdersLong.toNat (marketAt h.after h.market).holdersLong.toNat ∧
    Follows h (holds SIDE_SHORT) h.m.holdersShort.toNat (marketAt h.after h.market).holdersShort.toNat ∧
    Follows h (·.posPnl.toNat) h.m.totalPosPnl.toNat (marketAt h.after h.market).totalPosPnl.toNat ∧
    Follows h open1 h.m.activeLegs.toNat (marketAt h.after h.market).activeLegs.toNat := by
  obtain ⟨gains, other, o, b, f⟩ := filled done sane
  have so := sound done sane b.fee
  have n := Proofs.TradeEffects.fill_counts f.run
  have owed := (Proofs.TradeEffects.fill_gains f.run so).choose_spec.choose_spec.choose_spec.2.2
  have now : marketAt h.after h.market = marketWith h.m o.m := f.market.2
  obtain ⟨u, uSide, uStored, uL, uS, uU⟩ := stored done sane f (.inl rfl)
  obtain ⟨v, vSide, vStored, vL, vS, vU⟩ := stored done sane f (.inr rfl)
  rw [ite_eq_left rfl] at uL uS uU
  rw [ite_eq_right done.two.symm] at vL vS vU
  have nu := counts_after uStored uSide
  have nv := counts_after vStored vSide
  have pu : Counts h.before h.loser h.market h.pos := counts_before sane (done.parties (.inl rfl)).1
  have pv : Counts h.before h.taker h.market h.tpos := counts_before sane (done.parties (.inr rfl)).1
  have long := add_eq n.2.1 (of_starts done b.fee (fun p => TradeEffects.counted p.long) fun _ _ => rfl)
    (of_ends (h.pos.long = 0) b.x b.y (fun p => TradeEffects.counted p.long))
  have short := add_eq n.2.2 (of_starts done b.fee (fun p => TradeEffects.counted p.short) fun _ _ => rfl)
    (of_ends (h.pos.long = 0) b.x b.y (fun p => TradeEffects.counted p.short))
  have legs := add_eq n.1 (of_starts done b.fee (fun p => TradeEffects.counted (p.long + p.short)) fun _ _ => rfl)
    (of_ends (h.pos.long = 0) b.x b.y (fun p => TradeEffects.counted (p.long + p.short)))
  have unpaid := add_eq owed (of_starts done b.fee (·.unpaid.toNat) fun _ _ => rfl)
    (of_ends (h.pos.long = 0) b.x b.y (·.unpaid.toNat))
  have i1 : own h.after h.loser h.market (holds SIDE_LONG) = TradeEffects.counted b.x.long := nu.long.trans (by rw [uL])
  have i2 : own h.after h.loser h.market (holds SIDE_SHORT) = TradeEffects.counted b.x.short := nu.short.trans (by rw [uS])
  have i3 : own h.after h.loser h.market (·.posPnl.toNat) = b.x.unpaid.toNat := nu.unpaid.trans (by rw [uU])
  have i4 : own h.after h.loser h.market open1 = TradeEffects.counted (b.x.long + b.x.short) :=
    nu.openLegs.trans (by rw [uL, uS])
  have j1 : own h.after h.taker h.market (holds SIDE_LONG) = TradeEffects.counted b.y.long := nv.long.trans (by rw [vL])
  have j2 : own h.after h.taker h.market (holds SIDE_SHORT) = TradeEffects.counted b.y.short := nv.short.trans (by rw [vS])
  have j3 : own h.after h.taker h.market (·.posPnl.toNat) = b.y.unpaid.toNat := nv.unpaid.trans (by rw [vU])
  have j4 : own h.after h.taker h.market open1 = TradeEffects.counted (b.y.long + b.y.short) :=
    nv.openLegs.trans (by rw [vL, vS])
  rw [now]
  refine ⟨⟨?_⟩, ⟨?_⟩, ⟨?_⟩, ⟨?_⟩⟩
  · rw [pu.long, pv.long, i1, j1]
    exact long
  · rw [pu.short, pv.short, i2, j2]
    exact short
  · rw [pu.unpaid, pv.unpaid, i3, j3]
    exact unpaid
  · rw [pu.openLegs, pv.openLegs, i4, j4]
    exact legs

private theorem without {l : List Pubkey} (once : l.Nodup) (a : Pubkey) (w : Pubkey → Nat) :
    (l.map w).sum ≤ ((l.filter (· != a)).map w).sum + w a := by
  induction l with
  | nil => exact Nat.zero_le _
  | cons x l ih =>
    rw [List.nodup_cons] at once
    rw [List.map_cons, List.sum_cons, List.filter_cons]
    by_cases h : x = a
    · have keep : l.filter (· != a) = l :=
        List.filter_eq_self.mpr fun y hy => bne_iff_ne.mpr fun e => once.1 (by rw [h, ← e]; exact hy)
      rw [ite_eq_right (by rw [h, bne_self_eq_false]; exact Bool.false_ne_true), keep, h]
      omega
    · rw [ite_eq_left (bne_iff_ne.mpr h), List.map_cons, List.sum_cons]
      have := ih once.2
      omega

/-- A sum over any portfolios stays at most the market's total. -/
theorem sum_stays {h : Hit} (done : Done h) (sane : Sane h.before h.pid h.dex) {g : Rec.Leg → Nat} {old new : Nat}
    (before : ∀ ps : List Pubkey, ps.Nodup → (∀ p ∈ ps, PortfolioOf h.before h.pid h.dex p) →
      heldIn h.before ps h.market g ≤ old)
    (change : Follows h g old new)
    (ps : List Pubkey) (once : ps.Nodup) (all : ∀ p ∈ ps, PortfolioOf h.after h.pid h.dex p) :
    heldIn h.after ps h.market g ≤ new := by
  have change := change.eq
  have held (c : Chain) (l : List Pubkey) : heldIn c l h.market g = (l.map fun p => own c p h.market g).sum := rfl
  obtain ⟨qs, hqs⟩ : ∃ qs, qs = (ps.filter (· != h.loser)).filter (· != h.taker) := ⟨_, rfl⟩
  have mem : ∀ q ∈ qs, q ∈ ps ∧ q ≠ h.loser ∧ q ≠ h.taker := fun q has => by
    rw [hqs, List.mem_filter, List.mem_filter] at has
    exact ⟨has.1.1, bne_iff_ne.mp has.1.2, bne_iff_ne.mp has.2⟩
  have nodup : qs.Nodup := hqs ▸ (once.filter _).filter _
  have big := before (h.loser :: h.taker :: qs) (by
      rw [List.nodup_cons, List.nodup_cons, List.mem_cons]
      exact ⟨fun x => x.elim done.two fun x => (mem _ x).2.1 rfl, fun x => (mem _ x).2.2 rfl, nodup⟩) (fun p hp => by
      rcases List.mem_cons.mp hp with rfl | hp
      · exact done.records.1
      rcases List.mem_cons.mp hp with rfl | hp
      · exact done.records.2.1
      exact (kinds_after done sane p).2.1.mp (all p (mem p hp).1))
  rw [held, List.map_cons, List.map_cons, List.sum_cons, List.sum_cons] at big
  have same : (qs.map fun p => own h.after p h.market g) = qs.map fun p => own h.before p h.market g := by
    refine List.map_congr_left fun q hq => ?_
    have isQ := (kinds_after done sane q).2.1.mp (all q (mem q hq).1)
    have notM : q ≠ h.market := fun e => by
      have isM := done.records.2.2
      rw [← e] at isM
      have sizes : Rec.Portfolio.accountSize.toNat ≠ Rec.Market.size.toNat := by decide
      exact sizes (isQ.2.1.symm.trans isM.2.1)
    have acct := stranger done (mem q hq).2.1 (mem q hq).2.2 notM
    unfold own legsIn positions
    rw [acct]
  have a := without once h.loser (fun p => own h.after p h.market g)
  have b := without (once.filter (· != h.loser)) h.taker (fun p => own h.after p h.market g)
  rw [← hqs, same] at b
  rw [held]
  omega

/-! ### No contract is without a holder -/

/-- Millionths that a position is written with are at most its exact size. -/
theorem part_le (q : Nat) {factor : Nat} (pos : 0 < factor) :
    ((q / factor : Nat) : Rat) / (1000000 : Nat) ≤ (q : Rat) / (factor * 1000000 : Nat) := by
  have whole : ((q / factor : Nat) : Rat) * (factor : Rat) ≤ (q : Rat) := by
    rw [← Rat.natCast_mul, Rat.natCast_le_natCast]
    exact Nat.div_mul_le_self _ _
  have f : (0 : Rat) < (factor : Rat) := Rat.natCast_pos.mpr pos
  have d : (0 : Rat) < (factor * 1000000 : Nat) := Rat.natCast_pos.mpr (Nat.mul_pos pos (by decide))
  refine Rat.not_lt.mp fun above => Rat.not_lt.mpr whole ?_
  have above := (Rat.div_lt_iff d).mp above
  rw [Rat.natCast_mul] at above
  have m : (0 : Rat) < (1000000 : Nat) := Rat.natCast_pos.mpr (by decide)
  have same : ((q / factor : Nat) : Rat) / (1000000 : Nat) * ((factor : Rat) * (1000000 : Nat)) =
      ((q / factor : Nat) : Rat) * (factor : Rat) := by
    have nz : ((1000000 : Nat) : Rat) ≠ 0 := Rat.ne_of_gt m
    grind
  rwa [same] at above

/-- The two exact sizes in the traded market do not grow together. -/
theorem sizes_after {h : Hit} (done : Done h) (sane : Sane h.before h.pid h.dex) (side : UInt8)
    (which : side = SIDE_LONG ∨ side = SIDE_SHORT) :
    exactOn side h.m h.x' + exactOn side h.m h.y' ≤ exactOn side h.m h.x + exactOn side h.m h.y := by
  obtain ⟨gains, other, o, b, op⟩ := opened done sane
  obtain ⟨-, -, am, s, s', took, added, see, -⟩ := seen done sane op
  have real : side ≠ SIDE_FLAT := by
    rcases which with e | e <;> rw [e] <;> decide
  have tx : Tidy h.x := tidy sane done.records.1 _
  have ty : Tidy h.y := tidy sane done.records.2.1 _
  by_cases mine : h.x.side = side
  case neg =>
    have a : h.x'.side ≠ side := by
      rw [see.sideX]
      split
      · exact fun e => real e.symm
      · exact mine
    have b_ : h.y'.side ≠ side := by
      rw [see.sideY]
      exact mine
    rw [ExactSums.exact_other a, ExactSums.exact_other b_, Rat.add_zero]
    have p := ExactSums.exact_nonneg side h.m h.x
    have q := ExactSums.exact_nonneg side h.m h.y
    grind
  obtain ⟨long, short, legs, now⟩ := market_counts done sane
  have sameSide (l : Rec.Leg) : sideFactor l h.m' = sideFactor l h.m := by
    unfold sideFactor Hit.m'
    rw [now]
  -- afterwards both are written at the factor of the side
  have new_ (l : Rec.Leg) (on : l.side = side ∨ l.qty = 0)
      (new : l.qty = 0 ∨ (0 < l.factor.toNat ∧ sideFactor l h.m' = l.factor)) :
      exactOn side h.m l ≤ (l.qty.toNat : Rat) / (1000000 : Nat) := by
    have nonneg : (0 : Rat) ≤ (l.qty.toNat : Rat) / (1000000 : Nat) := by
      rw [Rat.div_def]
      exact Rat.mul_nonneg Rat.natCast_nonneg (Rat.le_of_lt (Rat.inv_pos.mpr (Rat.natCast_pos.mpr (by decide))))
    unfold exactOn
    split
    case isFalse => exact nonneg
    rcases new with z | ⟨pos, e⟩
    · rw [z, show (0 : UInt64).toNat = 0 from rfl, show ((0 : Nat) : Rat) = 0 from rfl, Rat.zero_mul,
        Rat.div_def, Rat.div_def, Rat.zero_mul, Rat.zero_mul]
      exact Rat.le_refl
    · rw [← sameSide, e, show Audit.PARTS = 1000000 from rfl, ← Rat.natCast_mul]
      have same : ((l.qty.toNat * l.factor.toNat : Nat) : Rat) / (l.factor.toNat * 1000000 : Nat) =
          (l.qty.toNat : Rat) / (1000000 : Nat) := by
        have a : (l.factor.toNat : Rat) ≠ 0 := Rat.ne_of_gt (Rat.natCast_pos.mpr pos)
        have m : ((1000000 : Nat) : Rat) ≠ 0 := Rat.ne_of_gt (Rat.natCast_pos.mpr (by decide))
        rw [Rat.natCast_mul, Rat.natCast_mul]
        grind
      rw [same]
      exact Rat.le_refl
  have onX : h.x'.side = side ∨ h.x'.qty = 0 := by
    rw [see.sideX]
    by_cases z : h.x'.qty = 0
    · exact .inr z
    · exact .inl (by rw [ite_eq_right z, mine])
  have x' := new_ h.x' onX see.newX
  have y' := new_ h.y' (.inl (see.sideY.trans mine)) (.inr see.newY)
  -- before: the millionths that each was worth
  have posX : 0 < h.x.factor.toNat := tx.written.resolve_left fun e => see.some (tx.empty.mpr e)
  have x : ((h.x.qty.toNat * (sideFactor h.x h.m).toNat / h.x.factor.toNat : Nat) : Rat) / (1000000 : Nat) ≤
      exactOn side h.m h.x := by
    unfold exactOn
    rw [ite_eq_left mine, show Audit.PARTS = 1000000 from rfl, ← Rat.natCast_mul]
    exact part_le _ posX
  have y : ((TradeSides.partsNat s.factor h.y.qty h.y.factor : Nat) : Rat) / (1000000 : Nat) ≤
      exactOn side h.m h.y := by
    unfold TradeSides.partsNat
    by_cases z : h.y.qty = 0
    · rw [z, show (0 : UInt64).toNat = 0 from rfl, Nat.zero_mul, Nat.zero_div, show ((0 : Nat) : Rat) = 0 from rfl,
        Rat.div_def, Rat.zero_mul]
      exact ExactSums.exact_nonneg _ _ _
    have posY : 0 < h.y.factor.toNat := ty.written.resolve_left z
    have on : h.y.side = side := (see.before.resolve_left fun e => z (ty.empty.mp e)).trans mine
    have f : sideFactor h.y h.m = s.factor := by
      rw [see.factorIs]
      unfold sideFactor
      rw [on, mine]
    unfold exactOn
    rw [ite_eq_left on, show Audit.PARTS = 1000000 from rfl, ← Rat.natCast_mul, f, Nat.max_eq_left (by omega)]
    exact part_le _ posY
  have whole : h.x'.qty.toNat + h.y'.qty.toNat ≤
      h.x.qty.toNat * (sideFactor h.x h.m).toNat / h.x.factor.toNat +
        TradeSides.partsNat s.factor h.y.qty h.y.factor := by
    have added_ := see.moved.added
    rw [← see.rawY, see.isQty, show Percolator.PARTS.toNat = 1000000 from rfl] at added_
    have left : h.x'.qty.toNat + h.qty * 1000000 ≤
        h.x.qty.toNat * (sideFactor h.x h.m).toNat / h.x.factor.toNat := by
      by_cases less : h.qty < h.held
      · exact Nat.le_of_eq (see.parts less)
      have le : h.qty ≤ h.held := (amount_rule op am).1
      have all : h.qty = h.held := by omega
      rw [see.flat.mpr all, show (0 : UInt64).toNat = 0 from rfl, Nat.zero_add, all]
      unfold Hit.held Positions.contracts
      rw [show Audit.PARTS = 1000000 from rfl, ← Nat.div_div_eq_div_mul]
      exact Nat.div_mul_le_self _ _
    omega
  have sum : (h.x'.qty.toNat : Rat) / (1000000 : Nat) + (h.y'.qty.toNat : Rat) / (1000000 : Nat) ≤
      ((h.x.qty.toNat * (sideFactor h.x h.m).toNat / h.x.factor.toNat : Nat) : Rat) / (1000000 : Nat) +
        ((TradeSides.partsNat s.factor h.y.qty h.y.factor : Nat) : Rat) / (1000000 : Nat) := by
    have cast : (h.x'.qty.toNat : Rat) + (h.y'.qty.toNat : Rat) ≤
        ((h.x.qty.toNat * (sideFactor h.x h.m).toNat / h.x.factor.toNat : Nat) : Rat) +
          (TradeSides.partsNat s.factor h.y.qty h.y.factor : Rat) := by
      rw [← Rat.natCast_add, ← Rat.natCast_add, Rat.natCast_le_natCast]
      exact whole
    have inv : (0 : Rat) ≤ ((1000000 : Nat) : Rat)⁻¹ :=
      Rat.le_of_lt (Rat.inv_pos.mpr (Rat.natCast_pos.mpr (by decide)))
    have scaled := Rat.mul_le_mul_of_nonneg_right cast inv
    simp only [Rat.div_def]
    grind
  grind

/-- No takeover moves the factor of a side. -/
theorem factors_stay {h : Hit} (done : Done h) (sane : Sane h.before h.pid h.dex) {k : Pubkey}
    (isM : MarketOf h.before h.pid h.dex k) (l : Rec.Leg) :
    sideFactor l (marketAt h.after k) = sideFactor l (marketAt h.before k) := by
  by_cases traded : k = h.market
  · subst traded
    obtain ⟨long, short, legs, now⟩ := market_counts done sane
    unfold sideFactor
    rw [now]
    rfl
  have two : ¬ (k = h.loser ∨ k = h.taker) := fun e => by
    obtain ⟨-, -, -, -, -, isP⟩ := party done e
    have sizes : Rec.Portfolio.accountSize.toNat ≠ Rec.Market.size.toNat := by decide
    exact sizes (isP.2.1.symm.trans isM.2.1)
  have same := stranger done (fun e => two (.inl e)) (fun e => two (.inr e)) traded
  unfold marketAt
  rw [same]

/-- The exact sizes on a side, over any portfolios, still fit what the market counts there. -/
theorem room_after {h : Hit} (done : Done h) (sane : Sane h.before h.pid h.dex) (ps : List Pubkey) (once : ps.Nodup)
    (all : ∀ p ∈ ps, PortfolioOf h.after h.pid h.dex p) {k : Pubkey} (isM : MarketOf h.before h.pid h.dex k)
    (side : UInt8) (which : side = SIDE_LONG ∨ side = SIDE_SHORT) : 0 ≤ withoutHolder h.after ps k side := by
  have real : side ≠ SIDE_FLAT := by
    rcases which with e | e <;> rw [e] <;> decide
  -- of the market, the contracts and factors stay
  have market : (marketAt h.after k).oiLong = (marketAt h.before k).oiLong ∧
      (marketAt h.after k).oiShort = (marketAt h.before k).oiShort ∧
      exactOn side (marketAt h.after k) = exactOn side (marketAt h.before k) := by
    have kept : (marketAt h.after k).oiLong = (marketAt h.before k).oiLong ∧
        (marketAt h.after k).oiShort = (marketAt h.before k).oiShort ∧
        (marketAt h.after k).factorLong = (marketAt h.before k).factorLong ∧
        (marketAt h.after k).factorShort = (marketAt h.before k).factorShort := by
      by_cases traded : k = h.market
      · subst traded
        obtain ⟨long, short, legs, now⟩ := market_counts done sane
        rw [now]
        exact ⟨rfl, rfl, rfl, rfl⟩
      have two : ¬ (k = h.loser ∨ k = h.taker) := fun e => by
        obtain ⟨-, -, -, -, -, isP⟩ := party done e
        have sizes : Rec.Portfolio.accountSize.toNat ≠ Rec.Market.size.toNat := by decide
        exact sizes (isP.2.1.symm.trans isM.2.1)
      have same := stranger done (fun e => two (.inl e)) (fun e => two (.inr e)) traded
      unfold marketAt
      rw [same]
      exact ⟨rfl, rfl, rfl, rfl⟩
    refine ⟨kept.1, kept.2.1, funext fun l => ?_⟩
    unfold exactOn sideFactor
    rw [kept.2.2.1, kept.2.2.2]
  have before : ∀ qs : List Pubkey, qs.Nodup → (∀ p ∈ qs, PortfolioOf h.before h.pid h.dex p) →
      ExactSums.held h.before qs k (exactOn side (marketAt h.before k)) ≤
        ((if side = SIDE_LONG then (marketAt h.before k).oiLong else (marketAt h.before k).oiShort).toNat : Rat) := by
    intro qs n a
    have s := sane.1 qs n a k isM
    have room : 0 ≤ withoutHolder h.before qs k side := by
      rcases which with rfl | rfl
      · exact s.2.2.1
      · exact s.2.2.2.1
    rw [ExactSums.withoutHolder_eq] at room
    grind
  rw [ExactSums.withoutHolder_eq, market.1, market.2.1, market.2.2]
  suffices le : ExactSums.held h.after ps k (exactOn side (marketAt h.before k)) ≤
      ((if side = SIDE_LONG then (marketAt h.before k).oiLong else (marketAt h.before k).oiShort).toNat : Rat) by
    grind
  obtain ⟨g, eg⟩ : ∃ g, g = exactOn side (marketAt h.before k) := ⟨_, rfl⟩
  rw [← eg] at before ⊢
  have nothing : g noPosition = 0 := by
    rw [eg]
    exact ExactSums.exact_other fun e => real (e.symm.trans rfl)
  have nonneg (l : Rec.Leg) : 0 ≤ g l := eg ▸ ExactSums.exact_nonneg _ _ _
  have held (c : Chain) (l : List Pubkey) : ExactSums.held c l k g = (l.map fun p => ExactSums.own c p k g).sum := rfl
  obtain ⟨qs, hqs⟩ : ∃ qs, qs = (ps.filter (· != h.loser)).filter (· != h.taker) := ⟨_, rfl⟩
  have mem : ∀ q ∈ qs, q ∈ ps ∧ q ≠ h.loser ∧ q ≠ h.taker := fun q has => by
    rw [hqs, List.mem_filter, List.mem_filter] at has
    exact ⟨has.1.1, bne_iff_ne.mp has.1.2, bne_iff_ne.mp has.2⟩
  have nodup : qs.Nodup := hqs ▸ (once.filter _).filter _
  have big := before (h.loser :: h.taker :: qs) (by
      rw [List.nodup_cons, List.nodup_cons, List.mem_cons]
      exact ⟨fun x => x.elim done.two fun x => (mem _ x).2.1 rfl, fun x => (mem _ x).2.2 rfl, nodup⟩) (fun p hp => by
      rcases List.mem_cons.mp hp with rfl | hp
      · exact done.records.1
      rcases List.mem_cons.mp hp with rfl | hp
      · exact done.records.2.1
      exact (kinds_after done sane p).2.1.mp (all p (mem p hp).1))
  rw [held, List.map_cons, List.map_cons, List.sum_cons, List.sum_cons] at big
  have same : (qs.map fun p => ExactSums.own h.after p k g) = qs.map fun p => ExactSums.own h.before p k g := by
    refine List.map_congr_left fun q hq => ?_
    have isQ := (kinds_after done sane q).2.1.mp (all q (mem q hq).1)
    have notM : q ≠ h.market := fun e => by
      have isM := done.records.2.2
      rw [← e] at isM
      have sizes : Rec.Portfolio.accountSize.toNat ≠ Rec.Market.size.toNat := by decide
      exact sizes (isQ.2.1.symm.trans isM.2.1)
    have acct := stranger done (mem q hq).2.1 (mem q hq).2.2 notM
    unfold ExactSums.own positions
    rw [acct]
  -- the two of the takeover
  have one (p : Pubkey) (is : PortfolioOf h.before h.pid h.dex p) :
      ExactSums.own h.before p k g = g (positionAt h.before p k) := by
    change ((legsIn h.before p k).map g).sum = _
    unfold positionAt
    rcases TradeDone.one_record (k := k) sane is with e | ⟨l, e, -, -⟩
    · rw [e]
      exact nothing.symm
    · rw [e]
      exact Rat.add_zero _
  have two : ExactSums.own h.after h.loser k g + ExactSums.own h.after h.taker k g ≤
      ExactSums.own h.before h.loser k g + ExactSums.own h.before h.taker k g := by
    by_cases traded : k = h.market
    case neg =>
      have keep (p : Pubkey) (is : p = h.loser ∨ p = h.taker) :
          ExactSums.own h.after p k g = ExactSums.own h.before p k g := by
        change ((legsIn h.after p k).map g).sum = ((legsIn h.before p k).map g).sum
        rw [(party done is).2.2.1 k traded]
      rw [keep _ (.inl rfl), keep _ (.inr rfl)]
      exact Rat.le_refl
    have after (p : Pubkey) (y : Position) (w : Purse) (sd : Side h p w y) :
        ExactSums.own h.after p k g = g (positionAt h.after p h.market) := by
      change ((legsIn h.after p k).map g).sum = _
      rw [traded]
      have here := sd.here
      unfold Stored at here
      unfold positionAt
      split at here
      · rw [here]
        exact nothing.symm
      · obtain ⟨l, e, -⟩ := here
        rw [e]
        exact Rat.add_zero _
    obtain ⟨_, _, _, _, _, _, _, -, -, -, -, -, first, second, -⟩ := done.calculation
    rw [after _ _ _ first, after _ _ _ second, one _ done.records.1, one _ done.records.2.1, traded, eg, traded]
    exact sizes_after done sane side which
  have a := drop_one once h.loser (fun p => ExactSums.own h.after p k g) fun _ => by
    exact ExactSums.sum_nonneg _ nonneg _
  have b := drop_one (once.filter (· != h.loser)) h.taker (fun p => ExactSums.own h.after p k g) fun _ => by
    exact ExactSums.sum_nonneg _ nonneg _
  rw [← hqs, same] at b
  rw [held]
  grind

/-! ### `Sane` is true again -/

/-- The market's limits still hold: of its record only the counts of positions change, and a side that has positions
    keeps them. -/
theorem limits_after {h : Hit} (done : Done h) (sane : Sane h.before h.pid h.dex) :
    Limits (marketAt h.after h.market) := by
  obtain ⟨gains, other, o, b, f⟩ := filled done sane
  have kept := market_kept done sane f
  have limits := sane.limits h.market done.records.2.2
  change Limits h.m at limits
  rw [f.market.2, marketWith_kept kept]
  obtain ⟨balanced, oiL, oiS, fL, fS, remL, remS, holdL, holdS, -, value, mmim, imb, fee, front, minm, move_, price_,
    premium, owed, stood, -, resolved_, factors, auth, number, lend⟩ := limits
  have holdL' : o.m.holdersLong = 0 → h.m.factorLong.toNat = Audit.FACTOR_ONE := fun z =>
    holdL ((kept.holdsLong.resolve_right fun ne => ne z).symm.trans z)
  have holdS' : o.m.holdersShort = 0 → h.m.factorShort.toNat = Audit.FACTOR_ONE := fun z =>
    holdS ((kept.holdsShort.resolve_right fun ne => ne z).symm.trans z)
  exact ⟨balanced, oiL, oiS, fL, fS, remL, remS, holdL', holdS', fun z => absurd z kept.some, value, mmim, imb, fee,
    front, minm, move_, price_, premium, owed, stood,
    fun zero => (f.young.1.1 zero).elim, resolved_, factors, auth, number,
    lend⟩

/-- The takeover does not touch the premium's slot. -/
theorem premiumSlot_after {h : Hit} (done : Done h) (sane : Sane h.before h.pid h.dex) :
    (marketAt h.after h.market).premiumSlot = (marketAt h.before h.market).premiumSlot := by
  obtain ⟨gains, other, o, b, f⟩ := filled done sane
  rw [f.market.2, marketWith_kept (market_kept done sane f)]
  rfl

/-- Lent cross-margin buffer: the takeover moves no money of the market. -/
theorem lending_after {h : Hit} (done : Done h) (sane : Sane h.before h.pid h.dex) (old : Lending h.m) :
    Lending (marketAt h.after h.market) := by
  obtain ⟨-, rl, rs, legs, now⟩ := market_after done sane
  rw [now]
  exact old

end Percolator.Core.Proofs.TakeoverDone
