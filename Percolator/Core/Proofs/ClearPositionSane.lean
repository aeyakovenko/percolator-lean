import Percolator.Core.Proofs.DexSol
import Percolator.Core.Proofs.ClearPositionPromises
import Percolator.Core.Proofs.Booked
import Percolator.Core.Proofs.SaneStep
import Percolator.Core.Proofs.ExactSums

/-! # ClearDeadLeg: the money stays backed, and what the promises assume is true again (sentence 4) -/
namespace Percolator.Core.Proofs.ClearPosition
open Percolator.Core.Audit.Positions
open LeanSVM LeanSVM.Verify LeanSVM.Verify.HandlerContract
open Percolator Percolator.Core Percolator.Core.Impl Percolator.Core.Impl.ClearPosition Percolator.Core.Proofs.Words
open Percolator.Core.Audit Percolator.Core.Audit.Positions
open Percolator.Core.Audit.ClearPosition Percolator.Core.Proofs.SaneStep

variable {r : Call} {i : Nat} {l : Rec.Leg} {n' : Numbers}

/-- The market keeps its name, its dex, its status and its money. -/
theorem market_keeps (f : Facts r i l n') : r.m'.dex = r.m.dex ∧
    r.m'.marketId = r.m.marketId ∧ r.m'.status = r.m.status ∧ r.m'.realizedPool = r.m.realizedPool ∧
    r.m'.crossMarginBuffer = r.m.crossMarginBuffer ∧ r.m'.rewardAccrued = r.m.rewardAccrued ∧
        r.m'.bankruptcyBuffer = r.m.bankruptcyBuffer ∧
    r.m'.totalPosPnl = r.m.totalPosPnl := by
  rw [market_eq f]
  split
  all_goals exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem not_portfolio (f : Facts r i l n') {dx : Pubkey} : ¬ PortfolioOf r.c r.pid dx r.mkt.key := fun p =>
  absurd (f.marketSize.symm.trans p.2.1) (by decide)

theorem not_market (f : Facts r i l n') {dx : Pubkey} : ¬ MarketOf r.c r.pid dx r.pfl.key := fun p =>
  absurd (f.portfolioSize.symm.trans p.2.1) (by decide)

theorem portfolio_same (f : Facts r i l n') (dx q : Pubkey) :
    PortfolioOf r.after r.pid dx q ↔ PortfolioOf r.c r.pid dx q := by
  by_cases e : q = r.mkt.key
  · subst e
    obtain ⟨_, size, -, now⟩ := f.marketData
    refine ⟨fun p => absurd p.2.1 ?_, fun p => absurd p (not_portfolio f)⟩
    rw [now]
    dsimp only
    rw [size]
    decide
  by_cases e' : q = r.pfl.key
  · subst e'
    obtain ⟨data, size, marker, now⟩ := f.portfolioData
    have dex : (portfolioAt r.after r.pfl.key).dex = (portfolioAt r.c r.pfl.key).dex := by
      rw [show portfolioAt r.after r.pfl.key = _ from header_eq f]
      rfl
    unfold PortfolioOf
    rw [dex, now]
    dsimp only
    rw [size, f.portfolioSize, marker]
  · exact (same_records (f.others q (by simp [e, e']))).2.2.2.2

theorem market_same (f : Facts r i l n') (dx q : Pubkey) :
    MarketOf r.after r.pid dx q ↔ MarketOf r.c r.pid dx q := by
  by_cases e : q = r.pfl.key
  · subst e
    obtain ⟨_, size, -, now⟩ := f.portfolioData
    refine ⟨fun p => absurd p.2.1 ?_, fun p => absurd p (not_market f)⟩
    rw [now]
    dsimp only
    rw [size]
    decide
  by_cases e' : q = r.mkt.key
  · subst e'
    obtain ⟨data, size, marker, now⟩ := f.marketData
    unfold MarketOf
    rw [show (marketAt r.after r.mkt.key).dex = _ from (market_keeps f).1, now]
    dsimp only
    rw [size, f.marketSize, marker, f.marketMarker]
    exact Iff.rfl
  · exact (same_records (f.others q (by simp [e, e']))).2.2.2.1

/-- Every market but this one is as before. -/
theorem other_market (f : Facts r i l n') {dx q : Pubkey} (h : MarketOf r.c r.pid dx q) (ne : q ≠ r.mkt.key) :
    marketAt r.after q = marketAt r.c q := by
  have ne' : q ≠ r.pfl.key := fun e => not_market f (e ▸ h)
  exact (same_records (pid := r.pid) (dex := dx) (f.others q (by simp [ne, ne']))).2.2.1

theorem other_portfolio (f : Facts r i l n') {dx q : Pubkey} (h : PortfolioOf r.c r.pid dx q) (ne : q ≠ r.pfl.key) :
    r.after.acctOrEmpty q = r.c.acctOrEmpty q := by
  have ne' : q ≠ r.mkt.key := fun e => not_portfolio f (e ▸ h)
  exact (same_records (pid := r.pid) (dex := dx) (f.others q (by simp [ne, ne']))).1

/-- The portfolio's sums, as the handler read them. -/
theorem numbers_money (l : Rec.Leg) (m : Rec.Market) (h : Rec.Portfolio) :
    (numbersOf l m h).free = h.capital ∧ (numbersOf l m h).locked = h.totalLockedMm ∧
    (numbersOf l m h).mm = h.totalMm ∧ (numbersOf l m h).im = h.totalIm := by
  unfold numbersOf
  split
  all_goals exact ⟨rfl, rfl, rfl, rfl⟩

/-- No token moves, and the market and the portfolio record the same money together. -/
theorem balanced (f : Facts r i l n') (dx vault : Pubkey) (out : vault ∉ [r.mkt.key, r.pfl.key]) :
    MoneyBooked r.pid dx vault [r.mkt.key, r.pfl.key] r.c r.after := by
  constructor
  · have v := (same_records (pid := r.pid) (dex := dx) (f.others vault out)).1
    have a := f.isMarket
    have b := f.ours
    simp only [owedByAll, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, tokens, v]
    rw [Booked.owedBy_market a, Booked.owedBy_market ((market_same f _ _).mpr a), Booked.owedBy_portfolio b,
      Booked.owedBy_portfolio ((portfolio_same f _ _).mpr b)]
    have m := market_keeps f
    have h := header_eq f
    have c1 := f.closed.free
    have c2 := f.closed.locked
    rw [(numbers_money l r.m r.h).1] at c1
    rw [(numbers_money l r.m r.h).2.1] at c2
    simp only [mineOf] at c1 c2
    rw [show marketAt r.after r.mkt.key = r.m' from rfl, show marketAt r.c r.mkt.key = r.m from rfl,
      show portfolioAt r.after r.pfl.key = r.h' from rfl, show portfolioAt r.c r.pfl.key = r.h from rfl, h,
      m.2.2.2.1, m.2.2.2.2.1, m.2.2.2.2.2.1, m.2.2.2.2.2.2.1]
    dsimp only
    split
    · omega
    · rfl
  · intro q hq
    exact Booked.owedBy_same (same_records (pid := r.pid) (dex := dx) (f.others q hq)).1

/-- `sum_change`, when the two agree on the places below the bound only. -/
theorem sum_change_lt {a b : Nat → Nat} {i n : Nat} (hi : i < n) (rest : ∀ j < n, j ≠ i → b j = a j) :
    ((List.range n).map b).sum + a i = ((List.range n).map a).sum + b i := by
  have h := sum_change (a := a) (b := fun j => if j < n then b j else a j) hi fun j ne => by
    split
    · exact rest j ‹_› ne
    · rfl
  have e : (List.range n).map (fun j => if j < n then b j else a j) = (List.range n).map b :=
    List.map_congr_left fun j hj => ite_eq_left (List.mem_range.mp hj)
  rw [e] at h
  simp only [ite_eq_left hi] at h
  exact h

/-- What stays of the position in a sum. -/
def stays (l : Rec.Leg) (f : Rec.Leg → Nat) : Nat := if l.posPnl = 0 then 0 else f (flatOf l)

theorem own_here (f : Facts r i l n') (g : Rec.Leg → Nat) :
    own r.after r.pfl.key r.mkt.key g + g l = own r.c r.pfl.key r.mkt.key g + stays l g := by
  obtain ⟨others, kept, gone⟩ := f.places
  have h := sum_change_lt (a := part (r.c.acctOrEmpty r.pfl.key).data r.mkt.key g)
    (b := part (r.after.acctOrEmpty r.pfl.key).data r.mkt.key g) f.small
    fun j hj ne => by simp only [part, others j hj ne]
  have a : part (r.c.acctOrEmpty r.pfl.key).data r.mkt.key g i = g l := by
    unfold part
    rw [f.here, ite_eq_left ⟨f.used, f.market⟩]
  have b : part (r.after.acctOrEmpty r.pfl.key).data r.mkt.key g i = stays l g := by
    unfold part stays
    by_cases z : l.posPnl = 0
    · rw [ite_eq_left z, ite_eq_right fun h => h.1 (gone z ▸ rfl)]
    · rw [ite_eq_right z, kept z, ite_eq_left ⟨f.used, f.market⟩]
  rw [own_eq, own_eq]
  rw [a, b] at h
  exact h

theorem own_elsewhere (f : Facts r i l n') {q : Pubkey} (ne : q ≠ r.mkt.key) (g : Rec.Leg → Nat) :
    own r.after r.pfl.key q g = own r.c r.pfl.key q g := by
  obtain ⟨others, kept, gone⟩ := f.places
  rw [own_eq, own_eq]
  refine congrArg List.sum (List.map_congr_left fun j hj => ?_)
  by_cases e : j = i
  · subst e
    have a : part (r.c.acctOrEmpty r.pfl.key).data q g j = 0 := by
      unfold part
      rw [f.here]
      exact ite_eq_right fun h => ne (h.2.symm.trans f.market)
    rw [a]
    unfold part
    by_cases z : l.posPnl = 0
    · exact ite_eq_right fun h => h.1 (gone z ▸ rfl)
    · rw [kept z]
      exact ite_eq_right fun h => ne (h.2.symm.trans f.market)
  · simp only [part, others j (List.mem_range.mp hj) e]

/-- My side has one position less, and the other side as many. -/
theorem holders_after (f : Facts r i l n') (side : UInt8) (two : side = SIDE_LONG ∨ side = SIDE_SHORT) :
    (if side = SIDE_LONG then r.m'.holdersLong else r.m'.holdersShort).toNat + holds side l =
      (if side = SIDE_LONG then r.m.holdersLong else r.m.holdersShort).toNat := by
  have t := others_keep f
  obtain ⟨-, -, a, b, -⟩ := t
  have mine := (((f.sane.2.1 r.pfl.key f.ours).2.2.2 l f.member).2.2.2.1).resolve_left f.open_
  have one : 1 ≤ (numbersOf l r.m r.h).holders.toNat := by
    have := f.closed.holders
    omega
  unfold numbersOf at one
  unfold holds
  rcases mine with s | s <;> rcases two with rfl | rfl <;>
    simp only [s, ↓reduceIte, show SIDE_SHORT ≠ SIDE_LONG by decide,
      show SIDE_LONG ≠ SIDE_SHORT by decide] at one a b ⊢ <;> omega

/-- The factor of a side with positions stays, and its contracts lose at most what I held. -/
theorem side_kept (f : Facts r i l n') (side : UInt8) (two : side = SIDE_LONG ∨ side = SIDE_SHORT)
    (some : (if side = SIDE_LONG then r.m'.holdersLong else r.m'.holdersShort).toNat ≠ 0) :
    (if side = SIDE_LONG then r.m'.factorLong else r.m'.factorShort) =
      (if side = SIDE_LONG then r.m.factorLong else r.m.factorShort) ∧
    (if side = SIDE_LONG then r.m.oiLong else r.m.oiShort).toNat ≤
      (if side = SIDE_LONG then r.m'.oiLong else r.m'.oiShort).toNat +
        (if l.side = side then contracts l r.m else 0) := by
  obtain ⟨-, -, a, b, c, d, e, g⟩ := others_keep f
  have gone : (if r.m.status = STATUS_WINDDOWN then contracts l r.m else 0) ≤ contracts l r.m := by
    split
    · exact Nat.le_refl _
    · exact Nat.zero_le _
  have mine := (((f.sane.2.1 r.pfl.key f.ours).2.2.2 l f.member).2.2.2.1).resolve_left f.open_
  have no : SIDE_SHORT ≠ SIDE_LONG := by decide
  have no' : SIDE_LONG ≠ SIDE_SHORT := by decide
  rcases two with rfl | rfl
  · simp only [↓reduceIte] at some ⊢
    rw [← a] at c e g
    refine ⟨UInt64.toNat_inj.mp (c.trans (ite_eq_right some)), ?_⟩
    rw [ite_eq_right fun h => some h.1] at e
    rcases mine with s | s
    · simp only [s, ↓reduceIte] at e ⊢
      omega
    · simp only [s, no, ↓reduceIte] at e ⊢
      omega
  · simp only [no, ↓reduceIte] at some ⊢
    rw [← b] at d e g
    refine ⟨UInt64.toNat_inj.mp (d.trans (ite_eq_right some)), ?_⟩
    rw [ite_eq_right fun h => some h.2] at g
    rcases mine with s | s
    · simp only [s, no', ↓reduceIte] at g ⊢
      omega
    · simp only [s, no, ↓reduceIte] at g ⊢
      omega

theorem rat_own_here (f : Facts r i l n') (side : UInt8) (two : side = SIDE_LONG ∨ side = SIDE_SHORT)
    (m : Rec.Market) :
    ExactSums.own r.after r.pfl.key r.mkt.key (exactOn side m) + exactOn side m l =
      ExactSums.own r.c r.pfl.key r.mkt.key (exactOn side m) := by
  obtain ⟨others, kept, gone⟩ := f.places
  have flat : SIDE_FLAT ≠ side := by
    rcases two with rfl | rfl <;> decide
  have h := ExactSums.sum_change (a := ExactSums.part (r.c.acctOrEmpty r.pfl.key).data r.mkt.key (exactOn side m))
    (b := ExactSums.part (r.after.acctOrEmpty r.pfl.key).data r.mkt.key (exactOn side m)) f.small
    fun j hj ne => by simp only [ExactSums.part, others j hj ne]
  have a : ExactSums.part (r.c.acctOrEmpty r.pfl.key).data r.mkt.key (exactOn side m) i = exactOn side m l := by
    unfold ExactSums.part
    rw [f.here, ite_eq_left ⟨f.used, f.market⟩]
  have b : ExactSums.part (r.after.acctOrEmpty r.pfl.key).data r.mkt.key (exactOn side m) i = 0 := by
    unfold ExactSums.part
    by_cases z : l.posPnl = 0
    · exact ite_eq_right fun h => h.1 (gone z ▸ rfl)
    · rw [kept z]
      split
      · exact ExactSums.exact_other flat
      · rfl
  rw [ExactSums.own_eq, ExactSums.own_eq]
  rw [a, b, Rat.add_zero] at h
  exact h

theorem rat_own_elsewhere (f : Facts r i l n') {q : Pubkey} (ne : q ≠ r.mkt.key) (g : Rec.Leg → Rat) :
    ExactSums.own r.after r.pfl.key q g = ExactSums.own r.c r.pfl.key q g := by
  obtain ⟨others, kept, gone⟩ := f.places
  rw [ExactSums.own_eq, ExactSums.own_eq]
  refine congrArg List.sum (List.map_congr_left fun j hj => ?_)
  by_cases e : j = i
  · subst e
    have a : ExactSums.part (r.c.acctOrEmpty r.pfl.key).data q g j = 0 := by
      unfold ExactSums.part
      rw [f.here]
      exact ite_eq_right fun h => ne (h.2.symm.trans f.market)
    rw [a]
    unfold ExactSums.part
    by_cases z : l.posPnl = 0
    · exact ite_eq_right fun h => h.1 (gone z ▸ rfl)
    · rw [kept z]
      exact ite_eq_right fun h => ne (h.2.symm.trans f.market)
  · simp only [ExactSums.part, others j (List.mem_range.mp hj) e]

/-- The sums over all portfolios. -/
theorem sums_after (f : Facts r i l n') (ps : List Pubkey) (once : ps.Nodup)
    (all : ∀ p ∈ ps, PortfolioOf r.after r.pid r.dex p) (q : Pubkey) (hq : MarketOf r.after r.pid r.dex q) :
    let m := marketAt r.after q
    heldIn r.after ps q (holds SIDE_LONG) ≤ m.holdersLong.toNat ∧
    heldIn r.after ps q (holds SIDE_SHORT) ≤ m.holdersShort.toNat ∧
    0 ≤ withoutHolder r.after ps q SIDE_LONG ∧ 0 ≤ withoutHolder r.after ps q SIDE_SHORT ∧
    heldIn r.after ps q (·.posPnl.toNat) ≤ m.totalPosPnl.toNat ∧
    heldIn r.after ps q (fun l => if l.side = SIDE_FLAT then 0 else 1) ≤ m.activeLegs.toNat := by
  have hq := (market_same f _ _).mp hq
  have all := fun p hp => (portfolio_same f _ _).mp (all p hp)
  have old := fun ps h1 h2 => f.sane.1 ps h1 h2 q hq
  have rest : ∀ p, p ≠ r.pfl.key → PortfolioOf r.c r.pid r.dex p → positions r.after p = positions r.c p :=
    fun p ne h => by simp only [positions, other_portfolio f h ne]
  have go (g : Rec.Leg → Nat) {T T' : Nat}
      (before : ∀ ps : List Pubkey, ps.Nodup → (∀ p ∈ ps, PortfolioOf r.c r.pid r.dex p) → heldIn r.c ps q g ≤ T)
      (change : own r.after r.pfl.key q g + T ≤ own r.c r.pfl.key q g + T') : heldIn r.after ps q g ≤ T' :=
    held_le f.ours before rest change ps once all
  -- on both sides: what the market counts covers the exact sizes
  have exact_ (side : UInt8) (d : Rat) (m : Rec.Market)
      (le : ∀ ps : List Pubkey, ps.Nodup → (∀ p ∈ ps, PortfolioOf r.c r.pid r.dex p) →
        0 ≤ withoutHolder r.c ps q side) (same : marketAt r.c q = m)
      (less : ExactSums.own r.after r.pfl.key q (exactOn side m) + d ≤
        ExactSums.own r.c r.pfl.key q (exactOn side m)) :
      ExactSums.held r.after ps q (exactOn side m) ≤
        ((if side = SIDE_LONG then m.oiLong else m.oiShort).toNat : Rat) - d := by
    refine ExactSums.held_le (P := PortfolioOf r.c r.pid r.dex) f.ours (fun qs h1 h2 => ?_) rest
      (ExactSums.own_nonneg _ _ _ _ _) less ps once all
    have := le qs h1 h2
    rw [ExactSums.withoutHolder_eq, same] at this
    grind
  by_cases e : q = r.mkt.key
  · subst e
    have legs := (others_keep f).2.1
    have pnl := (market_keeps f).2.2.2.2.2.2.2
    have count (side : UInt8) (two : side = SIDE_LONG ∨ side = SIDE_SHORT) :
        heldIn r.after ps r.mkt.key (holds side) ≤
          (if side = SIDE_LONG then r.m'.holdersLong else r.m'.holdersShort).toNat := by
      have before : ∀ ps : List Pubkey, ps.Nodup → (∀ p ∈ ps, PortfolioOf r.c r.pid r.dex p) →
          heldIn r.c ps r.mkt.key (holds side) ≤
            (if side = SIDE_LONG then r.m.holdersLong else r.m.holdersShort).toNat := fun ps a b => by
        rcases two with rfl | rfl
        · exact (old ps a b).1
        · exact (old ps a b).2.1
      refine go _ before ?_
      have own := own_here f (holds side)
      have zero : stays l (holds side) = 0 := by
        have flat : SIDE_FLAT ≠ side := by
          rcases two with rfl | rfl <;> decide
        unfold stays
        rw [holds, show (flatOf l).side = SIDE_FLAT from rfl, ite_eq_right flat, ite_self]
      have := holders_after f side two
      omega
    have size (side : UInt8) (two : side = SIDE_LONG ∨ side = SIDE_SHORT) :
        0 ≤ withoutHolder r.after ps r.mkt.key side := by
      rw [ExactSums.withoutHolder_eq]
      change 0 ≤ ((if side = SIDE_LONG then r.m'.oiLong else r.m'.oiShort).toNat : Rat) -
        ExactSums.held r.after ps r.mkt.key (exactOn side r.m')
      by_cases none_ : (if side = SIDE_LONG then r.m'.holdersLong else r.m'.holdersShort).toNat = 0
      · have := count side two
        rw [none_] at this
        rw [ExactSums.held_none (Nat.le_zero.mp this)]
        have : (0 : Rat) ≤ ((if side = SIDE_LONG then r.m'.oiLong else r.m'.oiShort).toNat : Rat) :=
          Rat.natCast_nonneg
        grind
      obtain ⟨factor, oi⟩ := side_kept f side two none_
      have same : exactOn side r.m' = exactOn side r.m := by
        funext x
        unfold exactOn Audit.sideFactor
        split
        · next s =>
          rcases two with rfl | rfl
          · simp only [↓reduceIte] at factor
            simp only [s, beq_self_eq_true, ↓reduceIte, factor]
          · simp only [show SIDE_SHORT ≠ SIDE_LONG by decide, ↓reduceIte] at factor
            simp only [s, show (SIDE_SHORT == SIDE_LONG) = false by decide, Bool.false_eq_true, ↓reduceIte, factor]
        · rfl
      rw [same]
      have mine : ((if l.side = side then contracts l r.m else 0 : Nat) : Rat) ≤ exactOn side r.m l := by
        split
        · next s =>
          have written := ((f.sane.2.1 r.pfl.key f.ours).2.2.2 l f.member).2.2.2.2.2.1 f.open_
          exact s ▸ ExactSums.contracts_le_exact (UInt64.lt_iff_toNat_lt.mp written.1)
        · exact ExactSums.exact_nonneg _ _ _
      have held := exact_ side (exactOn side r.m l) r.m (fun ps a b => by
        rcases two with rfl | rfl
        · exact (old ps a b).2.2.1
        · exact (old ps a b).2.2.2.1) rfl (by rw [rat_own_here f side two r.m]; exact Rat.le_refl)
      have oi : (((if side = SIDE_LONG then r.m.oiLong else r.m.oiShort).toNat : Nat) : Rat) ≤
          (((if side = SIDE_LONG then r.m'.oiLong else r.m'.oiShort).toNat +
            (if l.side = side then contracts l r.m else 0) : Nat) : Rat) := Rat.natCast_le_natCast.mpr oi
      rw [Rat.natCast_add] at oi
      grind
    have oP := own_here f (·.posPnl.toNat)
    have oN := own_here f (fun l => if l.side = SIDE_FLAT then 0 else 1)
    have zP : stays l (·.posPnl.toNat) = l.posPnl.toNat := by
      unfold stays
      split
      · next z => rw [z]; rfl
      · rfl
    have zN : stays l (fun l => if l.side = SIDE_FLAT then 0 else 1) = 0 := by
      unfold stays
      split
      · rfl
      · rfl
    rw [zP] at oP
    rw [zN, ite_eq_right f.open_] at oN
    refine ⟨count SIDE_LONG (.inl rfl), count SIDE_SHORT (.inr rfl), size SIDE_LONG (.inl rfl),
      size SIDE_SHORT (.inr rfl), go _ (fun ps a b => (old ps a b).2.2.2.2.1) ?_,
      go _ (fun ps a b => (old ps a b).2.2.2.2.2) ?_⟩
    · change _ + r.m.totalPosPnl.toNat ≤ _ + r.m'.totalPosPnl.toNat
      rw [pnl]
      omega
    · change _ + r.m.activeLegs.toNat ≤ _ + r.m'.activeLegs.toNat
      omega
  · dsimp only
    have same (g : Rec.Leg → Nat) {T : Nat} : own r.after r.pfl.key q g + T ≤ own r.c r.pfl.key q g + T :=
      Nat.le_of_eq (congrArg (· + T) (own_elsewhere f e g))
    have size (side : UInt8) (before : ∀ ps : List Pubkey, ps.Nodup → (∀ p ∈ ps, PortfolioOf r.c r.pid r.dex p) →
        0 ≤ withoutHolder r.c ps q side) : 0 ≤ withoutHolder r.after ps q side := by
      have held := exact_ side 0 (marketAt r.c q) before rfl
        (by rw [Rat.add_zero, rat_own_elsewhere f e]; exact Rat.le_refl)
      rw [ExactSums.withoutHolder_eq, other_market f hq e]
      grind
    rw [other_market f hq e]
    exact ⟨go _ (fun ps a b => (old ps a b).1) (same _), go _ (fun ps a b => (old ps a b).2.1) (same _),
      size _ (fun ps a b => (old ps a b).2.2.1), size _ (fun ps a b => (old ps a b).2.2.2.1),
      go _ (fun ps a b => (old ps a b).2.2.2.2.1) (same _), go _ (fun ps a b => (old ps a b).2.2.2.2.2) (same _)⟩

/-- Every market keeps its number and its status. -/
theorem rules (f : Facts r i l n') {q : Pubkey} (hq : MarketOf r.c r.pid r.dex q) :
    (marketAt r.after q).marketId = (marketAt r.c q).marketId ∧
    (marketAt r.after q).status = (marketAt r.c q).status := by
  by_cases e : q = r.mkt.key
  · subst e
    exact ⟨(market_keeps f).2.1, (market_keeps f).2.2.1⟩
  · rw [other_market f hq e]
    exact ⟨rfl, rfl⟩

theorem active_used {d : ByteArray} {j : Nat} (g : Rec.Leg → UInt64) (h : (positionIn d j).active ≠ 0) :
    active d g j = (g (positionIn d j)).toNat := ite_eq_right h

theorem active_free {d : ByteArray} {j : Nat} (g : Rec.Leg → UInt64) (h : (positionIn d j).active = 0) :
    active d g j = 0 := ite_eq_left h

/-- Place `i` in a sum of the portfolio's header. -/
theorem header_part (f : Facts r i l n') (g : Rec.Leg → UInt64) (flat : g (flatOf l) = 0) :
    sumOf g (r.after.acctOrEmpty r.pfl.key).data + (g l).toNat =
      sumOf g (r.c.acctOrEmpty r.pfl.key).data := by
  obtain ⟨others, kept, gone⟩ := f.places
  have small := f.small
  have here := f.here
  have used := f.used
  rw [header_sum, header_sum]
  generalize (r.after.acctOrEmpty r.pfl.key).data = d' at *
  generalize (r.c.acctOrEmpty r.pfl.key).data = d at *
  have a : active d g i = (g l).toNat := by rw [active_used g (here ▸ used), here]
  have b : active d' g i = 0 := by
    by_cases z : l.posPnl = 0
    · exact active_free g (gone z ▸ rfl)
    · have k := kept z
      rw [active_used g (by rw [k]; exact used), k, flat]
      rfl
  have h := sum_change_lt (a := active d g) (b := active d' g) small fun j hj ne => by
    simp only [active, others j hj ne]
  omega

theorem totals_after (f : Facts r i l n') : SumsExact (r.after.acctOrEmpty r.pfl.key).data := by
  obtain ⟨t1, t2, t3, t4⟩ := (f.sane.2.1 r.pfl.key f.ours).1
  obtain ⟨others, kept, gone⟩ := f.places
  have h : Rec.Portfolio.readBytes (r.after.acctOrEmpty r.pfl.key).data = _ := header_eq f
  have c1 := f.closed.locked
  have c2 := f.closed.mm
  have c3 := f.closed.im
  have p1 := header_part f Rec.Leg.lockedMm rfl
  have p2 := header_part f Rec.Leg.cachedMm rfl
  have p3 := header_part f Rec.Leg.cachedIm rfl
  rw [(numbers_money l r.m r.h).2.1] at c1
  rw [(numbers_money l r.m r.h).2.2.1] at c2
  rw [(numbers_money l r.m r.h).2.2.2] at c3
  simp only [mineOf] at c1 c2 c3
  change r.h.totalLockedMm.toNat = _ at t1
  change r.h.totalMm.toNat = _ at t2
  change r.h.totalIm.toNat = _ at t3
  unfold SumsExact
  rw [h]
  refine ⟨?_, ?_, ?_, fun j hj => ?_⟩
  · dsimp only
    omega
  · dsimp only
    omega
  · dsimp only
    omega
  · by_cases e : j = i
    · subst e
      intro x _
      by_cases z : l.posPnl = 0
      · have : x = noPosition := gone z
        rw [this]
        exact ⟨rfl, rfl, rfl⟩
      · have : x = flatOf l := kept z
        rw [this]
        exact ⟨rfl, rfl, rfl⟩
    · rw [others j hj e]
      exact t4 j hj

/-- What the portfolios look like. -/
theorem portfolios_after (f : Facts r i l n') (p : Pubkey) (hp : PortfolioOf r.after r.pid r.dex p) :
    SumsExact (r.after.acctOrEmpty p).data ∧
    (∀ j < 8, (positionIn (r.after.acctOrEmpty p).data j).active = 0 →
      positionIn (r.after.acctOrEmpty p).data j = noPosition) ∧ ((positions r.after p).map (·.marketId)).Nodup ∧
    ∀ x ∈ positions r.after p, MarketOf r.after r.pid r.dex x.market ∧
      x.marketId = (marketAt r.after x.market).marketId ∧ (x.side ≠ SIDE_FLAT ∨ 0 < x.posPnl) ∧
      (x.side = SIDE_FLAT ∨ x.side = SIDE_LONG ∨ x.side = SIDE_SHORT) ∧ (x.side = SIDE_FLAT ↔ x.qty = 0) ∧
      (x.side ≠ SIDE_FLAT → 0 < x.factor ∧ sideFactor x (marketAt r.after x.market) ≤ x.factor) ∧
      (x.side ≠ SIDE_FLAT → (marketAt r.after x.market).status ≠ STATUS_RESOLVED) ∧
        x.cachedMm.toNat ≤ 2 ^ 57 ∧ x.cachedIm.toNat ≤ 2 ^ 57 := by
  have hp0 := hp
  have hp := (portfolio_same f _ _).mp hp
  obtain ⟨totals, free, once, each⟩ := f.sane.2.1 p hp
  -- a position that is still there was written at a factor at least as large as its side's now
  have factor : ∀ x ∈ positions r.after p, x ∈ positions r.c p → x.side ≠ SIDE_FLAT →
      0 < x.factor ∧ sideFactor x (marketAt r.after x.market) ≤ x.factor := by
    intro x now before open_
    obtain ⟨market, -, -, sides, -, written, -⟩ := each x before
    have was := written open_
    by_cases e : x.market = r.mkt.key
    · have two := sides.resolve_left open_
      have count := (sums_after f [p] (by simp) (by simpa using hp0) r.mkt.key
        ((market_same f _ _).mpr f.isMarket))
      have one : holds x.side x ≤ heldIn r.after [p] r.mkt.key (holds x.side) := by
        rw [heldIn_eq, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero]
        exact le_sum (holds x.side) (List.mem_filter.mpr ⟨now, by simpa using e⟩)
      rw [show holds x.side x = 1 from ite_eq_left rfl] at one
      have some : (if x.side = SIDE_LONG then r.m'.holdersLong else r.m'.holdersShort).toNat ≠ 0 := by
        rcases two with s | s
        · rw [s] at one
          have := Nat.le_trans one count.1
          rw [s, ite_eq_left rfl]
          exact Nat.ne_of_gt this
        · rw [s] at one
          have := Nat.le_trans one count.2.1
          rw [s, ite_eq_right (by decide)]
          exact Nat.ne_of_gt this
      have kept := (side_kept f x.side two some).1
      have same : sideFactor x (marketAt r.after x.market) = sideFactor x (marketAt r.c x.market) := by
        rw [e]
        change sideFactor x r.m' = sideFactor x r.m
        unfold Audit.sideFactor
        rcases two with s | s
        · simp only [s, ↓reduceIte] at kept
          simp only [s, beq_self_eq_true, ↓reduceIte, kept]
        · simp only [s, show SIDE_SHORT ≠ SIDE_LONG by decide, ↓reduceIte] at kept
          simp only [s, show (SIDE_SHORT == SIDE_LONG) = false by decide, Bool.false_eq_true, ↓reduceIte, kept]
      exact same ▸ was
    · rw [other_market f market e]
      exact was
  have old : ∀ x ∈ positions r.after p, x ∈ positions r.c p → MarketOf r.after r.pid r.dex x.market ∧
      x.marketId = (marketAt r.after x.market).marketId ∧ (x.side ≠ SIDE_FLAT ∨ 0 < x.posPnl) ∧
      (x.side = SIDE_FLAT ∨ x.side = SIDE_LONG ∨ x.side = SIDE_SHORT) ∧ (x.side = SIDE_FLAT ↔ x.qty = 0) ∧
      (x.side ≠ SIDE_FLAT → 0 < x.factor ∧ sideFactor x (marketAt r.after x.market) ≤ x.factor) ∧
      (x.side ≠ SIDE_FLAT → (marketAt r.after x.market).status ≠ STATUS_RESOLVED) ∧
        x.cachedMm.toNat ≤ 2 ^ 57 ∧ x.cachedIm.toNat ≤ 2 ^ 57 := by
    intro x now hx
    obtain ⟨a, b, c, d, e, -, g⟩ := each x hx
    have same := rules f a
    refine ⟨(market_same f _ _).mpr a, ?_, c, d, e, factor x now hx, ?_⟩
    · rw [same.1]
      exact b
    · rw [same.2]
      exact g
  by_cases e : p = r.pfl.key
  · subst e
    refine ⟨totals_after f, fun j hj z => ?_, ?_, fun x hx => ?_⟩
    · obtain ⟨others, kept, gone⟩ := f.places
      by_cases ne : j = i
      · subst ne
        by_cases g : l.posPnl = 0
        · exact gone g
        · rw [kept g] at z
          exact absurd z f.used
      · rw [others j hj ne] at z ⊢
        exact free j hj z
    · obtain ⟨others, kept, gone⟩ := f.places
      have back (j : Nat) (hj : j < 8) (h : (positionIn (r.after.acctOrEmpty r.pfl.key).data j).active ≠ 0) :
          (positionIn (r.c.acctOrEmpty r.pfl.key).data j).active ≠ 0 ∧
          (positionIn (r.after.acctOrEmpty r.pfl.key).data j).marketId =
            (positionIn (r.c.acctOrEmpty r.pfl.key).data j).marketId := by
        by_cases ne : j = i
        · subst ne
          have z : l.posPnl ≠ 0 := fun z => h (gone z ▸ rfl)
          rw [f.here, kept z]
          exact ⟨f.used, rfl⟩
        · rw [others j hj ne] at h ⊢
          exact ⟨h, rfl⟩
      unfold positions
      rw [List.Nodup, List.pairwise_map, List.pairwise_filter, List.pairwise_map, List.pairwise_iff_getElem]
      simp only [List.length_range, List.getElem_range, decide_eq_true_eq]
      intro a b ha hb lt aa ab same
      have xa := back a (by simpa using ha) aa
      have xb := back b (by simpa using hb) ab
      rw [xa.2, xb.2] at same
      exact Nat.ne_of_lt lt (one_place once ha hb xa.1 xb.1 same)
    · rcases ((money_free f).2.2 x).mp hx with ⟨before, -⟩ | ⟨rfl, gain⟩
      · exact old x hx before
      · obtain ⟨a, b, -⟩ := each l f.member
        refine ⟨(market_same f _ _).mpr a, ?_, .inr gain, .inl rfl, ⟨fun _ => rfl, fun _ => rfl⟩,
          fun n => absurd rfl n, fun n => absurd rfl n, Nat.zero_le _, Nat.zero_le _⟩
        change l.marketId = (marketAt r.after l.market).marketId
        rw [(rules f a).1]
        exact b
  · have same := other_portfolio f hp e
    have unchanged : positions r.after p = positions r.c p := by simp only [positions, same]
    refine ⟨by rw [same]; exact totals, by rw [same]; exact free, by rw [unchanged]; exact once, fun x hx => ?_⟩
    exact old x hx (unchanged ▸ hx)

/-- The program's limits. -/
theorem limits_after (f : Facts r i l n') (q : Pubkey) (hq : MarketOf r.after r.pid r.dex q) :
    Limits (marketAt r.after q) := by
  have hq := (market_same f _ _).mp hq
  by_cases e : q = r.mkt.key
  · subst e
    obtain ⟨a1, a2, a3, a4, a5, a6, a7, -, -, -, a11, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, -, b11, b12, keys⟩ :=
      (f.sane.2.2.1 r.mkt.key hq).1
    change r.m.status = _ → r.m.oiLong = r.m.oiShort at a1
    change r.m.oiLong ≤ _ at a2
    change r.m.oiShort ≤ _ at a3
    change r.m.factorLong.toNat ≤ _ at a4
    change r.m.factorShort.toNat ≤ _ at a5
    change max r.m.oiLong.toNat r.m.oiShort.toNat * r.m.markPrice.toNat ≤ _ at a11
    change r.m.status = _ → FactorKept r.m.factorLong.toNat ∧ FactorKept r.m.factorShort.toNat at b12
    obtain ⟨-, -, hl, hs, fl, fs, ol, os⟩ := others_keep f
    have active (s : r.m.status = STATUS_ACTIVE) : (if r.m.status = STATUS_WINDDOWN then contracts l r.m else 0) = 0 :=
      ite_eq_right (by rw [s]; decide)
    have hasPrice : r.m.markPrice ≠ 0 := by
      have := SaneStep.priced f.sane f.ours f.member
      rw [f.market] at this
      exact this
    have less_l : r.m'.oiLong.toNat ≤ r.m.oiLong.toNat := by
      rw [ol]
      repeat' split
      all_goals omega
    have less_s : r.m'.oiShort.toNat ≤ r.m.oiShort.toNat := by
      rw [os]
      repeat' split
      all_goals omega
    have two_l : r.m'.factorLong.toNat = FACTOR_ONE.toNat ∨ r.m'.factorLong = r.m.factorLong := by
      rw [← UInt64.toNat_inj (b := r.m.factorLong), fl]
      by_cases z : (r.m.holdersLong.toNat - if l.side = SIDE_LONG then 1 else 0) = 0
      · rw [ite_eq_left z]
        exact .inl rfl
      · rw [ite_eq_right z]
        exact .inr rfl
    have two_s : r.m'.factorShort.toNat = FACTOR_ONE.toNat ∨ r.m'.factorShort = r.m.factorShort := by
      rw [← UInt64.toNat_inj (b := r.m.factorShort), fs]
      by_cases z : (r.m.holdersShort.toNat - if l.side = SIDE_LONG then 0 else 1) = 0
      · rw [ite_eq_left z]
        exact .inl rfl
      · rw [ite_eq_right z]
        exact .inr rfl
    have one_kept : FactorKept FACTOR_ONE.toNat := by decide
    have one_l : r.m'.holdersLong = 0 → r.m'.factorLong.toNat = FACTOR_ONE.toNat := fun z => by
      rw [fl, ← hl, z]
      rfl
    have one_s : r.m'.holdersShort = 0 → r.m'.factorShort.toNat = FACTOR_ONE.toNat := fun z => by
      rw [fs, ← hs, z]
      rfl
    have empty : r.m'.holdersLong = 0 ∧ r.m'.holdersShort = 0 → r.m'.oiLong = 0 ∧ r.m'.oiShort = 0 := fun z => by
      rw [← UInt64.toNat_inj, ← UInt64.toNat_inj, ol, os, ← hl, ← hs, z.1, z.2]
      exact ⟨rfl, rfl⟩
    have equal (s : r.m.status = STATUS_ACTIVE) : r.m'.oiLong = r.m'.oiShort := by
      apply UInt64.toNat_inj.mp
      simp only [ol, os, active s, ite_self, Nat.sub_zero, a1 s]
    have same : r.m' = { r.m with
        oiLong := r.m'.oiLong, oiShort := r.m'.oiShort, holdersLong := r.m'.holdersLong,
        holdersShort := r.m'.holdersShort, factorLong := r.m'.factorLong, factorShort := r.m'.factorShort,
        activeLegs := r.m'.activeLegs } := (others_keep f).1
    unfold Limits
    rw [show marketAt r.after r.mkt.key = r.m' from rfl]
    have status : r.m'.status = r.m.status := (market_keeps f).2.2.1
    have n1 : r.m'.oiLong ≤ MAX_OI := UInt64.le_iff_toNat_le.mpr
      (Nat.le_trans less_l (UInt64.le_iff_toNat_le.mp a2))
    have n2 : r.m'.oiShort ≤ MAX_OI := UInt64.le_iff_toNat_le.mpr
      (Nat.le_trans less_s (UInt64.le_iff_toNat_le.mp a3))
    have n3 : r.m'.factorLong.toNat ≤ FACTOR_ONE.toNat := by
      rcases two_l with h | h
      · exact Nat.le_of_eq h
      · rw [h]
        exact a4
    have n4 : r.m'.factorShort.toNat ≤ FACTOR_ONE.toNat := by
      rcases two_s with h | h
      · exact Nat.le_of_eq h
      · rw [h]
        exact a5
    have notional : max r.m'.oiLong.toNat r.m'.oiShort.toNat * r.m'.markPrice.toNat ≤
        MAX_MKT_NOTIONAL.toNat * POS_SCALE.toNat := by
      have price : r.m'.markPrice = r.m.markPrice := by
        rw [same]
      rw [price]
      exact Nat.le_trans (Nat.mul_le_mul_right _ (by omega)) a11
    have factors (s : r.m'.status = STATUS_ACTIVE) :
        FactorKept r.m'.factorLong.toNat ∧ FactorKept r.m'.factorShort.toNat := by
      have old := b12 (status ▸ s)
      constructor
      · rcases two_l with h | h
        · exact h ▸ one_kept
        · rw [h]
          exact old.1
      · rcases two_s with h | h
        · exact h ▸ one_kept
        · rw [h]
          exact old.2
    have noPrice : r.m'.markPrice ≠ 0 := by
      rw [same]
      exact hasPrice
    have eq' (s : r.m'.status = STATUS_ACTIVE) : r.m'.oiLong = r.m'.oiShort := equal (status ▸ s)
    generalize r.m' = m' at same n1 n2 n3 n4 one_l one_s empty notional factors noPrice eq' ⊢
    subst_eqs
    rw [same] at n1 n2 n3 n4 one_l one_s empty notional factors noPrice eq' ⊢
    exact ⟨eq', n1, n2, n3, n4, a6, a7, one_l, one_s, empty, notional, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10,      fun z => absurd z noPrice, b11, factors, keys⟩
  · rw [other_market f hq e]
    exact (f.sane.2.2.1 q hq).1

/-- No trade, so the premium is as old as before. -/
theorem started_after (f : Facts r i l n') (q : Pubkey) (hq : MarketOf r.after r.pid r.dex q) :
    (marketAt r.after q).premiumSlot = (marketAt r.c q).premiumSlot := by
  by_cases e : q = r.mkt.key
  · subst e
    rw [show marketAt r.after r.mkt.key = r.m' from rfl, market_eq f]
    split <;> rfl
  · rw [other_market f ((market_same f _ _).mp hq) e]

theorem same_sol (f : Facts r i l n') : ∀ q ∈ [r.mkt.key, r.pfl.key],
    (r.after.acctOrEmpty q).lamports = (r.c.acctOrEmpty q).lamports := by
  intro q hq
  obtain ⟨_, -, -, market⟩ := f.marketData
  obtain ⟨_, -, -, portfolio⟩ := f.portfolioData
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl
  · rw [market]
  · rw [portfolio]

theorem rich_after (f : Facts r i l n') (q : Pubkey)
    (hq : MarketOf r.after r.pid r.dex q ∨ PortfolioOf r.after r.pid r.dex q) :
    (r.after.acctOrEmpty q).lamports ≠ 0 := by
  have old := f.sane.2.2.2 q (.inr (hq.imp (market_same f _ _).mp (portfolio_same f _ _).mp))
  by_cases e : q ∈ [r.mkt.key, r.pfl.key]
  · rw [same_sol f q e]
    exact old
  · rw [(same_records (pid := r.pid) (dex := r.dex) (f.others q e)).1]
    exact old

theorem sol_after (f : Facts r i l n') (q : Pubkey)
    (hq : q = r.dex ∧ DexOf r.after r.pid q ∨ MarketOf r.after r.pid r.dex q ∨ PortfolioOf r.after r.pid r.dex q) :
    (r.after.acctOrEmpty q).lamports ≠ 0 := by
  rcases hq with ⟨e, isDex⟩ | hq
  · have mkt : q ≠ r.mkt.key := ne_dex_size isDex ((market_same f _ _).mpr f.isMarket).2.1 (by decide)
    have pfl : q ≠ r.pfl.key := ne_dex_size isDex ((portfolio_same f _ _).mpr f.ours).2.1 (by decide)
    refine dex_rich (f.sane.2.2.2 q) e isDex ?_
    rw [f.others q (by simp [mkt, pfl])]
  exact rich_after f q hq

/-- What the two accounts record together stays the same, no tokens move, and no other record changes. -/
theorem moneyIsThere (r : Call) (done : r.Happened) (dex vault : Pubkey) (out : vault ∉ [r.mkt.key, r.pfl.key]) :
    MoneyBooked r.pid dex vault [r.mkt.key, r.pfl.key] r.c r.after := by
  obtain ⟨i, l, n', f⟩ := facts r done
  exact balanced f dex vault out

/-- Sentences 1 to 4. -/
theorem closesOnePosition : ClosesOnePosition := fun r done => by
  obtain ⟨i, l, n', f⟩ := facts r done
  have data := only_data r done.1
  exact ⟨⟨l, only_dead f, money_free f, others_keep f⟩, (market_same f _ _).mpr f.isMarket,
    (portfolio_same f _ _).mpr f.ours, data.1, data.2, only r done.1, sums_after f, portfolios_after f,
    fun q hq => ⟨limits_after f q hq, by
      rw [started_after f q hq]
      exact Nat.le_trans (f.sane.2.2.1 q ((market_same f _ _).mp hq)).2 (Percolator.DexSol.later r done.1)⟩,
    sol_after f⟩

end Percolator.Core.Proofs.ClearPosition
