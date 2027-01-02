import Percolator.Core.Proofs.QuickKeeperArith
import Percolator.Core.Proofs.QuickKeeperLocks
import Percolator.Core.Proofs.FactorTop

/-! # What a keeper that is quick enough saves the bankruptcy buffer (percolator-lean#450)

One measure carries it (`wants`): what the positions of the market lack for the price updates that are still free. It is
0 when all locks are full. While no side is cut, a price update uses up one of the free updates and leaves the measure.
Every other instruction adds at most the rounding of two positions. When a side is cut, or the free updates are used
up, what is left of the measure covers what is owed, and the proof of 4h goes on from there. -/
set_option autoImplicit false

namespace Percolator.Core.Proofs.QuickKeeper
open LeanSVM LeanSVM.Verify Percolator Percolator.Core
open Percolator.Core.Audit Percolator.Core.Audit.Positions Percolator.Core.Audit.Headline
open Percolator.Core.Proofs.Lent (held)
open Percolator.Core.Proofs.LateKeeper
open Percolator.Core.Proofs.Never (path_append)

/-- The number on the page. -/
example (m : Rec.Market) (h : m.mmBps = 250) (h' : m.maxMoveBps = 5) : MarginPays m 49 ∧ ¬ MarginPays m 50 := by
  unfold MarginPays
  rw [h, h']
  decide

def updates (k : Pubkey) (es : List TxEntry) : Nat := (es.filter (UpdatesPrice k)).length

/-! ### The invariant -/

def want (c : Chain) (k : Pubkey) (N G : Nat) (p : Pubkey) : Int := ((held c p k).map (wants N G (marketAt c k))).sum

/-- As `LateKeeper.Within`, with what the positions lack for the free updates in place of what they owe. -/
def Ready (c : Chain) (pid dex k : Pubkey) (start allowed N G : Nat) : Prop :=
  ∀ ps : List Pubkey, ps.Nodup → (∀ p ∈ ps, PortfolioOf c pid dex p) →
    (ps.map (want c k N G)).sum + ((start : Int) - (marketAt c k).bankruptcyBuffer.toNat) * (scale * N) ≤
      (allowed : Int) * (scale * N)

theorem want_nonneg (c : Chain) (k : Pubkey) (N G : Nat) (p : Pubkey) : 0 ≤ want c k N G p :=
  g6_sum_nonneg _ (wants_nonneg N G _) _

theorem short_le (c : Chain) (k : Pubkey) (N G : Nat) (p : Pubkey) : short c k p * N ≤ want c k N G p := by
  unfold short want
  induction held c p k with
  | nil => simp
  | cons l L ih =>
    simp only [List.map_cons, List.sum_cons, Int.add_mul]
    have := owes_le N G (marketAt c k) l
    omega

theorem Ready.within {c : Chain} {pid dex k : Pubkey} {start allowed N G : Nat} (pos : 0 < N)
    (ready : Ready c pid dex k start allowed N G) : Within c pid dex k start allowed := by
  intro ps once all
  have h := ready ps once all
  have sum : (ps.map (short c k)).sum * N ≤ (ps.map (want c k N G)).sum := by
    clear h all once
    induction ps with
    | nil => simp
    | cons p ps ih =>
      simp only [List.map_cons, List.sum_cons, Int.add_mul]
      have := short_le c k N G p
      omega
  refine Int.le_of_mul_le_mul_right (a := (N : Int)) ?_ (by omega)
  rw [Int.add_mul, Int.mul_assoc, Int.mul_assoc]
  omega

theorem Ready.more {c : Chain} {pid dex k : Pubkey} {start allowed allowed' N G : Nat}
    (ready : Ready c pid dex k start allowed N G) (le : allowed ≤ allowed') :
    Ready c pid dex k start allowed' N G := fun ps once all =>
  Int.le_trans (ready ps once all) (Int.mul_le_mul_of_nonneg_right (by omega)
    (Int.mul_nonneg (by decide) (Int.natCast_nonneg _)))

theorem int_sum_zero {α : Type} (f : α → Int) : ∀ L : List α, (∀ x ∈ L, f x = 0) → (L.map f).sum = 0
  | [], _ => rfl
  | x :: L, zero => by
    rw [List.map_cons, List.sum_cons, zero x List.mem_cons_self,
      int_sum_zero f L fun y h => zero y (List.mem_cons_of_mem _ h), Int.add_zero]

/-! ### The start -/

/-- In an uncut market a settled position with a full lock lacks nothing. -/
theorem full_wants {c : Chain} {pid dex k p : Pubkey} (sane : Sane c pid dex) (tops : Tops c pid)
    (is : PortfolioOf c pid dex p) (uncut : Uncut (marketAt c k)) {l : Rec.Leg} (mem : l ∈ held c p k)
    (settled : l.entryK = index (marketAt c k) l.side) (lock : mm l (marketAt c k) ≤ l.lockedMm.toNat)
    {move N free : Nat} {G : Nat → Nat} (cover : Cover move (marketAt c k).mmBps.toNat N free G) {j : Nat}
    (le : j ≤ free) : wants N (G j) (marketAt c k) l = 0 := by
  obtain ⟨inside, side, -⟩ := mem_held.mp mem
  have shape := (sane.2.1 p is).2.2.2 l inside
  have some : l.qty ≠ 0 := fun z => side (shape.2.2.2.2.1.mpr z)
  obtain ⟨same, pos⟩ := written_at_one sane is uncut mem (tops.held is k l mem)
  exact wants_full settled (qty_le_contracts same pos)
    (margin_covers cover le (Nat.le_trans (mm_value some) lock))

/-! ### How far the index is from where a position was settled -/

/-- No position of the market was settled more than `D` index units above where its side stands now. -/
def Near (c : Chain) (pid dex k : Pubkey) (D : Nat) : Prop := ∀ p, PortfolioOf c pid dex p → ∀ l ∈ held c p k,
  (l.entryK.toNat : Int) - (index (marketAt c k) l.side).toNat ≤ D

/-- So near, no booking takes everything: on an uncut side the index has moved by less than a field holds. -/
theorem near_fit {c : Chain} {pid dex k p : Pubkey} {D : Nat} (sane : Sane c pid dex) (tops : Tops c pid)
    (is : PortfolioOf c pid dex p) (uncut : Uncut (marketAt c k)) (near : Near c pid dex k D)
    (small : D ≤ 10000000000000000) {l : Rec.Leg} (mem : l ∈ held c p k) :
    -(2 ^ 64 - 1) < (((index (marketAt c k) l.side).toNat : Int) - l.entryK.toNat) * (Audit.FACTOR_ONE : Nat) /
      (l.factor.toNat : Int) := by
  obtain ⟨same, pos⟩ := written_at_one sane is uncut mem (tops.held is k l mem)
  have one : l.factor.toNat = Audit.FACTOR_ONE := by
    rw [← same]
    unfold sideFactor
    split
    · exact uncut.1
    · exact uncut.2
  have := near p is l mem
  rw [one, Int.mul_ediv_cancel _ (by omega)]
  omega

theorem near_losses {c : Chain} {pid dex k : Pubkey} {D : Nat} (sane : Sane c pid dex) (tops : Tops c pid)
    (uncut : Uncut (marketAt c k)) (near : Near c pid dex k D) (small : D ≤ 10000000000000000) :
    LossesFit c pid dex k := by
  intro p is l mem at_
  have mem : l ∈ held c p k := List.mem_filter.mpr ⟨mem, decide_eq_true at_⟩
  obtain ⟨inside, side, -⟩ := mem_held.mp mem
  have shape := (sane.2.1 p is).2.2.2 l inside
  have some : l.qty ≠ 0 := fun z => side (shape.2.2.2.2.1.mpr z)
  have fit := near_fit sane tops is uncut near small mem
  obtain ⟨same, pos⟩ := written_at_one sane is uncut mem (tops.held is k l mem)
  have one : l.factor.toNat = Audit.FACTOR_ONE := by
    rw [← same]
    unfold sideFactor
    split
    · exact uncut.1
    · exact uncut.2
  have exact_ : (((index (marketAt c k) l.side).toNat : Int) - l.entryK.toNat) * (Audit.FACTOR_ONE : Nat) /
      (l.factor.toNat : Int) = ((index (marketAt c k) l.side).toNat : Int) - l.entryK.toNat := by
    rw [one, Int.mul_ediv_cancel _ (by omega)]
  have low := near p is l mem
  have moved_ := moved_exact l (index (marketAt c k) l.side) fit
  rw [moved_, exact_]
  have unit : ((POS_SCALE.toNat : Int) * K_SCALE.toNat * (Audit.PARTS : Nat)) = 10000000000000000 := by decide
  have most : Impl.Settle.most.toNat = 18446744073709551615 := by decide
  rw [unit, most]
  refine (Int.le_ediv_iff_mul_le (by decide)).mpr ?_
  have q : l.qty.toNat < 18446744073709551616 := l.qty.toNat_lt
  have d : -(10000000000000000 : Int) ≤
      min (((index (marketAt c k) l.side).toNat : Int) - l.entryK.toNat) (2 ^ 64 - 1) := by omega
  have := Int.mul_le_mul_of_nonneg_left d (Int.natCast_nonneg l.qty.toNat)
  omega

/-- A price update of an uncut market moves the index of a position's side down by at most a full step. -/
theorem index_fall (dep : Deployment) (dex k p : Pubkey) (a b : Chain) (e : TxEntry) (s : Step dep dex k a e b)
    (price : UpdatesPrice k e) (is : PortfolioOf a dep.progId dex p) (uncut : Uncut (marketAt a k)) {l : Rec.Leg}
    (mem : l ∈ held a p k) :
    ((index (marketAt a k) l.side).toNat : Int) - (index (marketAt b k) l.side).toNat ≤ fullStep (marketAt a k) := by
  have sane := (Never.reached_sane Never.opsStep s.reached).2 dex
  have tops : Tops a dep.progId := FactorTop.reached_top dep a s.reached
  obtain ⟨isSide, -, -, -, holders⟩ := position_facts dep dex k p a s.reached is l mem
  obtain ⟨same, pos⟩ := written_at_one sane is uncut mem (tops.held is k l mem)
  have one : (factorOf (marketAt a k) l.side).toNat = Audit.FACTOR_ONE := by
    rw [← sideFactor_eq]
    unfold sideFactor
    split
    · exact uncut.1
    · exact uncut.2
  obtain ⟨down, -, sides⟩ := price_sides dep dex k a b e s price holders
  have fall := (sides l.side isSide).2
  rw [one, Int.natCast_mul] at fall
  have unit : Audit.FACTOR_ONE = 1000000000000000000 := by decide +kernel
  rw [unit] at fall
  omega

theorem full_step_small {m : Rec.Market} (limits : Positions.Limits m) :
    fullStep m ≤ MAX_PRICE.toNat * m.maxMoveBps.toNat := by
  have price : m.markPrice.toNat ≤ MAX_PRICE.toNat :=
    UInt64.le_iff_toNat_le.mp limits.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have scale_ : K_SCALE.toNat = 10000 := by decide
  unfold fullStep
  rw [scale_]
  exact Nat.le_trans (Nat.div_mul_le_self _ _) (Nat.mul_le_mul_right _ price)

/-! ### An instruction that is no price update -/

theorem rules_stay (dep : Deployment) (dex k : Pubkey) (a b : Chain) (e : TxEntry) (s : Step dep dex k a e b) :
    (marketAt b k).mmBps = (marketAt a k).mmBps := by
  have rules := Never.rulesNeverChange Never.opsStep dep dex k a b s.reached s.before
    ⟨[e], .entry s.step (.nil _)⟩ s.after s.same
  unfold Audit.Never.OnlyMarketCounters at rules
  rw [rules]

theorem mark_stays (dep : Deployment) (dex k : Pubkey) (a b : Chain) (e : TxEntry) (s : Step dep dex k a e b)
    (quiet : ¬ UpdatesPrice k e) : (marketAt b k).markPrice = (marketAt a k).markPrice := by
  have live := ((Never.reached_numbered Never.opsStep s.reached).markets dex k s.before).1
  rcases Lend.pricesMoveOnlyInAPriceUpdate dep dex k a b e ⟨s.reached, live.1, s.step⟩ s.before s.after with
    ⟨mark, -⟩ | ⟨metas, sg, data, calls, rfl, byte, -⟩
  · exact mark
  · have no : metaIsWritable metas k ≠ true := fun w => by
      obtain ⟨m, mem, h⟩ := List.any_eq_true.mp w
      exact quiet (by
        simp only [UpdatesPrice, decide_eq_true_eq]
        exact ⟨byte, m, mem, beq_iff_eq.mp (Bool.and_eq_true _ _ ▸ h).1⟩)
    have step := s.step
    cases step
    unfold marketAt Chain.acctOrEmpty
    rw [Committed.readOnly no]

/-- The rounding of the two portfolios that an instruction can change. -/
theorem want_step (dep : Deployment) (dex k : Pubkey) (a b : Chain) (e : TxEntry) (s : Step dep dex k a e b)
    (quiet : ¬ UpdatesPrice k e) (uncut : Uncut (marketAt a k)) {move N free D : Nat} {G : Nat → Nat}
    (cover : Cover move (marketAt a k).mmBps.toNat N free G) {j : Nat} (le : j ≤ free)
    (near : Near a dep.progId dex k D) (small : D ≤ 10000000000000000) :
    ∃ two : List Pubkey, two.length = 2 ∧ ∀ p, PortfolioOf b dep.progId dex p → want b k N (G j) p ≤ 0 ∨
      PortfolioOf a dep.progId dex p ∧
        want b k N (G j) p ≤ want a k N (G j) p + if p ∈ two then 2 * (scale * N) else 0 := by
  obtain ⟨two, count, each⟩ := few dep dex k a b e s quiet uncut
  have saneA := (Never.reached_sane Never.opsStep s.reached).2 dex
  have saneB := (Never.reached_sane Never.opsStep (g6_reached_after dep a b e s.reached s.step)).2 dex
  have topsA : Tops a dep.progId := FactorTop.reached_top dep a s.reached
  have topsB : Tops b dep.progId := FactorTop.reached_top dep b (g6_reached_after dep a b e s.reached s.step)
  have at_ : ∀ side, index (marketAt b k) side = index (marketAt a k) side := index_stays dep dex k a b e s quiet
  have mark := mark_stays dep dex k a b e s quiet
  have extra : 0 ≤ 2 * (scale * (N : Int)) :=
    Int.mul_nonneg (by decide) (Int.mul_nonneg (by decide) (Int.natCast_nonneg _))
  refine ⟨two, count, fun p is => ?_⟩
  rcases each p is with none_ | ⟨was, some⟩
  · left
    unfold want
    rw [none_]
    exact Int.le_refl 0
  right
  refine ⟨was, ?_⟩
  have nonneg := want_nonneg a k N (G j) p
  have old : ∀ l ∈ held a p k, wants N (G j) (marketAt b k) l ≤ want a k N (G j) p := fun l mem => by
    rw [wants_same (at_ l.side) mark]
    exact g6_mem_le_sum _ (wants_nonneg N (G j) _) mem
  have one := g6_held_one b _ dex k p saneB is
  have single : ∀ bound : Int, 0 ≤ bound → (∀ l ∈ held b p k, wants N (G j) (marketAt b k) l ≤ bound) →
      want b k N (G j) p ≤ bound := by
    intro bound pos all
    unfold want
    generalize held b p k = L at one all ⊢
    match L, one, all with
    | [], _, _ => exact pos
    | [l], _, all => simpa using all l List.mem_cons_self
    | _ :: _ :: _, one, _ => exact absurd one (by simp)
  rcases some with same | ⟨mine, some⟩
  · refine single _ ?_ fun l mem => ?_
    · split <;> omega
    · have := old l (same l mem)
      split <;> omega
  rw [ite_eq_left mine]
  refine single _ (by omega) fun l' mem => ?_
  rcases some l' mem with before | kept
  · have := old l' before
    omega
  have full (lock : l'.cachedMm.toNat ≤ l'.lockedMm.toNat) : wants N (G j) (marketAt b k) l' = 0 :=
    full_wants saneB topsB is kept.uncut mem kept.settled (kept.margin ▸ lock)
      (by rw [rules_stay dep dex k a b e s]; exact cover) le
  rcases kept.lock with lock | ⟨l, l_mem, side, units⟩
  · rw [full (UInt64.le_iff_toNat_le.mp lock)]
    omega
  cases e with
  | other q =>
    have same := (settles_by_others dep dex k a b q s p is).2.1
    have := old l' (same ▸ mem)
    omega
  | ours metas sg data calls =>
    obtain ⟨inA, sideA, atA⟩ := mem_held.mp l_mem
    obtain ⟨inB, sideB, atB⟩ := mem_held.mp mem
    have stays := Lock.lockStaysWithSize_holds dep dex p a b metas sg
      ⟨s.reached.1, saneA, data, calls, s.step⟩ was l (List.mem_filter.mpr ⟨inA, decide_eq_true sideA⟩)
      l' (List.mem_filter.mpr ⟨inB, decide_eq_true sideB⟩) (atB.trans atA.symm) side
    rcases Nat.lt_or_ge l'.lockedMm.toNat l'.cachedMm.toNat with shorter | lock
    rotate_left
    · rw [full lock]
      omega
    have was' : l ∈ held a p k := l_mem
    have one (x : Chain) (l : Rec.Leg) (u : Uncut (marketAt x k)) (same : sideFactor l (marketAt x k) = l.factor) :
        l.factor.toNat = Audit.FACTOR_ONE := by
      rw [← same]
      unfold sideFactor
      split
      · exact u.1
      · exact u.2
    have f := one a l uncut (written_at_one saneA was uncut l_mem (topsA.held was k l l_mem)).1
    have f' := one b l' kept.uncut (written_at_one saneB is kept.uncut mem (topsB.held is k l' mem)).1
    have part : (l.lockedMm.toNat - (-(booked a l)).toNat) * l'.qty.toNat / l.qty.toNat ≤
        l'.lockedMm.toNat := by
      have unit : 0 < Audit.FACTOR_ONE := by decide +kernel
      rw [f, f', Nat.mul_div_mul_right _ _ unit] at stays
      omega
    have qty : l.qty ≠ 0 := fun z => sideA (((saneA.2.1 p was).2.2.2 l inA).2.2.2.2.1.mpr z)
    have fit := near_fit saneA topsA was uncut near small l_mem
    rw [← atA] at fit
    have last := wants_part (N := N) (G := G j) a (marketAt b k) l l' sideA qty units
      kept.settled fit (by rw [atA]; exact mark) part
    rw [atA] at last
    have := g6_mem_le_sum _ (wants_nonneg N (G j) (marketAt a k)) l_mem
    unfold want
    omega

/-- An instruction that is no price update leaves every position as near as before, or settles it. -/
theorem near_step (dep : Deployment) (dex k : Pubkey) (a b : Chain) (e : TxEntry) (s : Step dep dex k a e b)
    (quiet : ¬ UpdatesPrice k e) (uncut : Uncut (marketAt a k)) {D : Nat} (near : Near a dep.progId dex k D) :
    Near b dep.progId dex k D := by
  obtain ⟨two, -, each⟩ := few dep dex k a b e s quiet uncut
  intro p is l mem
  rcases each p is with none_ | ⟨was, some⟩
  · rw [none_] at mem
    exact absurd mem List.not_mem_nil
  have old : l ∈ held a p k → (l.entryK.toNat : Int) - (index (marketAt b k) l.side).toNat ≤ D := fun h => by
    rw [index_stays dep dex k a b e s quiet]
    exact near p was l h
  rcases some with same | ⟨-, some⟩
  · exact old (same l mem)
  rcases some l mem with before | kept
  · exact old before
  · rw [kept.settled]
    omega

/-- A price update of an uncut market moves every position a full step farther, at most. -/
theorem near_price (dep : Deployment) (dex k : Pubkey) (a b : Chain) (e : TxEntry) (s : Step dep dex k a e b)
    (price : UpdatesPrice k e) (uncut : Uncut (marketAt a k)) {D S : Nat} (near : Near a dep.progId dex k D)
    (step : fullStep (marketAt a k) ≤ S) : Near b dep.progId dex k (D + S) := by
  intro p is l mem
  obtain ⟨was, same, -⟩ := price_leaves dep dex k a b e s price p is
  rw [same] at mem
  have old := near p was l mem
  have fall := index_fall dep dex k p a b e s price was uncut mem
  omega

/-- A sum over portfolios of which two may have grown. -/
theorem sum_two (f g : Pubkey → Int) (q : Pubkey → Bool) (extra : Int) (pos : 0 ≤ extra) (nonneg : ∀ p, 0 ≤ g p)
    (x y : Pubkey) : ∀ ps : List Pubkey, ps.Nodup →
    (∀ p ∈ ps, f p ≤ 0 ∨ q p = true ∧ f p ≤ g p + if p = x ∨ p = y then extra else 0) →
    (ps.map f).sum ≤ ((ps.filter q).map g).sum + ((if x ∈ ps then extra else 0) + if y ∈ ps then extra else 0)
  | [], _, _ => by simp
  | p :: ps, once, each => by
    obtain ⟨new, once⟩ := List.nodup_cons.mp once
    have ih := sum_two f g q extra pos nonneg x y ps once fun z h => each z (List.mem_cons_of_mem _ h)
    have now := each p List.mem_cons_self
    have own := nonneg p
    have fx : (if x ∈ p :: ps then extra else 0) = (if x ∈ ps then extra else 0) + if p = x then extra else 0 := by
      by_cases e : p = x
      · subst e
        simp [new]
      · simp [e, Ne.symm e]
    have fy : (if y ∈ p :: ps then extra else 0) = (if y ∈ ps then extra else 0) + if p = y then extra else 0 := by
      by_cases e : p = y
      · subst e
        simp [new]
      · simp [e, Ne.symm e]
    have grown : (if p = x ∨ p = y then extra else 0) ≤ (if p = x then extra else 0) + if p = y then extra else 0 := by
      by_cases e : p = x
      · rw [ite_eq_left (.inl e), ite_eq_left e]
        split <;> omega
      · rw [ite_eq_right e, Int.zero_add]
        by_cases e' : p = y
        · rw [ite_eq_left (.inr e'), ite_eq_left e']
          exact Int.le_refl _
        · rw [ite_eq_right (fun h => h.elim e e'), ite_eq_right e']
          exact Int.le_refl _
    have pay : 0 ≤ (if p = x then extra else 0) + if p = y then extra else 0 := by
      split <;> split <;> omega
    rw [fx, fy]
    cases h : q p
    · have : f p ≤ 0 := now.resolve_right fun t => by simp [h] at t
      simp only [List.map_cons, List.sum_cons, List.filter_cons, h, Bool.false_eq_true, ↓reduceIte]
      omega
    · simp only [List.map_cons, List.sum_cons, List.filter_cons, h, ↓reduceIte]
      rcases now with zero | ⟨-, le⟩
      · omega
      · omega

theorem ready_step (dep : Deployment) (dex k : Pubkey) (a b : Chain) (e : TxEntry) (s : Step dep dex k a e b)
    (quiet : ¬ UpdatesPrice k e) (key : KeySignsNothing (marketAt a k).bankruptcyBufferAuth [e]) (uncut : Uncut
        (marketAt a k))
    {move N free start allowed D : Nat} {G : Nat → Nat} (cover : Cover move (marketAt a k).mmBps.toNat N free G)
    {j : Nat} (le : j ≤ free) (near : Near a dep.progId dex k D) (small : D ≤ 10000000000000000)
    (ready : Ready a dep.progId dex k start allowed N (G j)) :
    Ready b dep.progId dex k start (allowed + 8) N (G j) := by
  classical
  obtain ⟨two, count, each⟩ := want_step dep dex k a b e s quiet uncut cover le near small
  obtain ⟨p₁, p₂, rfl⟩ : ∃ p₁ p₂, two = [p₁, p₂] := match two, count with
    | [p₁, p₂], _ => ⟨p₁, p₂, rfl⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at each
  have unit : 0 ≤ scale * (N : Int) := Int.mul_nonneg (by decide) (Int.natCast_nonneg _)
  have most (ps : List Pubkey) : ((if p₁ ∈ ps then 2 * (scale * (N : Int)) else 0) +
      if p₂ ∈ ps then 2 * (scale * (N : Int)) else 0) ≤ 4 * (scale * N) := by
    split <;> split <;> omega
  have simple (buf : (marketAt a k).bankruptcyBuffer ≤ (marketAt b k).bankruptcyBuffer) :
      Ready b dep.progId dex k start (allowed + 8) N (G j) := by
    intro ps once all
    have sum := sum_two (want b k N (G j)) (want a k N (G j)) (fun p => decide (PortfolioOf a dep.progId dex p))
      (2 * (scale * N)) (by omega) (want_nonneg a k N (G j)) p₁ p₂ ps once
      (fun p here => (each p (all p here)).imp_right fun h => ⟨decide_eq_true h.1, h.2⟩)
    have old := ready _ (List.filter_sublist.nodup once) (fun p here => of_decide_eq_true (List.mem_filter.mp here).2)
    have buf := Int.mul_le_mul_of_nonneg_right (Int.ofNat_le.mpr (UInt64.le_iff_toNat_le.mp buf)) unit
    have := most ps
    simp only [Int.sub_mul, Int.natCast_add, Int.add_mul] at old ⊢
    omega
  cases e with
  | other q => exact simple (by rw [g6_other_bankruptcyBuffer dep dex k a b q s]; exact UInt64.le_refl _)
  | ours metas sg data calls =>
    have key : (marketAt a k).bankruptcyBufferAuth ∉ sg := key metas sg data calls List.mem_cons_self
    by_cases close : byteArrayRead data 0 = IxOp.liquidate
    rotate_left
    · exact simple (bankruptcyBuffer_stands dep dex k a b metas sg data calls s key close)
    have fits := near_losses ((Never.reached_sane Never.opsStep s.reached).2 dex)
      (FactorTop.reached_top dep a s.reached) uncut near small
    rcases closing_pays dep dex k a b metas sg data calls s key close fits with buf | ⟨p₀, was, _, gone, paid⟩
    · exact simple buf
    intro ps once all
    have sum := sum_two (want b k N (G j)) (want a k N (G j))
      (fun p => decide (PortfolioOf a dep.progId dex p ∧ p ≠ p₀))
      (2 * (scale * N)) (by omega) (want_nonneg a k N (G j)) p₁ p₂ ps once (fun p here => by
        by_cases closed : p = p₀
        · left
          unfold want
          rw [closed, gone]
          exact Int.le_refl 0
        · exact (each p (all p here)).imp_right fun h => ⟨decide_eq_true ⟨h.1, closed⟩, h.2⟩)
    have old := ready (p₀ :: ps.filter fun p => decide (PortfolioOf a dep.progId dex p ∧ p ≠ p₀))
      (List.nodup_cons.mpr
        ⟨fun h => (of_decide_eq_true (List.mem_filter.mp h).2).2 rfl, List.filter_sublist.nodup once⟩)
      (fun p here => by
        rcases List.mem_cons.mp here with rfl | there
        · exact was
        · exact (of_decide_eq_true (List.mem_filter.mp there).2).1)
    have paid := Int.mul_le_mul_of_nonneg_right paid (Int.natCast_nonneg N)
    have lacked := short_le a k N (G j) p₀
    have := most ps
    simp only [List.map_cons, List.sum_cons] at old
    simp only [Int.sub_mul, Int.natCast_add, Int.add_mul, Int.mul_assoc] at old paid ⊢
    omega

/-! ### A price update -/

open Percolator.Core.Audit.Cranks in
theorem mark_moves (dep : Deployment) (dex k : Pubkey) (a b : Chain) (e : TxEntry) (s : Step dep dex k a e b)
    (price : UpdatesPrice k e)
    (some : ¬ ((marketAt a k).holdersLong = 0 ∧ (marketAt a k).holdersShort = 0)) :
    (marketAt b k).markPrice.toNat ≤
      (marketAt a k).markPrice.toNat + (marketAt a k).markPrice.toNat * (marketAt a k).maxMoveBps.toNat / 10000 := by
  rcases g2_price_call dep dex k a b e s price with same | ⟨d, ok, at_, -, key, now⟩
  · rw [same]
    exact Nat.le_add_right _ _
  have before : d.mkt.before = marketAt a k := by
    rw [← at_, ← key]
    rfl
  have sane := (Never.reached_sane Never.opsStep s.reached).2 dex
  have limits := (sane.2.2.1 k s.before).1
  rw [← before] at limits some ⊢
  have allowed := (price_works d limits).mp ok
  unfold Price.Allowed at allowed
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, moves, -⟩ := allowed
  have full : ¬ d.empty := fun h => some h.2.2
  have within := (moves.resolve_left full).2.1
  have budget : d.budget ≤ d.mkt.before.markPrice.toNat * d.mkt.before.maxMoveBps.toNat / 10000 := by
    unfold Price.budget
    refine Nat.div_le_div_right (Nat.mul_le_mul_left _ ?_)
    split <;> omega
  have mark : (marketAt b k).markPrice = d.new := by
    rw [now, (price_effect d limits ok).1]
  rw [mark]
  unfold Price.diff at within
  omega

theorem sum_le {α : Type} (f g : α → Int) : ∀ L : List α, (∀ x ∈ L, f x ≤ g x) → (L.map f).sum ≤ (L.map g).sum
  | [], _ => Int.le_refl _
  | x :: L, each => by
    have := each x List.mem_cons_self
    have := sum_le f g L fun y h => each y (List.mem_cons_of_mem _ h)
    simp only [List.map_cons, List.sum_cons]
    omega

theorem ahead_diff (m m' : Rec.Market) (l : Rec.Leg) (one : l.factor.toNat = Audit.FACTOR_ONE) :
    ahead m l - ahead m' l = (l.qty.toNat : Int) * ((index m l.side).toNat - (index m' l.side).toNat) := by
  have pos : ((Audit.FACTOR_ONE : Nat) : Int) ≠ 0 := by decide +kernel
  unfold ahead
  rw [one, Int.mul_ediv_cancel _ pos, Int.mul_ediv_cancel _ pos, ← Int.mul_sub]
  congr 1
  omega

theorem ready_price (dep : Deployment) (dex k : Pubkey) (a b : Chain) (e : TxEntry) (s : Step dep dex k a e b)
    (price : UpdatesPrice k e) (uncut : Uncut (marketAt a k)) {N start allowed G G' : Nat}
    (next : 10000 * G' = (marketAt a k).maxMoveBps.toNat * N + (10000 + (marketAt a k).maxMoveBps.toNat) * G)
    (ready : Ready a dep.progId dex k start allowed N G') : Ready b dep.progId dex k start allowed N G := by
  have sane := (Never.reached_sane Never.opsStep s.reached).2 dex
  have old := fun p (is : PortfolioOf b dep.progId dex p) => price_leaves dep dex k a b e s price p is
  have less : ∀ p, PortfolioOf b dep.progId dex p → want b k N G p ≤ want a k N G' p := by
    intro p is
    obtain ⟨was, same, -⟩ := old p is
    unfold want
    rw [same]
    have all : ∀ l ∈ held a p k, wants N G (marketAt b k) l ≤ wants N G' (marketAt a k) l := by
      intro l mem
      have tops : Tops a dep.progId := FactorTop.reached_top dep a s.reached
      obtain ⟨same_, pos_⟩ := written_at_one sane was uncut mem (tops.held was k l mem)
      have one : l.factor.toNat = Audit.FACTOR_ONE := by
        rw [← same_]
        unfold sideFactor
        split
        · exact uncut.1
        · exact uncut.2
      obtain ⟨-, -, -, -, holders⟩ := position_facts dep dex k p a s.reached was l mem
      have fall := index_fall dep dex k p a b e s price was uncut mem
      have step : fullStep (marketAt a k) =
          (marketAt a k).markPrice.toNat * (marketAt a k).maxMoveBps.toNat / 10000 * 10000 := by
        have scale_ : K_SCALE.toNat = 10000 := by decide
        unfold fullStep
        rw [scale_]
      rw [step] at fall
      refine wants_price (q := (marketAt a k).markPrice.toNat * (marketAt a k).maxMoveBps.toNat / 10000) ?_
        (Nat.div_mul_le_self _ _) (mark_moves dep dex k a b e s price ?_) next
      · rw [ahead_diff _ _ _ one]
        exact Int.mul_le_mul_of_nonneg_left fall (Int.natCast_nonneg _)
      · exact fun h => holders.elim (fun x => x h.1) (fun x => x h.2)
    exact sum_le _ _ _ all
  intro ps once all
  have before := ready ps once fun p here => (old p (all p here)).1
  rw [g6_price_bankruptcyBuffer dep dex k a b e s price]
  have sum := sum_le (want b k N G) (want a k N G') ps fun p here => less p (all p here)
  exact Int.le_trans (Int.add_le_add_right sum _) before

/-! ### The whole history -/

/-- Time passes, or empty accounts are removed: the portfolios and the market stay. -/
theorem quiet_same (dep : Deployment) (dex k : Pubkey) (a b : Chain) (reached : Reached Percolator.Core.program dep a)
    (market : MarketOf a dep.progId dex k)
    (still : b = reapZeroLamportAccounts a ∨ (a.slot.toNat ≤ b.slot.toNat ∧ b.accts = a.accts))
    (now : MarketOf b dep.progId dex k) : marketAt b k = marketAt a k ∧
      ∀ p, PortfolioOf b dep.progId dex p → PortfolioOf a dep.progId dex p ∧ held b p k = held a p k := by
  have ours : dep.progId ≠ Pubkey.zero := reached.2.1
  have q : Never.Quiet dep.progId a b := by
    rcases still with rfl | ⟨-, accts⟩
    · exact Never.quiet_reap ours
    · exact Never.quiet_time accts
  refine ⟨by simp only [marketAt, q.data k market.1 now.1], fun p is => ?_⟩
  have owner : (a.acctOrEmpty p).owner = dep.progId := (q.records dex p (.inr (.inl is))).symm.trans is.1
  have data := q.data p owner is.1
  refine ⟨?_, by simp only [held, sided, positions, data]⟩
  unfold PortfolioOf portfolioAt at is ⊢
  rw [data] at is
  exact ⟨owner, is.2⟩

/-- What holds while the updates are free. -/
structure Good (c : Chain) (pid dex k : Pubkey) (start allowed N G D : Nat) : Prop where
  near : Near c pid dex k D
  within : Within c pid dex k start allowed
  ready : Uncut (marketAt c k) → Ready c pid dex k start allowed N G

theorem good_quiet (dep : Deployment) (dex k : Pubkey) (a b : Chain) (reached : Reached Percolator.Core.program dep a)
    (market : MarketOf a dep.progId dex k)
    (still : b = reapZeroLamportAccounts a ∨ (a.slot.toNat ≤ b.slot.toNat ∧ b.accts = a.accts))
    (now : MarketOf b dep.progId dex k) {start allowed N G D : Nat}
    (good : Good a dep.progId dex k start allowed N G D) : Good b dep.progId dex k start allowed N G D := by
  obtain ⟨sameM, same⟩ := quiet_same dep dex k a b reached market still now
  have near : Near b dep.progId dex k D := fun p is l mem => by
    rw [(same p is).2] at mem
    rw [sameM]
    exact good.near p (same p is).1 l mem
  refine ⟨near, within_quiet dep dex k a b start allowed reached market still now good.within,
    fun uncut ps once all => ?_⟩
  have old := good.ready (sameM ▸ uncut) ps once fun p here => (same p (all p here)).1
  rw [sameM, List.map_congr_left (g := want a k N G) fun p here => by
    unfold want
    rw [(same p (all p here)).2, sameM]]
  exact old

theorem good_start (dep : Deployment) (dex k : Pubkey) (c : Chain) (reached : Reached Percolator.Core.program dep c)
    (full : LocksFull c dep.progId dex k) {move N free : Nat} {G : Nat → Nat}
    (cover : Cover move (marketAt c k).mmBps.toNat N free G) :
    Good c dep.progId dex k (marketAt c k).bankruptcyBuffer.toNat 0 N (G free) 0 := by
  have sane := (Never.reached_sane Never.opsStep reached).2 dex
  have locks : ∀ p, PortfolioOf c dep.progId dex p → ∀ l ∈ held c p k,
      l.entryK = index (marketAt c k) l.side ∧ mm l (marketAt c k) ≤ l.lockedMm.toNat := fun p is l mem =>
    full p is l (List.mem_filter.mp mem).1 (of_decide_eq_true (List.mem_filter.mp mem).2)
  have tops : Tops c dep.progId := FactorTop.reached_top dep c reached
  refine ⟨fun p is l mem => by rw [(locks p is l mem).1]; omega, ?_, ?_⟩
  · intro ps once all
    have zero : (ps.map (short c k)).sum = 0 := int_sum_zero _ _ fun p here =>
      int_sum_zero _ _ fun l mem => settled_owes_nothing _ _ (locks p (all p here) l mem).1
    rw [zero, Int.sub_self]
    simp
  · intro uncut ps once all
    have zero : (ps.map (want c k N (G free))).sum = 0 := int_sum_zero _ _ fun p here =>
      int_sum_zero _ _ fun l mem => full_wants sane tops (all p here) uncut mem (locks p (all p here) l mem).1
        (locks p (all p here) l mem).2 cover (Nat.le_refl _)
    rw [zero, Int.sub_self]
    simp

theorem plain_quick {dep : Deployment} {k : Pubkey} {value : Nat} {a b : Chain} {fs : List TxEntry}
    (h : HistoryPath (fun a e b => StepWithin dep k value a e b ∧ Uncut (marketAt a k)) a fs b) :
    HistoryPath (EntryStep dep) a fs b := by
  induction h with
  | nil => exact .nil _
  | entry step _ ih => exact .entry step.1.1 ih
  | reap _ ih => exact .reap ih
  | time slot accts _ ih => exact .time slot accts ih

theorem good_run (dep : Deployment) (dex k : Pubkey) (c c' : Chain) (value start : Nat)
    (reached : Reached Percolator.Core.program dep c) (market : MarketOf c dep.progId dex k)
    (end_ : MarketOf c' dep.progId dex k) (sameId : (marketAt c' k).marketId = (marketAt c k).marketId)
    (open_yet : (marketAt c' k).status ≠ STATUS_RESOLVED) {N free : Nat} {G : Nat → Nat}
    (cover : Cover (marketAt c k).maxMoveBps.toNat (marketAt c k).mmBps.toNat N free G)
    (room : free * (MAX_PRICE.toNat * (marketAt c k).maxMoveBps.toNat) ≤ 10000000000000000) :
    ∀ a fs b, HistoryPath (fun a e b => StepWithin dep k value a e b ∧ Uncut (marketAt a k)) a fs b →
      ∀ gone rest, HistoryPath (EntryStep dep) c gone a → HistoryPath (EntryStep dep) b rest c' →
      KeySignsNothing (marketAt c k).bankruptcyBufferAuth fs → ∀ allowed j, j ≤ free → updates k fs ≤ j →
      Good a dep.progId dex k start allowed N (G j) ((free - j) * (MAX_PRICE.toNat * (marketAt c k).maxMoveBps.toNat)) →
      Good b dep.progId dex k start (allowed + 8 * fs.length) N (G (j - updates k fs))
        ((free - (j - updates k fs)) * (MAX_PRICE.toNat * (marketAt c k).maxMoveBps.toNat)) := by
  have there : ∀ {a gone rest}, HistoryPath (EntryStep dep) c gone a → HistoryPath (EntryStep dep) a rest c' →
      Reached Percolator.Core.program dep a ∧ MarketOf a dep.progId dex k ∧
      (marketAt a k).marketId = (marketAt c k).marketId ∧ (marketAt a k).status ≠ STATUS_RESOLVED ∧
      (marketAt a k).maxMoveBps = (marketAt c k).maxMoveBps ∧
          (marketAt a k).bankruptcyBufferAuth = (marketAt c k).bankruptcyBufferAuth ∧
      (marketAt a k).mmBps = (marketAt c k).mmBps := by
    intro a gone rest before after
    have h := still_there dep dex k c a c' gone rest reached before after market end_ sameId open_yet
    have rules := Never.rulesNeverChange Never.opsStep dep dex k c a reached market ⟨gone, before⟩ h.1 h.2.1
    unfold Audit.Never.OnlyMarketCounters at rules
    obtain ⟨entry, ne, c₀, history, fresh, old⟩ := reached
    exact ⟨⟨entry, ne, c₀, _, fresh, path_append old before⟩, h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2,
      by rw [rules]⟩
  intro a fs b path
  induction path with
  | nil =>
    intro _ _ _ _ _ allowed j _ _ good
    exact good
  | @entry a mid b e fs one more ih =>
    intro gone rest before last keys allowed j le enough good
    have thereA := there before (path_append (plain_quick (.entry one more)) last)
    have after : HistoryPath (EntryStep dep) c (gone ++ [e]) mid := path_append before (.entry one.1.1 (.nil _))
    have thereB := there after (path_append (plain_quick more) last)
    have s : Step dep dex k a e mid := ⟨thereA.1, one.1.1, thereA.2.1, thereB.2.1,
      thereB.2.2.1.trans thereA.2.2.1.symm, thereB.2.2.2.1⟩
    have ready := good.ready one.2
    have small : (free - j) * (MAX_PRICE.toNat * (marketAt c k).maxMoveBps.toNat) ≤ 10000000000000000 :=
      Nat.le_trans (Nat.mul_le_mul_right _ (Nat.sub_le _ _)) room
    have later : KeySignsNothing (marketAt c k).bankruptcyBufferAuth fs := fun metas sg data calls h =>
      keys metas sg data calls (List.mem_cons_of_mem _ h)
    by_cases price : UpdatesPrice k e
    · have count : updates k (e :: fs) = updates k fs + 1 := by
        unfold updates
        rw [List.filter_cons, ite_eq_left price]
        rfl
      rw [count] at enough ⊢
      have next := cover.next (j - 1) (by omega)
      rw [show j - 1 + 1 = j by omega, ← thereA.2.2.2.2.1] at next
      have now := (ready_price dep dex k a mid e s price one.2 next ready).more (Nat.le_add_right allowed 8)
      have step : fullStep (marketAt a k) ≤ MAX_PRICE.toNat * (marketAt c k).maxMoveBps.toNat := by
        have limits := (((Never.reached_sane Never.opsStep s.reached).2 dex).2.2.1 k s.before).1
        rw [← thereA.2.2.2.2.1]
        exact full_step_small limits
      have near := near_price dep dex k a mid e s price one.2 good.near step
      rw [show (free - j) * (MAX_PRICE.toNat * (marketAt c k).maxMoveBps.toNat) +
          MAX_PRICE.toNat * (marketAt c k).maxMoveBps.toNat =
          (free - (j - 1)) * (MAX_PRICE.toNat * (marketAt c k).maxMoveBps.toNat) by
        rw [show free - (j - 1) = (free - j) + 1 by omega, Nat.add_mul, Nat.one_mul]] at near
      have done := ih _ rest after last later _ (j - 1) (by omega) (by omega)
        ⟨near, now.within cover.pos, fun _ => now⟩
      rw [show j - (updates k fs + 1) = j - 1 - updates k fs by omega,
        show allowed + 8 * (e :: fs).length = allowed + 8 + 8 * fs.length by rw [List.length_cons]; omega]
      exact done
    · have count : updates k (e :: fs) = updates k fs := by
        unfold updates
        rw [List.filter_cons, ite_eq_right price]
      rw [count] at enough ⊢
      have now := ready_step dep dex k a mid e s price (fun metas sg data calls h => by
          rw [thereA.2.2.2.2.2.1]
          exact keys metas sg data calls (List.mem_singleton.mp h ▸ List.mem_cons_self))
        one.2 (by rw [thereA.2.2.2.2.2.2]; exact cover) le good.near small ready
      have near := near_step dep dex k a mid e s price one.2 good.near
      have done := ih _ rest after last later _ j le enough ⟨near, now.within cover.pos, fun _ => now⟩
      rw [show allowed + 8 * (e :: fs).length = allowed + 8 + 8 * fs.length by rw [List.length_cons]; omega]
      exact done
  | @reap a b fs more ih =>
    intro gone rest before last keys allowed j le enough good
    have after : HistoryPath (EntryStep dep) c gone (reapZeroLamportAccounts a) := by
      simpa using path_append before (.reap (.nil _))
    have thereA := there before (path_append (plain_quick (.reap more)) last)
    have thereB := there after (path_append (plain_quick more) last)
    exact ih gone rest after last keys allowed j le enough
      (good_quiet dep dex k a _ thereA.1 thereA.2.1 (.inl rfl) thereB.2.1 good)
  | @time a mid b fs slot accts more ih =>
    intro gone rest before last keys allowed j le enough good
    have after : HistoryPath (EntryStep dep) c gone mid := by
      simpa using path_append before (.time slot accts (.nil _))
    have thereA := there before (path_append (plain_quick (.time slot accts more)) last)
    have thereB := there after (path_append (plain_quick more) last)
    exact ih gone rest after last keys allowed j le enough
      (good_quiet dep dex k a _ thereA.1 thereA.2.1 (.inr ⟨slot, accts⟩) thereB.2.1 good)

theorem aQuickKeeperSavesTheBankruptcyBuffer : AQuickKeeperSavesTheBankruptcyBuffer := by
  intro dep dex k c c₁ c' quick late free value extra reached market full m _ pays path enough path' keys end_ sameId
    open_yet
  obtain ⟨G, cover⟩ := cover_exists pays
  have room : free * (MAX_PRICE.toNat * (marketAt c k).maxMoveBps.toNat) ≤ 10000000000000000 := by
    have moves := moves_within pays
    have limits := ((((Never.reached_sane Never.opsStep reached).2 dex).2.2.1 k market).1)
    have im : (marketAt c k).mmBps.toNat ≤ 10000 := by
      have a := UInt64.le_iff_toNat_le.mp limits.2.2.2.2.2.2.2.2.2.2.2.1.2.1
      have b := UInt64.le_iff_toNat_le.mp limits.2.2.2.2.2.2.2.2.2.2.2.2.1
      have bps : BPS_DEN.toNat = 10000 := by decide
      omega
    have price : MAX_PRICE.toNat = 1000000000000 := by decide
    rw [price, Nat.mul_left_comm]
    exact Nat.le_trans (Nat.mul_le_mul_left _ (Nat.le_trans moves im)) (by decide)
  have good := good_run dep dex k c c' value m.bankruptcyBuffer.toNat reached market end_ sameId open_yet cover room
      c quick c₁ path [] late (.nil _) (plain_path (fun _ _ _ step => step.1.1) path')
      (fun metas sg data calls h => keys metas sg data calls (List.mem_append_left _ h))
      0 free (Nat.le_refl _) enough (by
        rw [Nat.sub_self, Nat.zero_mul]
        exact good_start dep dex k c reached full cover)
  have last := within_bankruptcyBuffer (within_run dep dex k c c' value extra m.bankruptcyBuffer.toNat reached market
      end_ sameId open_yet c₁ late c' path' rfl quick (plain_quick path)
      (fun metas sg data calls h => keys metas sg data calls (List.mem_append_right _ h)) _ good.within)
  rw [List.length_append]
  change m.bankruptcyBuffer.toNat ≤ _ + updates k late * (oneStep value (marketAt c k) + extra) + _
  change m.bankruptcyBuffer.toNat ≤ _ + (_ + updates k late * (oneStep value (marketAt c k) + extra) + _) at last
  omega

/-! ### What a keeper leaves -/

/-- **After a keeper's visit all locks are full.** Every portfolio is up to date, and each lock in the market is full or
its owner has at least all margins in money. That is so when no gain is owed and nothing is left to take over. -/
theorem locksFull_of_visit {c : Chain} {pid dex k : Pubkey} (sane : Sane c pid dex)
    (visit : ∀ p, PortfolioOf c pid dex p → UpToDate c p ∧ ∀ l ∈ sided c p, l.market = k →
      mm l (marketAt c k) ≤ l.lockedMm.toNat ∨ marginNow c p ≤ money c p) : LocksFull c pid dex k := by
  intro p is l mem at_
  obtain ⟨⟨settled, short_, filled⟩, locks⟩ := visit p is
  obtain ⟨inside, side⟩ := List.mem_filter.mp mem
  have side : l.side ≠ SIDE_FLAT := of_decide_eq_true side
  have now := settled l inside side
  rw [at_] at now
  refine ⟨now.1, ?_⟩
  rcases locks l mem at_ with full | rich
  · exact full
  suffices same : l.lockedMm.toNat = l.cachedMm.toNat by
    rw [same, now.2.1]
    exact Nat.le_refl _
  rcases filled with none_ | full
  rotate_left
  · rw [full l inside]
  have sums := (sane.2.1 p is).1
  have margins : marginNow c p = ((positions c p).map (·.cachedMm.toNat)).sum := by
    unfold marginNow sided
    clear mem inside locks rich none_
    have each : ∀ l ∈ positions c p, (l.side ≠ SIDE_FLAT → mm l (marketAt c l.market) = l.cachedMm.toNat) ∧
        (l.side = SIDE_FLAT → l.cachedMm.toNat = 0) := fun x h =>
      ⟨fun s => (settled x h s).2.1.symm, fun flat => by rw [(MarginBound.flat_none sums h flat).1]; rfl⟩
    generalize positions c p = L at each
    induction L with
    | nil => rfl
    | cons x L ih =>
      have rest := ih fun y h => each y (List.mem_cons_of_mem _ h)
      have here := each x List.mem_cons_self
      by_cases flat : x.side = SIDE_FLAT
      · simp only [List.filter_cons, flat, ne_eq, not_true_eq_false, decide_false, Bool.false_eq_true, ite_false,
          List.map_cons, List.sum_cons, here.2 flat, Nat.zero_add]
        exact rest
      · simp only [List.filter_cons, flat, ne_eq, not_false_eq_true, decide_true, ite_true, List.map_cons,
          List.sum_cons, here.1 flat]
        rw [← rest]
  have paid : money c p = ((positions c p).map (·.lockedMm.toNat)).sum := by
    unfold money
    rw [none_]
    exact (Nat.zero_add _).trans (sums.1.trans (PortfolioThen.active_sum (·.lockedMm) _))
  have le : ((positions c p).map (·.lockedMm.toNat)).sum ≤ ((positions c p).map (·.cachedMm.toNat)).sum :=
    nat_sum_le _ _ _ fun x h => UInt64.le_iff_toNat_le.mp (short_ x h).2
  exact TradeDone.all_full (fun x h => UInt64.le_iff_toNat_le.mp (short_ x h).2)
    (by omega) l inside
where
  nat_sum_le (f g : Rec.Leg → Nat) : ∀ L : List Rec.Leg, (∀ x ∈ L, f x ≤ g x) → (L.map f).sum ≤ (L.map g).sum
    | [], _ => Nat.le_refl _
    | x :: L, each => by
      have := each x List.mem_cons_self
      have := nat_sum_le f g L fun y h => each y (List.mem_cons_of_mem _ h)
      simp only [List.map_cons, List.sum_cons]
      omega

end Percolator.Core.Proofs.QuickKeeper

#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Core.Proofs.QuickKeeper."
