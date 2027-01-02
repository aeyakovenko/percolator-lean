import Percolator.Core.Proofs.LateKeeperPrice
import Percolator.Core.Proofs.NewMoney

/-! # Each price update costs a market's bankruptcy buffer at most one step (percolator-lean#444, goal 2)

One measure carries it: what the positions of the market owe beyond their own unpaid gain and locked money (`short`).
A price update raises it by at most one step of the larger side, and on a cut side by the rounding (`cutRounding`).
Every other call leaves each portfolio's part or makes it smaller, and the bankruptcy buffer pays only out of it. So
measure plus what the bankruptcy buffer has paid stays below the allowance. -/
set_option autoImplicit false

namespace Percolator.Core.Proofs.LateKeeper
open LeanSVM LeanSVM.Verify Percolator Percolator.Core
open Percolator.Core.Audit Percolator.Core.Audit.Positions Percolator.Core.Audit.Headline
open Percolator.Core.Proofs.Lent (held)
open Percolator.Core.Proofs.Never (path_append)

/-- The bankruptcy buffer falls only when a position is closed, unless its key signs. -/
theorem bankruptcyBuffer_stands (dep : Deployment) (dex k : Pubkey) (a b : Chain) (metas : List TxAccMeta)
    (sg : List Pubkey) (data : ByteArray) (calls : List CpiCall)
    (s : Step dep dex k a (.ours metas sg data calls) b) (key : (marketAt a k).bankruptcyBufferAuth ∉ sg)
    (op : byteArrayRead data 0 ≠ IxOp.liquidate) : (marketAt a k).bankruptcyBuffer ≤ (marketAt b k).bankruptcyBuffer :=
        by
  obtain ⟨bounds, ran⟩ := s.step.ran
  have entry := s.reached.1
  rw [entry] at ran
  have listed := (Percolator.Core.onlyListed _ _ _ _ _ _ bounds ran).2
  have sane := (Proofs.Never.reached_sane Proofs.Never.opsStep s.reached).2 dex
  have falls := (Proofs.BankruptcyBuffer.bankruptcyBufferOpStep_all _ listed dep dex k a b metas sg data calls entry
      sane rfl s.step
    s.before (.inl key)).1 fun resolved => absurd resolved s.open_yet
  unfold Proofs.BankruptcyBuffer.payers at falls
  rw [ite_eq_right op] at falls
  exact UInt64.le_iff_toNat_le.mpr (Nat.le_of_sub_eq_zero (Nat.le_zero.mp falls))

/-- A loss that cannot be paid is within what the position owes, rounded up. -/
theorem g3_missing {op : UInt8} (r : PortfolioText.Call op) (l : Rec.Leg) (broke : 0 < r.missing l)
    (qty : l.side ≠ SIDE_FLAT → l.qty ≠ 0) (fit : l.side ≠ SIDE_FLAT → -(Impl.Settle.most.toNat : Int) ≤
      (l.qty.toNat : Int) * moved l (index (r.m l) l.side) / (POS_SCALE.toNat * K_SCALE.toNat * Audit.PARTS)) :
    l.side ≠ SIDE_FLAT ∧ (r.missing l : Int) * scale ≤ owes (r.m l) l + scale := by
  have le : r.missing l ≤ r.loss l - l.lockedMm.toNat := Nat.sub_le ..
  have loss : r.loss l = (-(l.posPnl.toNat + r.result l)).toNat := rfl
  have side : l.side ≠ SIDE_FLAT := by
    intro flat
    have zero : r.result l = 0 := by
      unfold PortfolioText.Call.result PortfolioText.resultOf
      exact ite_eq_left flat
    omega
  refine ⟨side, ?_⟩
  have fit := fit side
  have exact_ := moved_fits l (index (r.m l) l.side) (qty side) fit
  have pos : (0 : Int) < scale := by decide
  have unit : ((POS_SCALE.toNat : Int) * K_SCALE.toNat * (Audit.PARTS : Nat)) = scale := by decide
  have result : r.result l = max (-(Positions.most : Int)) (min ((l.qty.toNat : Int) * moved l (index (r.m l) l.side) /
      scale) (Positions.most - max (r.m l).totalPosPnl.toNat l.posPnl.toNat : Nat)) := by
    unfold PortfolioText.Call.result PortfolioText.resultOf
    rw [ite_eq_right side, unit]
  have floor : (l.qty.toNat : Int) * moved l (index (r.m l) l.side) <
      ((l.qty.toNat : Int) * moved l (index (r.m l) l.side) / scale) * scale + scale := by
    have := Int.lt_ediv_add_one_mul_self ((l.qty.toNat : Int) * moved l (index (r.m l) l.side)) pos
    rwa [Int.add_mul, Int.one_mul] at this
  have negative : (l.qty.toNat : Int) * moved l (index (r.m l) l.side) / scale < 0 := by omega
  have same : (l.qty.toNat : Int) * moved l (index (r.m l) l.side) = ahead (r.m l) l := by
    unfold ahead
    rw [exact_]
    congr 1
    refine Int.min_eq_left ?_
    apply Classical.byContradiction
    intro big
    have : 0 ≤ moved l (index (r.m l) l.side) := by
      rw [exact_]
      omega
    have := Int.ediv_nonneg (Int.mul_nonneg (Int.natCast_nonneg l.qty.toNat) this) (Int.le_of_lt pos)
    omega
  have first : (r.missing l : Int) ≤ -((l.qty.toNat : Int) * moved l (index (r.m l) l.side) / scale) -
      (l.posPnl.toNat + l.lockedMm.toNat : Nat) := by omega
  have second : (r.missing l : Int) ≤ (Positions.most : Int) - (l.posPnl.toNat + l.lockedMm.toNat : Nat) := by
    omega
  have one := Int.mul_le_mul_of_nonneg_right first (Int.le_of_lt pos)
  have two := Int.mul_le_mul_of_nonneg_right second (Int.le_of_lt pos)
  rw [Int.sub_mul, Int.neg_mul] at one
  rw [Int.sub_mul] at two
  rw [same] at one floor
  unfold owes
  omega

/-- A position that is there after a refresh or a closing was there before, with the same market, side and units, and it
was not broke. -/
theorem g3_back {op : UInt8} (r : PortfolioText.Call op) (which : r.isRefresh ∨ r.isClose) (h : r.Happened)
    (once : ((positions r.after r.portfolio.key).map (·.marketId)).Nodup) (l' : Rec.Leg)
    (inside : l' ∈ positions r.after r.portfolio.key) : ∃ l ∈ positions r.c r.portfolio.key, ¬ r.Broke l ∧
      l'.market = l.market ∧ l'.side = l.side ∧ l'.qty = l.qty ∧
      OnlyMoneyMoved (r.m l) (marketAt r.after l.market) := by
  obtain ⟨each, back⟩ := Proofs.PortfolioThen.positionsStay r which h
  obtain ⟨l, member, number, whole, notDone, unspent⟩ := back l' inside
  obtain ⟨moved, stays⟩ := each l member whole unspent
  obtain ⟨x, x_mem, x_is⟩ := stays notDone
  have eq : l' = x := Lock.one_per_market.numbered_once once inside x_mem (by rw [x_is]; exact number.symm)
  refine ⟨l, member, whole, ?_, ?_, ?_, moved⟩ <;> rw [eq, x_is]

/-- A closing takes from the bankruptcy buffer no more than one portfolio owes beyond its own money, rounded up, and
    afterwards
that portfolio holds nothing in the market. -/
theorem closing_pays (dep : Deployment) (dex k : Pubkey) (a b : Chain) (metas : List TxAccMeta)
    (sg : List Pubkey) (data : ByteArray) (calls : List CpiCall)
    (s : Step dep dex k a (.ours metas sg data calls) b) (_key : (marketAt a k).bankruptcyBufferAuth ∉ sg)
    (op : byteArrayRead data 0 = IxOp.liquidate) (fits : LossesFit a dep.progId dex k) :
    (marketAt a k).bankruptcyBuffer ≤ (marketAt b k).bankruptcyBuffer ∨
    ∃ p, PortfolioOf a dep.progId dex p ∧ PortfolioOf b dep.progId dex p ∧ held b p k = [] ∧
      (((marketAt a k).bankruptcyBuffer.toNat : Int) - (marketAt b k).bankruptcyBuffer.toNat) * scale ≤ short a k p +
          scale := by
  have saneB : Sane b dep.progId dex := by
    obtain ⟨e, ne, c₀, history, fresh, old⟩ := s.reached
    exact (Proofs.Never.reached_sane Proofs.Never.opsStep
      ⟨e, ne, c₀, _, fresh, path_append old (.entry s.step (.nil _))⟩).2 dex
  refine g3_call dep dex k a b metas sg data calls s (.inr op) (Q := fun b => Sane b dep.progId dex →
    MarketOf b dep.progId dex k → (marketAt a k).bankruptcyBuffer ≤ (marketAt b k).bankruptcyBuffer ∨
      ∃ p, PortfolioOf a dep.progId dex p ∧ PortfolioOf b dep.progId dex p ∧ held b p k = [] ∧
        (((marketAt a k).bankruptcyBuffer.toNat : Int) - (marketAt b k).bankruptcyBuffer.toNat) * scale ≤ short a k p +
            scale)
    (fun r which h pid same _ saneAfter _ => ?_) saneB s.after
  have was := s.before
  rw [← pid] at was saneAfter ⊢
  rw [← same] at was ⊢
  have shown := g3_committed r which h.1
  obtain ⟨only, -, -⟩ := Proofs.PortfolioRan.onlyTheseAccounts r which h.1
  have whole := Proofs.PortfolioRan.wholePortfolio r which h
  by_cases mine : k ∈ r.portfolio.key :: r.markets.map (·.key)
  rotate_left
  · left
    unfold marketAt
    rw [only k mine]
    exact UInt64.le_refl _
  rcases List.mem_cons.mp mine with first | listed
  · exact absurd (whole.2.1.2.1.symm.trans (first ▸ was.2.1)) (by decide)
  obtain ⟨a_, inside, key⟩ := List.mem_map.mp listed
  have dex_ : dex = r.dex.key := was.2.2.2.symm.trans (key ▸ (whole.2.2.2.2 a_ inside).2)
  obtain ⟨l, member, market⟩ := List.mem_map.mp (whole.2.2.1.mem_iff.mp listed)
  have market_ : marketAt r.committed k = marketAt r.after k := by
    unfold marketAt
    rw [shown]
  by_cases spent : r.Spent l
  · left
    have more := (Proofs.PortfolioMoney.marketMoney r which h l member).2.2.2.2.1 spent
    simp only [PortfolioText.Call.m, market] at more
    rw [market_]
    exact UInt64.le_iff_toNat_le.mpr (by omega)
  have money := (Proofs.PortfolioMoney.marketMoney r which h l member).2.2.2.1 spent
  have paid : (marketAt r.after k).bankruptcyBuffer.toNat + min (r.missing l) (marketAt r.c k).bankruptcyBuffer.toNat =
      (marketAt r.c k).bankruptcyBuffer.toNat := by
    simp only [PortfolioText.Call.m, market] at money
    exact money
  rw [market_]
  by_cases none_ : r.missing l = 0
  · left
    rw [none_, Nat.zero_min, Nat.add_zero] at paid
    exact UInt64.le_iff_toNat_le.mpr (Nat.le_of_eq paid.symm)
  right
  have legs (side : l.side ≠ SIDE_FLAT) : l.qty ≠ 0 := by
    have shape := (((Never.reached_sane Never.opsStep s.reached).2 dex).2.1 r.portfolio.key
      (same ▸ pid ▸ dex_ ▸ whole.2.1)).2.2.2 l (same ▸ member)
    exact fun z => side (shape.2.2.2.2.1.mpr z)
  obtain ⟨side, owed⟩ := g3_missing r l (Nat.pos_of_ne_zero none_) legs (fun side => by
    have := fits r.portfolio.key (same ▸ pid ▸ dex_ ▸ whole.2.1) l
      (List.mem_filter.mpr ⟨same ▸ member, decide_eq_true side⟩) market
    simpa only [PortfolioText.Call.m, market, same] using this)
  refine ⟨r.portfolio.key, dex_ ▸ whole.2.1, ?_, ?_, ?_⟩
  · have now := (Proofs.PortfolioSane.headerStays r which h).2.2.2.1
    unfold PortfolioOf portfolioAt at now ⊢
    rw [shown, dex_]
    exact now
  · have is : PortfolioOf r.committed r.pid dex r.portfolio.key := by
      have now := (Proofs.PortfolioSane.headerStays r which h).2.2.2.1
      unfold PortfolioOf portfolioAt at now ⊢
      rw [shown, dex_]
      exact now
    have positions_ : positions r.committed r.portfolio.key = positions r.after r.portfolio.key := by
      unfold positions
      rw [shown]
    have once := (saneAfter.2.1 _ is).2.2.1
    rw [positions_] at once
    refine List.eq_nil_iff_forall_not_mem.mpr fun y inHeld => ?_
    unfold held sided at inHeld
    obtain ⟨inSided, atK⟩ := List.mem_filter.mp inHeld
    have inAfter := (List.mem_filter.mp inSided).1
    rw [positions_] at inAfter
    obtain ⟨x, x_mem, whole_, at_, -⟩ := g3_back r which h once y inAfter
    have eq : x = l := Lock.one_per_market h.2 whole.2.1 member x_mem
      ((at_.symm.trans (of_decide_eq_true atK)).trans market.symm)
    exact whole_ (eq ▸ Nat.pos_of_ne_zero none_)
  · have inHeld : l ∈ held r.c r.portfolio.key k := by
      unfold held sided
      exact List.mem_filter.mpr ⟨List.mem_filter.mpr ⟨member, decide_eq_true side⟩, decide_eq_true market⟩
    have nonneg : ∀ (ls : List Int), (∀ x ∈ ls, 0 ≤ x) → ∀ x ∈ ls, x ≤ ls.sum := by
      intro ls
      induction ls with
      | nil => simp
      | cons y ys ih =>
        intro all x m
        have rest : ∀ z ∈ ys, 0 ≤ z := fun z h => all z (List.mem_cons_of_mem _ h)
        have total : ∀ zs : List Int, (∀ z ∈ zs, 0 ≤ z) → 0 ≤ zs.sum := by
          intro zs
          induction zs with
          | nil => simp
          | cons w ws ih2 =>
            intro all2
            have := all2 w List.mem_cons_self
            have := ih2 fun z h => all2 z (List.mem_cons_of_mem _ h)
            rw [List.sum_cons]
            omega
        have := all y List.mem_cons_self
        have := total ys rest
        rw [List.sum_cons]
        rcases List.mem_cons.mp m with rfl | m
        · omega
        · have := ih rest x m
          omega
    have part : owes (marketAt r.c k) l ≤ short r.c k r.portfolio.key := by
      unfold short
      refine nonneg _ (fun x here => ?_) _ (List.mem_map_of_mem inHeld)
      obtain ⟨y, -, rfl⟩ := List.mem_map.mp here
      unfold owes
      omega
    have drop : ((marketAt r.c k).bankruptcyBuffer.toNat : Int) - (marketAt r.after k).bankruptcyBuffer.toNat ≤
        r.missing l := by
      omega
    have pos : (0 : Int) ≤ scale := by decide
    have := Int.mul_le_mul_of_nonneg_right drop pos
    have same_ : r.m l = marketAt r.c k := by
      unfold PortfolioText.Call.m
      rw [market]
    rw [same_] at owed
    omega

/-- Time passes, or empty accounts are removed: the invariant stays. -/
theorem within_quiet (dep : Deployment) (dex k : Pubkey) (a b : Chain) (start allowed : Nat)
    (reached : Reached Percolator.Core.program dep a) (market : MarketOf a dep.progId dex k)
    (still : b = reapZeroLamportAccounts a ∨ (a.slot.toNat ≤ b.slot.toNat ∧ b.accts = a.accts))
    (now : MarketOf b dep.progId dex k) (within : Within a dep.progId dex k start allowed) :
    Within b dep.progId dex k start allowed := by
  have ours : dep.progId ≠ Pubkey.zero := reached.2.1
  have q : Never.Quiet dep.progId a b := by
    rcases still with rfl | ⟨-, accts⟩
    · exact Never.quiet_reap ours
    · exact Never.quiet_time accts
  have kData : (b.acctOrEmpty k).data = (a.acctOrEmpty k).data := q.data k market.1 now.1
  have sameM : marketAt b k = marketAt a k := by simp only [marketAt, kData]
  have old : ∀ p, PortfolioOf b dep.progId dex p →
      PortfolioOf a dep.progId dex p ∧ short b k p = short a k p := by
    intro p is
    have owner : (a.acctOrEmpty p).owner = dep.progId :=
      (q.records dex p (.inr (.inl is))).symm.trans is.1
    have data := q.data p owner is.1
    refine ⟨?_, ?_⟩
    · unfold PortfolioOf portfolioAt at is ⊢
      rw [data] at is
      exact ⟨owner, is.2⟩
    · simp only [short, held, sided, positions, sameM, data]
  intro ps once all
  rw [sameM, List.map_congr_left fun p here => (old p (all p here)).2]
  exact within ps once fun p here => (old p (all p here)).1

/-- At the start: nothing beyond own money, rounded up to whole units, is nothing at all. -/
theorem short_at_start (dep : Deployment) (dex k p : Pubkey) (c : Chain)
    (reached : Reached Percolator.Core.program dep c) (there : PortfolioOf c dep.progId dex p)
    (none : shortIn c k p = 0) : short c k p = 0 := by
  unfold short
  have zeros : ∀ l ∈ held c p k, owes (marketAt c k) l = 0 := by
    intro l here
    unfold held sided at here
    obtain ⟨here, atK⟩ := List.mem_filter.mp here
    obtain ⟨here, notFlat⟩ := List.mem_filter.mp here
    have atK : l.market = k := of_decide_eq_true atK
    have notFlat : l.side ≠ SIDE_FLAT := of_decide_eq_true notFlat
    have shape := (((Never.reached_sane Never.opsStep reached).2 dex).2.1 p there).2.2.2 l here
    have qty : 1 ≤ l.qty.toNat := by
      have : l.qty.toNat ≠ 0 := fun z => notFlat (shape.2.2.2.2.1.mpr (UInt64.toNat_inj.mp z))
      omega
    have zero : shortBy c l = 0 := by
      have : shortBy c l ≤ shortIn c k p :=
        Proofs.SaneStep.le_sum (shortBy c) (List.mem_filter.mpr ⟨here, decide_eq_true atK⟩)
      omega
    have unit : ((POS_SCALE.toNat : Int) * K_SCALE.toNat * (Audit.PARTS : Nat)) = 10000000000000000 := by decide
    have most : Positions.most = 18446744073709551615 := by decide
    unfold shortBy booked result PortfolioText.resultOf at zero
    rw [ite_eq_right notFlat, atK] at zero
    simp only [unit] at zero
    unfold owes
    rw [scale_is]
    by_cases rich : Positions.most ≤ l.posPnl.toNat + l.lockedMm.toNat
    · omega
    have low : -((l.posPnl.toNat + l.lockedMm.toNat : Nat) : Int) ≤
        (l.qty.toNat : Int) * moved l (index (marketAt c k) l.side) / 10000000000000000 := by omega
    have whole := Int.ediv_mul_le ((l.qty.toNat : Int) * moved l (index (marketAt c k) l.side))
      (b := 10000000000000000) (by decide)
    have product : -((l.posPnl.toNat + l.lockedMm.toNat : Nat) : Int) * 10000000000000000 ≤
        (l.qty.toNat : Int) * moved l (index (marketAt c k) l.side) :=
      Int.le_trans (Int.mul_le_mul_of_nonneg_right low (by decide)) whole
    have under : ((l.qty.toNat : Int) * moved l (index (marketAt c k) l.side)) ≥
        -(18446744073709551615 * 10000000000000000) := by omega
    have computed : moved l (index (marketAt c k) l.side) ≤
        (((index (marketAt c k) l.side).toNat : Int) - l.entryK.toNat) * (Audit.FACTOR_ONE : Nat) /
          (l.factor.toNat : Int) := by
      unfold moved at under ⊢
      dsimp only at under ⊢
      split
      · rename_i all
        rw [ite_eq_left all] at under
        have := Int.mul_le_mul_of_nonneg_right (Int.ofNat_le.mpr qty) (show (0 : Int) ≤ 2 ^ 128 by decide)
        rw [Int.mul_neg] at under
        omega
      · exact Int.min_le_left _ _
    have bound : (l.qty.toNat : Int) * moved l (index (marketAt c k) l.side) ≤ ahead (marketAt c k) l :=
      Int.mul_le_mul_of_nonneg_left computed (Int.natCast_nonneg _)
    generalize (l.qty.toNat : Int) * moved l (index (marketAt c k) l.side) = y at product bound
    omega
  have : ∀ L : List Rec.Leg, (∀ l ∈ L, owes (marketAt c k) l = 0) → (L.map (owes (marketAt c k))).sum = 0 := by
    intro L
    induction L with
    | nil => intro _; rfl
    | cons x L ih =>
      intro all
      rw [List.map_cons, List.sum_cons, all x List.mem_cons_self, ih fun y h => all y (List.mem_cons_of_mem _ h)]
      rfl
  exact this _ zeros

theorem g6_held_one (c : Chain) (pid dex k p : Pubkey) (sane : Sane c pid dex) (is : PortfolioOf c pid dex p) :
    (held c p k).length ≤ 1 := by
  obtain ⟨-, -, once, each⟩ := sane.2.1 p is
  have sub : (held c p k).Sublist (positions c p) := by
    unfold held sided
    generalize positions c p = P
    exact List.filter_sublist.trans List.filter_sublist
  have ids : ∀ l ∈ held c p k, l.marketId = (marketAt c k).marketId := by
    intro l here
    have atK : l.market = k := by
      unfold held at here
      exact of_decide_eq_true (List.mem_filter.mp here).2
    rw [(each l (sub.subset here)).2.1, atK]
  revert once sub ids
  generalize held c p k = L
  generalize positions c p = P
  generalize (marketAt c k).marketId = m
  intro once sub ids
  have nodup := (sub.map (fun l => l.marketId)).nodup once
  match L, nodup, ids with
  | [], _, _ => exact Nat.zero_le _
  | [_], _, _ => exact Nat.le_refl _
  | x :: y :: _, nodup, ids =>
    have hx := ids x List.mem_cons_self
    have hy := ids y (List.mem_cons_of_mem _ List.mem_cons_self)
    simp [hx, hy] at nodup

theorem g6_sum_nonneg {α : Type} (f : α → Int) (nonneg : ∀ x, 0 ≤ f x) : ∀ l : List α, 0 ≤ (l.map f).sum
  | [] => by simp
  | x :: l => by
    have := g6_sum_nonneg f nonneg l
    have := nonneg x
    simp only [List.map_cons, List.sum_cons]
    omega

theorem g6_mem_le_sum {α : Type} (f : α → Int) (nonneg : ∀ x, 0 ≤ f x) {x : α} :
    ∀ {l : List α}, x ∈ l → f x ≤ (l.map f).sum
  | y :: l, here => by
    simp only [List.map_cons, List.sum_cons]
    rcases List.mem_cons.mp here with rfl | there
    · have := g6_sum_nonneg f nonneg l
      omega
    · have := g6_mem_le_sum f nonneg there
      have := nonneg y
      omega

theorem g6_sum_filter {α : Type} (f g : α → Int) (q : α → Bool) : ∀ l : List α,
    (∀ x ∈ l, q x = true → f x ≤ g x) → (∀ x ∈ l, q x = false → f x ≤ 0) →
    (l.map f).sum ≤ ((l.filter q).map g).sum
  | [], _, _ => by simp
  | x :: l, on, off => by
    have ih := g6_sum_filter f g q l (fun y h => on y (List.mem_cons_of_mem _ h))
      (fun y h => off y (List.mem_cons_of_mem _ h))
    cases h : q x
    · have := off x List.mem_cons_self h
      simp only [List.map_cons, List.sum_cons, List.filter_cons, h, Bool.false_eq_true, ↓reduceIte]
      omega
    · have := on x List.mem_cons_self h
      simp only [List.map_cons, List.sum_cons, List.filter_cons, h, ↓reduceIte]
      omega

/-- A call that is no price update keeps the invariant, with one unit more for its rounding. -/
theorem within_call (dep : Deployment) (dex k : Pubkey) (a b : Chain) (metas : List TxAccMeta)
    (sg : List Pubkey) (data : ByteArray) (calls : List CpiCall) (start allowed : Nat)
    (s : Step dep dex k a (.ours metas sg data calls) b) (key : (marketAt a k).bankruptcyBufferAuth ∉ sg)
    (quiet : ¬ UpdatesPrice k (.ours metas sg data calls)) (fits : LossesFit a dep.progId dex k)
    (within : Within a dep.progId dex k start allowed) :
    Within b dep.progId dex k start (allowed + 1) := by
  have reachedB := g6_reached_after dep a b _ s.reached s.step
  have saneA : Sane a dep.progId dex := (Never.reached_sane Never.opsStep s.reached).2 dex
  have saneB : Sane b dep.progId dex := (Never.reached_sane Never.opsStep reachedB).2 dex
  have scaleIs : scale = 10000000000000000 := by decide
  have nonneg : ∀ p, 0 ≤ short a k p := fun p => g6_sum_nonneg _ (owes_nonneg _) _
  have stays : ∀ l : Rec.Leg, owes (marketAt b k) l = owes (marketAt a k) l := fun l =>
    owes_index _ _ l (index_stays dep dex k a b _ s quiet l.side)
  have less : ∀ p, PortfolioOf b dep.progId dex p →
      (∀ l ∈ held b p k, l ∈ held a p k ∨ l.entryK = index (marketAt b k) l.side) → short b k p ≤ short a k p := by
    intro p is from_
    have one := g6_held_one b _ dex k p saneB is
    have sum : short b k p = ((held b p k).map (owes (marketAt b k))).sum := rfl
    rw [sum]
    generalize held b p k = L at one from_ ⊢
    match L, one, from_ with
    | [], _, _ => exact nonneg p
    | [l], _, from_ =>
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Int.add_zero]
      rcases from_ l List.mem_cons_self with old | settled
      · rw [stays]
        exact g6_mem_le_sum _ (owes_nonneg _) old
      · rw [settled_owes_nothing _ _ settled]
        exact nonneg p
    | _ :: _ :: _, one, _ => exact absurd one (by simp)
  -- when no portfolio is closed
  have simple : (marketAt a k).bankruptcyBuffer ≤ (marketAt b k).bankruptcyBuffer →
      (∀ p, PortfolioOf b dep.progId dex p → short b k p = 0 ∨
        PortfolioOf a dep.progId dex p ∧ short b k p ≤ short a k p) →
      Within b dep.progId dex k start (allowed + 1) := by
    intro buf each ps once all
    have sum : (ps.map (short b k)).sum ≤
        ((ps.filter fun p => decide (PortfolioOf a dep.progId dex p)).map (short a k)).sum := by
      apply g6_sum_filter
      · intro p here is
        rcases each p (all p here) with zero | ⟨-, le⟩
        · rw [zero]
          exact nonneg p
        · exact le
      · intro p here isNot
        rcases each p (all p here) with zero | ⟨was, -⟩
        · omega
        · exact absurd was (of_decide_eq_false isNot)
    have old := within _ (List.filter_sublist.nodup once)
      (fun p here => of_decide_eq_true (List.mem_filter.mp here).2)
    have buf : (marketAt a k).bankruptcyBuffer.toNat ≤ (marketAt b k).bankruptcyBuffer.toNat :=
        UInt64.le_iff_toNat_le.mp buf
    rw [scaleIs] at old ⊢
    omega
  by_cases close : byteArrayRead data 0 = IxOp.liquidate
  · have each := fun p (is : PortfolioOf b dep.progId dex p) =>
      settles_by_portfolio dep dex k a b metas sg data calls s (.inr close) p is
    rcases closing_pays dep dex k a b metas sg data calls s key close fits with buf | ⟨p₀, was, _, gone, paid⟩
    · exact simple buf fun p is => .inr ⟨(each p is).1, less p is (each p is).2⟩
    intro ps once all
    have sum : (ps.map (short b k)).sum ≤ ((ps.filter fun p => decide (p ≠ p₀)).map (short a k)).sum := by
      apply g6_sum_filter
      · intro p here _
        exact less p (all p here) (each p (all p here)).2
      · intro p _ isNot
        have : p = p₀ := Classical.not_not.mp (of_decide_eq_false isNot)
        rw [this]
        unfold short
        rw [gone]
        exact Int.le_refl 0
    have old := within (p₀ :: ps.filter fun p => decide (p ≠ p₀))
      (List.nodup_cons.mpr ⟨fun h => of_decide_eq_true (List.mem_filter.mp h).2 rfl, List.filter_sublist.nodup once⟩)
      (fun p here => by
        rcases List.mem_cons.mp here with rfl | there
        · exact was
        · exact (each p (all p (List.mem_filter.mp there).1)).1)
    simp only [List.map_cons, List.sum_cons] at old
    rw [scaleIs] at old paid ⊢
    omega
  have buf := bankruptcyBuffer_stands dep dex k a b metas sg data calls s key close
  by_cases refresh : byteArrayRead data 0 = IxOp.refreshLeg
  · refine simple buf fun p is => ?_
    have h := settles_by_portfolio dep dex k a b metas sg data calls s (.inl refresh) p is
    exact .inr ⟨h.1, less p is h.2⟩
  by_cases trade : byteArrayRead data 0 ∈ [IxOp.trade, IxOp.tradeWithMatcher, IxOp.takeover]
  · refine simple buf fun p is => ?_
    have h := settles_by_trade dep dex k a b metas sg data calls s trade p is
    exact .inr ⟨h.1, less p is h.2⟩
  by_cases price : byteArrayRead data 0 = IxOp.updateOracle
  · have unnamed : ∀ m ∈ metas, m.key ≠ k := fun m inMetas e =>
      quiet (by simpa [UpdatesPrice, price] using ⟨m, inMetas, e⟩)
    have h := g6_other_price dep dex k a b metas sg data calls s price unnamed
    refine simple buf fun p is => .inr ⟨(h.2 p is).1, less p is fun l here => .inl ?_⟩
    rwa [(h.2 p is).2] at here
  refine simple buf fun p is => ?_
  have rest : byteArrayRead data 0 ∉ [IxOp.refreshLeg, IxOp.liquidate, IxOp.trade,
      IxOp.tradeWithMatcher, IxOp.takeover, IxOp.updateOracle] := by
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at trade ⊢
    exact ⟨refresh, close, trade.1, trade.2.1, trade.2.2, price⟩
  rcases settles_by_rest dep dex k a b metas sg data calls s rest p is with empty | ⟨was, old⟩
  · exact .inl (by simp [short, empty])
  · exact .inr ⟨was, less p is fun l here => .inl (old l here)⟩

/-- A step that is no instruction of the program changes no market, with or without portfolios. -/
theorem g6_other_bankruptcyBuffer (dep : Deployment) (dex k : Pubkey) (a b : Chain) (other : Pubkey)
    (s : Step dep dex k a (.other other) b) : (marketAt b k).bankruptcyBuffer = (marketAt a k).bankruptcyBuffer := by
  have q : Never.Quiet dep.progId a b := Never.quiet_other s.reached.2.1 s.step
  have data := q.data k s.before.1 s.after.1
  simp only [marketAt, data]

/-- A step that is no instruction of the program keeps the invariant. -/
theorem within_other (dep : Deployment) (dex k : Pubkey) (a b : Chain) (other : Pubkey) (start allowed : Nat)
    (s : Step dep dex k a (.other other) b) (within : Within a dep.progId dex k start allowed) :
    Within b dep.progId dex k start (allowed + 1) := by
  have quiet : ¬ UpdatesPrice k (.other other) := by simp [UpdatesPrice]
  have old := fun p (is : PortfolioOf b dep.progId dex p) => settles_by_others dep dex k a b other s p is
  have same : ∀ p, PortfolioOf b dep.progId dex p → short b k p = short a k p := by
    intro p is
    unfold short
    rw [(old p is).2.1]
    exact congrArg List.sum (List.map_congr_left fun l _ =>
      owes_index _ _ l (index_stays dep dex k a b _ s quiet l.side))
  intro ps once all
  have before := within ps once fun p here => (old p (all p here)).1
  have buf := g6_other_bankruptcyBuffer dep dex k a b other s
  have scaleIs : scale = 10000000000000000 := by decide
  rw [buf, List.map_congr_left fun p here => same p (all p here)]
  rw [scaleIs] at before ⊢
  omega

/-- A price update leaves the bankruptcy buffer, with or without portfolios. -/
theorem g6_price_bankruptcyBuffer (dep : Deployment) (dex k : Pubkey) (a b : Chain) (e : TxEntry) (s : Step dep dex k a
    e b)
    (price : UpdatesPrice k e) : (marketAt b k).bankruptcyBuffer = (marketAt a k).bankruptcyBuffer := by
  cases e with
  | other => simp [UpdatesPrice] at price
  | ours metas sg data calls =>
    have op : byteArrayRead data 0 = IxOp.updateOracle := by
      simp only [UpdatesPrice, decide_eq_true_eq] at price
      exact price.1
    have after := s.after
    refine Proofs.Pays.of_call (Q := fun b => MarketOf b dep.progId dex k → (marketAt b k).bankruptcyBuffer =
      (marketAt a k).bankruptcyBuffer) Percolator.Core.itself s.reached.1 op s.step (fun d ok pid same _ _ is => ?_)
          after
    obtain ⟨st, post, mem, _, _, _, _, _, _, _, _, _, _, ran, _, _⟩ := d.ran_routed Cranks.routes_price ok
    have count := (CheckedDispatch.exactly_ok d.fits mem ran).1
    let call : Cranks.Price := { d with enough := Nat.le_of_eq count.symm }
    have done : call.ok := ok
    have lim := call_limits dep s.reached call same pid done
    obtain ⟨now, -, record, only⟩ := Cranks.price_effect call lim done
    rw [← same]
    by_cases named : k = call.mkt.key
    · have size : (d.after.acctOrEmpty call.mkt.key).data.size = Rec.Market.size.toNat := record.2.2.1
      have kept : d.after.acctOrEmpty k = d.committed.acctOrEmpty k := by
        rw [← named, d.after_eq ok] at size
        rw [d.after_eq ok]
        rcases g6_emptied d.c d.committed k with h | h
        · exact h
        · rw [h] at size
          exact absurd size (by decide)
      have eq : marketAt d.after call.mkt.key = call.mkt.after := rfl
      have before : marketAt d.c call.mkt.key = call.mkt.before := rfl
      have m : marketAt d.committed k = marketAt d.after k := by simp only [marketAt, kept]
      rw [m, named, eq, before, now, Proofs.NewMoney.rolled_eq]
      rfl
    · have kSame : d.committed.acctOrEmpty k = d.c.acctOrEmpty k := only k (by simpa using named)
      simp only [marketAt, kSame]

theorem g6_price_arith (after before paid : Int) (raw one allowed : Nat) (sum : after ≤ before + (raw : Int))
    (fits : raw ≤ one * 10000000000000000)
    (within : before + paid * 10000000000000000 ≤ (allowed : Int) * 10000000000000000) :
    after + paid * 10000000000000000 ≤ ((allowed + one : Nat) : Int) * 10000000000000000 := by
  omega

/-- A price update adds at most one step, and the rounding of a cut side. -/
theorem within_price (dep : Deployment) (dex k : Pubkey) (a b : Chain) (e : TxEntry)
    (start allowed value extra : Nat) (s : Step dep dex k a e b) (price : UpdatesPrice k e)
    (worth : sideValue (marketAt a k) ≤ value) (cut : cutRounding (marketAt a k) ≤ extra)
    (within : Within a dep.progId dex k start allowed) :
    Within b dep.progId dex k start (allowed + (oneStep value (marketAt a k) + extra)) := by
  have old := fun p (is : PortfolioOf b dep.progId dex p) => price_leaves dep dex k a b e s price p is
  intro ps once all
  have allA : ∀ p ∈ ps, PortfolioOf a dep.progId dex p := fun p here => (old p (all p here)).1
  have before := within ps once allA
  have buf : (marketAt b k).bankruptcyBuffer = (marketAt a k).bankruptcyBuffer :=
    g6_price_bankruptcyBuffer dep dex k a b e s price
  have after : ps.map (short b k) = ps.map fun p => ((held a p k).map (owes (marketAt b k))).sum :=
    List.map_congr_left fun p here => by
      unfold short
      rw [(old p (all p here)).2.1]
  have sum := sides_sum dep dex k a b e s price ps once allA
  have fits : max (marketAt a k).oiLong.toNat (marketAt a k).oiShort.toNat *
      (Audit.PARTS * (fullStep (marketAt a k) + bonus (marketAt a k))) ≤
      (oneStep value (marketAt a k) + extra) * 10000000000000000 := by
    have hK : K_SCALE.toNat = 10000 := by decide
    have hP : Audit.PARTS = 1000000 := rfl
    have full := step_fits (max (marketAt a k).oiLong.toNat (marketAt a k).oiShort.toNat)
      (marketAt a k).markPrice.toNat (marketAt a k).maxMoveBps.toNat value (by
        have h : POS_SCALE.toNat = 1000000 := by decide
        unfold sideValue at worth
        rwa [h] at worth)
    have more := Nat.le_trans (bonus_fits (marketAt a k)) (Nat.mul_le_mul_right _ cut)
    unfold fullStep oneStep
    rw [hK, hP, Nat.mul_add, Nat.mul_add, Nat.add_mul]
    omega
  have scaleIs : scale = 10000000000000000 := by decide
  rw [buf, after]
  rw [scaleIs] at before ⊢
  exact g6_price_arith _ _ _ _ _ _ sum fits before

theorem plain_path {dep : Deployment} {R : Chain → TxEntry → Chain → Prop}
    (entry : ∀ a e b, R a e b → EntryStep dep a e b) {a b : Chain} {fs : List TxEntry}
    (h : HistoryPath R a fs b) : HistoryPath (EntryStep dep) a fs b := by
  induction h with
  | nil => exact .nil _
  | entry step _ ih => exact .entry (entry _ _ _ step) ih
  | reap _ ih => exact .reap ih
  | time slot accts _ ih => exact .time slot accts ih

/-- The invariant along a history, one step of the price more for each update. `c` is where the market is known. -/
theorem within_run (dep : Deployment) (dex k : Pubkey) (c c' : Chain) (value extra start : Nat)
    (reached : Reached Percolator.Core.program dep c) (market : MarketOf c dep.progId dex k)
    (end_ : MarketOf c' dep.progId dex k) (sameId : (marketAt c' k).marketId = (marketAt c k).marketId)
    (open_ : (marketAt c' k).status ≠ STATUS_RESOLVED) :
    ∀ a fs b, HistoryPath (StepFits dep dex k value extra) a fs b → b = c' →
      ∀ gone, HistoryPath (EntryStep dep) c gone a → KeySignsNothing (marketAt c k).bankruptcyBufferAuth fs → ∀ allowed,
      Within a dep.progId dex k start allowed →
      Within b dep.progId dex k start
        (allowed + (fs.filter (UpdatesPrice k)).length * (oneStep value (marketAt c k) + extra) + fs.length) := by
  intro a fs b path
  have plain : ∀ {a b fs}, HistoryPath (StepFits dep dex k value extra) a fs b →
      HistoryPath (EntryStep dep) a fs b := plain_path fun _ _ _ step => step.1.1
  induction path with
  | nil => intro _ _ _ _ allowed within; simpa using within
  | @entry a mid b e fs one rest ih =>
    intro isEnd gone before inside allowed within
    have reachedA : Reached Percolator.Core.program dep a := by
      obtain ⟨entry, ne, c₀, history, fresh, old⟩ := reached
      exact ⟨entry, ne, c₀, _, fresh, path_append old before⟩
    have thereA := still_there dep dex k c a c' gone _ reached before (plain (isEnd ▸ HistoryPath.entry one rest))
      market end_ sameId open_
    have after : HistoryPath (EntryStep dep) c (gone ++ [e]) mid := path_append before (.entry one.1.1 (.nil _))
    have thereB := still_there dep dex k c mid c' _ _ reached after (plain (isEnd ▸ rest)) market end_ sameId open_
    have s : Step dep dex k a e mid := ⟨reachedA, one.1.1, thereA.1, thereB.1, thereB.2.1.trans thereA.2.1.symm,
      thereB.2.2.1⟩
    have size : oneStep value (marketAt a k) = oneStep value (marketAt c k) := by
      unfold oneStep
      rw [thereA.2.2.2.1]
    have next : Within mid dep.progId dex k start
        (allowed + (if UpdatesPrice k e then oneStep value (marketAt c k) + extra else 0) + 1) := by
      by_cases price : UpdatesPrice k e
      · rw [ite_eq_left price]
        have := within_price dep dex k a mid e _ allowed value extra s price (one.1.2 price) (one.2.1 price) within
        rw [size] at this
        intro ps once all
        exact Int.le_trans (this ps once all) (Int.mul_le_mul_of_nonneg_right (by omega) (by decide))
      · rw [ite_eq_right price, Nat.add_zero]
        cases e with
        | ours metas sg data calls =>
          have key : (marketAt a k).bankruptcyBufferAuth ∉ sg := by
            rw [thereA.2.2.2.2]
            exact inside metas sg data calls List.mem_cons_self
          exact within_call dep dex k a mid metas sg data calls _ _ s key price one.2.2 within
        | other other => exact within_other dep dex k a mid other _ _ s within
    have done := ih isEnd _ after
      (fun metas sg data calls h => inside metas sg data calls (List.mem_cons_of_mem _ h)) _ next
    intro ps once all
    refine Int.le_trans (done ps once all) (Int.mul_le_mul_of_nonneg_right (Int.ofNat_le.mpr ?_) (by decide))
    rw [List.filter_cons]
    split <;> simp [Nat.add_mul] <;> omega
  | @reap a b fs rest ih =>
    intro isEnd gone before inside allowed within
    have reachedA : Reached Percolator.Core.program dep a := by
      obtain ⟨entry, ne, c₀, history, fresh, old⟩ := reached
      exact ⟨entry, ne, c₀, _, fresh, path_append old before⟩
    have after : HistoryPath (EntryStep dep) c gone (reapZeroLamportAccounts a) := by
      simpa using path_append before (.reap (.nil _))
    have thereA := still_there dep dex k c a c' gone _ reached before (plain (isEnd ▸ HistoryPath.reap rest))
      market end_ sameId open_
    have thereB := still_there dep dex k c _ c' gone _ reached after (plain (isEnd ▸ rest)) market end_ sameId open_
    exact ih isEnd gone after inside allowed
      (within_quiet dep dex k a _ _ _ reachedA thereA.1 (.inl rfl) thereB.1 within)
  | @time a mid b fs slot accts rest ih =>
    intro isEnd gone before inside allowed within
    have reachedA : Reached Percolator.Core.program dep a := by
      obtain ⟨entry, ne, c₀, history, fresh, old⟩ := reached
      exact ⟨entry, ne, c₀, _, fresh, path_append old before⟩
    have after : HistoryPath (EntryStep dep) c gone mid := by
      simpa using path_append before (.time slot accts (.nil _))
    have thereA := still_there dep dex k c a c' gone _ reached before (plain (isEnd ▸ HistoryPath.time slot accts rest))
      market end_ sameId open_
    have thereB := still_there dep dex k c mid c' gone _ reached after (plain (isEnd ▸ rest)) market end_ sameId open_
    exact ih isEnd gone after inside allowed
      (within_quiet dep dex k a _ _ _ reachedA thereA.1 (.inr ⟨slot, accts⟩) thereB.1 within)

/-- What the invariant says of the bankruptcy buffer alone. -/
theorem within_bankruptcyBuffer {c : Chain} {pid dex k : Pubkey} {start allowed : Nat}
    (within : Within c pid dex k start allowed) : start ≤ (marketAt c k).bankruptcyBuffer.toNat + allowed := by
  have last := within [] List.nodup_nil (by simp)
  simp only [List.map_nil, List.sum_nil, Int.zero_add] at last
  have pos : (0 : Int) < scale := by decide
  have := Int.le_of_mul_le_mul_right last pos
  omega

theorem oneStepPerUpdate : OneStepPerUpdate := by
  intro dep dex k c c' es value extra reached market none m path keys end_ sameId open_
  have start : Within c dep.progId dex k m.bankruptcyBuffer.toNat 0 := by
    intro ps once all
    have each : ps.map (short c k) = ps.map (fun _ => (0 : Int)) := List.map_congr_left fun p here =>
      short_at_start dep dex k p c reached (all p here) (none p (all p here))
    have zero : (ps.map (short c k)).sum = 0 := by
      rw [each]
      clear each once all
      induction ps with
      | nil => rfl
      | cons p ps ih =>
        rw [List.map_cons, List.sum_cons, ih]
        rfl
    rw [zero]
    change 0 + ((m.bankruptcyBuffer.toNat : Int) - m.bankruptcyBuffer.toNat) * scale ≤ (0 : Int) * scale
    rw [Int.sub_self]
    simp
  have last := within_run dep dex k c c' value extra m.bankruptcyBuffer.toNat reached market end_ sameId open_ c es c' path
      rfl []
    (.nil _) keys 0 start
  have := within_bankruptcyBuffer last
  rw [Nat.zero_add, ← Nat.add_assoc] at this
  exact this

end Percolator.Core.Proofs.LateKeeper

#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Core.Proofs.LateKeeper."
