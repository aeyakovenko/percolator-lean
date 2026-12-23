import Percolator.Core.Proofs.TradeDone
import Percolator.Core.Proofs.TradeEffects

/-!
# Sentences 1 to 11 of the trade, from `Done`

Each theorem is the body of one sentence of the trade's page, for one deal of a sane DEX.
-/
set_option autoImplicit false

namespace Percolator.Core.Proofs.TradeDone

open LeanSVM LeanSVM.Verify LeanSVM.Verify.Query LeanSVM.Verify.DslArith Percolator Percolator.Core
open Percolator.Core.Audit Percolator.Core.Audit.Positions Percolator.Core.Audit.TradeText
open Percolator.Core.Impl.TradeFill
open Percolator.Core.Proofs.TradeBatch (Offer Result whole batch batch_iff)
open Percolator.Core.Proofs.TradePurse (topAll)
open Percolator.Core.Proofs.TradeFill (fillTaker_eq)

/-! ### Each fill -/

/-- Filling up the locks changes nothing but locks, and no lock gets larger than its maintenance margin. -/
theorem topped {α : Type} {p : Purse} {l : List Position} (short : ∀ x ∈ l, x.lock ≤ x.mm) (as : List α) (a : α)
    (y : Position) (h : (a, y) ∈ as.zip l) :
    ∃ lock, (a, { y with lock }) ∈ as.zip (topAll p l).2 ∧ y.lock ≤ lock ∧ lock ≤ y.mm := by
  induction l generalizing p as with
  | nil => simp at h
  | cons x l ih =>
    cases as with
    | nil => exact absurd h List.not_mem_nil
    | cons c as =>
      rw [List.zip_cons_cons, List.mem_cons] at h
      rcases h with h | h
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
        have le := UInt64.le_iff_toNat_le.mp (short y List.mem_cons_self)
        have s := Settle.sub_toNat le
        have m := Settle.least_toNat (y.mm - y.lock) p.free
        have b := y.mm.toNat_lt
        have t := Settle.add_toNat (a := y.lock) (b := Impl.Settle.least (y.mm - y.lock) p.free) (by omega)
        refine ⟨y.lock + Impl.Settle.least (y.mm - y.lock) p.free, List.mem_cons_self, ?_, ?_⟩
        · exact UInt64.le_iff_toNat_le.mpr (by omega)
        · exact UInt64.le_iff_toNat_le.mpr (by omega)
      · obtain ⟨lock, mem, low, high⟩ := ih (p := (Impl.TradeFill.topUp p x).1)
          (fun z hz => short z (List.mem_cons_of_mem _ hz)) as h
        exact ⟨lock, List.mem_cons_of_mem _ mem, low, high⟩

/-- What the calculation did in the market of fill `f`, and where it stands afterwards. -/
structure Filled (d : Deal) (f : Fill) (m' : Book) (a' b' : Position) (ta tb : Tally) (lockB lockS : UInt64) :
    Prop where
  run : (fill (termsOf (f.m d.before)) ⟨4, UInt64.ofNat f.qty, UInt64.ofNat f.price⟩ (bookOf (f.m d.before))
    (read d.before f.buyer f.market) (read d.before f.seller f.market)).eval = .ok (m', (a', ta), (b', tb))
  market : marketAt d.after f.market = marketWith (f.m d.before) m'
  buyer : Stored d.after f.buyer f.market (f.m d.before).marketId { a' with lock := lockB }
  seller : Stored d.after f.seller f.market (f.m d.before).marketId { b' with lock := lockS }
  locks : a'.lock ≤ lockB ∧ lockB ≤ a'.mm ∧ b'.lock ≤ lockS ∧ lockS ≤ b'.mm

theorem filled {d : Deal} {matcher : List Pubkey} (done : Done d matcher) {f : Fill} (mem : f ∈ d.fills) :
    ∃ m' a' b' ta tb lockB lockS, Filled d f m' a' b' ta tb lockB lockS := by
  obtain ⟨oA, oB, rs, a, b, -, -, calc_, written⟩ := done.calculation
  simp only [whole, Scalar.eval_ok_bind] at calc_
  obtain ⟨-, -, cA, -, cB, -, run⟩ := calc_
  obtain ⟨offers, each, ⟨p1, p2, add1, settled1, top1, check1⟩, q1, q2, add2, settled2, top2, check2⟩ :=
    batch_iff.mp run
  have short : ∀ r ∈ rs, r.2.x.lock ≤ r.2.x.mm ∧ r.2.y.lock ≤ r.2.y.mm := by
    intro r hr
    have ran := each r hr
    unfold Offer.run at ran
    simp only [Scalar.eval_ok_bind, Scalar.eval_ok_pure, fillTaker_eq] at ran
    obtain ⟨_, ⟨⟨m, u, v⟩, h, e1⟩, e2⟩ := ran
    have locks := (Proofs.TradeEffects.fill_settled h).choose_spec.choose_spec.choose_spec
    obtain ⟨-, -, -, -, -, l1, l2⟩ := locks
    subst e1
    rw [← e2]
    dsimp only
    split
    · exact ⟨l1, l2⟩
    · exact ⟨l2, l1⟩
  have e : rs.map (·.1) = d.fills.map (offerOf d) := offers
  obtain ⟨r, pair⟩ : ∃ r, (f, r) ∈ d.fills.zip rs := by
    obtain ⟨n, hn, at_⟩ := List.mem_iff_getElem.mp mem
    have len : rs.length = d.fills.length := by simpa using congrArg List.length e
    refine ⟨rs[n], List.mem_iff_getElem.mpr ⟨n, by rw [List.length_zip]; omega, ?_⟩⟩
    rw [List.getElem_zip, at_]
  have mine : r ∈ rs ∧ r.1 = offerOf d f := by
    obtain ⟨n, hn, at_⟩ := List.mem_iff_getElem.mp pair
    rw [List.getElem_zip, Prod.mk.injEq] at at_
    rw [List.length_zip] at hn
    refine ⟨at_.2 ▸ List.getElem_mem _, ?_⟩
    have := congrArg (·[n]?) e
    simp only [List.getElem?_map, List.getElem?_eq_getElem (show n < rs.length by omega),
      List.getElem?_eq_getElem (show n < d.fills.length by omega), Option.map_some, Option.some.injEq] at this
    rw [← at_.1, ← at_.2]
    exact this
  have written_ := written.markets (f, r) pair
  have ran := each r mine.1
  unfold Offer.run at ran
  rw [mine.2] at ran
  simp only [Scalar.eval_ok_bind, Scalar.eval_ok_pure, fillTaker_eq] at ran
  obtain ⟨_, ⟨⟨m', u, v⟩, run_, e1⟩, e2⟩ := ran
  have locks := (Proofs.TradeEffects.fill_settled run_).choose_spec.choose_spec.choose_spec
  obtain ⟨-, -, -, -, -, l1, l2⟩ := locks
  have sides := (done.markets f mem).2
  have shortX : ∀ x ∈ rs.map (·.2.x), x.lock ≤ x.mm := fun x hx => by
    obtain ⟨r', hr', rfl⟩ := List.mem_map.mp hx
    exact (short r' hr').1
  have shortY : ∀ x ∈ rs.map (·.2.y), x.lock ≤ x.mm := fun x hx => by
    obtain ⟨r', hr', rfl⟩ := List.mem_map.mp hx
    exact (short r' hr').2
  have zipped (g : Result → Position) : (f, g r.2) ∈ d.fills.zip (rs.map fun r => g r.2) := by
    obtain ⟨n, hn, at_⟩ := List.mem_iff_getElem.mp pair
    rw [List.getElem_zip, Prod.mk.injEq] at at_
    rw [List.length_zip] at hn
    refine List.mem_iff_getElem.mpr ⟨n, by rw [List.length_zip, List.length_map]; omega, ?_⟩
    rw [List.getElem_zip, List.getElem_map, at_.1, at_.2]
  obtain ⟨lx, memX, lowX, highX⟩ := topped (p := p2) shortX d.fills f r.2.x (zipped (·.x))
  obtain ⟨ly, memY, lowY, highY⟩ := topped (p := q2) shortY d.fills f r.2.y (zipped (·.y))
  rw [top1] at memX
  rw [top2] at memY
  have sx := written.first.traded _ memX
  have sy := written.second.traded _ memY
  subst e1
  rw [← e2] at sx sy written_ lowX highX lowY highY
  dsimp only [offerOf] at sx sy written_ lowX highX lowY highY run_
  rcases sides with ⟨hb, hs⟩ | ⟨hb, hs⟩
  · have buys : (decide (f.buyer = d.a)) = true := decide_eq_true hb
    simp only [buys, ite_true] at run_ sx sy written_ lowX highX lowY highY
    rw [← hb] at sx run_
    rw [← hs] at sy run_
    exact ⟨_, _, _, _, _, lx, ly, run_, written_.2, sx, sy, lowX, highX, lowY, highY⟩
  · have buys : (decide (f.buyer = d.a)) = false := decide_eq_false (hb ▸ done.two.symm)
    simp only [buys, Bool.false_eq_true, ite_false] at run_ sx sy written_ lowX highX lowY highY
    rw [← hs] at sx run_
    rw [← hb] at sy run_
    exact ⟨_, _, _, _, _, ly, lx, run_, written_.2, sy, sx, lowY, highY, lowX, highX⟩

/-! ### Positions, as the sentences read them -/

/-- In a sane DEX a portfolio has at most one record for a market. -/
theorem one_record {c : Chain} {pid dex p k : Pubkey} (sane : Sane c pid dex) (is : PortfolioOf c pid dex p) :
    legsIn c p k = [] ∨ ∃ l, legsIn c p k = [l] ∧ l ∈ positions c p ∧ l.market = k := by
  obtain ⟨-, -, once, each⟩ := sane.2.1 p is
  have sub : legsIn c p k = (positions c p).filter (·.market = k) := rfl
  have all : ∀ l ∈ legsIn c p k, l ∈ positions c p ∧ l.market = k := fun l hl => by
    rw [sub, List.mem_filter] at hl
    exact ⟨hl.1, of_decide_eq_true hl.2⟩
  have nodup : ((legsIn c p k).map (·.marketId)).Nodup := by
    rw [sub]
    exact once.sublist (List.filter_sublist.map _)
  cases e : legsIn c p k with
  | nil => exact .inl rfl
  | cons l rest =>
    have ml := all l (e ▸ List.mem_cons_self)
    cases rest with
    | nil => exact .inr ⟨l, rfl, ml⟩
    | cons l' rest =>
      have ml' := all l' (e ▸ List.mem_cons_of_mem _ List.mem_cons_self)
      have i1 := (each l ml.1).2.1
      have i2 := (each l' ml'.1).2.1
      rw [ml.2] at i1
      rw [ml'.2] at i2
      rw [e, List.map_cons, List.map_cons, List.nodup_cons] at nodup
      exact absurd (List.mem_cons.mpr (.inl (i1.trans i2.symm))) nodup.1

/-- The words read a market through the same numbers as the calculation. -/
theorem contracts_eq (l : Rec.Leg) (m : Rec.Market) (side : l.side = SIDE_LONG ∨ l.side = SIDE_SHORT) :
    contracts l m = if l.side = SIDE_LONG then Proofs.TradeEffects.heldOf (bookOf m).long l.rawBasis
      else Proofs.TradeEffects.heldOf (bookOf m).short l.rawBasis := by
  unfold contracts sideUnits sideContracts Proofs.TradeEffects.heldOf Proofs.TradeSides.worth bookOf
  rcases side with h | h
  · simp only [h, beq_self_eq_true, ite_true, UInt64.le_iff_toNat_le]
  · have ne : SIDE_SHORT ≠ SIDE_LONG := by decide
    simp only [h, beq_eq_false_iff_ne.mpr ne, ne, Bool.false_eq_true, ite_false, UInt64.le_iff_toNat_le]

theorem heldOf_nothing (s : Impl.Settle.Side) : Proofs.TradeEffects.heldOf s 0 = 0 := by
  unfold Proofs.TradeEffects.heldOf Proofs.TradeSides.worth
  split
  · rfl
  · rw [show (0 : UInt64).toNat = 0 from rfl, Nat.zero_mul, Nat.zero_div]

/-- A record that holds the calculation's position reads as that position. -/
theorem position_of_record {l : Rec.Leg} {m : Rec.Market}
    (flat : l.side = SIDE_FLAT ∨ l.side = SIDE_LONG ∨ l.side = SIDE_SHORT) :
    (if l.side = SIDE_LONG then (contracts l m : Int) else if l.side = SIDE_SHORT then -(contracts l m : Int) else 0) =
      Proofs.TradeEffects.position (bookOf m) (positionOf l) := by
  have d : SIDE_FLAT ≠ SIDE_LONG ∧ SIDE_FLAT ≠ SIDE_SHORT ∧ SIDE_SHORT ≠ SIDE_LONG ∧ SIDE_LONG ≠ SIDE_SHORT := by
    decide
  unfold Proofs.TradeEffects.position positionOf
  rcases flat with h | h | h
  · simp only [h, d.1, d.2.1, ite_false, heldOf_nothing]
    rfl
  · simp only [h, d.2.2.2, ite_true, ite_false, heldOf_nothing, contracts_eq l m (.inl h)]
    omega
  · simp only [h, d.2.2.1, ite_true, ite_false, heldOf_nothing, contracts_eq l m (.inr h)]
    omega

/-- The position before the trade. -/
theorem position_before {c : Chain} {pid dex p k : Pubkey} (sane : Sane c pid dex) (is : PortfolioOf c pid dex p) :
    position c p k = Proofs.TradeEffects.position (bookOf (marketAt c k)) (read c p k) := by
  unfold position read
  rcases one_record (k := k) sane is with e | ⟨l, e, mem, -⟩
  · simp only [e, List.map_nil, List.sum_nil, Proofs.TradeEffects.position, heldOf_nothing]
    rfl
  · have flat := ((sane.2.1 p is).2.2.2 l mem).2.2.2.1
    simp only [e, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Int.add_zero]
    exact position_of_record flat

/-- The position after the trade, from what is stored. -/
theorem position_after {c : Chain} {p k : Pubkey} {id : UInt64} {y : Position} {m : Book} {old : Rec.Market}
    (stored : Stored c p k id y) (market : marketAt c k = marketWith old m) (oneSide : y.long = 0 ∨ y.short = 0) :
    position c p k = Proofs.TradeEffects.position m y := by
  have d : SIDE_FLAT ≠ SIDE_LONG ∧ SIDE_FLAT ≠ SIDE_SHORT ∧ SIDE_SHORT ≠ SIDE_LONG ∧ SIDE_LONG ≠ SIDE_SHORT := by
    decide
  have long : (bookOf (marketAt c k)).long.contracts = m.long.contracts ∧
      (bookOf (marketAt c k)).long.units = m.long.units ∧
      (bookOf (marketAt c k)).short.contracts = m.short.contracts ∧
      (bookOf (marketAt c k)).short.units = m.short.units := by
    rw [market]
    exact ⟨rfl, rfl, rfl, rfl⟩
  have same (u v : UInt64) : Proofs.TradeEffects.heldOf (bookOf (marketAt c k)).long u =
      Proofs.TradeEffects.heldOf m.long u ∧ Proofs.TradeEffects.heldOf (bookOf (marketAt c k)).short v =
      Proofs.TradeEffects.heldOf m.short v := by
    unfold Proofs.TradeEffects.heldOf
    rw [long.1, long.2.1, long.2.2.1, long.2.2.2]
    exact ⟨rfl, rfl⟩
  unfold Stored at stored
  unfold position
  split at stored
  · rename_i gone
    simp only [stored, List.map_nil, List.sum_nil, Proofs.TradeEffects.position, gone.1, gone.2.1, heldOf_nothing]
    rfl
  · obtain ⟨l, e, holds⟩ := stored
    have flat : l.side = SIDE_FLAT ∨ l.side = SIDE_LONG ∨ l.side = SIDE_SHORT := by
      rw [holds.side]
      split
      · exact .inr (.inl rfl)
      · split
        · exact .inr (.inr rfl)
        · exact .inl rfl
    have units : (positionOf l).long = y.long ∧ (positionOf l).short = y.short := by
      unfold positionOf
      dsimp only
      rw [holds.side, holds.numbers.1]
      by_cases a : y.long = 0
      · have z : (0 : UInt64) + y.short = y.short := UInt64.zero_add _
        by_cases b : y.short = 0
        · simp only [a, b, ne_eq, not_true_eq_false, ite_false, d.1, d.2.1, and_self]
        · simp only [a, b, ne_eq, not_true_eq_false, not_false_eq_true, ite_false, ite_true, d.2.2.1, z, and_self]
      · have b : y.short = 0 := oneSide.resolve_left a
        simp only [a, b, ne_eq, not_false_eq_true, ite_true, d.2.2.2, ite_false, UInt64.add_zero, and_self]
    simp only [e, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Int.add_zero]
    rw [position_of_record flat]
    unfold Proofs.TradeEffects.position
    rw [units.1, units.2, (same y.long y.short).1, (same y.long y.short).2]

/-- A sane market and the two positions in it. -/
theorem sound {d : Deal} {matcher : List Pubkey} (done : Done d matcher) (sane : Sane d.before d.pid d.dex)
    {f : Fill} (mem : f ∈ d.fills) : Proofs.TradeEffects.Sound (bookOf (f.m d.before))
      (read d.before f.buyer f.market) (read d.before f.seller f.market) := by
  have isM := (done.markets f mem).1
  have who := (done.markets f mem).2
  have both : PortfolioOf d.before d.pid d.dex f.buyer ∧ PortfolioOf d.before d.pid d.dex f.seller ∧
      f.buyer ≠ f.seller := by
    rcases who with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [h1, h2]
    · exact ⟨done.records.1, done.records.2, done.two⟩
    · exact ⟨done.records.2, done.records.1, done.two.symm⟩
  have limits := sane.2.2.1 f.market isM
  obtain ⟨-, -, -, longCut, shortCut, -⟩ := limits
  have one (p : Pubkey) : (read d.before p f.market).long = 0 ∨ (read d.before p f.market).short = 0 := by
    unfold read
    split
    · rename_i l _ _
      unfold positionOf
      dsimp only
      by_cases h : l.side = SIDE_LONG
      · have ne : SIDE_LONG ≠ SIDE_SHORT := by decide
        exact .inr (by simp only [h, ne, ite_false])
      · exact .inl (by simp only [h, ite_false])
    · exact .inl rfl
  refine ⟨⟨longCut, shortCut⟩, ⟨one _, one _⟩, ?_⟩
  have sums := sane.1 [f.buyer, f.seller] (by simpa using both.2.2) (fun q hq => by
    rcases List.mem_cons.mp hq with rfl | hq
    · exact both.1
    · rw [List.mem_singleton.mp hq]
      exact both.2.1) f.market isM
  have held (p : Pubkey) (is : PortfolioOf d.before d.pid d.dex p) :
      (read d.before p f.market).long.toNat =
        (((positions d.before p).filter (·.market = f.market)).map (Positions.units SIDE_LONG)).sum ∧
      (read d.before p f.market).short.toNat =
        (((positions d.before p).filter (·.market = f.market)).map (Positions.units SIDE_SHORT)).sum := by
    have e : (positions d.before p).filter (·.market = f.market) = legsIn d.before p f.market := rfl
    rw [e]
    unfold read
    rcases one_record (k := f.market) sane is with h | ⟨l, h, -, -⟩
    · simp only [h, List.map_nil, List.sum_nil]
      exact ⟨rfl, rfl⟩
    · simp only [h, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero, Positions.units,
        positionOf]
      exact ⟨by split <;> rfl, by split <;> rfl⟩
  have a := held f.buyer both.1
  have b := held f.seller both.2.1
  unfold heldIn at sums
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero] at sums
  have l := sums.1
  have s := sums.2.1
  rw [← a.1, ← b.1] at l
  rw [← a.2, ← b.2] at s
  exact ⟨l, s⟩

end Percolator.Core.Proofs.TradeDone
