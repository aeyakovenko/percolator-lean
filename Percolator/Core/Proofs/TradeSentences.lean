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

/-! ### The sentences about contracts: 1, 2 and 7 -/

/-- What one fill did to the contracts, in the words of the sentences. -/
structure Contracts (d : Deal) (f : Fill) : Prop where
  moved : ∃ e g : Int, position d.after f.buyer f.market = position d.before f.buyer f.market + f.qty + e ∧
    position d.after f.seller f.market = position d.before f.seller f.market - f.qty + g ∧
    e.natAbs ≤ 1 ∧ g.natAbs ≤ 1 ∧ (f.Uncut d.before → e = 0 ∧ g = 0)
  interest : let m := f.m d.before; let m' := f.m d.after
    m'.oiLong.toNat + f.bothClose d.before = m.oiLong.toNat + f.bothOpen d.before ∧
    m'.oiShort.toNat + f.bothClose d.before = m.oiShort.toNat + f.bothOpen d.before
  reduces : (f.buyerOnlyReduces → position d.after f.buyer f.market ≤ 0) ∧
    (f.sellerOnlyReduces → 0 ≤ position d.after f.seller f.market)

theorem contracts_moved {d : Deal} {matcher : List Pubkey} (done : Done d matcher)
    (sane : Sane d.before d.pid d.dex) {f : Fill} (mem : f ∈ d.fills) : Contracts d f := by
  obtain ⟨m', a', b', ta, tb, lockB, lockS, fd⟩ := filled done mem
  have so := sound done sane mem
  have header := done.header f mem
  have who := (done.markets f mem).2
  have isB : PortfolioOf d.before d.pid d.dex f.buyer ∧ PortfolioOf d.before d.pid d.dex f.seller := by
    rcases who with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [h1, h2]
    · exact done.records
    · exact done.records.symm
  have after := Proofs.TradeEffects.one_side_after fd.run so
  have pb := position_after fd.buyer fd.market after.1
  have ps := position_after fd.seller fd.market after.2
  have eb := position_before (k := f.market) sane isB.1
  have es := position_before (k := f.market) sane isB.2
  have locked (y : Position) (lock : UInt64) :
      Proofs.TradeEffects.position m' { y with lock } = Proofs.TradeEffects.position m' y := rfl
  rw [locked] at pb ps
  have qty : (UInt64.ofNat f.qty).toNat = f.qty := by
    rw [UInt64.toNat_ofNat']
    exact Nat.mod_eq_of_lt header.sizes.1
  obtain ⟨closes, opens, -, isCloses, isOpens, longs, shorts, e, g, m1, m2, e1, e2, g1, g2, uncut⟩ :=
    Proofs.TradeEffects.moves fd.run so
  dsimp only at isCloses isOpens m1 m2 uncut
  rw [qty] at isCloses isOpens m1 m2
  have buyerShort : (-position d.before f.buyer f.market).toNat =
      Proofs.TradeEffects.heldOf (bookOf (f.m d.before)).short (read d.before f.buyer f.market).short := by
    have m : marketAt d.before f.market = f.m d.before := rfl
    rw [eb, m]
    unfold Proofs.TradeEffects.position
    rcases so.oneSide.1 with z | z <;> rw [z, heldOf_nothing] <;> omega
  have sellerLong : (position d.before f.seller f.market).toNat =
      Proofs.TradeEffects.heldOf (bookOf (f.m d.before)).long (read d.before f.seller f.market).long := by
    have m : marketAt d.before f.market = f.m d.before := rfl
    rw [es, m]
    unfold Proofs.TradeEffects.position
    rcases so.oneSide.2 with z | z <;> rw [z, heldOf_nothing] <;> omega
  have bc : f.bothClose d.before = closes := by
    unfold Fill.bothClose
    rw [buyerShort, sellerLong, isCloses]
  have bo : f.bothOpen d.before = opens := by
    unfold Fill.bothOpen Fill.handedOver
    rw [bc, buyerShort, sellerLong, isOpens]
  refine ⟨⟨e, g, ?_, ?_, by omega, by omega, fun u => uncut ?_⟩, ?_, ?_, ?_⟩
  · rw [pb, eb]
    exact m1
  · rw [ps, es]
    exact m2
  · exact u
  · dsimp only
    have now : f.m d.after = marketWith (f.m d.before) m' := fd.market
    rw [now, bc, bo]
    exact ⟨longs, shorts⟩
  · intro only
    have short := header.reduces.1 only
    have only' := (Proofs.TradeEffects.only_reduce fd.run so).1 (by
      rw [qty, ← buyerShort]
      omega)
    rw [pb]
    unfold Proofs.TradeEffects.position
    rw [only', heldOf_nothing]
    omega
  · intro only
    have long := header.reduces.2 only
    have only' := (Proofs.TradeEffects.only_reduce fd.run so).2 (by
      rw [qty, ← sellerLong]
      omega)
    rw [ps]
    unfold Proofs.TradeEffects.position
    rw [only', heldOf_nothing]
    omega

/-! ### Sentence 1, whole -/

theorem divUp_eq (a b : Nat) (hb : 0 < b) : divUp a b = Proofs.Settle.ceilDiv a b := by
  unfold divUp Proofs.Settle.ceilDiv
  split
  · rename_i h
    rcases h with h | h
    · subst h
      rw [Nat.zero_add, Nat.div_eq_of_lt (by omega)]
    · omega
  · rfl

/-- 1. Only what order and market allow. -/
theorem onlyWhatFits {d : Deal} {matcher : List Pubkey} (done : Done d matcher) (sane : Sane d.before d.pid d.dex) :
    ∀ f ∈ d.fills, f.Fits d.before ∧ (f.buyerOnlyReduces → position d.after f.buyer f.market ≤ 0) ∧
      (f.sellerOnlyReduces → 0 ≤ position d.after f.seller f.market) := by
  intro f mem
  obtain ⟨⟨e, g, -⟩, interest, reduces⟩ := contracts_moved done sane mem
  refine ⟨?_, reduces⟩
  obtain ⟨m', a', b', ta, tb, lockB, lockS, fd⟩ := filled done mem
  have header := done.header f mem
  have qty : (UInt64.ofNat f.qty).toNat = f.qty := by
    rw [UInt64.toNat_ofNat']
    exact Nat.mod_eq_of_lt header.sizes.1
  have maxPrice : MAX_PRICE.toNat < 2 ^ 64 := MAX_PRICE.toNat_lt
  have price : (UInt64.ofNat f.price).toNat = f.price := by
    rw [UInt64.toNat_ofNat']
    exact Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt header.sizes.2 maxPrice)
  obtain ⟨short, long, hs, hl, pos, -, near, active, limits⟩ := Proofs.TradeEffects.fill_fits fd.run
  dsimp only at near active limits pos
  have so := sound done sane mem
  have isB : PortfolioOf d.before d.pid d.dex f.buyer ∧ PortfolioOf d.before d.pid d.dex f.seller := by
    rcases (done.markets f mem).2 with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [h1, h2]
    · exact done.records
    · exact done.records.symm
  have market : marketAt d.before f.market = f.m d.before := rfl
  have buyerShort : (-position d.before f.buyer f.market).toNat = short.toNat := by
    rw [position_before sane isB.1, market, hs]
    unfold Proofs.TradeEffects.position
    rcases so.oneSide.1 with z | z <;> rw [z, heldOf_nothing] <;> omega
  have sellerLong : (position d.before f.seller f.market).toNat = long.toNat := by
    rw [position_before sane isB.2, market, hl]
    unfold Proofs.TradeEffects.position
    rcases so.oneSide.2 with z | z <;> rw [z, heldOf_nothing] <;> omega
  have closes : (Impl.TradeMoney.split (UInt64.ofNat f.qty) short long).closes.toNat = f.bothClose d.before := by
    unfold Fill.bothClose
    rw [(Proofs.TradeMoney.split_ok _ short long).1, qty, buyerShort, sellerLong]
  have all : (Impl.TradeMoney.split (UInt64.ofNat f.qty) short long).closes = UInt64.ofNat f.qty ↔
      f.bothClose d.before = f.qty := by
    rw [← UInt64.toNat_inj, closes, qty]
  have sum := (Proofs.TradeMoney.split_ok (UInt64.ofNat f.qty) short long).2.2
  have over := (Proofs.TradeMoney.split_ok (UInt64.ofNat f.qty) short long).2.1
  have opens : (Impl.TradeMoney.split (UInt64.ofNat f.qty) short long).opens.toNat = f.bothOpen d.before := by
    unfold Fill.bothOpen Fill.handedOver
    rw [← closes, buyerShort, sellerLong]
    omega
  have noOpens : (Impl.TradeMoney.split (UInt64.ofNat f.qty) short long).opens = 0 ↔ f.bothOpen d.before = 0 := by
    rw [← UInt64.toNat_inj, opens]
    rfl
  have active_ : 0 < f.bothOpen d.before → (f.m d.before).status = STATUS_ACTIVE := fun more => by
    have a : (termsOf (f.m d.before)).active = true := active.resolve_left fun z => by
      rw [noOpens] at z
      omega
    exact beq_iff_eq.mp a
  have mark : (termsOf (f.m d.before)).mark = (f.m d.before).markPrice := rfl
  have chosen : (pick (UInt64.ofNat f.price) (UInt64.ofNat f.price) (termsOf (f.m d.before)).mark).toNat =
      if f.price = 0 then f.mark d.before else f.price := by
    unfold pick
    by_cases z : f.price = 0
    · have : UInt64.ofNat f.price = 0 := by rw [z]; rfl
      rw [this, ite_eq_left z]
      rfl
    · have : UInt64.ofNat f.price ≠ 0 := fun h => z (by rw [← price, h]; rfl)
      rw [ite_eq_right z, show (UInt64.ofNat f.price != 0) = true by simpa using this, ite_eq_left rfl, price]
  unfold Fill.Fits
  refine ⟨?_, header.sizes.2, header.market.1, header.market.2, header.reduces.1, header.reduces.2, active_,
    header.young, fun priced more => ?_, fun more oi mem_ => ?_⟩
  · rw [UInt64.lt_iff_toNat_lt, qty] at pos
    exact pos
  · have h := near.resolve_left fun z => by
      rw [all] at z
      omega
    rw [chosen, ite_eq_right priced] at h
    have limits := sane.2.2.1 f.market (done.markets f mem).1
    obtain ⟨-, -, -, -, -, -, -, -, bands, -⟩ := limits
    have width : ((termsOf (f.m d.before)).imBps - (termsOf (f.m d.before)).mmBps).toNat =
        (f.m d.before).imBps.toNat - (f.m d.before).mmBps.toNat :=
      Settle.sub_toNat (UInt64.le_iff_toNat_le.mp bands)
    rw [width] at h
    exact h
  · have some : (Impl.TradeMoney.split (UInt64.ofNat f.qty) short long).opens ≠ 0 := fun z => by
      rw [noOpens] at z
      omega
    obtain ⟨l1, l2, l3, l4, value⟩ := limits.resolve_left some
    have now : f.m d.after = marketWith (f.m d.before) m' := fd.market
    dsimp only at interest
    rw [now] at interest
    have longs : m'.long.contracts.toNat + f.bothClose d.before = (f.m d.before).oiLong.toNat + f.bothOpen d.before :=
      interest.1
    have shorts : m'.short.contracts.toNat + f.bothClose d.before =
        (f.m d.before).oiShort.toNat + f.bothOpen d.before := interest.2
    have most : (f.m d.before).maxOi = (termsOf (f.m d.before)).maxContracts := rfl
    rw [UInt64.le_iff_toNat_le, ← most] at l1 l2
    rw [UInt64.le_iff_toNat_le] at l3 l4
    have scale : 0 < POS_SCALE.toNat := by decide
    have priced : f.mark d.before = (termsOf (f.m d.before)).mark.toNat := rfl
    have bound (n : Nat) (h : n ≤ max m'.long.contracts.toNat m'.short.contracts.toNat) :
        divUp (n * f.mark d.before) POS_SCALE.toNat ≤ MAX_MKT_NOTIONAL.toNat := by
      rw [divUp_eq _ _ scale, priced]
      refine Nat.le_trans ?_ value
      unfold Proofs.Settle.ceilDiv
      exact Nat.div_le_div_right (Nat.sub_le_sub_right (Nat.add_le_add_right (Nat.mul_le_mul_right _ h) _) _)
    rcases List.mem_cons.mp mem_ with rfl | mem_
    · have e : (f.m d.before).oiLong.toNat + f.bothOpen d.before - f.bothClose d.before =
          m'.long.contracts.toNat := by omega
      dsimp only
      rw [e]
      exact ⟨l1, l3, bound _ (Nat.le_max_left ..)⟩
    · rw [List.mem_singleton.mp mem_]
      have e : (f.m d.before).oiShort.toNat + f.bothOpen d.before - f.bothClose d.before =
          m'.short.contracts.toNat := by omega
      dsimp only
      rw [e]
      exact ⟨l2, l4, bound _ (Nat.le_max_right ..)⟩

end Percolator.Core.Proofs.TradeDone
