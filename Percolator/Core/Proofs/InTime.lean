import Percolator.Core.Proofs.RowTables
import Percolator.Core.Proofs.Price
import Percolator.Core.Proofs.PortfolioMoney

/-!
# 4f of the headline page: a position that is settled in time loses in full

One price update moves the index against a side by the side's factor times the step. A position was written at a
factor at least as large, and holds at most the contracts of its side. So in the position's own units one update takes
at most `SLOPE`, and all of the position's millionths together at most `MOST`: the open contracts are worth at most
100 billion dollars and the price moves by at most 15%. A side's factor is at least a thousandth, which bounds the
rounding. No other step moves an index (`Lend.pricesMoveOnlyInAPriceUpdate`). So 1229 updates take less than one
booking can hold.
-/
set_option autoImplicit false

namespace Percolator.Core.Proofs.InTime

open LeanSVM LeanSVM.Verify Percolator Percolator.Core
open Percolator.Core.Audit Percolator.Core.Audit.Never Percolator.Core.Audit.Positions Percolator.Core.Audit.Headline
open Percolator.Core.Proofs.Never

/-- The most that one update takes from one written contract, in index units times `FACTOR_ONE` over the position's
    factor: 15% of the largest price, and the rounding. -/
def SLOPE : Nat := MAX_PRICE.toNat * 1500 + 1000

/-- The same for all that one position holds, scaled by `PARTS`: 15% of 100 billion dollars, and the rounding. -/
def MOST : Nat := Audit.PARTS * (MAX_MKT_NOTIONAL.toNat * POS_SCALE.toNat * 1500 + MAX_OI.toNat * 1000)

/-- By how much an index fell. -/
def fall (a b : UInt64) : Nat := a.toNat - b.toNat

/-- A fall of `d` index units is what `n` updates can take from the position `l`, per written contract and in all. -/
def Within (l : Rec.Leg) (n d : Nat) : Prop := d * Audit.FACTOR_ONE ≤ l.factor.toNat * (n * SLOPE) ∧
  l.qty.toNat * (d * Audit.FACTOR_ONE) ≤ l.factor.toNat * (n * MOST)

theorem within_zero (l : Rec.Leg) (n : Nat) : Within l n 0 := by
  unfold Within
  rw [Nat.zero_mul, Nat.mul_zero]
  exact ⟨Nat.zero_le _, Nat.zero_le _⟩

theorem within_add {l : Rec.Leg} {n m d e f : Nat} (first : Within l n d) (rest : Within l m e) (le : f ≤ d + e) :
    Within l (n + m) f := by
  have scaled : f * Audit.FACTOR_ONE ≤ d * Audit.FACTOR_ONE + e * Audit.FACTOR_ONE := by
    rw [← Nat.add_mul]
    exact Nat.mul_le_mul_right _ le
  constructor
  · rw [Nat.add_mul, Nat.mul_add]
    exact Nat.le_trans scaled (Nat.add_le_add first.1 rest.1)
  · rw [Nat.add_mul, Nat.mul_add]
    refine Nat.le_trans (Nat.mul_le_mul_left _ scaled) ?_
    rw [Nat.mul_add]
    exact Nat.add_le_add first.2 rest.2

/-- What one update takes from a side with factor `side`, given the sizes of the position. -/
theorem within_one {l : Rec.Leg} {side oi price step d : Nat}
    (fell : d * Audit.FACTOR_ONE ≤ side * step + Audit.FACTOR_ONE)
    (kept : Audit.FACTOR_ONE ≤ Audit.Positions.FACTOR_FLOOR * side) (written : side ≤ l.factor.toNat)
    (inside : l.qty.toNat * side ≤ oi * (l.factor.toNat * Audit.PARTS))
    (notional : oi * price ≤ MAX_MKT_NOTIONAL.toNat * POS_SCALE.toNat) (count : oi ≤ MAX_OI.toNat)
    (moved : step ≤ price * 1500) (top : price ≤ MAX_PRICE.toNat) : Within l 1 d := by
  have whole : d * Audit.FACTOR_ONE ≤ side * (step + 1000) := by
    rw [Nat.mul_add, Nat.mul_comm side 1000]
    exact Nat.le_trans fell (Nat.add_le_add_left kept _)
  constructor
  · rw [Nat.one_mul]
    refine Nat.le_trans whole (Nat.mul_le_mul written ?_)
    exact Nat.add_le_add_right (Nat.le_trans moved (Nat.mul_le_mul_right _ top)) _
  · rw [Nat.one_mul]
    have all : oi * (step + 1000) ≤ MAX_MKT_NOTIONAL.toNat * POS_SCALE.toNat * 1500 + MAX_OI.toNat * 1000 := by
      rw [Nat.mul_add]
      refine Nat.add_le_add ?_ (Nat.mul_le_mul_right _ count)
      refine Nat.le_trans (Nat.mul_le_mul_left _ moved) ?_
      rw [← Nat.mul_assoc]
      exact Nat.mul_le_mul_right _ notional
    refine Nat.le_trans (Nat.mul_le_mul_left _ whole) ?_
    rw [← Nat.mul_assoc]
    refine Nat.le_trans (Nat.mul_le_mul_right _ inside) ?_
    rw [Nat.mul_comm oi, Nat.mul_assoc, Nat.mul_assoc]
    unfold MOST
    exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ all)

open Percolator.Core.Audit.Cranks in
/-- The new index of a side, from its factor, index and remainder. -/
theorem exact_fall (d : Price) (wins : Bool) (factor k rem : UInt64) (small : rem.toNat < Audit.FACTOR_ONE)
    (fits : Fits (d.exact wins factor k rem / (Audit.FACTOR_ONE : Int)).toNat) :
    fall k (UInt64.ofNat (d.exact wins factor k rem / (Audit.FACTOR_ONE : Int)).toNat) * Audit.FACTOR_ONE ≤
        factor.toNat * d.step + Audit.FACTOR_ONE ∧
      (factor.toNat = 0 → fall k (UInt64.ofNat (d.exact wins factor k rem / (Audit.FACTOR_ONE : Int)).toNat) = 0) := by
  unfold fall
  rw [UInt64.toNat_ofNat_of_lt' fits]
  have one : Audit.FACTOR_ONE = 1000000000000000000 := rfl
  have least : ((Audit.FACTOR_ONE * k.toNat + rem.toNat : Nat) : Int) - (factor.toNat * d.step : Nat) ≤
      d.exact wins factor k rem := by
    unfold Price.exact
    cases wins
    · simp only [Bool.false_eq_true, ↓reduceIte]
      omega
    · simp only [↓reduceIte, Int.one_mul]
      omega
  have none_ : factor.toNat = 0 →
      d.exact wins factor k rem = ((Audit.FACTOR_ONE * k.toNat + rem.toNat : Nat) : Int) := by
    intro zero
    unfold Price.exact
    rw [zero, Nat.zero_mul, Int.natCast_zero, Int.mul_zero, Int.add_zero]
  generalize d.exact wins factor k rem = x at least none_ ⊢
  generalize factor.toNat * d.step = loss at least ⊢
  rw [one] at small least none_ ⊢
  omega

open Percolator.Core.Audit.Cranks in
/-- One update, for a position that is part of a side. -/
theorem price_fall (d : Price) (ok : d.ok) (limits : Limits d.mkt.before) (l : Rec.Leg) (open_ : ¬ d.empty)
    (written : (sideFactor l d.mkt.before).toNat ≤ l.factor.toNat)
    (inside : l.qty.toNat * (sideFactor l d.mkt.before).toNat ≤
      (sideContracts l d.mkt.before).toNat * (l.factor.toNat * Audit.PARTS)) :
    Within l 1 (fall (index d.mkt.before l.side) (index d.mkt.after l.side)) := by
  have allowed := (price_works d limits).mp ok
  unfold Price.Allowed at allowed
  obtain ⟨-, -, -, -, -, -, active, -, -, -, -, move, -, -, -, -, fitsL, fitsS⟩ := allowed
  obtain ⟨now, -⟩ := price_effect d limits ok
  obtain ⟨-, oiL, oiS, -, -, smallL, smallS, -, -, -, notional, -, -, -, -, -, maxMove, top, -, -, -, -, -, kept, -⟩ :=
    limits
  have ten : K_SCALE.toNat = 10000 := rfl
  -- the side whose index falls is held by somebody, so the price stayed within the budget
  have update : ∀ (wins : Bool) (factor oi k rem : UInt64), factor = sideFactor l d.mkt.before →
      oi = sideContracts l d.mkt.before → rem.toNat < Audit.FACTOR_ONE → oi ≤ MAX_OI → FactorKept factor.toNat →
      oi.toNat ≤ max d.mkt.before.oiLong.toNat d.mkt.before.oiShort.toNat →
      Fits (d.exact wins factor k rem / (Audit.FACTOR_ONE : Int)).toNat →
      Within l 1 (fall k (UInt64.ofNat (d.exact wins factor k rem / (Audit.FACTOR_ONE : Int)).toNat)) := by
    intro wins factor oi k rem isFactor isOi small count floor le fits
    obtain ⟨fell, none_⟩ := exact_fall d wins factor k rem small fits
    rcases floor with zero | floor
    · rw [none_ zero]
      exact within_zero _ _
    rw [← isFactor] at written inside
    rw [← isOi] at inside
    have some : 0 < factor.toNat := Nat.pos_of_ne_zero fun zero => by
      rw [zero, Nat.mul_zero] at floor
      exact absurd floor (by decide)
    obtain ⟨-, near, -⟩ := move.resolve_left open_
    have funding : d.funding ≤ (d.budget - d.diff) * K_SCALE.toNat := by
      unfold Price.funding
      rw [ite_eq_right open_]
      exact Nat.min_le_right _ _
    have pays : d.diff * 10000 + d.funding ≤ d.budget * 10000 := by
      rw [ten] at funding
      omega
    have paid : (d.owed.sign * (d.funding : Int)).natAbs ≤ d.funding := by
      rw [Int.natAbs_mul, Int.natAbs_natCast]
      refine Nat.le_trans (Nat.mul_le_mul_right _ ?_) (Nat.le_of_eq (Nat.one_mul _))
      rcases Int.lt_trichotomy d.owed 0 with h | h | h
      · rw [Int.sign_eq_neg_one_of_neg h]
        decide
      · simp [h]
      · rw [Int.sign_eq_one_of_pos h]
        decide
    have gain : d.step ≤ d.budget * 10000 := by
      refine Nat.le_trans ?_ pays
      unfold Price.step Price.gain Price.diff
      rw [ten]
      omega
    have step : d.step ≤ d.mkt.before.markPrice.toNat * 1500 := by
      have most : d.mkt.before.maxMoveBps.toNat ≤ 1500 := UInt64.le_iff_toNat_le.mp maxMove
      refine Nat.le_trans gain ?_
      unfold Price.budget
      dsimp only
      refine Nat.le_trans (Nat.div_mul_le_self _ _) (Nat.mul_le_mul_left _ ?_)
      split <;> omega
    exact within_one fell floor written inside (Nat.le_trans (Nat.mul_le_mul_right _ le) notional)
      (UInt64.le_iff_toNat_le.mp count) step (UInt64.le_iff_toNat_le.mp top)
  unfold index sideFactor sideContracts at *
  rw [now]
  by_cases long : l.side = SIDE_LONG
  · simp only [long, beq_self_eq_true, ↓reduceIte] at update ⊢
    exact update (decide (0 ≤ d.gain)) _ _ _ _ rfl rfl smallL oiL (kept active).1 (Nat.le_max_left _ _) fitsL
  · simp only [long, beq_iff_eq, ↓reduceIte] at update ⊢
    exact update (decide (d.gain < 0)) _ _ _ _ rfl rfl smallS oiS (kept active).2 (Nat.le_max_right _ _) fitsS

/-- One position is part of what its market counts on that side. -/
theorem part_of_side {c : Chain} {pid dex p : Pubkey} (sane : Sane c pid dex) (is : PortfolioOf c pid dex p)
    {l : Rec.Leg} (mem : l ∈ sided c p) : MarketOf c pid dex l.market ∧ 0 < l.factor.toNat ∧
    (sideFactor l (marketAt c l.market)).toNat ≤ l.factor.toNat ∧
    l.qty.toNat * (sideFactor l (marketAt c l.market)).toNat ≤
      (sideContracts l (marketAt c l.market)).toNat * (l.factor.toNat * Audit.PARTS) ∧
    0 < (if l.side = SIDE_LONG then (marketAt c l.market).holdersLong
      else (marketAt c l.market).holdersShort).toNat := by
  obtain ⟨mem, live⟩ := List.mem_filter.mp mem
  have live : l.side ≠ SIDE_FLAT := of_decide_eq_true live
  obtain ⟨market, -, -, sides, -, written, -⟩ := (sane.2.1 p is).2.2.2 l mem
  have sums := sane.1 [p] (by simp) (by simpa using is) l.market market
  have here : l ∈ (positions c p).filter (·.market = l.market) := List.mem_filter.mpr ⟨mem, by simp⟩
  have one : ∀ side, l.side = side → 1 ≤ heldIn c [p] l.market (holds side) := fun side eq => by
    have inside := Proofs.PortfolioMoney.le_sum (f := holds side) here
    unfold heldIn
    rw [List.map_singleton, List.sum_singleton]
    rwa [show holds side l = 1 from ite_eq_left eq] at inside
  refine ⟨market, UInt64.lt_iff_toNat_lt.mp (written live).1, UInt64.le_iff_toNat_le.mp (written live).2,
    Proofs.PortfolioMoney.inside sane is mem, ?_⟩
  rcases sides with zero | long | short
  · exact absurd zero live
  · rw [ite_eq_left long]
    exact Nat.le_trans (one _ long) sums.1
  · rw [ite_eq_right (by rw [short]; decide)]
    exact Nat.le_trans (one _ short) sums.2.1

/-- One step, for a position that is there before it. -/
theorem step_fall {dep : Deployment} {dex p : Pubkey} {a b : Chain} {e : TxEntry}
    (reached : Reached Percolator.Core.program dep a) (one : EntryStep dep a e b) (is : PortfolioOf a dep.progId dex p)
    {l : Rec.Leg} (mem : l ∈ sided a p) (now : MarketOf b dep.progId dex l.market) :
    Within l (if UpdatesPrice l.market e then 1 else 0)
      (fall (index (marketAt a l.market) l.side) (index (marketAt b l.market) l.side)) := by
  have sane := (reached_sane opsStep reached).2 dex
  obtain ⟨market, -, written, inside, held⟩ := part_of_side sane is mem
  have limits := (sane.2.2.1 _ market).1
  have still : (marketAt b l.market).kLong = (marketAt a l.market).kLong ∧
      (marketAt b l.market).kShort = (marketAt a l.market).kShort →
      fall (index (marketAt a l.market) l.side) (index (marketAt b l.market) l.side) = 0 := by
    intro ⟨long, short⟩
    unfold fall index
    rw [long, short, Nat.sub_self]
  have dexIs : DexOf a dep.progId dex :=
    ((reached_numbered opsStep reached).portfolios dex p is).1
  rcases Lend.pricesMoveOnlyInAPriceUpdate dep dex l.market a b e ⟨reached, dexIs, one⟩ market now with
    same | ⟨metas, sg, data, calls, rfl, byte, -⟩
  · rw [still same.2.2]
    exact within_zero _ _
  have entry : dep.entrypoint = Percolator.Core.program := reached.1
  refine Pays.of_call Percolator.Core.itself (Q := fun x => x = b →
    Within l (if UpdatesPrice l.market (.ours metas sg data calls) then 1 else 0)
      (fall (index (marketAt a l.market) l.side) (index (marketAt x l.market) l.side)))
    entry byte one (fun d ok _ start named _ done => ?_) rfl
  obtain ⟨st, post, ran_, _, _, _, _, _, _, _, _, _, _, ran, _, _⟩ := d.ran_routed Cranks.routes_price ok
  have count := (CheckedDispatch.exactly_ok d.fits ran_ ran).1
  let call : Cranks.Price := { d with enough := Nat.le_of_eq count.symm }
  have fine : call.ok := ok
  obtain ⟨_, -, -, -, -, only⟩ := Cranks.price_written call fine
  have sol : (d.committed.acctOrEmpty l.market).lamports ≠ 0 := by
    rw [done]
    exact ((opsStep dep a b metas sg data calls reached (reached_numbered opsStep reached)
      (reached_sane opsStep reached).2 one).2 dex).2.2.2 _ (.inr (.inl now))
  have after : marketAt d.committed l.market = marketAt d.after l.market := by
    unfold marketAt
    rw [d.after_acct ok (.inl sol)]
  rw [after]
  by_cases here : l.market = call.mkt.key
  · have listed : ∃ m ∈ metas, m.key = l.market := by
      refine ⟨_, ?_, here.symm⟩
      rw [← named]
      exact List.getElem_mem _
    have yes : UpdatesPrice l.market (.ours metas sg data calls) = true := by
      simp only [UpdatesPrice, decide_eq_true_eq]
      exact ⟨byte, listed⟩
    rw [yes, ite_eq_left rfl]
    have before : marketAt a l.market = call.mkt.before := by
      rw [here, ← start]
      rfl
    rw [before] at limits written inside held ⊢
    rw [show marketAt d.after l.market = call.mkt.after from by rw [here]; rfl]
    refine price_fall call fine limits l (fun none => ?_) written inside
    unfold Cranks.Price.empty at none
    obtain ⟨-, -, long, short⟩ := none
    rw [long, short, ite_self] at held
    exact absurd held (Nat.lt_irrefl _)
  · have same : d.after.acctOrEmpty l.market = d.c.acctOrEmpty l.market :=
      call.after_of_onlyChanges fine only fun m => here (List.mem_singleton.mp m)
    have eq : marketAt d.after l.market = marketAt a l.market := by
      unfold marketAt
      rw [same, start]
    rw [eq]
    unfold fall
    rw [Nat.sub_self]
    exact within_zero _ _

/-- After Solana removes empty accounts or time passes, the same history is still one of the program. -/
theorem reached_next {dep : Deployment} {a b : Chain} {es : List TxEntry}
    (reached : Reached Percolator.Core.program dep a) (path : HistoryPath (EntryStep dep) a es b) :
    Reached Percolator.Core.program dep b := by
  obtain ⟨entry, ne, c₀, history, fresh, before⟩ := reached
  exact ⟨entry, ne, c₀, _, fresh, path_append before path⟩

theorem unsettled_same {a b : Chain} {pid dex p : Pubkey} {l : Rec.Leg} (same : b.acctOrEmpty p = a.acctOrEmpty p)
    (is : Unsettled a pid dex p l) : Unsettled b pid dex p l := by
  unfold Unsettled PortfolioOf portfolioAt sided positions at is ⊢
  rwa [same]

/-- Along the whole way: the fall is what that many updates can take. -/
theorem path_fall {dep : Deployment} {dex p : Pubkey} {l : Rec.Leg} {a c : Chain} {es : List TxEntry}
    (path : HistoryPath (fun a e b => EntryStep dep a e b ∧ Unsettled b dep.progId dex p l) a es c)
    (reached : Reached Percolator.Core.program dep a) (is : Unsettled a dep.progId dex p l) :
    Within l (es.filter (UpdatesPrice l.market)).length
      (fall (index (marketAt a l.market) l.side) (index (marketAt c l.market) l.side)) := by
  have market : ∀ {x : Chain}, Reached Percolator.Core.program dep x → Unsettled x dep.progId dex p l →
      MarketOf x dep.progId dex l.market := fun r u => by
    obtain ⟨isP, l', mem, same, -⟩ := u
    exact same ▸ (part_of_side ((reached_sane opsStep r).2 dex) isP mem).1
  induction path with
  | nil =>
    unfold fall
    rw [Nat.sub_self]
    exact within_zero _ _
  | @entry a b c e es one _ ih =>
    have next := reached_next reached (.entry one.1 (.nil _))
    have rest := ih next one.2
    have now := market next one.2
    obtain ⟨isP, l', mem, k, side, size, factor, -⟩ := is
    have first := step_fall reached one.1 isP mem (k ▸ now)
    unfold Within at first
    rw [k, side, size, factor] at first
    have length : (List.filter (UpdatesPrice l.market) (e :: es)).length =
        (if UpdatesPrice l.market e then 1 else 0) + (es.filter (UpdatesPrice l.market)).length := by
      rw [List.filter_cons]
      split
      · rw [List.length_cons, Nat.add_comm]
      · rw [Nat.zero_add]
    rw [length]
    refine within_add first rest ?_
    unfold fall
    omega
  | @reap a c es _ ih =>
    have next := reached_next reached (.reap (.nil _))
    have same : ∀ k, (a.acctOrEmpty k).lamports ≠ 0 →
        (reapZeroLamportAccounts a).acctOrEmpty k = a.acctOrEmpty k := fun k lives => by
      revert lives
      unfold Chain.acctOrEmpty reapZeroLamportAccounts
      cases get : a.accts k with
      | none => simp [get]
      | some acct =>
        intro lives
        have : acct.lamports ≠ 0 := by simpa [get] using lives
        simp [get, this]
    have lives := ((reached_sane opsStep reached).2 dex).2.2.2
    have rest := ih next (unsettled_same (same p (lives p (.inr (.inr is.1)))) is)
    have eq : marketAt (reapZeroLamportAccounts a) l.market = marketAt a l.market := by
      unfold marketAt
      rw [same _ (lives _ (.inr (.inl (market reached is))))]
    rwa [eq] at rest
  | @time a b c es slot accts _ ih =>
    have next := reached_next reached (.time slot accts (.nil _))
    have same : ∀ k, b.acctOrEmpty k = a.acctOrEmpty k := fun k => by
      unfold Chain.acctOrEmpty
      rw [accts]
    have rest := ih next (unsettled_same (same p) is)
    have eq : marketAt b l.market = marketAt a l.market := by
      unfold marketAt
      rw [same]
    rwa [eq] at rest

/-- **4f of the headline page.** -/
theorem settledInTimeLosesInFull : SettledInTimeLosesInFull := by
  intro dep dex p c c' es _ reached is l mem settled path few
  have lost := path_fall path reached ⟨is, l, mem, rfl, rfl, rfl, rfl, rfl⟩
  have positive := (part_of_side ((reached_sane opsStep reached).2 dex) is mem).2.1
  rw [← settled] at lost
  generalize index (marketAt c' l.market) l.side = now at lost ⊢
  have product : -((Impl.Settle.most.toNat * (POS_SCALE.toNat * K_SCALE.toNat * Audit.PARTS) : Nat) : Int) ≤
      (l.qty.toNat : Int) * moved l now := by
    have slope : (es.filter (UpdatesPrice l.market)).length * SLOPE ≤ 1229 * SLOPE := Nat.mul_le_mul_right _ few
    have whole : (es.filter (UpdatesPrice l.market)).length * MOST ≤ 1229 * MOST := Nat.mul_le_mul_right _ few
    have perContract := Nat.le_trans lost.1 (Nat.mul_le_mul_left _ slope)
    have inAll := Nat.le_trans lost.2 (Nat.mul_le_mul_left _ whole)
    unfold moved
    dsimp only
    by_cases down : now.toNat ≤ l.entryK.toNat
    rotate_left 1
    · have up : (0 : Int) ≤ ((now.toNat : Int) - l.entryK.toNat) * Audit.FACTOR_ONE / l.factor.toNat :=
        Int.ediv_nonneg (Int.mul_nonneg (by omega) (Int.natCast_nonneg _)) (Int.natCast_nonneg _)
      generalize ((now.toNat : Int) - l.entryK.toNat) * Audit.FACTOR_ONE / l.factor.toNat = exact at up ⊢
      rw [ite_eq_right (by omega)]
      have nonneg : (0 : Int) ≤ (l.qty.toNat : Int) * min exact (2 ^ 64 - 1) :=
        Int.mul_nonneg (Int.natCast_nonneg _) (by omega)
      omega
    have flip : ((now.toNat : Int) - l.entryK.toNat) * Audit.FACTOR_ONE =
        -((fall l.entryK now * Audit.FACTOR_ONE : Nat) : Int) := by
      unfold fall
      rw [Int.natCast_mul, ← Int.neg_mul, Int.ofNat_sub down, Int.neg_sub]
    rw [flip]
    generalize fall l.entryK now * Audit.FACTOR_ONE = lose at perContract inAll ⊢
    -- the quotient, and what it leaves over
    have split_ := Int.mul_ediv_add_emod (-(lose : Int)) l.factor.toNat
    have over := Int.emod_lt_of_pos (-(lose : Int)) (b := (l.factor.toNat : Int)) (by omega)
    generalize -(lose : Int) / (l.factor.toNat : Int) = exact at split_ ⊢
    generalize -(lose : Int) % (l.factor.toNat : Int) = rest at split_ over
    -- nothing is cut: per written contract the loss fits in 64 bits
    have small : -(1229 * SLOPE : Nat) ≤ exact := by
      refine Int.le_of_lt_add_one (Int.lt_of_mul_lt_mul_left (a := (l.factor.toNat : Int)) ?_ (by omega))
      have bound : (lose : Int) ≤ (l.factor.toNat : Int) * (1229 * SLOPE : Nat) := by
        rw [← Int.natCast_mul]
        exact Int.ofNat_le.mpr perContract
      rw [Int.mul_add, Int.mul_neg, Int.mul_one]
      omega
    have fits : (1229 * SLOPE : Nat) < 2 ^ 64 - 1 := by decide
    rw [ite_eq_right (by omega)]
    have all : (l.qty.toNat : Int) * -exact ≤ (1229 * MOST + l.qty.toNat : Nat) := by
      refine Int.le_of_mul_le_mul_left (a := (l.factor.toNat : Int)) ?_ (by omega)
      have product : (l.qty.toNat : Int) * lose ≤ (l.factor.toNat : Int) * (1229 * MOST : Nat) := by
        rw [← Int.natCast_mul, ← Int.natCast_mul]
        exact Int.ofNat_le.mpr inAll
      have less : (l.qty.toNat : Int) * rest ≤ (l.qty.toNat : Int) * l.factor.toNat :=
        Int.mul_le_mul_of_nonneg_left (Int.le_of_lt over) (Int.natCast_nonneg _)
      have same : (l.factor.toNat : Int) * -exact = lose + rest := by
        rw [Int.mul_neg]
        omega
      rw [Int.mul_left_comm, same, Int.mul_add, Int.natCast_add (1229 * MOST), Int.mul_add,
        Int.mul_comm (l.factor.toNat : Int) l.qty.toNat]
      exact Int.add_le_add product less
    have room : 1229 * MOST + 2 ^ 64 ≤ Impl.Settle.most.toNat * (POS_SCALE.toNat * K_SCALE.toNat * Audit.PARTS) := by
      decide
    have size := l.qty.toNat_lt
    -- the large constants stay closed: `omega` is not to compute them
    generalize 1229 * MOST = lost_ at all room
    generalize Impl.Settle.most.toNat * (POS_SCALE.toNat * K_SCALE.toNat * Audit.PARTS) = can at room ⊢
    rcases (show min exact (2 ^ 64 - 1) = exact ∨ (0 : Int) ≤ min exact (2 ^ 64 - 1) by omega) with same | nonneg
    · rw [same]
      rw [Int.mul_neg] at all
      omega
    · have := Int.mul_nonneg (Int.natCast_nonneg l.qty.toNat) nonneg
      omega
  exact (Int.le_ediv_iff_mul_le (by decide)).mpr (by
    rw [Int.neg_mul, ← Int.natCast_mul]
    exact product)

end Percolator.Core.Proofs.InTime

#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Core.Proofs.InTime.settledInTimeLosesInFull"
