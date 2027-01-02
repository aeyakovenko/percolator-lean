import Percolator.Core.Proofs.TakeoverOpened

/-! # The words of a takeover are the numbers of the calculation -/
set_option autoImplicit false

namespace Percolator.Core.Proofs.TakeoverDone

open LeanSVM LeanSVM.Verify LeanSVM.Verify.Query Percolator Percolator.Core
open Percolator.Core.Audit Percolator.Core.Audit.Positions Percolator.Core.Audit.TradeText
open Percolator.Core.Audit.TakeoverText (Hit positionAt lacks)
open Percolator.Core.Impl.TradeFill (Book Position Purse)
open Percolator.Core.Proofs.TradeDone (termsOf bookOf marketWith positionOf read purseOf Stored one_record contracts_eq)
open Percolator.Core.Proofs.TakeoverSteps (Input Output Between Steps)
open Percolator.Core.Proofs.TakeoverPiece (sideAt)

theorem read_is (c : Chain) (p k : Pubkey) : read c p k = positionOf (positionAt c p k) := by
  unfold TradeDone.read positionAt
  cases legsIn c p k <;> rfl

/-- What `Sane` says of the position of `p` in market `k`, whether there is one or not. -/
structure Tidy (l : Rec.Leg) : Prop where
  side : l.side = SIDE_FLAT ∨ l.side = SIDE_LONG ∨ l.side = SIDE_SHORT
  empty : l.side = SIDE_FLAT ↔ l.qty = 0
  written : Settle.Written l.qty l.factor

theorem tidy {c : Chain} {pid dex p : Pubkey} (sane : Sane c pid dex) (is : PortfolioOf c pid dex p) (k : Pubkey) :
    Tidy (positionAt c p k) := by
  unfold positionAt
  rcases one_record (k := k) sane is with e | ⟨l, e, mem, -⟩
  · rw [e]
    exact ⟨.inl rfl, ⟨fun _ => rfl, fun _ => rfl⟩, .inl rfl⟩
  · rw [e]
    have rules := (sane.2.1 p is).2.2.2 l mem
    refine ⟨rules.2.2.2.1, rules.2.2.2.2.1, ?_⟩
    by_cases flat : l.side = SIDE_FLAT
    · exact .inl (rules.2.2.2.2.1.mp flat)
    · exact .inr (rules.2.2.2.2.2.1 flat).1

theorem units_of {l : Rec.Leg} (t : Tidy l) : (positionOf l).long + (positionOf l).short = l.qty := by
  have d : SIDE_FLAT ≠ SIDE_LONG ∧ SIDE_FLAT ≠ SIDE_SHORT ∧ SIDE_SHORT ≠ SIDE_LONG ∧ SIDE_LONG ≠ SIDE_SHORT := by
    decide
  unfold positionOf
  rcases t.side with s | s | s
  · simp only [s, d.1, d.2.1, ite_false, t.empty.mp s]
    rfl
  · simp only [s, d.2.2.2, ite_true, ite_false, UInt64.add_zero]
  · simp only [s, d.2.2.1, ite_true, ite_false, UInt64.zero_add]

/-- The side of a position, as the calculation picks it. -/
theorem side_of {l : Rec.Leg} (t : Tidy l) (some : l.side ≠ SIDE_FLAT) (m : Rec.Market) :
    (sideAt (bookOf m) (positionOf l)).contracts = sideContracts l m ∧
      (sideAt (bookOf m) (positionOf l)).factor = sideFactor l m := by
  have d : SIDE_SHORT ≠ SIDE_LONG := by decide
  have held : l.qty ≠ 0 := fun e => some (t.empty.mpr e)
  unfold sideAt positionOf bookOf sideContracts sideFactor
  rcases t.side with s | s | s
  · exact absurd s some
  · simp [s, held]
  · simp [s, d]

-- Otherwise Lean compares two records by reading their bytes.
attribute [local irreducible] TradeDone.read TradeDone.purseOf positionAt marketAt portfolioAt

/-- The side of the position that is taken over, as the calculation takes it. -/
def sideOfHit (h : Hit) : Impl.Settle.Side := ⟨0, sideContracts h.x h.m, sideFactor h.x h.m⟩

/-- A number of contracts that the page and the program give alike, or both at least all `H` contracts: the program
    stops counting at the largest number that it can write. -/
def Same (H x y : Nat) : Prop := x = y ∨ (H ≤ x ∧ H ≤ y)

theorem Same.of_lt {H x y : Nat} (s : Same H x y) (lt : x < H ∨ y < H) : x = y :=
  s.resolve_right fun b => by omega

theorem Same.max {H a b c d : Nat} (s : Same H a b) (t : Same H c d) : Same H (Nat.max a c) (Nat.max b d) := by
  have e1 : Nat.max a c = Max.max a c := rfl
  have e2 : Nat.max b d = Max.max b d := rfl
  unfold Same at *
  omega

theorem Same.mono {H G x y : Nat} (s : Same H x y) (le : G ≤ H) : Same G x y :=
  s.imp_right fun b => by omega

/-- `contractsFor` of `shareUp` counts the page's contracts, or more than any position has. -/
theorem worth_same {h : Hit} {money d value n : UInt64} {H : Nat} (hm : 0 < h.m.markPrice.toNat)
    (hm' : h.m.markPrice.toNat ≤ 10 ^ 12) (hd : 0 < d.toNat)
    (h1 : (Impl.Settle.shareUp money Percolator.BPS_DEN d).eval = .ok value)
    (h2 : (Impl.Takeover.contractsFor h.m.markPrice value).eval = .ok n) (hH : H ≤ 11 * 10 ^ 12) :
    Same H (h.worth money.toNat d.toNat) n.toNat := by
  have e1 := Settle.shareUp_ok hd h1
  have e2 := Settle.shareUp_ok hm h2
  rw [show Percolator.BPS_DEN.toNat = 10 ^ 4 from rfl] at e1
  rw [show Percolator.POS_SCALE.toNat = 10 ^ 6 from rfl] at e2
  have page : h.worth money.toNat d.toNat = Proofs.Settle.ceilDiv
      (Proofs.Settle.ceilDiv (money.toNat * 10 ^ 4) d.toNat * 10 ^ 6) h.m.markPrice.toNat := by
    unfold Hit.worth
    rw [TradeDone.divUp_eq _ _ hd, TradeDone.divUp_eq _ _ hm]
  rw [page]
  obtain ⟨V, hV⟩ : ∃ V, Proofs.Settle.ceilDiv (money.toNat * 10 ^ 4) d.toNat = V := ⟨_, rfl⟩
  rw [show Impl.ceilDiv (money.toNat * 10 ^ 4) d.toNat = V from hV] at e1
  rw [hV]
  by_cases small : V ≤ 2 ^ 64 - 1
  · rw [Nat.min_eq_right small] at e1
    rw [e1] at e2
    unfold Same
    omega
  have full : value.toNat = 2 ^ 64 - 1 := by omega
  have low := (TakeoverHelps.ceil_bounds (value.toNat * 10 ^ 6) hm).1
  have high := (TakeoverHelps.ceil_bounds (V * 10 ^ 6) hm).1
  have big : ∀ c, value.toNat * 10 ^ 6 ≤ c * h.m.markPrice.toNat → H ≤ c := fun c k => by
    refine Nat.le_of_not_lt fun lt => ?_
    have := Nat.mul_le_mul (show c ≤ 11 * 10 ^ 12 by omega) hm'
    rw [full] at k
    omega
  have a := big _ low
  have b := big _ (Nat.le_trans (Nat.mul_le_mul_right _ (show value.toNat ≤ V by omega)) high)
  exact .inr ⟨b, by omega⟩

/-- The rounding of the page is the program's. -/
theorem rounding_words (h : Hit) :
    (Impl.Takeover.rounding h.m.markPrice (sideOfHit h)).toNat = h.rounding := by
  have whole : Percolator.FACTOR_ONE.toNat = Audit.FACTOR_ONE := by decide
  have one : (sideFactor h.x h.m).toNat = Audit.FACTOR_ONE ↔ (sideOfHit h).factor = Percolator.FACTOR_ONE := by
    have f : (sideOfHit h).factor = sideFactor h.x h.m := by unfold sideOfHit; rfl
    rw [f, ← UInt64.toNat_inj, whole]
  rw [TakeoverHelps.rounding_eq]
  unfold Hit.rounding TakeoverHelps.roundingNat
  by_cases c : (sideOfHit h).factor = Percolator.FACTOR_ONE
  · rw [ite_eq_left (one.mpr c), decide_eq_false (fun k => k c)]
    rfl
  · rw [ite_eq_right (fun k => c (one.mp k)), decide_eq_true c]
    rfl

/-- The program's `enoughFor` counts the page's `toFill`, where the margin rate is above the fee rate. -/
theorem fill_same {h : Hit} {short n : UInt64} {H : Nat} (hm : 0 < h.m.markPrice.toNat)
    (hm' : h.m.markPrice.toNat ≤ 10 ^ 12) (more : h.m.liqFeeBps.toNat < h.m.mmBps.toNat)
    (run : (Impl.Takeover.enoughFor (termsOf h.m) h.m.liqFeeBps (sideOfHit h) short).eval = .ok n)
    (hH : H ≤ 11 * 10 ^ 12) : Same H (h.toFill short.toNat) n.toNat := by
  simp only [Impl.Takeover.enoughFor, Scalar.eval_ok_bind] at run
  obtain ⟨money, h1, value, h2, h3⟩ := run
  have e := (DslArith.checkedAdd_exact h1).2.2
  rw [show (termsOf h.m).mark = h.m.markPrice from rfl] at e h3
  rw [rounding_words] at e
  have gap : (Impl.Settle.excess h.m.mmBps h.m.liqFeeBps).toNat = h.m.mmBps.toNat - h.m.liqFeeBps.toNat :=
    Settle.excess_toNat _ _
  have := worth_same (H := H) hm hm' (by rw [show (termsOf h.m).mmBps = h.m.mmBps from rfl, gap]; omega) h2 h3 hH
  rw [show (termsOf h.m).mmBps = h.m.mmBps from rfl, gap, e] at this
  exact this

/-- The smallest piece of the program is the page's. If it is less than the position, the margin rate is above the fee
    rate. -/
theorem smallest_same {h : Hit} {held smallest : UInt64} (hm : 0 < h.m.markPrice.toNat)
    (hm' : h.m.markPrice.toNat ≤ 10 ^ 12) (heldIs : h.held = held.toNat) (le : held.toNat ≤ 11 * 10 ^ 12)
    (run : (Impl.Takeover.smallestPiece (termsOf h.m) h.m.liqFeeBps (sideOfHit h)).eval = .ok smallest) :
    Same held.toNat h.smallest smallest.toNat ∧
      (smallest.toNat < held.toNat → h.m.liqFeeBps.toNat < h.m.mmBps.toNat) := by
  simp only [Impl.Takeover.smallestPiece, Scalar.eval_ok_bind, Scalar.eval_ok_pure] at run
  obtain ⟨value, h1, priced, h2, helps, h3, run⟩ := run
  unfold Hit.smallest
  rw [show (termsOf h.m).mmBps = h.m.mmBps from rfl] at run h1
  split at run
  · rename_i none_
    rw [ite_eq_left none_, heldIs, ← run, Settle.most_toNat]
    exact ⟨.inr ⟨Nat.le_refl _, by omega⟩, fun k => by omega⟩
  rename_i more
  have more' := more
  rw [UInt64.le_iff_toNat_le] at more'
  have e : smallest.toNat = max 1 (max priced.toNat helps.toNat) := by
    rw [← run, Settle.greatest_toNat, Settle.greatest_toNat]
    rfl
  rw [ite_eq_right more, e]
  refine ⟨?_, fun _ => by omega⟩
  rw [show (termsOf h.m).minMargin = h.m.minMm from rfl] at h1
  rw [show (termsOf h.m).mark = h.m.markPrice from rfl] at h2
  have positive : 0 < h.m.mmBps.toNat := by omega
  have a : Same held.toNat (h.worth h.m.minMm.toNat h.m.mmBps.toNat) priced.toNat :=
    worth_same (money := h.m.minMm) (d := h.m.mmBps) (value := value) (n := priced) hm hm' positive h1 h2 le
  have b := fill_same (h := h) (short := 0) (n := helps) (H := held.toNat) hm hm' (by omega) h3 le
  rw [show (0 : UInt64).toNat = 0 from rfl] at b
  exact (Same.max (.inl rfl) (Same.max a b))

/-- The amounts in words are the ones of the calculation. -/
structure Amounts (h : Hit) (b : Between) : Prop where
  held : h.held = b.held.toNat
  smallest : Same b.held.toNat h.smallest b.smallest.toNat
  needed : h.needed = b.need.toNat
  qty : h.qty = b.qty.toNat
  size : contractsUp h.x h.m = b.size.toNat

/-- What the calculation finds as needed, for a lock that lacks `lacking` under a position with `held`
    contracts. -/
theorem needed_words {h : Hit} {held short smallest need : UInt64} {lacking : Nat}
    (h3 : (Impl.Takeover.needed (termsOf h.m) h.m.liqFeeBps (sideOfHit h) held short smallest).eval = .ok need)
    (same : Same held.toNat h.smallest smallest.toNat)
    (fill : smallest.toNat < held.toNat → ∀ enough,
      (Impl.Takeover.enoughFor (termsOf h.m) h.m.liqFeeBps (sideOfHit h) short).eval = .ok enough →
      Same held.toNat (h.toFill lacking) enough.toNat) :
    need.toNat = (let n := max h.smallest (h.toFill lacking)
      if held.toNat - n ≤ h.smallest then held.toNat else n) := by
  simp only [Impl.Takeover.needed, Scalar.eval_ok_bind, Scalar.eval_ok_pure] at h3
  obtain ⟨enough, h1, h3⟩ := h3
  have g := Settle.greatest_toNat smallest enough
  have x := Settle.excess_toNat held (Impl.Settle.greatest smallest enough)
  have cut : need.toNat = if held.toNat - max smallest.toNat enough.toNat ≤ smallest.toNat then held.toNat
      else max smallest.toNat enough.toNat := by
    rw [← h3]
    by_cases c : Impl.Settle.excess held (Impl.Settle.greatest smallest enough) ≤ smallest
    · rw [ite_eq_left c, ite_eq_left (by rw [UInt64.le_iff_toNat_le] at c; omega)]
    · rw [ite_eq_right c, ite_eq_right (by rw [UInt64.le_iff_toNat_le] at c; omega), g]
  rw [cut]
  dsimp only
  by_cases lt : smallest.toNat < held.toNat
  · rw [same.of_lt (.inr lt)]
    have both := fill lt enough h1
    unfold Same at both
    split <;> split <;> omega
  · have : held.toNat ≤ h.smallest := by
      unfold Same at same
      omega
    rw [ite_eq_left (by omega), ite_eq_left (by omega)]

/-- The words of `Hit` are the numbers that the calculation finds. -/
theorem words_of {h : Hit} {held smallest need : UInt64}
    (written : Settle.Written h.x.qty h.x.factor) (hm : 0 < h.m.markPrice.toNat)
    (hm' : h.m.markPrice.toNat ≤ 10 ^ 12) (locked : h.x.lockedMm ≤ h.x.cachedMm) (le : held.toNat ≤ 11 * 10 ^ 12)
    (h1 : (Impl.Settle.contractsDown (sideOfHit h).factor h.x.qty h.x.factor).eval = .ok held)
    (h2 : (Impl.Takeover.smallestPiece (termsOf h.m) h.m.liqFeeBps (sideOfHit h)).eval = .ok smallest)
    (h3 : (Impl.Takeover.needed (termsOf h.m) h.m.liqFeeBps (sideOfHit h) held (h.x.cachedMm - h.x.lockedMm)
      smallest).eval = .ok need) :
    h.held = held.toNat ∧ Same held.toNat h.smallest smallest.toNat ∧ h.needed = need.toNat := by
  have held_ : h.held = held.toNat := (Settle.contractsDown_ok written h1).symm
  obtain ⟨same, more⟩ := smallest_same hm hm' held_ le h2
  refine ⟨held_, same, ?_⟩
  have short : (h.x.cachedMm - h.x.lockedMm).toNat = lacks h.x :=
    Settle.sub_toNat (UInt64.le_iff_toNat_le.mp locked)
  have n := needed_words (lacking := lacks h.x) h3 same fun lt _ run =>
    short ▸ fill_same hm hm' (more lt) run le
  unfold Hit.needed Hit.enough
  rw [held_]
  exact n.symm

theorem contracts_le_up (l : Rec.Leg) (m : Rec.Market) : contracts l m ≤ contractsUp l m :=
  Takeover.floor_le_ceil _ _

/-- The size that the fee's share divides by is the page's `contractsUp`. -/
theorem size_words {h : Hit} {size : UInt64} (written : Settle.Written h.x.qty h.x.factor)
    (hz : (Impl.Settle.contractsOf (sideOfHit h) h.x.qty h.x.factor).eval = .ok size) :
    contractsUp h.x h.m = size.toNat := by
  rw [Settle.contractsOf_ok written hz]
  rfl

/-- The margin of what a piece leaves, as the page writes it. -/
theorem rest_margin (h : Hit) (bps : UInt64) :
    Settle.marginNat (termsOf h.m).toTerms (sideOfHit h) h.rest.qty (sideOfHit h).factor bps =
      marginNeeded h.rest h.m bps := by
  have f : sideFactor h.rest h.m = sideFactor h.x h.m := rfl
  unfold Settle.marginNat marginNeeded Settle.contractsNat contractsUp
  rw [f]
  by_cases none_ : h.rest.qty = 0
  · rw [ite_eq_left none_, ite_eq_left none_]
  rw [ite_eq_right none_, ite_eq_right none_, Nat.max_comm]
  rfl

/-- What the calculation finds as needed after the piece is what the page says. -/
theorem after_words {h : Hit} {held smallest qty fee mm still : UInt64} (hm : 0 < h.m.markPrice.toNat)
    (hm' : h.m.markPrice.toNat ≤ 10 ^ 12) (bound : held.toNat ≤ 11 * 10 ^ 12)
    (h2 : (Impl.Takeover.smallestPiece (termsOf h.m) h.m.liqFeeBps (sideOfHit h)).eval = .ok smallest)
    (heldIs : h.held = held.toNat) (qtyIs : h.qty = qty.toNat) (le : qty ≤ held) (feeIs : h.fee = fee.toNat)
    (fits : fee ≤ h.x.lockedMm) (mmIs : mm.toNat = marginNeeded h.rest h.m h.m.mmBps)
    (h3 : (Impl.Takeover.needed (termsOf h.m) h.m.liqFeeBps (sideOfHit h) (held - qty)
      (Impl.Settle.excess mm (h.x.lockedMm - fee)) smallest).eval = .ok still) : h.neededAfter = still.toNat := by
  obtain ⟨same, more⟩ := smallest_same hm hm' heldIs bound h2
  have rest := Settle.sub_toNat (UInt64.le_iff_toNat_le.mp le)
  have short : (Impl.Settle.excess mm (h.x.lockedMm - fee)).toNat =
      marginNeeded h.rest h.m h.m.mmBps - (h.x.lockedMm.toNat - h.fee) := by
    rw [Settle.excess_toNat, Settle.sub_toNat (UInt64.le_iff_toNat_le.mp fits), mmIs, feeIs]
  have n := needed_words (lacking := marginNeeded h.rest h.m h.m.mmBps - (h.x.lockedMm.toNat - h.fee)) h3
    (same.mono (by omega)) fun lt _ run =>
      short ▸ fill_same hm hm' (more (by omega)) run (by omega)
  unfold Hit.neededAfter
  dsimp only
  rw [heldIs, qtyIs, ← rest]
  exact n.symm

/-- The side of the calculation is the side of the position that is taken over. -/
theorem input_side {h : Hit} (gains other : UInt64) (t : Tidy h.x) (some : h.x.side ≠ SIDE_FLAT) :
    (inputOf h gains other).side = sideOfHit h := by
  have e : read h.before h.loser h.market = positionOf h.x := read_is _ _ _
  obtain ⟨sc, sf⟩ := side_of t some h.m
  unfold Input.side inputOf sideOfHit
  dsimp only
  rw [e, sc, sf]

theorem side_bound {t : Impl.TradeStep.Terms} {m : Book} (limits : Proofs.TradeReduces.InLimits t m)
    (x : Position) : (sideAt m x).contracts.toNat ≤ 11 * 10 ^ 12 := by
  unfold TakeoverPiece.sideAt
  split
  · exact Nat.le_trans limits.long.1 (by omega)
  · exact Nat.le_trans limits.short.1 (by omega)

/-- The price of a takeover, and that no position has more contracts than the page counts. -/
theorem held_bound {h : Hit} {gains other : UInt64} {o : Output} {b : Between} (op : Opened h gains other o b) :
    0 < h.m.markPrice.toNat ∧ h.m.markPrice.toNat ≤ 10 ^ 12 ∧ b.held.toNat ≤ 11 * 10 ^ 12 := by
  have mark : 0 < h.m.markPrice.toNat := by
    have k := op.fine.mark
    unfold inputOf at k
    exact UInt64.lt_iff_toNat_lt.mp k
  have limits : Proofs.TradeReduces.InLimits (termsOf h.m) (bookOf h.m) := by
    have k := op.fine.limits
    unfold inputOf at k
    exact k
  have fit := op.fine.loser.fit
  have held := op.steps.held.1
  unfold inputOf at fit held
  dsimp only at fit held
  exact ⟨mark, limits.mark, Nat.le_trans (TakeoverPiece.held_le fit held) (side_bound limits _)⟩

theorem amounts {h : Hit} {gains other : UInt64} {o : Output} {b : Between} (op : Opened h gains other o b)
    (t : Tidy h.x) (some : h.x.side ≠ SIDE_FLAT) : Amounts h b := by
  have e : read h.before h.loser h.market = positionOf h.x := read_is _ _ _
  obtain ⟨hm, hm', bound⟩ := held_bound op
  have locked : h.x.lockedMm ≤ h.x.cachedMm := by
    have k := op.fine.loser.lock
    unfold inputOf at k
    dsimp only at k
    rw [e] at k
    exact k
  have s := op.steps
  have side := input_side gains other t some
  have held := s.held.1
  have need := s.need
  have smallest := s.smallest
  have size := s.size
  rw [side] at held need smallest size
  unfold inputOf at held need size
  dsimp only at held need size
  rw [e] at held need size
  rw [units_of t, show (positionOf h.x).factor = h.x.factor from rfl] at held size
  obtain ⟨a, b_, c⟩ := words_of t.written hm hm' locked bound held smallest need
  refine ⟨a, b_, c, ?_, size_words t.written size⟩
  unfold Hit.qty
  rw [c]
  exact op.facts.qty.1.symm

/-- A record afterwards, from what is stored, also if nothing is left of it. -/
structure Now (l : Rec.Leg) (y : Position) : Prop where
  tidy : Tidy l
  side : l.side = if y.long ≠ 0 then SIDE_LONG else if y.short ≠ 0 then SIDE_SHORT else SIDE_FLAT
  numbers : l.qty = y.long + y.short ∧ l.posPnl = y.unpaid ∧ l.cachedMm = y.mm ∧ l.cachedIm = y.im ∧
    l.lockedMm = y.lock
  kept : y.long + y.short ≠ 0 → l.factor = y.factor ∧ l.entryK = y.entryK

theorem now {c : Chain} {p k : Pubkey} {id : UInt64} {y : Position} (stored : Stored c p k id y)
    (one : y.long = 0 ∨ y.short = 0) (written : Settle.Written (y.long + y.short) y.factor) (none_ : y.long + y.short = 0 → y.mm = 0 ∧ y.im = 0 ∧ y.lock = 0) :
    Now (positionAt c p k) y := by
  have d : SIDE_FLAT ≠ SIDE_LONG ∧ SIDE_FLAT ≠ SIDE_SHORT ∧ SIDE_SHORT ≠ SIDE_LONG ∧ SIDE_LONG ≠ SIDE_SHORT := by
    decide
  unfold Stored at stored
  unfold positionAt
  split at stored
  · rename_i gone
    obtain ⟨g1, g2, g3⟩ := gone
    have z : y.long + y.short = 0 := by rw [g1, g2]; rfl
    obtain ⟨m0, i0, l0⟩ := none_ z
    rw [stored]
    refine ⟨⟨.inl rfl, ⟨fun _ => rfl, fun _ => rfl⟩, .inl rfl⟩, ?_, ?_, fun some => absurd z some⟩
    · simp only [g1, g2, ne_eq, not_true_eq_false, ite_false]
      rfl
    · rw [z, g3, m0, i0, l0]
      exact ⟨rfl, rfl, rfl, rfl, rfl⟩
  · obtain ⟨l, e, holds⟩ := stored
    rw [e]
    dsimp only [List.headD_cons]
    have side := holds.side
    obtain ⟨raw, factor, entry, pnl, cmm, cim, lock⟩ := holds.numbers
    have w : Settle.Written l.qty l.factor := by rw [raw, factor]; exact written
    refine ⟨?_, side, ⟨raw, pnl, cmm, cim, lock⟩, fun _ => ⟨factor, entry⟩⟩
    by_cases a : y.long = 0
    · by_cases b : y.short = 0
      · simp only [a, b, ne_eq, not_true_eq_false, ite_false] at side raw
        exact ⟨.inl side, ⟨fun _ => raw, fun _ => side⟩, w⟩
      · simp only [a, b, ne_eq, not_true_eq_false, not_false_eq_true, ite_false, ite_true, UInt64.zero_add] at side raw
        exact ⟨.inr (.inr side), ⟨fun h => absurd (h.symm.trans side) d.2.1, fun h => absurd (raw.symm.trans h) b⟩, w⟩
    · have b := one.resolve_left a
      simp only [a, b, ne_eq, not_false_eq_true, ite_true, UInt64.add_zero] at side raw
      exact ⟨.inr (.inl side), ⟨fun h => absurd (h.symm.trans side) d.1, fun h => absurd (raw.symm.trans h) a⟩, w⟩

end Percolator.Core.Proofs.TakeoverDone
