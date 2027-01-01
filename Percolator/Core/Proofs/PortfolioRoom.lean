import Percolator.Core.Proofs.PortfolioWritten
import Percolator.Core.Proofs.PortfolioAmounts
import Percolator.Core.Proofs.PortfolioClose

/-!
# Every step of the refresh and of mode 0 has room

A checked step is refused if a number does not fit. `Room` lists the few limits of one position and its market under
which no step is refused. Every account of the program is within them.
-/
set_option autoImplicit false
namespace Percolator.Core.Proofs.PortfolioRoom

open LeanSVM.Verify LeanSVM.Verify.Query LeanSVM.Verify.DslArith LeanSVM.Verify.DslArithU128 Percolator
open Percolator.Core.Impl.Settle Percolator.Core.Impl.Portfolio Percolator.Core.Proofs.Settle
open Percolator.Core.Proofs.Portfolio Percolator.Core.Impl.PortfolioWalk
open Percolator.Core.Proofs.PortfolioWritten (lastClose spent_rest whole settle_whole)
open LeanSVM.Verify.PassedWalk (State)

/-- The limits of one position and its market. -/
structure Room (q : Position) : Prop where
  owed : q.trader.unpaid.toNat ≤ q.pool.owed.toNat
  /-- All the money that the position and its market record. -/
  money : q.trader.cash.toNat + q.pool.cash.toNat + q.pool.crossMarginBuffer.toNat + q.rest.bankruptcyBuffer.toNat < 2 ^
      64
  lend : q.terms.lendBps.toNat ≤ 10000
  written : Written q.trader.qty q.trader.factor
  /-- The side's factor has only fallen since the position was written. -/
  sound : q.trader.qty = 0 ∨ q.side.factor.toNat ≤ q.trader.factor.toNat
  /-- The exact size is within the side. -/
  inside : q.trader.qty.toNat * q.side.factor.toNat ≤ q.side.contracts.toNat * (q.trader.factor.toNat * PARTS.toNat)
  few : q.side.contracts.toNat ≤ 10 ^ 13
  value : q.side.contracts.toNat * q.terms.mark.toNat ≤ 10 ^ 23
  mmBps : q.terms.mmBps.toNat ≤ 10000
  imBps : q.terms.imBps.toNat ≤ 10000
  floor : q.terms.minMargin.toNat ≤ 10 ^ 17

/-! ### Settling -/

theorem shareDown_fits {a b d : UInt64} : ∃ v, (shareDown a b d).eval = .ok v := by
  unfold shareDown
  rw [Scalar.eval_ite]
  split
  · exact ⟨_, rfl⟩
  · next h =>
    rw [decide_eq_true_eq, UInt64.le_iff_toNat_le, mulHi64_toNat] at h
    have hd : 0 < d.toNat := by omega
    refine ⟨_, (mulDivFloor_eval_ok_iff ..).mpr ⟨hd, ?_, rfl, UInt64.toNat_ofNat_of_lt' ?_⟩⟩ <;>
    · refine (Nat.div_lt_iff_lt_mul hd).mpr ?_
      have := (Nat.div_lt_iff_lt_mul (by decide : 0 < 2 ^ 64)).mp (Nat.lt_of_not_le h)
      exact Nat.mul_comm d.toNat _ ▸ this

theorem shareUp_fits {a b d : UInt64} : ∃ v, (shareUp a b d).eval = .ok v := by
  obtain ⟨q, h⟩ := shareDown_fits (a := a) (b := b) (d := d)
  simp only [shareUp, Scalar.eval_ok_bind, Scalar.eval_ok_pure]
  exact ⟨_, q, h, rfl⟩

theorem collect_fits {p : Pool} {money : UInt64}
    (h : p.cash.toNat + p.crossMarginBuffer.toNat + money.toNat < 2 ^ 64) : ∃ p', (collect p money).eval = .ok p' := by
  have m := least_toNat money p.lent
  have s := sub_toNat (a := money) (b := least money p.lent) (by omega)
  simp only [collect, Scalar.eval_ok_bind, Scalar.eval_ok_pure]
  exact ⟨_, _, add_ok (by omega), _, add_ok (by omega), rfl⟩

theorem sub_ok {x y : UInt64} (h : y.toNat ≤ x.toNat) : (checkedSub x y).eval = .ok (x - y) :=
  (checkedSub_eval_ok_iff ..).mpr ⟨h, rfl, sub_toNat h⟩

theorem settle_fits {k : UInt64} {p : Pool} {x : Trader} (owed : x.unpaid.toNat ≤ p.owed.toNat)
    (money : x.cash.toNat + p.cash.toNat + p.crossMarginBuffer.toNat < 2 ^ 64) : ∃ r, (settle k p x).eval = .ok r := by
  obtain ⟨up, h5⟩ := shareDown_fits (a := excess k x.entryK) (b := FACTOR_ONE) (d := x.factor)
  obtain ⟨down, h6⟩ := shareUp_fits (a := excess x.entryK k) (b := FACTOR_ONE) (d := x.factor)
  obtain ⟨won, h1⟩ := shareDown_fits (a := x.qty) (b := up) (d := POS_SCALE * K_SCALE * PARTS)
  obtain ⟨loses, h2⟩ := shareUp_fits (a := x.qty) (b := down) (d := POS_SCALE * K_SCALE * PARTS)
  obtain ⟨lost, isLost⟩ : ∃ v, v = if down = most then (if x.qty = 0 then 0 else most) else loses := ⟨_, rfl⟩
  simp only [settle, Scalar.eval_ok_bind, Scalar.eval_ok_pure]
  suffices rest : ∃ owed, (checkedSub (p.owed + least won (most - greatest p.owed x.unpaid))
      (least lost (x.unpaid + least won (most - greatest p.owed x.unpaid)))).eval = .ok owed ∧ ∃ p',
      (collect { p with owed } (least (lost - least lost (x.unpaid + least won (most - greatest p.owed x.unpaid)))
        x.cash)).eval = .ok p' by
    obtain ⟨owed, h3, p', h4⟩ := rest
    rw [isLost] at h3 h4
    exact ⟨_, up, h5, down, h6, won, h1, loses, h2, owed, h3, p', h4, rfl⟩
  have g := greatest_toNat p.owed x.unpaid
  have b1 := p.owed.toNat_lt
  have b2 := x.unpaid.toNat_lt
  have t := most_toNat
  have s := sub_toNat (a := most) (b := greatest p.owed x.unpaid) (by omega)
  -- the booked gain, what it pays of the loss, and what the locked money pays
  obtain ⟨got, isGot⟩ : ∃ got, got = least won (most - greatest p.owed x.unpaid) := ⟨_, rfl⟩
  have w := least_toNat won (most - greatest p.owed x.unpaid)
  rw [← isGot] at w ⊢
  have a1 := add_toNat (a := p.owed) (b := got) (by omega)
  have a2 := add_toNat (a := x.unpaid) (b := got) (by omega)
  obtain ⟨fromGains, isGains⟩ : ∃ v, v = least lost (x.unpaid + got) := ⟨_, rfl⟩
  have f := least_toNat lost (x.unpaid + got)
  rw [← isGains] at f ⊢
  obtain ⟨fromCash, isCash⟩ : ∃ v, v = least (lost - fromGains) x.cash := ⟨_, rfl⟩
  have c := least_toNat (lost - fromGains) x.cash
  rw [← isCash] at c ⊢
  obtain ⟨p', h4⟩ := collect_fits (p := { p with owed := p.owed + got - fromGains }) (money := fromCash) (by
    dsimp only
    omega)
  exact ⟨_, sub_ok (by omega), p', h4⟩

/-! ### Margins -/

/-- No margin is larger than this. -/
abbrev marginMost : Nat := 10 ^ 17 + 10 ^ 8

theorem ceil_le {a b d : Nat} (hd : 0 < d) (h : a ≤ b * d) : ceilDiv a d ≤ b := by
  simp only [Proofs.Settle.ceilDiv_eq]
  refine Nat.lt_succ_iff.mp ((Nat.div_lt_iff_lt_mul hd).mpr ?_)
  rw [Nat.succ_mul]
  omega

theorem ceil_fits {a b d : UInt64} {n : Nat} (hd : 0 < d.toNat) (h : a.toNat * b.toNat ≤ n * d.toNat)
    (small : n < 2 ^ 64) : ∃ v, (mulDivCeil a b d).eval = .ok v ∧ v.toNat ≤ n := by
  have le := ceil_le hd h
  simp only [Proofs.Settle.ceilDiv_eq] at le
  have lt := Nat.lt_of_le_of_lt le small
  exact ⟨_, (mulDivCeil_eval_ok_iff ..).mpr ⟨hd, lt, rfl, UInt64.toNat_ofNat_of_lt' lt⟩,
    (UInt64.toNat_ofNat_of_lt' lt).symm ▸ le⟩

theorem contracts_fits {s : Side} {qty factor : UInt64} (written : Written qty factor)
    (sound : qty = 0 ∨ s.factor.toNat ≤ factor.toNat)
    (inside : qty.toNat * s.factor.toNat ≤ s.contracts.toNat * (factor.toNat * PARTS.toNat)) :
    ∃ n, (contractsOf s qty factor).eval = .ok n ∧ n.toNat ≤ s.contracts.toNat := by
  unfold contractsOf
  rw [Scalar.eval_ite]
  split
  · exact ⟨0, rfl, Nat.zero_le _⟩
  next h =>
  rw [decide_eq_true_eq] at h
  have pos : 0 < factor.toNat := written.resolve_left h
  have le : s.factor.toNat ≤ factor.toNat := sound.resolve_left h
  have million : 0 < PARTS.toNat := by decide
  have whole : qty.toNat * s.factor.toNat ≤ s.contracts.toNat * PARTS.toNat * factor.toNat := by
    rw [Nat.mul_assoc, Nat.mul_comm PARTS.toNat]
    exact inside
  have parts : ∃ v, (Scalar.ite (s.factor = factor) (Scalar.pure qty) (mulDivCeil qty s.factor factor)).eval =
      .ok v ∧ v.toNat ≤ s.contracts.toNat * PARTS.toNat := by
    rw [Scalar.eval_ite]
    split
    · next e =>
      rw [decide_eq_true_eq] at e
      rw [e] at whole
      exact ⟨qty, rfl, Nat.le_of_mul_le_mul_right whole pos⟩
    · have c := ceil_le pos whole
      have small : ceilDiv (qty.toNat * s.factor.toNat) factor.toNat ≤ qty.toNat :=
        ceil_le pos (Nat.mul_le_mul_left _ le)
      simp only [Proofs.Settle.ceilDiv_eq] at c small
      have lt := Nat.lt_of_le_of_lt small qty.toNat_lt
      exact ⟨_, (mulDivCeil_eval_ok_iff ..).mpr ⟨pos, lt, rfl, UInt64.toNat_ofNat_of_lt' lt⟩,
        (UInt64.toNat_ofNat_of_lt' lt).symm ▸ c⟩
  obtain ⟨v, h1, b1⟩ := parts
  have one : (1 : UInt64).toNat = 1 := rfl
  obtain ⟨n, h2, b2⟩ := ceil_fits (a := v) (b := 1) (d := PARTS) (n := s.contracts.toNat) million
    (by rw [one, Nat.mul_one]; exact b1) s.contracts.toNat_lt
  exact ⟨n, by simp only [Scalar.eval_ok_bind]; exact ⟨v, h1, h2⟩, b2⟩

theorem margin_fits {t : Terms} {qty n bps : UInt64} (value : n.toNat * t.mark.toNat ≤ 10 ^ 23)
    (rate : bps.toNat ≤ 10000) (min : t.minMargin.toNat ≤ 10 ^ 17) :
    ∃ v, (marginFor t qty n bps).eval = .ok v ∧ v.toNat ≤ marginMost := by
  obtain ⟨v, h1, b1⟩ := ceil_fits (a := n) (b := t.mark) (d := POS_SCALE) (n := 10 ^ 17) (by decide)
    (Nat.le_trans value (by decide)) (by decide)
  obtain ⟨share, h2, b2⟩ := ceil_fits (a := v) (b := bps) (d := BPS_DENOM) (n := 10 ^ 17) (by decide)
    (Nat.mul_le_mul b1 rate) (by decide)
  have share_ : (shareOfValue t.mark n bps).eval = .ok share := by
    simp only [shareOfValue, Scalar.eval_ok_bind]
    exact ⟨v, h1, h2⟩
  simp only [marginFor, Scalar.eval_ok_bind, Scalar.eval_ok_pure]
  refine ⟨_, ⟨share, share_, rfl⟩, ?_⟩
  split
  · exact Nat.zero_le _
  · rw [greatest_toNat]
    unfold marginMost
    omega

theorem margins_fit {q : Position} (room : Room q) {x : Trader}
    (size : x.qty = q.trader.qty ∧ x.factor = q.trader.factor) :
    ∃ x', (setMargins q.terms q.side x).eval = .ok x' := by
  obtain ⟨n, h1, le⟩ := contracts_fits (s := q.side) room.written room.sound room.inside
  rw [← size.1, ← size.2] at h1
  have value : n.toNat * q.terms.mark.toNat ≤ 10 ^ 23 := Nat.le_trans (Nat.mul_le_mul_right _ le) room.value
  obtain ⟨mm, h2, -⟩ := margin_fits (qty := x.qty) value room.mmBps room.floor
  obtain ⟨im, h3, -⟩ := margin_fits (qty := x.qty) value room.imBps room.floor
  simp only [setMargins, Scalar.eval_ok_bind, Scalar.eval_ok_pure]
  exact ⟨_, n, h1, mm, h2, im, h3, rfl⟩

/-- Both margins that the market asks for are small. -/
theorem margins_small {q : Position} (room : Room q) : needOf q ≤ marginMost ∧ openOf q ≤ marginMost := by
  obtain ⟨n, h1, le⟩ := contracts_fits (s := q.side) room.written room.sound room.inside
  have value : n.toNat * q.terms.mark.toNat ≤ 10 ^ 23 := Nat.le_trans (Nat.mul_le_mul_right _ le) room.value
  obtain ⟨mm, h2, b2⟩ := margin_fits (qty := q.trader.qty) value room.mmBps room.floor
  obtain ⟨im, h3, b3⟩ := margin_fits (qty := q.trader.qty) value room.imBps room.floor
  rw [marginFor_ok (contractsOf_ok room.written h1) h2] at b2
  rw [marginFor_ok (contractsOf_ok room.written h1) h3] at b3
  exact ⟨b2, b3⟩

/-! ### Paying gains -/

theorem payGains_fits {inPart : Bool} {t : Terms} {p : Pool} {x : Trader} (owed : x.unpaid.toNat ≤ p.owed.toNat)
    (lend : t.lendBps.toNat ≤ 10000) (money : x.cash.toNat + p.cash.toNat + p.crossMarginBuffer.toNat < 2 ^ 64) :
    ∃ r, (payGains inPart t p x).eval = .ok r := by
  have b := p.crossMarginBuffer.toNat_lt
  have m := sub_toNat (a := most) (b := p.crossMarginBuffer) (by rw [most_toNat]; omega)
  rw [most_toNat] at m
  have l := least_toNat p.lent (most - p.crossMarginBuffer)
  have a := add_toNat (a := p.crossMarginBuffer) (b := least p.lent (most - p.crossMarginBuffer)) (by omega)
  simp only [payGains, Impl.Settle.poolFunds, Scalar.eval_ok_bind, Scalar.eval_ok_pure]
  generalize excess (p.crossMarginBuffer + least p.lent (most - p.crossMarginBuffer)) t.newMoney = all at *
  have small : all.toNat * t.lendBps.toNat / 10000 < 2 ^ 64 := by
    refine Nat.lt_of_le_of_lt (Nat.div_le_of_le_mul ?_) all.toNat_lt
    rw [Nat.mul_comm]
    exact Nat.mul_le_mul_right _ lend
  have h1 := (bpsFloor_eval_ok_iff all t.lendBps _).mpr ⟨small, rfl, UInt64.toNat_ofNat_of_lt' small⟩
  generalize UInt64.ofNat (all.toNat * t.lendBps.toNat / 10000) = limit at h1
  have i := least_toNat p.crossMarginBuffer (excess limit p.lent)
  have f := add_toNat (a := p.cash) (b := least p.crossMarginBuffer (excess limit p.lent)) (by omega)
  have h2 := add_ok (x := p.cash) (y := least p.crossMarginBuffer (excess limit p.lent)) (by omega)
  generalize p.cash + least p.crossMarginBuffer (excess limit p.lent) = funds at f h2
  have paid : (payable inPart t.active p funds x.unpaid).toNat ≤ min p.owed.toNat funds.toNat := by
    have cashLe : p.cash.toNat ≤ funds.toNat := by omega
    rw [payable_toNat]
    split
    · omega
    split
    · rename_i no c
      have : ¬ p.owed.toNat ≤ funds.toNat := fun h => no ⟨c.1, h⟩
      omega
    · omega
  have rest (paid : UInt64) (le : paid.toNat ≤ min p.owed.toNat funds.toNat) :
      (checkedSub p.crossMarginBuffer (paid - least paid p.cash)).eval =
          .ok (p.crossMarginBuffer - (paid - least paid p.cash)) ∧
      (checkedSub p.owed paid).eval = .ok (p.owed - paid) ∧ (checkedAdd x.cash paid).eval = .ok (x.cash + paid) := by
    have c := least_toNat paid p.cash
    have s := sub_toNat (a := paid) (b := least paid p.cash) (by omega)
    exact ⟨sub_ok (by omega), sub_ok (by omega), add_ok (by omega)⟩
  obtain ⟨h3, h4, h5⟩ := rest _ paid
  exact ⟨_, _, ⟨_, h1, h2⟩, _, h3, _, h4, _, h5, rfl⟩

/-! ### One position -/

theorem settleOne_fits {w : Purse} {q : Position} (room : Room q) (free : w.free.toNat + freedOf q < 2 ^ 64) :
    ∃ r, (settleOne w q).eval = .ok r := by
  have money := room.money
  obtain ⟨⟨p1, x1, debt⟩, h1⟩ := settle_fits (k := q.side.k) room.owed (by omega)
  obtain ⟨unpaid, cash, -, flows, owed, size, -⟩ := settle_exact room.written h1
  obtain ⟨x2, h2⟩ := margins_fit room size
  obtain ⟨x2Is, -, -⟩ := setMargins_ok (by rw [size.1, size.2]; exact room.written) h2
  have sameUnpaid : x2.unpaid = x1.unpaid := by rw [x2Is]
  have z := zero_toNat
  have f1 := flows.cash
  have f2 := flows.crossMarginBuffer
  have before := room.owed
  obtain ⟨⟨p2, x3⟩, h3⟩ := payGains_fits (inPart := true) (t := q.terms) (p := p1) (x := { x2 with cash := 0 })
    (by
      change x2.unpaid.toNat ≤ _
      rw [sameUnpaid]
      omega) room.lend (by
      change (0 : UInt64).toNat + _ + _ < _
      omega)
  -- how much becomes free is known from the same step with an empty purse
  have h4 : ∀ v : Purse, v.free.toNat + (x2.cash - least x2.cash x2.mm).toNat + x3.cash.toNat < 2 ^ 64 →
      ∃ r, (settleOne v q).eval = .ok r := fun v small => by
    simp only [settleOne, Scalar.eval_ok_bind, Scalar.eval_ok_pure]
    have a := add_toNat (a := v.free) (b := x2.cash - least x2.cash x2.mm) (by omega)
    have b := add_ok (x := v.free + (x2.cash - least x2.cash x2.mm)) (y := x3.cash) (by omega)
    exact ⟨_, _, h1, _, h2, _, h3, _, add_ok (by omega), _, b, rfl⟩
  have gains := payGains_exact h3
  extract_lets pays at gains
  obtain ⟨-, got, -, flows', -⟩ := gains
  have g1 := flows'.cash
  have g2 := flows'.crossMarginBuffer
  have l := least_toNat x2.cash x2.mm
  have s := sub_toNat (a := x2.cash) (b := least x2.cash x2.mm) (by omega)
  have sameCash : x2.cash.toNat = x1.cash.toNat := by rw [x2Is]
  rw [z] at got
  obtain ⟨⟨w', q'⟩, h⟩ := h4 ⟨0, 0⟩ (by
    dsimp only
    rw [z]
    omega)
  have exact_ := (settleOne_exact room.written h).1
  simp only [settleOne, Scalar.eval_ok_bind, Scalar.eval_ok_pure, Prod.mk.injEq] at h
  obtain ⟨_, e1, _, e2, _, e3, _, e4, _, e5, rfl, -⟩ := h
  cases Except.ok.inj (h1.symm.trans e1)
  cases Except.ok.inj (h2.symm.trans e2)
  cases Except.ok.inj (h3.symm.trans e3)
  have a4 := (checkedAdd_exact e4).2.2
  have a5 := (checkedAdd_exact e5).2.2
  dsimp only at exact_ a4 a5
  exact h4 w (by omega)

/-- No money is made or lost: what the position and its market record is freed, stays locked, or is in the market. -/
theorem same_money {q q' : Position} {paidIn lock : Nat} (b : BookedTo q q' paidIn lock) :
    q'.pool.cash.toNat + q'.pool.crossMarginBuffer.toNat + paidOf q =
        q.pool.cash.toNat + q.pool.crossMarginBuffer.toNat + paidIn := by
  have c := b.flows.cash
  have i := b.flows.crossMarginBuffer
  omega

/-- Of the owedBy money, what is freed. -/
theorem freed_le {q : Position} (room : Room q) :
    freedOf q ≤ q.trader.cash.toNat + q.pool.cash.toNat + q.pool.crossMarginBuffer.toNat := by
  have paid : paidOf q ≤ q.pool.cash.toNat + q.pool.crossMarginBuffer.toNat := by
    unfold paidOf
    split
    · next h =>
      have h := h.2
      have := room.owed
      unfold fundsOf at h
      omega
    · split <;> omega
  unfold freedOf
  omega

/-- Settling and paying, when `free` pays the debts. `T` is all the money that there is. -/
theorem payOne_fits {free spare : UInt64} {q : Position} {T : Nat} (room : Room q) (small : T < 2 ^ 64)
    (all : free.toNat + (q.trader.cash.toNat + q.pool.cash.toNat + q.pool.crossMarginBuffer.toNat - freedOf q) ≤ T) :
    ∃ r, (settleAndPayOne free spare q).eval = .ok r := by
  have le := freed_le room
  have money := room.money
  obtain ⟨⟨w, q1⟩, h1⟩ := settleOne_fits (w := ⟨0, 0⟩) room (by
    change 0 + _ < _
    omega)
  obtain ⟨-, debt, b⟩ := settleOne_exact room.written h1
  have same := same_money b
  have m := least_toNat free q1.debt
  obtain ⟨p, h2⟩ := collect_fits (p := q1.pool) (money := least free q1.debt) (by
    unfold freedOf at all
    unfold keptOf at all
    unfold debtOf at debt
    omega)
  simp only [settleAndPayOne, payOne, Scalar.eval_ok_bind, Scalar.eval_ok_pure]
  exact ⟨_, _, h1, _, ⟨p, h2, rfl⟩, rfl⟩

/-! ### Closing -/

theorem close_fits {q : Position} (may : q.rest.mayClose = true)
    (money : q.pool.cash.toNat + q.pool.crossMarginBuffer.toNat + q.rest.bankruptcyBuffer.toNat < 2 ^ 64)
    (written : Written q.trader.qty q.trader.factor)
    (sound : q.trader.qty = 0 ∨ q.side.factor.toNat ≤ q.trader.factor.toNat)
    (inside : q.trader.qty.toNat * q.side.factor.toNat ≤ q.side.contracts.toNat * (q.trader.factor.toNat * PARTS.toNat))
    (own : 0 < q.rest.ownHolders.toNat) (open_ : 0 < q.rest.openPositions.toNat) :
    ∃ q', (close q).eval = .ok q' := by
  have m := least_toNat q.debt q.rest.bankruptcyBuffer
  obtain ⟨p, h1⟩ := collect_fits (p := q.pool) (money := least q.debt q.rest.bankruptcyBuffer) (by omega)
  have million : 0 < PARTS.toNat := by decide
  have one : (1 : UInt64).toNat = 1 := rfl
  have g := greatest_toNat q.trader.factor 1
  have pos : 0 < (greatest q.trader.factor 1).toNat := by omega
  have small : q.trader.qty.toNat * q.side.factor.toNat / (greatest q.trader.factor 1).toNat < 2 ^ 64 := by
    refine Nat.lt_of_le_of_lt (Nat.div_le_of_le_mul ?_) q.trader.qty.toNat_lt
    rcases sound with e | le
    · rw [eq_zero (congrArg UInt64.toNat e), zero_toNat, Nat.zero_mul]
      exact Nat.zero_le _
    · rw [Nat.mul_comm (greatest _ _).toNat]
      exact Nat.mul_le_mul_left _ (by omega)
  have h2 := (mulDivFloor_eval_ok_iff q.trader.qty q.side.factor (greatest q.trader.factor 1) _).mpr
    ⟨pos, small, rfl, UInt64.toNat_ofNat_of_lt' small⟩
  generalize parts_ : UInt64.ofNat _ = parts at h2
  obtain ⟨closed, h3⟩ : ∃ n, (contractsDown q.side.factor q.trader.qty q.trader.factor).eval = .ok n := by
    simp only [contractsDown, partsAt, Scalar.eval_ok_bind, Scalar.eval_ok_pure]
    exact ⟨_, parts, h2, rfl⟩
  have le : closed.toNat ≤ q.side.contracts.toNat := by
    rw [contractsDown_ok written h3]
    refine Nat.div_le_of_le_mul ?_
    rw [Nat.mul_comm (_ * PARTS.toNat)]
    exact inside
  have l := sub_toNat (a := q.side.contracts) (b := closed) le
  obtain ⟨cut, h4⟩ : ∃ v, (Scalar.ite (q.side.contracts = 0) (Scalar.pure 0)
      (mulDivFloor q.rest.factor (q.side.contracts - closed) q.side.contracts)).eval = .ok v := by
    rw [Scalar.eval_ite]
    split
    · exact ⟨0, rfl⟩
    · next h =>
      rw [decide_eq_true_eq] at h
      have some : 0 < q.side.contracts.toNat := Nat.pos_of_ne_zero fun z => h (eq_zero z)
      have lt : q.rest.factor.toNat * (q.side.contracts - closed).toNat / q.side.contracts.toNat < 2 ^ 64 := by
        refine Nat.lt_of_le_of_lt (Nat.div_le_of_le_mul ?_) q.rest.factor.toNat_lt
        rw [Nat.mul_comm q.side.contracts.toNat]
        exact Nat.mul_le_mul_left _ (by omega)
      exact ⟨_, (mulDivFloor_eval_ok_iff ..).mpr ⟨some, lt, rfl, UInt64.toNat_ofNat_of_lt' lt⟩⟩
  simp only [close, Scalar.eval_ok_bind, Scalar.eval_ok_pure]
  refine ⟨_, (), by rw [may]; rfl, p, h1, closed, h3, _, sub_ok le, cut, h4, _,
    sub_ok (by change 1 ≤ _; omega), _, sub_ok (by change 1 ≤ _; omega), rfl⟩

/-! ### The steps of the walk -/

/-- `settle_whole` the other way round. -/
theorem of_whole {free spare : UInt64} {m : Seen} {slot : UInt64}
    (h : ∃ r, (settleAndPayOne free spare (whole m slot)).eval = .ok r) :
    ∃ f p q, (settleAndPayOne free spare m.p).eval = .ok (f, p, q) := by
  simp only [settleAndPayOne, settleOne, payOne, whole, Scalar.eval_ok_bind, Scalar.eval_ok_pure] at h ⊢
  obtain ⟨_, _, ⟨a, h1, b, h2, c, h3, d, h4, e, h5, rfl⟩, _, ⟨g, h6, rfl⟩, rfl⟩ := h
  exact ⟨_, _, _, _, ⟨a, h1, b, h2, c, h3, d, h4, e, h5, rfl⟩, _, ⟨g, h6, rfl⟩, rfl⟩

theorem add_fits {s : State} {m : Seen} {l : Place} (room : Room (whole m s.d))
    (free : s.a.toNat + freedOf (whole m s.d) < 2 ^ 64) :
    ∃ s', (Impl.PortfolioWalk.add s m l).eval = .ok s' := by
  obtain ⟨_, h⟩ := settleOne_fits (w := ⟨s.a, s.b⟩) room free
  simp only [settleOne, whole, Scalar.eval_ok_bind, Scalar.eval_ok_pure] at h
  obtain ⟨a, h1, b, h2, c, h3, d, h4, e, h5, -⟩ := h
  simp only [Impl.PortfolioWalk.add, settleOne, Scalar.eval_ok_bind, Scalar.eval_ok_pure]
  exact ⟨_, _, ⟨a, h1, b, h2, c, h3, d, h4, e, h5, rfl⟩, rfl⟩

theorem pay_fits {s : State} {m : Seen} {l : Place}
    (h : ∃ r, (settleAndPayOne s.a s.c (whole m s.d)).eval = .ok r) : ∃ v, (pay s m l).eval = .ok v := by
  obtain ⟨f, p, q, h⟩ := of_whole h
  simp only [pay, Scalar.eval_ok_bind, Scalar.eval_ok_pure]
  exact ⟨_, _, h, rfl⟩

theorem payOrClose_fits {s : State} {m : Seen} {l : Place} {r : UInt64 × UInt64 × Position}
    (h : (settleAndPayOne s.a 0 (whole m s.d)).eval = .ok r)
    (closes : ∃ v, (lastClose s m l r.2.2).eval = .ok v) : ∃ v, (payOrClose s m l).eval = .ok v := by
  obtain ⟨f, p, q, h'⟩ := of_whole ⟨r, h⟩
  obtain rfl := Except.ok.inj (h.symm.trans (settle_whole (slot := s.d) h').1)
  dsimp only at closes
  obtain ⟨v, done⟩ := closes
  simp only [lastClose, spent_rest, Scalar.eval_ok_bind] at done
  obtain ⟨t, isThin, done⟩ := done
  simp only [payOrClose, Scalar.eval_ok_bind]
  suffices rest : ∃ v, (Scalar.ite (q.debt == 0 && !t) (Scalar.pure (paid s m l f s.c q)) _).eval = .ok v by
    obtain ⟨v, rest⟩ := rest
    exact ⟨v, _, h', t, isThin, rest⟩
  rw [Scalar.eval_ite] at done ⊢
  by_cases keep : (q.debt == 0 && !t) = true
  · rw [ite_eq_left keep]
    exact ⟨_, rfl⟩
  rw [ite_eq_right keep] at done ⊢
  simp only [Scalar.eval_ok_bind] at done ⊢
  obtain ⟨bankruptcyBuffer, added, c, closed, done⟩ := done
  suffices rest : ∃ v, (Scalar.ite (q.debt == 0 && !c.terms.active) (Scalar.pure (paid s m l f s.c q)) _).eval =
      .ok v by
    obtain ⟨v, rest⟩ := rest
    exact ⟨v, bankruptcyBuffer, added, c, closed, rest⟩
  rw [Scalar.eval_ite]
  split
  · exact ⟨_, rfl⟩
  · exact ⟨_, rfl⟩

end Percolator.Core.Proofs.PortfolioRoom
