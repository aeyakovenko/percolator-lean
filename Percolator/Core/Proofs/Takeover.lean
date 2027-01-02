import Percolator.Core.Impl.Takeover
import Percolator.Core.Proofs.TradeFill

/-! # A takeover settles nothing, and pieces cost no more fee

The fill books both traders first. If both portfolios are up to date, that changes nothing: no result is left to book,
and a gain that is still unpaid stays unpaid, because the market cannot pay it now. -/
namespace Percolator.Core.Proofs.Takeover

open LeanSVM.Verify.Query LeanSVM.Verify.DslArith Percolator
open Percolator.Core.Impl.Settle Percolator.Core.Impl.TradeBook Percolator.Core.Proofs.Settle
open Percolator.Core.Proofs.TradeBook

/-- The market cannot pay the gains it owes. -/
def CannotPay (t : Terms) (p : Pool) : Prop := t.active = false ∨
  p.cash.toNat + min p.crossMarginBuffer.toNat (((backing p).toNat - t.newMoney.toNat) * t.lendBps.toNat / 10000 - p.lent.toNat) <
      p.owed.toNat

/-- Nothing is left to do for this trader: his result is booked, and he has no gain that could be paid. -/
structure Quiet (t : Terms) (k : UInt64) (p : Pool) (x : Trader) : Prop where
  booked : x.qty = 0 ∨ x.entryK = k
  written : Written x.qty x.factor
  owed : x.unpaid.toNat ≤ p.owed.toNat
  waits : x.unpaid = 0 ∨ CannotPay t p

theorem collect_zero {p p' : Pool} (h : (collect p 0).eval = .ok p') : p' = p := by
  simp only [collect, Scalar.eval_ok_bind, Scalar.eval_ok_pure] at h
  obtain ⟨i, h1, c, h2, rfl⟩ := h
  have zero : least 0 p.lent = 0 := UInt64.toNat_inj.mp (by rw [least_toNat]; exact Nat.zero_min _)
  rw [zero] at h1 h2 ⊢
  rw [(checkedAdd_exact h1).2.1, (checkedAdd_exact h2).2.1]
  simp only [UInt64.sub_zero, UInt64.add_zero]

theorem settle_quiet {t : Terms} {k : UInt64} {p p' : Pool} {x x' : Trader} {debt : UInt64} (q : Quiet t k p x)
    (h : (settle k p x).eval = .ok (p', x', debt)) : p' = p ∧ x' = { x with entryK := k } ∧ debt = 0 := by
  simp only [settle, Scalar.eval_ok_bind, Scalar.eval_ok_pure, Prod.mk.injEq] at h
  obtain ⟨up, hu, down, hd, won, w, lost, l, owed, o, p3, c, rfl, rfl, rfl⟩ := h
  have scale : (POS_SCALE * K_SCALE * PARTS).toNat = 10 ^ 16 := rfl
  have one : FACTOR_ONE.toNat ≠ 0 := by decide
  have same (e : x.entryK = k) (positive : 0 < x.factor.toNat) : up.toNat = 0 ∧ down.toNat = 0 := by
    have a := shareDown_ok positive hu
    have b := shareUp_ok positive hd
    rw [e, excess_toNat, Nat.sub_self] at a b
    exact ⟨by rw [a, Nat.zero_mul, Nat.zero_div, Nat.min_zero],
      by rw [b, Nat.zero_mul]; simp [Percolator.Core.Impl.ceilDiv]⟩
  have zero : x.qty.toNat * up.toNat = 0 ∧ x.qty.toNat * down.toNat = 0 := by
    rcases q.booked with u | e
    · rw [u]
      exact ⟨Nat.zero_mul _, Nat.zero_mul _⟩
    · rcases q.written with u | positive
      · rw [u]
        exact ⟨Nat.zero_mul _, Nat.zero_mul _⟩
      · obtain ⟨a, b⟩ := same e positive
        rw [a, b]
        exact ⟨Nat.mul_zero _, Nat.mul_zero _⟩
  have none : won = 0 ∧ (if down = most then (if x.qty = 0 then 0 else most) else lost) = 0 := by
    have a := shareDown_ok (by rw [scale]; decide) w
    have b := shareUp_ok (by rw [scale]; decide) l
    rw [zero.1] at a
    rw [zero.2] at b
    have lostZero : lost = 0 := UInt64.toNat_inj.mp (by rw [b, scale]; decide)
    refine ⟨UInt64.toNat_inj.mp (by rw [a]; simp), ?_⟩
    split
    · rename_i big
      have : x.qty = 0 := by
        rcases q.booked with u | e
        · exact u
        rcases q.written with u | positive
        · exact u
        have d := (same e positive).2
        rw [big] at d
        exact absurd d (by decide)
      rw [ite_eq_left this]
    · exact lostZero
  obtain ⟨rfl, noLoss⟩ := none
  rw [noLoss] at o c ⊢
  have z (n : UInt64) : least 0 n = 0 := UInt64.toNat_inj.mp (by rw [least_toNat]; exact Nat.zero_min _)
  simp only [z, UInt64.sub_zero, UInt64.add_zero] at o c ⊢
  have e := (checkedSub_exact o).2.1
  rw [UInt64.sub_zero] at e
  subst e
  exact ⟨collect_zero c, by simp⟩

theorem payGains_quiet {t : Terms} {p p' : Pool} {x x' : Trader} (waits : x.unpaid = 0 ∨ CannotPay t p)
    (h : (payGains false t p x).eval = .ok (p', x')) : p' = p ∧ x' = x := by
  obtain ⟨limit, funds, paid, h1, h2, h3, -, -, -, h4⟩ := (payGains_iff ..).mp h
  have none : paid = 0 := by
    rw [h3, payable_full]
    rcases waits with z | off | short
    · rw [z]
      split <;> rfl
    · rw [off]
      rfl
    · rw [(bpsFloor_exact h1).2.1, excess_toNat] at h2
      have no : ¬ p.owed ≤ funds := by
        rw [UInt64.le_iff_toNat_le]
        have : BPS_DEN.toNat = 10000 := rfl
        omega
      simp [no]
  subst none
  simp only [Prod.mk.injEq] at h4
  have zero : least 0 p.cash = 0 := UInt64.toNat_inj.mp (by rw [least_toNat]; exact Nat.zero_min _)
  obtain ⟨rfl, rfl⟩ := h4
  simp only [pays, zero, UInt64.sub_zero, UInt64.add_zero, and_self]

/-- **Between two portfolios that are up to date a fill settles nothing.** -/
theorem bookBoth_quiet {t : Terms} {kA kB : UInt64} {p p' : Pool} {a b a' b' : Trader} {debtA debtB : UInt64}
    (qa : Quiet t kA p a) (qb : Quiet t kB p b) (h : (bookBoth t kA kB p a b).eval = .ok (p', a', b', debtA, debtB)) :
    p' = p ∧ a' = { a with entryK := kA } ∧ b' = { b with entryK := kB } ∧ debtA = 0 ∧ debtB = 0 := by
  have one {k : UInt64} {q : Pool} {x y : Trader} {d : UInt64} (quiet : Quiet t k p x)
      (h : (book k p x).eval = .ok (q, y, d)) : q = p ∧ y = { x with entryK := k } ∧ d = 0 := by
    simp only [book, Scalar.eval_ok_bind, Scalar.eval_ok_pure, Prod.mk.injEq] at h
    obtain ⟨⟨p1, x1, d1⟩, h1, p2, h2, rfl, rfl, rfl⟩ := h
    obtain ⟨rfl, rfl, rfl⟩ := settle_quiet quiet h1
    exact ⟨collect_zero h2, rfl, rfl⟩
  obtain ⟨p1, p2, p3, a1, b1, h1, h2, h3, h4⟩ := bookBoth_ok h
  obtain ⟨rfl, rfl, rfl⟩ := one qa h1
  obtain ⟨rfl, rfl, rfl⟩ := one qb h2
  obtain ⟨rfl, rfl⟩ := payGains_quiet (x := { a with entryK := kA }) qa.waits h3
  obtain ⟨rfl, rfl⟩ := payGains_quiet (x := { b with entryK := kB }) qb.waits h4
  exact ⟨rfl, rfl, rfl, rfl, rfl⟩

/-! ### The fee -/

theorem floor_le_ceil (a d : Nat) : a / d ≤ Proofs.Settle.ceilDiv a d := by
  rw [Proofs.Settle.ceilDiv_eq]
  rcases Nat.eq_zero_or_pos d with rfl | pos
  · rw [Nat.div_zero]
    exact Nat.zero_le _
  exact Nat.div_le_div_right (by omega)

/-- The fee for `qty` of the position's `held` contracts. -/
theorem feeFor_ok {t : Impl.TradeStep.Terms} {feeBps held lock qty fee : UInt64}
    (h : (Impl.Takeover.feeFor t feeBps held lock qty).eval = .ok fee) : 0 < held.toNat ∧
    fee.toNat = min (qty.toNat * t.mark.toNat / 10 ^ 6 * feeBps.toNat / 10 ^ 4)
      (lock.toNat * qty.toNat / held.toNat) := by
  simp only [Impl.Takeover.feeFor, Scalar.eval_ok_bind, Scalar.eval_ok_pure] at h
  obtain ⟨value, h1, most_, h2, share, h4, rfl⟩ := h
  refine ⟨(mulDivFloor_exact h4).1, ?_⟩
  have scale : POS_SCALE.toNat = 10 ^ 6 := rfl
  rw [least_toNat, (bpsFloor_exact h2).2.1, (mulDivFloor_exact h1).2.2.1, (mulDivFloor_exact h4).2.2.1, scale]

/-- One piece: the contracts taken and the fee. -/
structure Piece where
  (contracts fee : Nat)

def total (f : Piece → Nat) (l : List Piece) : Nat := (l.map f).sum

/-- `bps` of the value of `contracts`, as `feeFor` computes it. -/
def valueFee (mark bps contracts : Nat) : Nat := contracts * mark / 10 ^ 6 * bps / 10 ^ 4

theorem floors (a b : Nat) {n : Nat} (pos : 0 < n) : a / n + b / n ≤ (a + b) / n := by
  rw [Nat.le_div_iff_mul_le pos, Nat.add_mul]
  exact Nat.add_le_add (Nat.div_mul_le_self ..) (Nat.div_mul_le_self ..)

theorem valueFee_add (mark bps a b : Nat) : valueFee mark bps a + valueFee mark bps b ≤ valueFee mark bps (a + b) := by
  unfold valueFee
  refine Nat.le_trans (floors _ _ (by decide)) (Nat.div_le_div_right ?_)
  rw [← Nat.add_mul, Nat.add_mul a b]
  exact Nat.mul_le_mul_right _ (floors _ _ (by decide))

/-- Pieces taken one after the other at one price, from a position with `had` contracts and `lock` locked. Nothing else
    moves the lock in between. -/
def Taken (mark bps : Nat) : Nat → Nat → List Piece → Prop
  | _, _, [] => True
  | lock, had, x :: l => 0 < had ∧ x.contracts ≤ had ∧ x.fee ≤ valueFee mark bps x.contracts ∧
      x.fee ≤ lock * x.contracts / had ∧ Taken mark bps (lock - x.fee) (had - x.contracts) l

theorem contracts_fit {mark bps : Nat} : ∀ {l : List Piece} {lock had : Nat}, Taken mark bps lock had l →
    total (·.contracts) l ≤ had
  | [], _, _, _ => Nat.zero_le _
  | x :: l, _, had, h => by
    have := contracts_fit h.2.2.2.2
    have := h.2.1
    simp only [total, List.map_cons, List.sum_cons] at *
    omega

/-- **Splitting never costs more fee.** All pieces together cost at most the fee rate on the value of all contracts
    taken, rounded down once, and at most the share of the first lock that all contracts taken were of the position. -/
theorem pieces_cost_no_more {mark bps : Nat} : ∀ {l : List Piece} {lock had : Nat}, Taken mark bps lock had l →
    total (·.fee) l ≤ valueFee mark bps (total (·.contracts) l) ∧ total (·.fee) l * had ≤ lock * total (·.contracts) l
  | [], _, _, _ => ⟨Nat.zero_le _, by simp [total]⟩
  | x :: l, lock, had, h => by
    obtain ⟨pos, inside, byValue, byLock, rest⟩ := h
    have fits := contracts_fit rest
    obtain ⟨value, share⟩ := pieces_cost_no_more rest
    -- after the whole position is gone nothing is left to take
    have none : had - x.contracts = 0 → l = [] := fun z => by
      cases l with
      | nil => rfl
      | cons y l => exact absurd rest.1 (by omega)
    have first : x.fee * had ≤ lock * x.contracts := Nat.le_trans (Nat.mul_le_mul_right _ byLock)
        (Nat.div_mul_le_self _ _)
    have paid : x.fee ≤ lock :=
      Nat.le_of_mul_le_mul_right (Nat.le_trans first (Nat.mul_le_mul_left _ inside)) pos
    by_cases gone : had - x.contracts = 0
    · obtain rfl := none gone
      simp only [total, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero]
      exact ⟨byValue, first⟩
    clear none rest
    simp only [total, List.map_cons, List.sum_cons] at *
    generalize (l.map (·.fee)).sum = F at *
    generalize (l.map (·.contracts)).sum = T at *
    constructor
    · have := valueFee_add mark bps x.contracts T
      omega
    · obtain ⟨w, had_⟩ := Nat.exists_eq_add_of_le (show x.contracts + T ≤ had by omega)
      obtain ⟨left, lock_⟩ := Nat.exists_eq_add_of_le paid
      rw [show had - x.contracts = T + w by omega, show lock - x.fee = left by omega] at share
      subst had_ lock_
      refine Nat.le_of_mul_le_mul_right (c := T + w) ?_ (by omega)
      have a := Nat.mul_le_mul_right (x.contracts + T + w) share
      have b := Nat.mul_le_mul_left w first
      grind

end Percolator.Core.Proofs.Takeover
