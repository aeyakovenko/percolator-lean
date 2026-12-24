import Percolator.Core.Audit.Headline
import Percolator.Core.Proofs.Booked
import LeanSVM.Verify.Hygiene

/-! `MoneyIsThere` (old 9) and `HeaderStays` (old 6) of the Portfolio page, with their old texts, from the sentences
that stay there and `Headline.KeepsSane`. The lemmas of `Booked` speak of any records. -/
set_option autoImplicit false

namespace Percolator.Core.Derive.OldPortfolioMoney
open LeanSVM LeanSVM.Verify Percolator Percolator.Core Percolator.Core.Audit Percolator.Core.Audit.Positions
open Percolator.Core.Audit.PortfolioText Percolator.Core.Audit.PortfolioText.Call Percolator.Core.Proofs.Booked

def OldHeaderStays : Prop := ∀ {op : UInt8} (r : Call op), r.isRefresh ∨ r.isClose → r.Happened →
  OnlySums r.h r.h' ∧ Sane r.after r.pid r.dex.key

def MoneyIsThere : Prop := ∀ {op : UInt8} (r : Call op), r.isRefresh ∨ r.isClose → r.Happened →
  let mine := r.portfolio.key :: r.markets.map (·.key)
  ∀ dex vault, vault ∉ mine → MoneyBooked r.pid dex vault mine r.c r.after

theorem headerStays (stays : HeaderStays) (sane : Headline.KeepsSane) : OldHeaderStays := by
  intro op r which h
  refine ⟨(stays r which h).1, sane op { r with enough := Nat.zero_le _ } _ h.1 (fun same => ?_) h.2⟩
  subst same
  rcases which with e | e
  · exact absurd (show IxOp.clearDeadLeg = IxOp.refreshLeg from e) (by decide)
  · exact absurd (show IxOp.clearDeadLeg = IxOp.liquidate from e) (by decide)

/-- Two lists with keys that occur once: the same sum, if each number of one stands in the other or is 0. -/
theorem sum_match {α : Type} [DecidableEq α] (key : α → UInt64) (f g : α → Nat) : ∀ (B A : List α),
    (B.map key).Nodup → (A.map key).Nodup → (∀ b ∈ B, ∃ a ∈ A, key a = key b ∧ f b = g a) →
    (∀ a ∈ A, g a ≠ 0 → ∃ b ∈ B, key b = key a) → (B.map f).sum = (A.map g).sum
  | [], A, _, _, _, back => by
    refine (List.sum_eq_zero_iff_forall_eq_nat.mpr fun x m => ?_).symm
    obtain ⟨a, at_, rfl⟩ := List.mem_map.mp m
    exact Classical.byContradiction fun no => by
      obtain ⟨_, m, _⟩ := back a at_ no
      cases m
  | b :: B, A, once, onceA, to, back => by
    obtain ⟨a, m, same, value⟩ := to b List.mem_cons_self
    have perm := List.perm_cons_erase m
    have onceE := (perm.map key).nodup_iff.mp onceA
    rw [List.map_cons, List.nodup_cons] at once onceE
    have rest := sum_match key f g B (A.erase a) once.2 onceE.2 (fun b' m' => by
        obtain ⟨a', ma, k, v⟩ := to b' (List.mem_cons_of_mem _ m')
        refine ⟨a', (List.mem_erase_of_ne fun e => ?_).mpr ma, k, v⟩
        subst e
        exact once.1 (List.mem_map.mpr ⟨b', m', k.symm.trans same⟩)) (fun a' m' no => by
        obtain ⟨b', mb, k⟩ := back a' (List.mem_of_mem_erase m') no
        rcases List.mem_cons.mp mb with rfl | mb
        · exact absurd (List.mem_map.mpr ⟨a', m', k.symm.trans same.symm⟩) onceE.1
        · exact ⟨b', mb, k⟩)
    rw [(perm.map g).sum_nat, List.map_cons, List.map_cons, List.sum_cons, List.sum_cons, rest, value]

theorem sum_add {α : Type} (f g : α → Nat) (l : List α) :
    (l.map fun x => f x + g x).sum = (l.map f).sum + (l.map g).sum := by
  induction l with
  | nil => rfl
  | cons x l ih => simp only [List.map_cons, List.sum_cons, ih]; omega

theorem sum_int {α : Type} (f : α → Int) (g h : α → Nat) (l : List α) (each : ∀ x ∈ l, f x + g x = h x) :
    (l.map f).sum + ((l.map g).sum : Nat) = ((l.map h).sum : Nat) := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    have := each x List.mem_cons_self
    have := ih fun y m => each y (List.mem_cons_of_mem _ m)
    simp only [List.map_cons, List.sum_cons]
    omega

def all (m : Rec.Market) : Nat := m.realizedPool.toNat + m.insurance.toNat + m.rewardAccrued.toNat + m.buffer.toNat

theorem moneyIsThere (whole : WholePortfolio) (books : BooksOnlyTheResults) (gains : GainsPaidOrKept)
    (header : HeaderStays) (only : OnlyTheseAccounts) (money : MarketMoney) (stay : PositionsStay)
    (refused : BrokeIsRefused) (closes : ClosesExactlyTheBroke) (others : OthersInTheMarket)
    (keeps : Headline.KeepsSane) : MoneyIsThere := by
  intro op r which h mine dex vault apart
  obtain ⟨only, -, -⟩ := only r which h.1
  obtain ⟨-, isP, perm, -⟩ := whole r which h
  obtain ⟨-, isP', isM'⟩ := header r which h
  have sane' := (headerStays header keeps r which h).2
  have same (k : Pubkey) (no : k ∉ mine) := r.after_of_onlyChanges h.1 only no
  refine ⟨?_, fun k no => owedBy_same (same k no)⟩
  have still : tokens r.after vault = tokens r.c vault := by
    unfold tokens
    rw [same vault apart]
  rw [still]
  refine congrArg (· + _) ?_
  -- the fees stay
  have fees (l : Rec.Leg) (m : l ∈ r.mine) : (marketAt r.after l.market).rewardAccrued = (r.m l).rewardAccrued := by
    by_cases broke : r.Broke l
    · rcases which with isR | isC
      · exact absurd broke (refused r isR h l m)
      · have := (others r isC h l m broke).1
        unfold OnlyMoneyAndSides at this
        rw [this]
    · have := ((stay r which h).1 l m broke).1
      unfold OnlyMoneyMoved at this
      rw [this]
  have paidPart (l : Rec.Leg) : r.paid l ≤ r.gain l := by
    unfold Call.paid
    dsimp only
    split
    · exact Nat.le_refl _
    · exact Nat.zero_le _
  have balance (l : Rec.Leg) (m : l ∈ r.mine) :
      all (marketAt r.after l.market) + (r.paid l + r.missing l) = all (r.m l) + r.loss l := by
    have part : r.missing l ≤ r.loss l := Nat.le_trans (Nat.sub_le ..) (Nat.sub_le ..)
    have moved := money r which h l m
    dsimp only at moved
    obtain ⟨pool, insurance, -, buffer, -⟩ := moved
    unfold all
    rw [fees l m]
    omega
  -- the unpaid gains afterwards
  have gone (l : Rec.Leg) (m : l ∈ r.mine) (some_ : r.gain l - r.paid l ≠ 0) :
      ∃ l' ∈ r.mine', l'.marketId = l.marketId := by
    have notBroke : ¬ r.Broke l := fun broke => by
      rcases which with isR | isC
      · exact refused r isR h l m broke
      · have := ((closes r isC h).2.2 l m broke).2.1
        omega
    obtain ⟨l', m', is⟩ := ((stay r which h).1 l m notBroke).2 fun done => by
      have := done.2
      omega
    exact ⟨l', m', by rw [is]⟩
  have unpaid := sum_match (·.marketId) (·.posPnl.toNat) (fun l => r.gain l - r.paid l) r.mine' r.mine
    (sane'.2.1 _ isP').2.2.1 (h.2.2.1 _ isP).2.2.1 (gains r which h) gone
  have worth := books r which h
  dsimp only at worth
  unfold Call.sum at worth
  have results := sum_int r.result (fun l => l.posPnl.toNat + r.loss l) r.gain r.mine fun l _ => by
    unfold Call.gain Call.loss
    omega
  have gains_ : (r.mine.map r.gain).sum =
      (r.mine.map fun l => r.gain l - r.paid l).sum + (r.mine.map r.paid).sum := by
    rw [← sum_add]
    exact congrArg List.sum (List.map_congr_left fun l _ => by have := paidPart l; omega)
  have markets : (r.mine.map fun l => all (marketAt r.after l.market)).sum +
      ((r.mine.map r.paid).sum + (r.mine.map r.missing).sum) =
      (r.mine.map fun l => all (r.m l)).sum + (r.mine.map r.loss).sum := by
    rw [← sum_add, ← sum_add, ← sum_add]
    exact congrArg List.sum (List.map_congr_left balance)
  rw [sum_add] at results
  have each (l : Rec.Leg) (m : l ∈ r.mine) : MarketOf r.c r.pid r.dex.key l.market ∧
      MarketOf r.after r.pid r.dex.key l.market := by
    refine ⟨((h.2.2.1 _ isP).2.2.2 l m).1, ?_⟩
    obtain ⟨a, member, is⟩ := List.mem_map.mp (perm.mem_iff.mpr (List.mem_map.mpr ⟨l, m, rfl⟩))
    exact is ▸ isM' a member
  have over (f : Pubkey → Nat) : ((r.markets.map (·.key)).map f).sum = (r.mine.map fun l => f l.market).sum := by
    rw [(perm.map f).sum_nat, List.map_map]
    rfl
  unfold owedByAll
  rw [List.map_cons, List.map_cons, List.sum_cons, List.sum_cons, over, over, owedBy_portfolio isP,
    owedBy_portfolio isP', List.map_congr_left fun l m => owedBy_market (each l m).1,
    List.map_congr_left fun l m => owedBy_market (each l m).2]
  by_cases e : r.dex.key = dex
  · simp only [ite_eq_left e]
    change r.h'.capital.toNat + r.h'.totalLockedMm.toNat + (r.mine.map fun l => all (marketAt r.after l.market)).sum =
      r.h.capital.toNat + r.h.totalLockedMm.toNat + (r.mine.map fun l => all (r.m l)).sum
    omega
  · simp only [ite_eq_right e]

end Percolator.Core.Derive.OldPortfolioMoney

#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Core.Derive.OldPortfolioMoney."
