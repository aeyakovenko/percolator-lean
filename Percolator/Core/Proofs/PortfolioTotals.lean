import Percolator.Core.Proofs.PortfolioThen

/-! # Refresh and mode 0: the sums afterwards (sentences 2a and 3) -/
namespace Percolator.Core.Proofs.PortfolioThen
open LeanSVM LeanSVM.Verify LeanSVM.Verify.Query LeanSVM.Verify.PassedWalk LeanSVM.Verify.VerifiedHandler
open Percolator Percolator.Core.Audit Percolator.Core.Audit.Positions Percolator.Core.Audit.PortfolioText
open Percolator.Core.Impl (legAt legOi legRaw legMarginNat)
open Percolator.Core.Impl.Settle Percolator.Core.Impl.Portfolio
open Percolator.Core.Proofs.Portfolio Percolator.Core.Proofs.PortfolioLegs
open Percolator.Core.Proofs.PortfolioBooked (mine recordOf tableOf)
open Percolator.Core.Proofs.PortfolioTable (written)
open Percolator.Core.Proofs.PortfolioAfter Percolator.Core.Proofs.PortfolioKeeps
open Percolator.Core.Proofs.PortfolioAttempt (facts)
open Percolator.Core.Audit.PortfolioText.Call (sum)
open Percolator.Core.Proofs.PortfolioMoney

variable {op : UInt8}

/-! ### Sentence 3 -/

theorem fill_sum {f : Leg → Nat} : ∀ {L : List Leg} {s : Nat} {g : Leg → Nat}, (∀ (i : Nat) (hi : i < L.length),
    g L[i] = min (f L[i]) (s - ((L.take i).map f).sum)) → (L.map g).sum = min s (L.map f).sum
  | [], s, g, _ => (Nat.min_zero s).symm
  | a :: L, s, g, h => by
    have first := h 0 (Nat.zero_lt_succ _)
    have rest := fill_sum (f := f) (L := L) (s := s - f a) (g := g) fun i hi => by
      have := h (i + 1) (Nat.succ_lt_succ hi)
      rw [List.take_succ_cons, List.map_cons, List.sum_cons] at this
      rw [Nat.sub_sub]
      exact this
    simp only [List.getElem_cons_zero, List.take_zero, List.map_nil, List.sum_nil, Nat.sub_zero] at first
    rw [List.map_cons, List.map_cons, List.sum_cons, List.sum_cons, rest, first]
    omega

theorem miss_sum {f : Leg → Nat} : ∀ {L : List Leg} {s : Nat} {g : Leg → Nat}, (∀ (i : Nat) (hi : i < L.length),
    g L[i] = f L[i] - (s - ((L.take i).map f).sum)) → (L.map g).sum = (L.map f).sum - s
  | [], s, g, _ => (Nat.zero_sub s).symm
  | a :: L, s, g, h => by
    have first := h 0 (Nat.zero_lt_succ _)
    have rest := miss_sum (f := f) (L := L) (s := s - f a) (g := g) fun i hi => by
      have := h (i + 1) (Nat.succ_lt_succ hi)
      rw [List.take_succ_cons, List.map_cons, List.sum_cons] at this
      rw [Nat.sub_sub]
      exact this
    simp only [List.getElem_cons_zero, List.take_zero, List.map_nil, List.sum_nil, Nat.sub_zero] at first
    rw [List.map_cons, List.map_cons, List.sum_cons, List.sum_cons, rest, first]
    omega

theorem sum_add (f g : Leg → Nat) (ls : List Leg) : sum (fun l => f l + g l) ls = sum f ls + sum g ls := by
  unfold sum
  induction ls with
  | nil => rfl
  | cons a ls ih =>
    simp only [List.map_cons, List.sum_cons] at ih ⊢
    omega

theorem sum_same {f g : Leg → Nat} {ls : List Leg} (h : ∀ l ∈ ls, f l = g l) : sum f ls = sum g ls :=
  congrArg List.sum (List.map_congr_left h)

theorem sum_perm {f : Leg → Nat} {a b : List Leg} (h : a.Perm b) : sum f a = sum f b := (h.map f).sum_nat

/-- `older` in the list `L`. -/
theorem Table.before {r : Call op} {L A : List Leg} (t : Table r L A) (f : Leg → Nat) (i : Nat) (hi : i < L.length) :
    sum f (r.older L[i]) = ((L.take i).map f).sum := older_sum t.perm t.up f i hi

theorem Table.missing {r : Call op} {L A : List Leg} (t : Table r L A) :
    sum r.missing r.mine = sum r.debt r.mine - r.free := by
  rw [← sum_perm t.perm, ← sum_perm t.perm]
  refine miss_sum fun i hi => ?_
  unfold Call.missing
  rw [t.before]

theorem Table.locks {r : Call op} {L A : List Leg} (t : Table r L A) :
    sum (lockOf r) r.mine = sum r.kept r.mine + min r.spare (sum r.lacks r.mine) := by
  obtain ⟨fill, isFill⟩ : ∃ g : Leg → Nat, ∀ l, g l = min (r.lacks l) (r.spare - sum r.lacks (r.older l)) :=
    ⟨_, fun _ => rfl⟩
  have filled : sum fill L = min r.spare (sum r.lacks L) :=
    fill_sum (f := r.lacks) (g := fill) fun i hi => by rw [isFill, t.before]
  have both : sum (lockOf r) r.mine = sum r.kept r.mine + sum fill r.mine := by
    rw [← sum_add]
    exact sum_same fun l _ => by rw [isFill]; rfl
  rw [both, ← sum_perm (f := fill) t.perm, filled, sum_perm (f := r.lacks) t.perm]

theorem broke_short {r : Call op} {L A : List Leg} (t : Table r L A) {l : Leg} (member : l ∈ r.mine)
    (broke : r.Broke l) : r.spare = 0 := by
  have all := t.missing
  have one : r.missing l ≤ sum r.missing r.mine := le_sum (f := r.missing) member
  unfold Call.Broke at broke
  unfold Call.spare
  omega

/-- What is gone held no lock and no gain. -/
theorem gone_nothing {r : Call op} (which : r.isRefresh ∨ r.isClose) (h : r.Happened) {L A : List Leg}
    (t : Table r L A) {l : Leg} (member : l ∈ r.mine) (gone : r.Broke l ∨ r.Done l) :
    lockOf r l = 0 ∧ r.gain l - r.paid l = 0 := by
  rcases gone with broke | done
  · obtain ⟨gain, left⟩ := broke_empty broke
    unfold lockOf Call.kept
    rw [broke_short t member broke, left, gain]
    omega
  · have flat := ((h.2.2.1 _ (is_portfolio which h)).2.2.2 _ member).2.2.2.2.1.mp done.1
    have none : mm l (r.m l) = 0 := flat_mm flat _
    unfold lockOf Call.kept Call.lacks
    rw [none, done.2]
    omega

theorem Table.sum_now {r : Call op} {L A : List Leg} (t : Table r L A) {f g : Leg → Nat} (zero : f noPosition = 0)
    (gone : ∀ l ∈ r.mine, r.Broke l ∨ r.Done l → g l = 0) (stay : ∀ l ∈ r.mine, ∀ l', Now r l l' → f l' = g l) :
    sum f r.mine' = sum g r.mine := by
  have each (i : Nat) (hi : i < L.length) (ha : i < A.length) :
      f A[i] = g L[i] ∧ (A[i].active = 0 → f A[i] = 0) := by
    have member := t.perm.mem_iff.mp (List.getElem_mem hi)
    by_cases some : r.Broke L[i] ∨ r.Done L[i]
    · rw [t.gone i hi ha some, zero, gone _ member some]
      exact ⟨rfl, fun _ => rfl⟩
    · have ⟨a, b⟩ := not_or.mp some
      have now := t.stays i hi ha a b
      refine ⟨stay _ member _ now, fun none => ?_⟩
      have used := (List.mem_filter.mp member).2
      rw [now.same] at none
      exact absurd none (of_decide_eq_true used)
  have drop : ∀ (A : List Leg), (∀ l ∈ A, l.active = 0 → f l = 0) → sum f (A.filter (·.active ≠ 0)) = sum f A := by
    intro A
    unfold sum
    induction A with
    | nil => exact fun _ => rfl
    | cons a A ih =>
      intro z
      have ih := ih fun l m => z l (List.mem_cons_of_mem _ m)
      rw [List.filter_cons, List.map_cons, List.sum_cons]
      by_cases none : a.active = 0
      · rw [ite_eq_right (by simp [none]), z a List.mem_cons_self none, ih, Nat.zero_add]
      · rw [ite_eq_left (by simp [none]), List.map_cons, List.sum_cons, ih]
  have inA : ∀ l ∈ A, l.active = 0 → f l = 0 := fun l m => by
    obtain ⟨i, ha, rfl⟩ := List.mem_iff_getElem.mp m
    exact (each i (t.length ▸ ha) ha).2
  rw [sum_perm t.now, drop A inA, ← sum_perm t.perm]
  unfold sum
  refine congrArg List.sum (List.ext_getElem (by simp [t.length]) fun i a b => ?_)
  rw [List.getElem_map, List.getElem_map]
  exact (each i (by simpa using b) (by simpa using a)).1

/-- The sums that a header must show are the sums over the positions. -/
theorem active_sum (f : Leg → UInt64) (d : ByteArray) : sumActiveLegField f d =
    sum (fun l => (f l).toNat) (((List.range 8).map (legAt d)).filter (·.active ≠ 0)) := by
  have all : ∀ (js : List Nat) (acc : Nat), js.foldl (fun acc j =>
      if (legAt d j).active = 0 then acc else acc + (f (legAt d j)).toNat) acc =
        acc + sum (fun l => (f l).toNat) ((js.map (legAt d)).filter (·.active ≠ 0)) := by
    intro js
    induction js with
    | nil => exact fun _ => rfl
    | cons j js ih =>
      intro acc
      rw [List.foldl_cons, ih, List.map_cons, List.filter_cons]
      by_cases none : (legAt d j).active = 0
      · rw [ite_eq_left none, ite_eq_right (by simp [none])]
      · rw [ite_eq_right none, ite_eq_left (by simp [none])]
        unfold sum
        rw [List.map_cons, List.sum_cons, Nat.add_assoc]
  exact (all _ 0).trans (Nat.zero_add _)

/-- All my money after the call, from the numbers before it. -/
theorem Table.money {r : Call op} (which : r.isRefresh ∨ r.isClose) (h : r.Happened) {L A : List Leg}
    (t : Table r L A) :
    r.h'.totalLockedMm.toNat = sum r.kept r.mine + min r.spare (sum r.lacks r.mine) ∧
    sum (·.posPnl.toNat) r.mine' = sum (fun l => r.gain l - r.paid l) r.mine ∧
    r.h'.capital.toNat + r.h'.totalLockedMm.toNat + sum r.loss r.mine =
      r.h.capital.toNat + r.h.totalLockedMm.toNat + sum r.paid r.mine + sum r.missing r.mine := by
  have locked : r.h'.totalLockedMm.toNat = sum r.kept r.mine + min r.spare (sum r.lacks r.mine) := by
    rw [t.sums.1, ← t.locks]
    exact t.sum_now rfl (fun l m g => (gone_nothing which h t m g).1) fun _ _ _ n => n.lock
  have gains : sum (·.posPnl.toNat) r.mine' = sum (fun l => r.gain l - r.paid l) r.mine :=
    t.sum_now rfl (fun l m g => (gone_nothing which h t m g).2) fun _ _ _ n => n.unpaid
  refine ⟨locked, gains, ?_⟩
  have before : r.h.totalLockedMm.toNat = sum (·.lockedMm.toNat) r.mine := by
    exact (h.2.2.1 _ (is_portfolio which h)).1.1.trans (active_sum _ _)
  have missing := t.missing
  have capital := t.capital
  have free : r.free = r.h.capital.toNat + sum (fun l => r.left l - r.kept l + r.paid l) r.mine := rfl
  have spare : r.spare = r.free - sum r.debt r.mine := rfl
  have a1 : sum (fun l => r.left l - r.kept l + r.paid l) r.mine + sum r.kept r.mine =
      sum r.left r.mine + sum r.paid r.mine := by
    rw [← sum_add, ← sum_add]
    refine sum_same fun l _ => ?_
    have : r.kept l ≤ r.left l := Nat.min_le_left ..
    omega
  have a2 : sum r.left r.mine + sum r.loss r.mine = sum (·.lockedMm.toNat) r.mine + sum r.debt r.mine := by
    rw [← sum_add, ← sum_add]
    refine sum_same fun l _ => ?_
    unfold Call.left Call.debt
    omega
  omega

theorem booksOnlyTheResults : BooksOnlyTheResults := by
  intro op r which h
  obtain ⟨L, A, t⟩ := table which h
  obtain ⟨-, gains, money⟩ := t.money which h
  have a3 : sum (fun l => r.gain l - r.paid l) r.mine + sum r.paid r.mine = sum r.gain r.mine := by
    rw [← sum_add]
    exact sum_same fun l _ => Nat.sub_add_cancel (paid_le_gain r l)
  have a4 : ∀ ls : List Leg, (sum r.gain ls : Int) - sum r.loss ls =
      sum (·.posPnl.toNat) ls + (ls.map r.result).sum := by
    intro ls
    unfold sum
    induction ls with
    | nil => rfl
    | cons a ls ih =>
      simp only [List.map_cons, List.sum_cons] at ih ⊢
      have : (r.gain a : Int) - r.loss a = a.posPnl.toNat + r.result a := by
        unfold Call.gain Call.loss
        omega
      omega
  have := a4 r.mine
  dsimp only
  omega

/-! ### Sentence 2a -/

theorem index_side (r : Call op) (l : Leg) : (at_ r l).side.k =
    if l.side = SIDE_FLAT then l.entryK else index (r.m l) l.side := rfl

theorem margin_moved {l l' : Leg} {m m' : Market} (moved : OnlyMoneyMoved m m') (side : l.side = l'.side)
    (units : l.rawBasis = l'.rawBasis) :
    mm l' m' = mm l m ∧ im l' m' = im l m ∧ index m' l'.side = index m l.side := by
  rw [moved]
  unfold mm im legMarginNat Percolator.Core.Impl.legOi Percolator.Core.Impl.legRaw
  rw [← side, ← units]
  exact ⟨rfl, rfl, rfl⟩

/-- In the market of a position that is not broke and has a gain that is not paid, nothing moves but the gain. -/
theorem still_cannot_pay {r : Call op} (which : r.isRefresh ∨ r.isClose) (h : r.Happened) {l : Leg}
    (member : l ∈ r.mine) (fine : ¬ r.Broke l) (waits : r.paid l < r.gain l) :
    ¬ CanPay (marketRec r.after l.market) := by
  have money := marketMoney r which h l member
  have moved := onlyMoneyMoves which h member fine
  have loss : r.loss l = 0 := by
    unfold Call.gain at waits
    unfold Call.loss
    omega
  have missing : r.missing l = 0 := by
    unfold Call.Broke at fine
    omega
  have owes := (held h.2 (is_portfolio which h) member).1
  have none : r.paid l = 0 ∧ ¬ ((r.m l).status = STATUS_ACTIVE ∧
      (r.m l).totalPosPnl.toNat - l.posPnl.toNat + r.gain l ≤ funds (r.m l)) := by
    unfold Call.paid at waits ⊢
    dsimp only at waits ⊢
    split at waits
    · exact absurd waits (Nat.lt_irrefl _)
    · next no => exact ⟨ite_eq_right no, no⟩
  dsimp only at money
  rw [loss, missing, none.1] at money
  simp only [Nat.zero_min, Nat.zero_sub, Nat.add_zero, Nat.sub_zero] at money
  obtain ⟨pool, insurance, lent, -, owed, -⟩ := money
  have status : (marketRec r.after l.market).status = (r.m l).status := by rw [moved]
  have front : (marketRec r.after l.market).maxFrontBps = (r.m l).maxFrontBps := by rw [moved]
  have same : funds (marketRec r.after l.market) = funds (r.m l) := by
    unfold funds
    rw [pool, insurance, lent, front]
  rintro ⟨active, enough⟩
  refine none.2 ⟨status.symm.trans active, ?_⟩
  rw [same] at enough
  change _ ≤ (r.m l).totalPosPnl.toNat at owes
  omega

theorem upToDateAfterwards : UpToDateAfterwards := by
  intro op r which h
  obtain ⟨L, A, t⟩ := table which h
  have locks (l' : Leg) (l : Leg) (n : Now r l l') : l'.lockedMm.toNat ≤ l'.cachedMm.toNat := by
    rw [n.lock, n.mm]
    unfold lockOf Call.lacks Call.kept
    omega
  refine ⟨fun l' member open_ => ?_, fun l' member => ?_, ?_⟩
  · obtain ⟨l, m, fine, -, n⟩ := t.back member
    obtain ⟨-, market, side, units⟩ := n.id
    have moved := onlyMoneyMoves which h m fine
    obtain ⟨a, b, c⟩ := margin_moved moved side units
    dsimp only
    rw [← market, a, b, c]
    refine ⟨?_, n.mm, n.im⟩
    rw [n.index, index_side, ite_eq_right (side ▸ open_)]
  · obtain ⟨l, m, fine, -, n⟩ := t.back member
    refine ⟨?_, UInt64.le_iff_toNat_le.mpr (locks l' l n)⟩
    by_cases waits : r.paid l < r.gain l
    · exact .inr (n.id.2.1 ▸ still_cannot_pay which h m fine waits)
    · refine .inl (UInt64.toNat_inj.mp (n.unpaid.trans ?_))
      exact Nat.sub_eq_zero_of_le (Nat.le_of_not_lt waits)
  · by_cases none : r.h'.capital = 0
    · exact .inl none
    · refine .inr fun l' member => ?_
      obtain ⟨l, m, -, -, n⟩ := t.back member
      have some : r.h'.capital.toNat ≠ 0 := fun z => none (UInt64.toNat_inj.mp z)
      have capital := t.capital
      refine UInt64.toNat_inj.mp ?_
      rw [n.lock, n.mm]
      have part : sum r.lacks (r.older l) + r.lacks l ≤ sum r.lacks r.mine := by
        obtain ⟨i, hi, -, rfl⟩ := t.at_ m
        rw [t.before, ← sum_perm t.perm]
        unfold sum
        have split_ : L.map r.lacks = (L.take i).map r.lacks ++ r.lacks L[i] :: (L.drop (i + 1)).map r.lacks := by
          rw [← List.map_cons, ← List.map_append, List.getElem_cons_drop, List.take_append_drop]
        rw [split_, List.sum_append, List.sum_cons]
        omega
      have kept : r.kept l ≤ mm l (r.m l) := Nat.min_le_right ..
      have lacks : r.lacks l = mm l (r.m l) - r.kept l := rfl
      unfold lockOf
      omega

end Percolator.Core.Proofs.PortfolioThen
