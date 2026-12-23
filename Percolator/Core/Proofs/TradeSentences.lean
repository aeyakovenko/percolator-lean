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

end Percolator.Core.Proofs.TradeDone
