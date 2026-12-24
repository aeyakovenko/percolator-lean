import Percolator.Core.Proofs.TradePage
import Percolator.Core.Proofs.TakeoverCalls
import Percolator.Core.Proofs.TradeSignedDone
import Percolator.Core.Proofs.TradeWithMatcherDone
/-! A trade or a takeover takes no contract from the others, whatever the state of the market, also while it winds down.
The old `postAdl_open_preserves_adl_min` and `postAdl_close_preserves_adl_min` said it of a side's contracts per unit;
here it follows for both sides from `Done`, what the program's proof shows of every accepted call. -/
set_option autoImplicit false
open LeanSVM LeanSVM.Verify LeanSVM.Verify.Query LeanSVM.Verify.DslArith
open Percolator Percolator.Core Percolator.Core.Audit Percolator.Core.Audit.Positions
open Percolator.Core.Audit.TradeText
open Percolator.Core.Audit.TakeoverText (Hit)
open Percolator.Core.Impl.TradeSides (move)
open Percolator.Core.Impl.Settle (Side)
open Percolator.Core.Impl.TradeMoney (split)
open Percolator.Core.Proofs Percolator.Core.Proofs.TradeSides
namespace DeriveShares

/-- A side's contracts per unit do not fall. -/
def Kept (oi raw oi' raw' : UInt64) : Prop := oi.toNat * raw'.toNat ≤ oi'.toNat * raw.toNat

/-- The old form: the least ratio stays, as long as somebody is on the side. -/
theorem Kept.least {oi raw oi' raw' : UInt64} (kept : Kept oi raw oi' raw') (some : 0 < raw'.toNat)
    (least : ADL_MIN.toNat ≤ ADL_ONE.toNat * oi.toNat / raw.toNat) :
    ADL_MIN.toNat ≤ ADL_ONE.toNat * oi'.toNat / raw'.toNat := by
  have min : ADL_MIN.toNat = 1000000 := rfl
  have pos : 0 < raw.toNat := by
    refine Nat.pos_of_ne_zero fun z => ?_
    rw [z, Nat.div_zero, min] at least
    omega
  rw [Nat.le_div_iff_mul_le pos] at least
  rw [Nat.le_div_iff_mul_le some]
  refine Nat.le_of_mul_le_mul_right ?_ pos
  calc ADL_MIN.toNat * raw'.toNat * raw.toNat = ADL_MIN.toNat * raw.toNat * raw'.toNat := Nat.mul_right_comm ..
    _ ≤ ADL_ONE.toNat * oi.toNat * raw'.toNat := Nat.mul_le_mul_right _ least
    _ = ADL_ONE.toNat * (oi.toNat * raw'.toNat) := Nat.mul_assoc ..
    _ ≤ ADL_ONE.toNat * (oi'.toNat * raw.toNat) := Nat.mul_le_mul_left _ kept
    _ = ADL_ONE.toNat * oi'.toNat * raw.toNat := (Nat.mul_assoc ..).symm

theorem move_keeps {s s' : Side} {had held removes adds taken added : UInt64} (hC : s.contracts ≤ s.units)
    (hHad : had ≤ s.units) (hHeld : held.toNat = worth s.units.toNat s.contracts.toNat had.toNat)
    (hr : removes ≤ held) (h : (move s had held removes adds).eval = .ok (s', taken, added)) :
    Kept s.contracts s.units s'.contracts s'.units := by
  have moved := move_ok hC hHad hHeld hr h
  simp only [move, Scalar.eval_ok_bind, Scalar.eval_ok_require] at h
  obtain ⟨added', h1, taken', h2, contracts, -, units, -, _, -, h⟩ := h
  simp only [Scalar.eval_ok_pure, Prod.mk.injEq] at h
  obtain ⟨-, rfl, rfl⟩ := h
  rw [UInt64.le_iff_toNat_le] at hC
  unfold Kept
  by_cases empty : s.units.toNat = 0
  · rw [show s.contracts.toNat = 0 by omega, Nat.zero_mul]
    exact Nat.zero_le _
  rw [Scalar.eval_ite] at h1 h2
  have in_ : added'.toNat * s.contracts.toNat ≤ adds.toNat * s.units.toNat := by
    by_cases c : adds = 0 ∨ s.units = s.contracts
    · rw [decide_eq_true c] at h1
      obtain rfl := Except.ok.inj h1
      exact Nat.mul_le_mul_left _ hC
    · rw [decide_eq_false c] at h1
      exact (mulDivFloor_exact h1).2.2.2.1
  have out : removes.toNat * s.units.toNat ≤ taken'.toNat * s.contracts.toNat := by
    by_cases c : removes = held
    · rw [decide_eq_true c] at h2
      obtain rfl := Except.ok.inj h2
      rw [c, hHeld, worth_eq hC (Nat.pos_of_ne_zero empty)]
      exact Nat.div_mul_le_self _ _
    · rw [decide_eq_false c] at h2
      exact (mulDivCeil_exact h2).2.2.2.1
  have u := congrArg (s.contracts.toNat * ·) moved.units
  have c := congrArg (· * s.units.toNat) moved.contracts
  simp only [Nat.mul_add, Nat.add_mul] at u c
  rw [Nat.mul_comm s.contracts.toNat taken'.toNat, Nat.mul_comm s.contracts.toNat added'.toNat] at u
  omega

/-- **A trade.** In every traded market, active or winding down, both sides keep their contracts per unit, and nobody
else's position gets smaller. -/
theorem trade {d : Deal} {matcher : List Pubkey} (done : TradeDone.Done d matcher)
    (sane : Sane d.before d.pid d.dex) {f : Fill} (mem : f ∈ d.fills) :
    Kept (f.m d.before).oiLong (f.m d.before).rawBasisLong (f.m d.after).oiLong (f.m d.after).rawBasisLong ∧
    Kept (f.m d.before).oiShort (f.m d.before).rawBasisShort (f.m d.after).oiShort (f.m d.after).rawBasisShort ∧
    ∀ p, PortfolioOf d.before d.pid d.dex p → p ≠ d.a → p ≠ d.b →
      (position d.before p f.market).natAbs ≤ (position d.after p f.market).natAbs := by
  obtain ⟨m', a', b', ta, tb, lockB, lockS, fd⟩ := TradeDone.filled done mem
  have sound := TradeDone.sound done sane mem
  obtain ⟨heldShort, heldLong, x, y, z, sold, bought, covered, shorted, hs, hl, -, -, -, -, -, mvL, mvS, -⟩ :=
    (TradeFill.fill_ok fd.run).parts
  have bt := TradeEffects.split_parts (UInt64.ofNat f.qty) heldShort heldLong true
  have bf := TradeEffects.split_parts (UInt64.ofNat f.qty) heldShort heldLong false
  dsimp only at bt bf
  simp only [ite_true, Bool.false_eq_true, ite_false] at bt bf
  have after : f.m d.after = TradeDone.marketWith (f.m d.before) m' := fd.market
  rw [after]
  refine ⟨?_, ?_, fun p is a b => ?_⟩
  · exact move_keeps sound.cut.1 (UInt64.le_iff_toNat_le.mpr (by have := sound.within.1; omega)) hl
      (UInt64.le_iff_toNat_le.mpr bf.2.1) mvL
  · exact move_keeps sound.cut.2 (UInt64.le_iff_toNat_le.mpr (by have := sound.within.2; omega)) hs
      (UInt64.le_iff_toNat_le.mpr bt.2.1) mvS
  · exact ((TradePage.othersKeepTheirs done sane [p] (by simp) (fun q hq => by
      rw [List.mem_singleton.mp hq]; exact ⟨is, a, b⟩) f mem).1 p (List.mem_singleton.mpr rfl)).1

/-- **A takeover.** The same. A takeover needs an active market. -/
theorem takeover {h : Hit} (done : TakeoverDone.Done h) (sane : Sane h.before h.pid h.dex) :
    Kept h.m.oiLong h.m.rawBasisLong h.m'.oiLong h.m'.rawBasisLong ∧
    Kept h.m.oiShort h.m.rawBasisShort h.m'.oiShort h.m'.rawBasisShort ∧
    ∀ p, PortfolioOf h.before h.pid h.dex p → p ≠ h.loser → p ≠ h.taker →
      (position h.before p h.market).natAbs ≤ (position h.after p h.market).natAbs := by
  obtain ⟨same, long, short, -⟩ := Percolator.Core.Proofs.TakeoverDone.marketStays done sane
  have l : h.m'.oiLong = h.m.oiLong := by rw [same]
  have s : h.m'.oiShort = h.m.oiShort := by rw [same]
  refine ⟨?_, ?_, fun p is a b => (Percolator.Core.Proofs.TakeoverDone.othersKeepTheirs done sane is a b).1⟩
  · unfold Kept
    rw [l]
    exact Nat.mul_le_mul_left _ (UInt64.le_iff_toNat_le.mp long)
  · unfold Kept
    rw [s]
    exact Nat.mul_le_mul_left _ (UInt64.le_iff_toNat_le.mp short)

/-- **Every accepted Op 11.** -/
theorem op11 (t : TradeOp11.Call) (ok : t.ok) (sane : Sane t.c t.pid t.dex.key) {f : Fill} (mem : f ∈ t.fills) :
    Kept (f.m t.c).oiLong (f.m t.c).rawBasisLong (f.m t.after).oiLong (f.m t.after).rawBasisLong ∧
    Kept (f.m t.c).oiShort (f.m t.c).rawBasisShort (f.m t.after).oiShort (f.m t.after).rawBasisShort :=
  let all := trade (TradeSignedDone.done t ok sane).1 sane mem
  ⟨all.1, all.2.1⟩

/-- **Every accepted Op 23.** -/
theorem op23 (t : TradeOp23.Call) (ok : t.ok) (sane : Sane t.c t.pid t.dex.key) {f : Fill} (mem : f ∈ t.fills) :
    Kept (f.m t.c).oiLong (f.m t.c).rawBasisLong (f.m t.after).oiLong (f.m t.after).rawBasisLong ∧
    Kept (f.m t.c).oiShort (f.m t.c).rawBasisShort (f.m t.after).oiShort (f.m t.after).rawBasisShort :=
  let all := trade (TradeWithMatcherDone.done t ok sane).1 sane mem
  ⟨all.1, all.2.1⟩

/-- **Every accepted Op 15.** -/
theorem op15 (r : TakeoverText.Call) (h : r.Happened) :
    Kept r.hit.m.oiLong r.hit.m.rawBasisLong r.hit.m'.oiLong r.hit.m'.rawBasisLong ∧
    Kept r.hit.m.oiShort r.hit.m.rawBasisShort r.hit.m'.oiShort r.hit.m'.rawBasisShort :=
  let all := takeover (TakeoverCalls.does r h).done h.2
  ⟨all.1, all.2.1⟩

end DeriveShares
#print axioms DeriveShares.trade
#print axioms DeriveShares.takeover
#print axioms DeriveShares.Kept.least
#print axioms DeriveShares.op11
#print axioms DeriveShares.op23
#print axioms DeriveShares.op15
