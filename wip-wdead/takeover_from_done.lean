/- Append this to takeover_text.lean, with `import Percolator.Core.Proofs.TakeoverAllowed` in front: sentences 3 to 8
   and 11 follow, as they are written in the text, once an accepted call gives `Done`. -/
namespace Percolator.Core.Audit.TakeoverText
open LeanSVM.Verify Percolator.Core.Audit.Positions Percolator.Core.Proofs

theorem before_is (r : Call) (a : Bool) : (if a then r.loser.before else r.taker.before) =
    portfolioAt r.c (if a then r.loser.key else r.taker.key) := by cases a <;> rfl
theorem after_is (r : Call) (a : Bool) : (if a then r.loser.after else r.taker.after) =
    portfolioAt r.after (if a then r.loser.key else r.taker.key) := by cases a <;> rfl

/-- The numbers of sentence 1. -/
theorem s1 (does : ∀ r : Call, r.Happened → TakeoverDone.Done r.hit) (r : Call) (h : r.Happened) : let k := r.hit
    k.m.status = STATUS_ACTIVE ∧ Young r.c k.m ∧ Priced r.c r.taker.key ∧ r.CanBeTaken ∧ 0 < k.held ∧
    (k.y.side = SIDE_FLAT ∨ k.y.side = k.x.side) ∧
    (k.qty = k.needed ∨ (k.smallest ≤ k.qty ∧ k.smallest ≤ (k.held - k.qty) / 2)) :=
  TakeoverDone.onlyIf (does r h) h.2

attribute [local irreducible] portfolioAt marketAt positionAt

variable (does : ∀ r : Call, r.Happened → TakeoverDone.Done r.hit)
include does

theorem s3 : TakesWhatIsNeeded := fun r h => TakeoverDone.takesWhatIsNeeded (does r h) h.2
theorem s4 : EveryPieceHelps := fun r h => TakeoverDone.everyPieceHelps (does r h) h.2
theorem s5 : NoTinyPieces := fun r h => TakeoverDone.noTinyPieces (does r h) h.2
theorem s6 : TheFee := by
  intro r h
  have e := TakeoverDone.theFee (does r h) h.2
  have a := before_is r true
  have b := after_is r true
  have c := before_is r false
  have d := after_is r false
  simp only [ite_true, ite_false, Bool.false_eq_true] at a b c d
  dsimp only
  rw [a, b, c, d]
  exact e
theorem s7 : PiecesCostNoMore := by
  intro r s h g next _ _ market loser
  have e := TakeoverDone.piecesCostNoMore (h := r.hit) (g := s.hit) (does r h) (does s g) h.2 g.2 next market loser
  have a := before_is r true
  have b := after_is s true
  simp only [ite_true] at a b
  dsimp only
  rw [a, b]
  exact e
theorem s8 : OnlyThisPositionMoves := fun r h => TakeoverDone.onlyThisPositionMoves (does r h) h.2
theorem s11 : TakerCanCarryIt := by
  intro r h
  have e := TakeoverDone.takerCanCarryIt (does r h) h.2
  have d := after_is r false
  simp only [ite_false, Bool.false_eq_true] at d
  dsimp only
  rw [d]
  exact e
#print axioms s1
#print axioms s3
#print axioms s4
#print axioms s5
#print axioms s6
#print axioms s7
#print axioms s8
#print axioms s11
end Percolator.Core.Audit.TakeoverText
