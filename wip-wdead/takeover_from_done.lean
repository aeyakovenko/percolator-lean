/- Append this to takeover_text.lean, with `import Percolator.Core.Proofs.TakeoverAlways` and
   `import Percolator.Core.Proofs.TakeoverKept` in front: sentences 3 to 8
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
/-- An allowed call names one of the passed markets, and two different portfolios. -/
theorem named (r : Call) (a : r.TheseAccounts) (one : r.asked.length = 1) :
    MarketOf r.c r.pid r.dex.key r.hit.market ∧ r.hit.loser ≠ r.hit.taker := by
  obtain ⟨-, distinct, -, -, -, -, -, -, all, -⟩ := a
  constructor
  · obtain ⟨x, e⟩ := List.length_eq_one_iff.mp one
    have m : r.hit.market = x.1 := by
      unfold Call.hit
      rw [e]
      rfl
    have mem : x ∈ r.asked := by rw [e]; exact List.mem_singleton_self _
    unfold Call.asked at mem
    obtain ⟨⟨k, i⟩, hk, rfl⟩ := List.mem_map.mp (List.mem_filter.mp mem).1
    rw [m]
    exact all _ (List.mem_map.mpr ⟨k, List.fst_mem_of_mem_zipIdx hk, rfl⟩)
  · intro e
    change r.loser.key = r.taker.key at e
    have d : (r.metas.map (·.key)).Nodup := distinct
    have long : 4 ≤ r.metas.length := r.enough
    have k1 : r.loser.key = (r.metas.map (·.key))[1]'(by simp; omega) := by
      rw [List.getElem_map]
      rfl
    have k2 : r.taker.key = (r.metas.map (·.key))[2]'(by simp; omega) := by
      rw [List.getElem_map]
      rfl
    rw [k1, k2] at e
    exact absurd ((List.Nodup.getElem_inj d).mp e) (by decide)

/-- The numbers of sentence 2: in a call as sentence 2 describes it, the calculation accepts. Without `rate` this is
    false: a fee above 100% can overflow. -/
theorem s2 (r : Call) (vault : Pubkey) (sane : Sane r.c r.pid r.dex.key)
    (covers : VaultCovers r.c r.pid r.dex.key vault)
    (a : r.Allowed) (t : r.TakerIsReady) (legs : r.hit.m.activeLegs.toNat < 2 ^ 63)
    (rate : r.hit.m.liqFeeBps.toNat ≤ 10 ^ 4) {gains other : UInt64}
    (gainsAre : gains.toNat = min (r.hit.gains r.hit.loser) (2 ^ 64 - 1)) :
    ∃ x, (Impl.Takeover.takeOver (TradeDone.termsOf r.hit.m) r.hit.m.liqFeeBps r.hit.asks gains true other
      (TradeDone.bookOf r.hit.m) (TradeDone.read r.c r.hit.loser r.hit.market)
      (TradeDone.read r.c r.hit.taker r.hit.market)
      (TradeDone.purseOf r.c r.hit.loser) (TradeDone.purseOf r.c r.hit.taker)).eval = .ok x := by
  obtain ⟨isM, two⟩ := named r a.1 a.2.2.1
  obtain ⟨⟨-, -, -, -, -, -, is1, is2, -⟩, -, -, -, -, up1, up2, -, young, -, can, contract, -, rule⟩ := a
  exact TakeoverDone.neverRefused (h := r.hit) sane covers two is1 is2 isM up1 young.1 up2 can.1 can.2.1 can.2.2
    contract rule ⟨t.1, t.2.2.1, t.2.2.2⟩ legs rate gainsAre
#print axioms s2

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

/- 9 and 10, as written in the text (wrip): -/
namespace Percolator.Core.Audit.TakeoverText
open LeanSVM.Verify Percolator.Core.Audit.Positions Percolator.Core.Proofs
attribute [local irreducible] portfolioAt marketAt positionAt
variable (does : ∀ r : Call, r.Happened → TakeoverDone.Done r.hit)
include does
theorem s9 : MarketStays := fun r h => TakeoverDone.marketStays (does r h) h.2
theorem s10 : OthersKeepTheirs := fun r h _ is nl nt => TakeoverDone.othersKeepTheirs (does r h) h.2 is nl nt
#print axioms s9
#print axioms s10
end Percolator.Core.Audit.TakeoverText
