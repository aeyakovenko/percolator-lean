import Percolator.Core.Audit.ClearPosition
import Percolator.Core.Proofs.Booked
import LeanSVM.Verify.Hygiene

/-! `ClosesOnePosition` of the ClearPosition page, with its old text, from the same sentence without its money clause and
from `OnlyIf`.
The lemmas of `Booked` speak of any records. -/
set_option autoImplicit false

namespace Percolator.Core.Derive.OldClearMoney
open LeanSVM LeanSVM.Verify Percolator Percolator.Core Percolator.Core.Audit Percolator.Core.Audit.Positions
open Percolator.Core.Audit.ClearPosition Percolator.Core.Proofs.Booked

def OldClosesOnePosition : Prop := ∀ r : Call, r.Happened →
  (∃ l, OnlyDeadOrWindingDown r l ∧ MyMoneyIsFree r l ∧ OthersKeepTheirs r l) ∧
  (∀ dex vault, vault ∉ [r.mkt.key, r.pfl.key] → MoneyBooked r.pid dex vault [r.mkt.key, r.pfl.key] r.c r.after) ∧
  MarketOf r.after r.pid r.dex r.mkt.key ∧ PortfolioOf r.after r.pid r.dex r.pfl.key ∧
  r.mkt.OnlyDataChanges ∧ r.pfl.OnlyDataChanges ∧ r.OnlyChanges [r.mkt.key, r.pfl.key] ∧ Sane r.after r.pid r.dex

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

theorem sum_places (f : Rec.Leg → UInt64) (data : ByteArray) (ls : List Nat) :
    (ls.map fun j => let l := positionIn data j; if l.active = 0 then 0 else (f l).toNat).sum =
      (((ls.map (positionIn data)).filter (·.active ≠ 0)).map fun l => (f l).toNat).sum := by
  induction ls with
  | nil => rfl
  | cons j ls ih =>
    dsimp only at ih ⊢
    by_cases z : (positionIn data j).active = 0
    · simp only [List.map_cons, List.sum_cons, List.filter_cons, z, ih]
      simp
    · simp only [List.map_cons, List.sum_cons, List.filter_cons, z, ih]
      simp [z]

/-- The locked money in the header is the sum over the positions. -/
theorem locked {c : Chain} {pid dex p : Pubkey} (sane : Sane c pid dex) (is : PortfolioOf c pid dex p) :
    (portfolioAt c p).totalLockedMm.toNat = ((positions c p).map (·.lockedMm.toNat)).sum :=
  (sane.2.1 p is).1.1.trans (sum_places Rec.Leg.lockedMm _ (List.range 8))

theorem drop (key : Rec.Leg → UInt64) (l : Rec.Leg) : ∀ A : List Rec.Leg, (A.map key).Nodup → l ∈ A →
    (A.map fun a => if key a = key l then 0 else a.lockedMm.toNat).sum + l.lockedMm.toNat =
      (A.map (·.lockedMm.toNat)).sum
  | [], _, m => nomatch m
  | a :: A, once, m => by
    rw [List.map_cons, List.nodup_cons] at once
    rcases List.mem_cons.mp m with rfl | m
    · have rest : (A.map fun a => if key a = key l then 0 else a.lockedMm.toNat) = A.map (·.lockedMm.toNat) :=
        List.map_congr_left fun a at_ => ite_eq_right fun e => once.1 (List.mem_map.mpr ⟨a, at_, e⟩)
      simp only [List.map_cons, List.sum_cons, rest, ↓reduceIte]
      omega
    · have ne : key a ≠ key l := fun e => once.1 (List.mem_map.mpr ⟨l, m, e.symm⟩)
      have := drop key l A once.2 m
      simp only [List.map_cons, List.sum_cons, ite_eq_right ne]
      omega

/-- One position goes, or stays without locked money: the sum of the locks falls by its lock. -/
theorem one_less (A B : List Rec.Leg) (l flat : Rec.Leg) (P : Prop) (onceA : (A.map (·.marketId)).Nodup)
    (onceB : (B.map (·.marketId)).Nodup) (mine : l ∈ A) (id : flat.marketId = l.marketId) (none : flat.lockedMm = 0)
    (now : ∀ x, x ∈ B ↔ (x ∈ A ∧ x.marketId ≠ l.marketId) ∨ (x = flat ∧ P)) :
    (B.map (·.lockedMm.toNat)).sum + l.lockedMm.toNat = (A.map (·.lockedMm.toNat)).sum := by
  rw [sum_match (·.marketId) (·.lockedMm.toNat) (fun a => if a.marketId = l.marketId then 0 else a.lockedMm.toNat)
    B A onceB onceA (fun b m => ?_) (fun a m no => ?_)]
  · exact drop (·.marketId) l A onceA mine
  · rcases (now b).mp m with ⟨old, ne⟩ | ⟨same, -⟩
    · exact ⟨b, old, rfl, (ite_eq_right ne).symm⟩
    · subst same
      refine ⟨l, mine, id.symm, ?_⟩
      rw [none, ite_eq_left rfl]
      rfl
  · have ne : a.marketId ≠ l.marketId := fun e => no (ite_eq_left e)
    exact ⟨a, (now a).mpr (.inl ⟨m, ne⟩), rfl⟩

theorem closesOnePosition (new : ClosesOnePosition) (onlyIf : ClearPosition.OnlyIf) : OldClosesOnePosition := by
  intro r h
  have all := new r h
  obtain ⟨⟨l, dead, free, others⟩, isM', isP', mkt, pfl, only, sane'⟩ := new r h
  refine ⟨all.1, fun dex vault apart => ?_, isM', isP', mkt, pfl, only, sane'⟩
  have same (k : Pubkey) (no : k ∉ [r.mkt.key, r.pfl.key]) := r.after_of_onlyChanges h.1 only no
  have isM := dead.2.1
  have mine := dead.2.2.1
  have record := (onlyIf.1 r h.1).2.2.2.2.1
  have isP : PortfolioOf r.c r.pid r.dex r.pfl.key := ⟨record.2.1, record.2.2.1, record.2.2.2, rfl⟩
  have onceA := (h.2.2.1 _ isP).2.2.1
  have sums := one_less _ _ l
    { l with side := SIDE_FLAT, rawBasis := 0, lockedMm := 0, cachedMm := 0, cachedIm := 0 } _ onceA
    (sane'.2.1 _ isP').2.2.1 mine rfl rfl free.2.2
  have lockedOld := locked h.2 isP
  have lockedNew := locked sane' isP'
  have capital := free.1
  refine ⟨?_, fun k no => owedBy_same (same k no)⟩
  have still : tokens r.after vault = tokens r.c vault := by
    unfold tokens
    rw [same vault apart]
  rw [still]
  refine congrArg (· + _) ?_
  have market := others.1
  change marketAt r.after r.mkt.key = _ at market
  simp only [owedByAll, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  rw [owedBy_market isM, owedBy_market isM', owedBy_portfolio isP, owedBy_portfolio isP', market]
  change (portfolioAt r.after r.pfl.key).capital.toNat = (portfolioAt r.c r.pfl.key).capital.toNat + _ at capital
  by_cases e : r.dex = dex
  · simp only [ite_eq_left e]
    change r.m.realizedPool.toNat + r.m.insurance.toNat + r.m.rewardAccrued.toNat + r.m.buffer.toNat + _ =
      r.m.realizedPool.toNat + r.m.insurance.toNat + r.m.rewardAccrued.toNat + r.m.buffer.toNat + _
    omega
  · simp only [ite_eq_right e]

end Percolator.Core.Derive.OldClearMoney

#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Core.Derive.OldClearMoney."
