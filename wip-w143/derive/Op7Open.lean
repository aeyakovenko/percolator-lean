import Percolator.Core.Audit.WithdrawCollateral
import LeanSVM.Verify.PromiseHandler

/-! The three old promises of Op 7, restated for the new entry, follow from the nine new sentences alone. The clauses
about the sums in the dex record have no subject any more (#386). -/
namespace Percolator.Scratch
open LeanSVM LeanSVM.Verify Percolator Percolator.Core Percolator.Core.Impl
open Percolator.Core.Audit Percolator.Core.Audit.Positions Percolator.Core.Audit.Withdraw

theorem foldl_le {f g : Nat → Nat → Nat} : ∀ {l : List Nat} {a b : Nat},
    (∀ j ∈ l, ∀ x y, x ≤ y → f x j ≤ g y j) → a ≤ b → l.foldl f a ≤ l.foldl g b
  | [], _, _, _, h => h
  | j :: l, _, _, step, h => foldl_le (l := l) (fun i hi => step i (.tail _ hi)) (step j (.head _) _ _ h)

def openLeg (l : Rec.Leg) : Bool := l.active != 0 && l.side != SIDE_FLAT
def legExpIm (l : Rec.Leg) (m : Rec.Market) : Nat := marginNeeded l m m.imBps
def openIm (c : Chain) (data : ByteArray) : Nat := (List.range MAX_LEGS.toNat).foldl (fun acc j =>
  let l := positionIn data j
  if openLeg l then acc + legExpIm l (marketAt c l.market) else acc) 0
def oldSum (f : Rec.Leg → UInt64) (data : ByteArray) : Nat := (List.range MAX_LEGS.toNat).foldl (fun acc j =>
  let l := positionIn data j
  if l.active = 0 then acc else acc + (f l).toNat) 0

theorem oldSum_eq (f : Rec.Leg → UInt64) (data : ByteArray) : oldSum f data = sumOf f data := by
  have all : ∀ (xs : List Nat) (a : Nat), xs.foldl (fun acc j =>
      let l := positionIn data j
      if l.active = 0 then acc else acc + (f l).toNat) a = a + (xs.map fun j =>
        let l := positionIn data j
        if l.active = 0 then 0 else (f l).toNat).sum := by
    intro xs
    induction xs with
    | nil => exact fun _ => rfl
    | cons x xs ih =>
      intro a
      rw [List.foldl_cons, ih, List.map_cons, List.sum_cons]
      dsimp only
      split
      · omega
      · omega
  exact (all _ 0).trans (Nat.zero_add _)

theorem unsigned (P : Promises) (d : Call)
    (bad : d.pfl.before.owner ∉ d.sg ∨ 9 ≤ d.ix.size ∧ (d.amount = 0 ∨ d.pfl.before.capital < d.amount ∨
      (d.pfl.before.capital - d.amount).toNat + d.pfl.before.totalLockedMm.toNat < d.pfl.before.totalIm.toNat)) :
    ¬ d.ok ∧ d.after.accts = d.c.accts := by
  have no : ¬ d.ok := by
    intro ok
    obtain ⟨⟨-, -, -, -, -, -, -, -, owner, signed, -, -, -, -, -, some_, enough, -⟩, margin, -⟩ := P.1.1 d ok
    rcases bad with no | ⟨-, zero | short | low⟩
    · exact no (owner ▸ signed)
    · exact absurd (zero ▸ some_ : (0 : UInt64) < 0) (by decide)
    · exact absurd enough (UInt64.not_le.mpr short)
    · have b := UInt64.toNat_sub_of_le d.pfl.before.capital d.amount enough
      have e := UInt64.le_iff_toNat_le.mp enough
      unfold Call.stays at margin
      omega
  exact ⟨no, congrArg _ (d.refused no)⟩

theorem marks (P : Promises) (d : Call) (ok : d.ok) :
    d.pfl.old.owner = d.pid ∧ d.pfl.old.data.size = Rec.Portfolio.accountSize.toNat ∧ d.pfl.before.dex = d.dex.key ∧
    (∀ j < MAX_LEGS.toNat, openLeg (positionIn d.pfl.old.data j) = true → (positionIn d.pfl.old.data j).cachedIm.toNat =
      legExpIm (positionIn d.pfl.old.data j) (marketAt d.c (positionIn d.pfl.old.data j).market)) ∧
    (SumsExact d.pfl.old.data → openIm d.c d.pfl.old.data ≤
      (d.pfl.before.capital - d.amount).toNat + d.pfl.before.totalLockedMm.toNat) := by
  obtain ⟨⟨-, -, -, -, -, -, isPfl, dexIs, -, -, -, -, -, -, -, -, enough, -⟩, margin, settled, -⟩ := P.1.1 d ok
  have im : ∀ j < MAX_LEGS.toNat, openLeg (positionIn d.pfl.old.data j) = true →
      (positionIn d.pfl.old.data j).cachedIm.toNat = legExpIm (positionIn d.pfl.old.data j)
        (marketAt d.c (positionIn d.pfl.old.data j).market) := by
    intro j hj isOpen
    unfold openLeg at isOpen
    simp only [Bool.and_eq_true, bne_iff_ne] at isOpen
    exact (settled _ (List.mem_filter.mpr ⟨List.mem_map_of_mem (List.mem_range.mpr hj),
      decide_eq_true isOpen.1⟩) isOpen.2).2.2
  refine ⟨isPfl.2.1, isPfl.2.2.1, dexIs, im, fun exact_ => ?_⟩
  have sums : openIm d.c d.pfl.old.data ≤ oldSum Rec.Leg.cachedIm d.pfl.old.data := by
    unfold openIm oldSum
    refine foldl_le (fun j hj x y le => ?_) (Nat.le_refl 0)
    have small := List.mem_range.mp hj
    dsimp only
    by_cases isOpen : openLeg (positionIn d.pfl.old.data j) = true
    · have active : (positionIn d.pfl.old.data j).active ≠ 0 := by
        intro zero
        simp [openLeg, zero] at isOpen
      rw [ite_eq_left isOpen, ite_eq_right active, im j small isOpen]
      omega
    · rw [ite_eq_right isOpen]
      split
      · exact le
      · omega
  have total : d.pfl.before.totalIm.toNat = oldSum Rec.Leg.cachedIm d.pfl.old.data :=
    exact_.2.2.1.trans (oldSum_eq _ _).symm
  have less := UInt64.toNat_sub_of_le d.pfl.before.capital d.amount enough
  have fit := UInt64.le_iff_toNat_le.mp enough
  unfold Call.stays at margin
  omega

theorem books (P : Promises) (d : Call) (ok : d.ok) (funded : FundedTransfer d.vault.old d.dest.old d.amount) :
    0 < d.amount ∧ d.pfl.before.owner = d.owner.key ∧ d.owner.key ∈ d.sg ∧ d.amount ≤ d.pfl.before.capital ∧
    d.pfl.before.totalIm.toNat ≤ (d.pfl.before.capital - d.amount).toNat + d.pfl.before.totalLockedMm.toNat ∧
    d.vault.key = d.dex.before.vaultPda ∧ d.mint.key = d.dex.before.quoteMint ∧ d.token.key = splTokenProgId ∧
    d.vault.old.owner = splTokenProgId ∧ d.dex.new = d.dex.old ∧
    d.pfl.after = { d.pfl.before with capital := d.pfl.before.capital - d.amount } ∧
    (∀ j < MAX_LEGS.toNat, positionIn d.pfl.new.data j = positionIn d.pfl.old.data j) ∧
    (∀ k, k ∉ [d.pfl.key, d.dest.key, d.vault.key] → d.after.acctOrEmpty k = d.c.acctOrEmpty k) ∧
    d.vault.new.splAmount.toNat + d.amount.toNat = d.vault.old.splAmount.toNat ∧
    d.dest.new.splAmount.toNat = d.dest.old.splAmount.toNat + d.amount.toNat := by
  obtain ⟨⟨unique, -, -, -, -, isDex, isPfl, -, owner, signed, vaultIs, mintIs, token, -, -, some_, enough, -⟩, margin,
    -⟩ := P.1.1 d ok
  obtain ⟨-, -, -, pays, arrive, else_, -⟩ := P
  have moved := arrive d ok funded
  have less := UInt64.toNat_sub_of_le d.pfl.before.capital d.amount enough
  have fit := UInt64.le_iff_toNat_le.mp enough
  unfold Call.stays at margin
  have other : ∀ k, k ∉ [d.pfl.key, d.dest.key, d.vault.key] → d.after.acctOrEmpty k = d.c.acctOrEmpty k :=
    fun k h => d.after_of_onlyChanges ok (else_ d ok).1 h
  have size : (d.c.acctOrEmpty d.dex.key).data.size = Rec.Dex.size.toNat := isDex.2.2.1
  have ds : (d.c.acctOrEmpty d.dest.key).data.size = 165 := moved.destination.2.1
  have vs : (d.c.acctOrEmpty d.vault.key).data.size = 165 := moved.source.2.1
  have ps : (d.c.acctOrEmpty d.pfl.key).data.size = Rec.Portfolio.accountSize.toNat := isPfl.2.2.1
  refine ⟨some_, owner, signed, enough, by omega, vaultIs, mintIs, token, moved.source.1, other _ ?_,
    (pays d ok).1, (pays d ok).2.2, other, moved.left, moved.arrived⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]
  refine ⟨fun e => ?_, fun e => ?_, fun e => ?_⟩
  · have same := (congrArg (fun k => (d.c.acctOrEmpty k).data.size) e).symm.trans size
    exact absurd (ps.symm.trans same) (by decide)
  · have same := (congrArg (fun k => (d.c.acctOrEmpty k).data.size) e).symm.trans size
    exact absurd (ds.symm.trans same) (by decide)
  · have same := (congrArg (fun k => (d.c.acctOrEmpty k).data.size) e).symm.trans size
    exact absurd (vs.symm.trans same) (by decide)

end Percolator.Scratch
#print axioms Percolator.Scratch.books
#print axioms Percolator.Scratch.marks
#print axioms Percolator.Scratch.unsigned
