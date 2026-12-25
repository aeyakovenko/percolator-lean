import Percolator.Proofs.KeepersInv

/-! # One more refresh keeps what holds -/
set_option autoImplicit false

namespace Percolator.Proofs.Keepers
open LeanSVM LeanSVM.Verify LeanSVM.Verify.ConstructiveChainAuto Percolator Percolator.Core Percolator.Core.Audit
open Percolator.Core.Audit.Positions Percolator.Audit.Keepers
open Percolator.Core.Audit.PortfolioText (Call resultOf)
open Percolator.Core.Proofs.Words Percolator.Core.Proofs.PortfolioThen

attribute [local irreducible] positionIn

/-! ### Sums with one place changed -/

theorem over_single {q : Nat → Bool} {f : Nat → Nat} {l : List Nat} {j : Nat} (nodup : l.Nodup) (member : j ∈ l)
    (taken : q j = true) (only : ∀ i ∈ l, q i = true → i = j) : over q f l = f j := by
  rw [over_split (f := f) nodup member taken, over_none, Nat.zero_add]
  intro i mi qi
  simp only [Bool.and_eq_true, bne_iff_ne] at qi
  exact absurd (only i mi qi.1) qi.2

theorem total_single {c : Chain} {k p : Pubkey} {j x : Nat} {f g : Pubkey → Nat → Nat} (small : j < 8)
    (at_ : inMarket c p k j = true) (only : ∀ i < 8, inMarket c p k i = true → i = j) (now : g p j = f p j + x) :
    ∀ {S : List Pubkey}, S.Nodup → p ∈ S → (∀ q ∈ S, q ≠ p → ∀ i < 8, inMarket c q k i = true → g q i = f q i) →
      total c k S g = total c k S f + x
  | [], _, member, _ => by cases member
  | a :: S, nodup, member, same => by
    obtain ⟨fresh, rest⟩ := List.nodup_cons.mp nodup
    have one (h : Pubkey → Nat → Nat) : over (inMarket c p k) (h p) (List.range 8) = h p j :=
      over_single List.nodup_range (List.mem_range.mpr small) at_ fun i m => only i (List.mem_range.mp m)
    rw [total_cons, total_cons]
    by_cases is : a = p
    · subst is
      have : total c k S g = total c k S f := total_congr fun q m i lt h =>
        same q (List.mem_cons_of_mem _ m) (fun e => fresh (e ▸ m)) i lt h
      rw [this, one g, one f, now]
      omega
    · have member : p ∈ S := (List.mem_cons.mp member).resolve_left fun e => is e.symm
      rw [total_single small at_ only now rest member fun q m => same q (List.mem_cons_of_mem _ m)]
      have : over (inMarket c a k) (g a) (List.range 8) = over (inMarket c a k) (f a) (List.range 8) := by
        refine over_congr fun i m => ?_
        split
        · exact same a List.mem_cons_self is i (List.mem_range.mp m) ‹_›
        · rfl
      omega

/-! ### What the start of the run says about a portfolio -/

theorem same_number {α β : Type} (f : α → β) : ∀ {l : List α}, (l.map f).Nodup →
    ∀ a ∈ l, ∀ b ∈ l, f a = f b → a = b
  | [], _, a, member, _, _, _ => by cases member
  | x :: l, nodup, a, ma, b, mb, same => by
    rw [List.map_cons, List.nodup_cons] at nodup
    rcases List.mem_cons.mp ma with rfl | ma <;> rcases List.mem_cons.mp mb with h | mb
    · exact h.symm
    · exact absurd (List.mem_map.mpr ⟨b, mb, same.symm⟩) nodup.1
    · exact absurd (List.mem_map.mpr ⟨a, ma, same.trans (congrArg f h)⟩) nodup.1
    · exact same_number f nodup.2 a ma b mb same

/-- A portfolio of the start chain: no two places hold the same market. -/
theorem one_each {c : Chain} {pid dex p : Pubkey} (sane : Sane c pid dex) (isP : PortfolioOf c pid dex p) {i j : Nat}
    (li : i < 8) (lj : j < 8) (ti : (slot c p i).active ≠ 0) (tj : (slot c p j).active ≠ 0)
    (same : number c p i = number c p j) : i = j := by
  have nodup := (sane.2.1 p isP).2.2.1
  unfold positions at nodup
  have nodup : (((List.range 8).filter fun k => decide ((slot c p k).active ≠ 0)).map
      fun k => (slot c p k).marketId).Nodup := by
    rw [List.filter_map, List.map_map] at nodup
    exact nodup
  have member (k : Nat) (lt : k < 8) (t : (slot c p k).active ≠ 0) :
      k ∈ (List.range 8).filter fun k => decide ((slot c p k).active ≠ 0) :=
    List.mem_filter.mpr ⟨List.mem_range.mpr lt, by simpa using t⟩
  exact same_number _ nodup _ (member i li ti) _ (member j lj tj) (UInt64.toNat_inj.mp same)

theorem mine_slot {c : Chain} {p : Pubkey} {l : Rec.Leg} :
    l ∈ positions c p ↔ ∃ j < 8, slot c p j = l ∧ l.active ≠ 0 := by
  unfold positions slot
  simp only [List.mem_filter, List.mem_map, List.mem_range, decide_eq_true_eq]
  constructor
  · rintro ⟨⟨j, lt, rfl⟩, t⟩
    exact ⟨j, lt, rfl, t⟩
  · rintro ⟨j, lt, rfl, t⟩
    exact ⟨⟨j, lt, rfl⟩, t⟩

theorem sum_mine (c : Chain) (p : Pubkey) (f : Rec.Leg → Nat) :
    PortfolioText.Call.sum f (positions c p) = all c p (fun j => f (slot c p j)) := by
  unfold PortfolioText.Call.sum positions all
  rw [over_filter]
  rfl

/-- What a flat place of a portfolio lacks is nothing. -/
theorem flat_lacks {c : Chain} {pid dex p : Pubkey} (sane : Sane c pid dex) (isP : PortfolioOf c pid dex p) {j : Nat}
    (lt : j < 8) (t : (slot c p j).active ≠ 0) (flat : (slot c p j).side = SIDE_FLAT) :
    mm (slot c p j) (place c p j) = 0 ∧ lacks c p j = 0 ∧ kept c p j = 0 := by
  have member : slot c p j ∈ positions c p := mine_slot.mpr ⟨j, lt, rfl, t⟩
  obtain ⟨-, -, -, -, empty, -⟩ := (sane.2.1 p isP).2.2.2 _ member
  have zero : mm (slot c p j) (place c p j) = 0 := by
    unfold mm
    exact flat_mm (empty.mp flat) _
  unfold lacks kept
  rw [zero]
  omega

/-! ### The greedy filling, a second time -/

theorem fill_again (E L P O a : Nat) (below : O + a ≤ L) :
    min a (E - O) + min (a - min a (E - O)) (E - L + P - (O - min E O)) = min a (E + P - O) := by omega

/-! ### Numbers of a place -/

theorem result_le_raw (m : Rec.Market) (owed : Nat) (l : Rec.Leg) : resultOf m owed l ≤ rawGain m l := by
  unfold resultOf rawGain
  by_cases flat : l.side = SIDE_FLAT
  · simp [flat]
  simp only [flat, ↓reduceIte]
  have scale : (POS_SCALE.toNat : Int) * (K_SCALE.toNat : Int) = ((POS_SCALE.toNat * K_SCALE.toNat : Nat) : Int) := by
    norm_cast
  by_cases up : l.entryK.toNat ≤ (index m l.side).toNat
  · have x : (l.rawBasis.toNat : Int) * ((index m l.side).toNat - l.entryK.toNat) /
        (POS_SCALE.toNat * K_SCALE.toNat) =
        ((l.rawBasis.toNat * ((index m l.side).toNat - l.entryK.toNat) / (POS_SCALE.toNat * K_SCALE.toNat) : Nat)
          : Int) := by
      rw [Int.natCast_ediv, Int.natCast_mul, Int.ofNat_sub up, scale]
    rw [x]
    generalize l.rawBasis.toNat * ((index m l.side).toNat - l.entryK.toNat) / (POS_SCALE.toNat * K_SCALE.toNat) = g
    omega
  · have x : (l.rawBasis.toNat : Int) * ((index m l.side).toNat - l.entryK.toNat) /
        (POS_SCALE.toNat * K_SCALE.toNat) ≤ 0 := by
      refine Int.ediv_nonpos_of_nonpos_of_neg ?_ (by decide)
      exact Int.mul_nonpos_of_nonneg_of_nonpos (by omega) (by omega)
    generalize (l.rawBasis.toNat : Int) * ((index m l.side).toNat - l.entryK.toNat) /
      (POS_SCALE.toNat * K_SCALE.toNat) = g at x ⊢
    have zero : (index m l.side).toNat - l.entryK.toNat = 0 := by omega
    simp only [zero, Nat.mul_zero, Nat.zero_div]
    omega

/-- A position that was settled at the index of the market has no result. -/
theorem result_zero {m : Rec.Market} {owed : Nat} {l : Rec.Leg}
    (settled : l.side ≠ SIDE_FLAT → l.entryK = index m l.side) : resultOf m owed l = 0 := by
  unfold resultOf
  by_cases flat : l.side = SIDE_FLAT
  · simp [flat]
  simp only [flat, ↓reduceIte]
  rw [settled flat, Int.sub_self, Int.mul_zero, Int.zero_ediv]
  omega

/-- What a market holds does not change what it says about margins, indexes and status. -/
theorem money_only {m m' : Rec.Market} (h : OnlyMoneyMoved m m') (l : Rec.Leg) (owed : Nat) :
    resultOf m' owed l = resultOf m owed l ∧ mm l m' = mm l m ∧ im l m' = im l m ∧
    index m' l.side = index m l.side ∧ m'.status = m.status ∧ rawGain m' l = rawGain m l := by
  unfold OnlyMoneyMoved at h
  rw [h]
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem OnlyMoneyMoved.trans {a b c : Rec.Market} (x : OnlyMoneyMoved a b) (y : OnlyMoneyMoved b c) :
    OnlyMoneyMoved a c := by
  unfold OnlyMoneyMoved at *
  rw [y, x]

end Percolator.Proofs.Keepers
