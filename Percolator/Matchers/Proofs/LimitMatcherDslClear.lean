import Percolator.Matchers.Proofs.LimitMatcherDslBytes

set_option autoImplicit false
set_option linter.unusedSimpArgs false

/-! `clearAllOrdersLoop` leaves exactly the all-zero order table, whatever the slots held before. -/

namespace Percolator.LimitMatcher.DslEq

open LeanSVM LeanSVM.Input LeanSVM.Math LeanSVM.CPI Percolator Percolator.LimitMatcher

/-- `s` with the `len` bytes starting at `lo` zeroed. -/
def zeroed (s : SvmState) (lo : UInt64) (len : Nat) : SvmState :=
  { s with mem := fun x => if (x - lo).toNat < len then 0 else s.mem x }

theorem near_iff (x a : UInt64) :
    (x - a).toNat < 8 ↔ x = a ∨ x = a + 1 ∨ x = a + 2 ∨ x = a + 3 ∨ x = a + 4 ∨ x = a + 5 ∨ x = a + 6 ∨
      x = a + 7 := by
  have key : ∀ k : UInt64, x = a + k ↔ (x - a).toNat = k.toNat := by
    intro k
    rw [UInt64.toNat_inj]
    constructor
    · rintro rfl
      rw [UInt64.add_comm, UInt64.add_sub_cancel]
    · intro h
      rw [← h, UInt64.add_comm, UInt64.sub_add_cancel]
  have key0 : x = a ↔ (x - a).toNat = 0 := by
    have h := key 0
    rw [UInt64.add_zero] at h
    exact h
  rw [key0, key 1, key 2, key 3, key 4, key 5, key 6, key 7]
  simp only [UInt64.toNat_ofNat]
  omega

theorem mem_writeU64_zero (s : SvmState) (a : UInt64) :
    s.writeU64 a 0 = zeroed s a 8 := by
  have eta : s.writeU64 a 0 = { s with mem := (s.writeU64 a 0).mem } := rfl
  rw [eta]
  unfold zeroed
  congr 1
  funext x
  have e : a + 4 + 1 = a + 5 ∧ a + 4 + 2 = a + 6 ∧ a + 4 + 2 + 1 = a + 7 ∧ a + 2 + 1 = a + 3 := by
    refine ⟨?_, ?_, ?_, ?_⟩
    all_goals
      simp only [UInt64.add_assoc]
      rfl
  unfold SvmState.writeU64 SvmState.writeU32 SvmState.writeU16 SvmState.writeU8
  have e7 : a + 6 + 1 = a + 7 := by
    rw [UInt64.add_assoc]
    rfl
  simp only [e.1, e.2.1, e.2.2.1, e.2.2.2, e7, near_iff, beq_iff_eq]
  repeat' split
  all_goals first
    | rfl
    | (exfalso
       simp_all)

theorem zeroWords_eq (base : Ptr) :
    ∀ (n : Nat), 8 * n < 2 ^ 64 → ∀ (off : UInt64) (s : SvmState),
      zeroWords base off (UInt64.ofNat n) s = .ok () (zeroed s (base + off) (8 * n))
  | 0, _, off, s => by
    rw [zeroWords.eq_def]
    have : zeroed s (base + off) (8 * 0) = s := by
      unfold zeroed
      simp
    rw [this]
    rfl
  | n + 1, hn, off, s => by
    have hNe : (UInt64.ofNat (n + 1) == 0) = false := beq_eq_false_iff_ne.mpr fun h => by
      have hNat := congrArg UInt64.toNat h
      rw [UInt64.toNat_ofNat_of_lt' (show n + 1 < 2 ^ 64 by omega)] at hNat
      exact Nat.succ_ne_zero n hNat
    have hSub : UInt64.ofNat (n + 1) - 1 = UInt64.ofNat n := by
      rw [UInt64.ofNat_add]
      exact UInt64.add_sub_cancel _ _
    have step : zeroWords base off (UInt64.ofNat (n + 1)) s =
        zeroWords base (off + 8) (UInt64.ofNat n) (s.writeU64 (base + off) 0) := by
      rw [zeroWords.eq_def]
      simp only [hNe, Bool.false_eq_true, ↓reduceDIte, hSub]
      rfl
    rw [step, zeroWords_eq base n (by omega), mem_writeU64_zero]
    congr 1
    unfold zeroed
    congr 1
    funext x
    have e : x - (base + (off + 8)) = x - (base + off) - 8 := by
      rw [← UInt64.add_assoc]
      apply UInt64.toBitVec_inj.mp
      simp only [UInt64.toBitVec_sub, UInt64.toBitVec_add]
      exact (BitVec.sub_sub _ _ _).symm
    simp only [e, UInt64.toNat_sub, show (8 : UInt64).toNat = 8 from rfl]
    have hlt := (x - (base + off)).toNat_lt
    simp only [UInt64.toNat_sub] at hlt
    by_cases h1 : (2 ^ 64 - 8 + (2 ^ 64 - (base + off).toNat + x.toNat) % 2 ^ 64) % 2 ^ 64 < 8 * n
    · rw [ite_eq_left h1, ite_eq_left (by omega)]
    · rw [ite_eq_right h1]
      by_cases h2 : (2 ^ 64 - (base + off).toNat + x.toNat) % 2 ^ 64 < 8
      · rw [ite_eq_left h2, ite_eq_left (by omega)]
      · rw [ite_eq_right h2, ite_eq_right (by omega)]

/-- One `clearOrderSlot` either leaves the other slots alone or rewrites the `ocoLink` of a live partner. -/
theorem clearOrderSlot_eq (d i : Ptr) (s : SvmState) :
    ∃ t, (t = s ∨ ∃ j : UInt64, j < MAX_ORDERS ∧ j ≠ i ∧ s.mem (orderPtrAt d j) ≠ 0 ∧
        t = s.writeU8 (orderPtrAt d j + 4) OCO_NONE) ∧
      clearOrderSlot d i s = .ok () (zeroed t (orderPtrAt d i) 80) := by
  have tail : ∀ t : SvmState, zeroWords (orderPtrAt d i) 0 (BookOff.orderStride >>> 3) t =
      .ok () (zeroed t (orderPtrAt d i) 80) := by
    intro t
    have h := zeroWords_eq (orderPtrAt d i) 10 (by decide) 0 t
    rw [UInt64.add_zero] at h
    exact h
  have load : ∀ {β : Type} (a : Ptr) (f : UInt8 → SolanaM β) (t : SvmState),
      (rawLoadU8 a >>= f) t = f (t.mem a) t := fun _ _ _ => rfl
  have store : ∀ {β : Type} (a : Ptr) (v : UInt8) (f : Unit → SolanaM β) (t : SvmState),
      (rawStoreU8 a v >>= f) t = f () (t.writeU8 a v) := fun _ _ _ _ => rfl
  unfold clearOrderSlot
  simp only [loadU8, storeU8, OrdOff.active, OrdOff.ocoLink, UInt64.add_zero, load, store, ite_app]
  split
  · split
    · rename_i hA hB
      split
      · rename_i hC
        simp only [Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne] at hB
        refine ⟨_, Or.inr ⟨_, hB.1, hB.2, ?_, rfl⟩, tail _⟩
        simp only [Bool.and_eq_true, bne_iff_ne] at hC
        exact hC.1
      · exact ⟨s, Or.inl rfl, tail s⟩
    · exact ⟨s, Or.inl rfl, tail s⟩
  · exact ⟨s, Or.inl rfl, tail s⟩

/-- Byte offset of slot `j` from the order table's base. -/
theorem slot_off (d : Ptr) (j : UInt64) (hj : j.toNat < 8) :
    ∃ c : UInt64, c.toNat = 80 * j.toNat ∧ orderPtrAt d j = d + BookOff.ordersBase + c := by
  refine ⟨j * BookOff.orderStride, ?_, rfl⟩
  have h80 : BookOff.orderStride.toNat = 80 := rfl
  rw [UInt64.toNat_mul, h80, Nat.mod_eq_of_lt (by omega), Nat.mul_comm]

theorem toNat_sub_slot (x B c : UInt64) :
    (x - (B + c)).toNat = (2 ^ 64 - c.toNat + (x - B).toNat) % 2 ^ 64 := by
  have e : x - (B + c) = x - B - c := by
    apply UInt64.toBitVec_inj.mp
    simp only [UInt64.toBitVec_sub, UInt64.toBitVec_add]
    exact (BitVec.sub_sub _ _ _).symm
  rw [e, UInt64.toNat_sub]

/-- With the first `k` slots already zero, the rest of the loop ends in the all-zero table. -/
theorem clearLoop_from (d : Ptr) (s : SvmState) :
    ∀ (n k : Nat), k + n = 8 → ∀ s' : SvmState, s' = { s with mem := s'.mem } →
      (∀ x, (x - (d + BookOff.ordersBase)).toNat < 80 * k → s'.mem x = 0) →
      (∀ x, ¬ (x - (d + BookOff.ordersBase)).toNat < 640 → s'.mem x = s.mem x) →
      clearAllOrdersLoop d (UInt64.ofNat k) s' = .ok () (zeroed s (d + BookOff.ordersBase) 640)
  | 0, k, hk, s', hs, hz, ho => by
    obtain rfl : k = 8 := by omega
    have e : s' = zeroed s (d + BookOff.ordersBase) 640 := by
      rw [hs]
      unfold zeroed
      congr 1
      funext x
      split
      · rename_i h
        exact hz x h
      · rename_i h
        exact ho x h
    rw [clearAllOrdersLoop.eq_def, dite_eq_right (show ¬ UInt64.ofNat 8 < MAX_ORDERS by decide), ← e]
    rfl
  | n + 1, k, hk, s', hs, hz, ho => by
    have hkNat : (UInt64.ofNat k).toNat = k := UInt64.toNat_ofNat_of_lt' (show k < 2 ^ 64 by omega)
    have hlt : UInt64.ofNat k < MAX_ORDERS := by
      rw [UInt64.lt_iff_toNat_lt, hkNat]
      change k < 8
      omega
    have hNext : UInt64.ofNat k + 1 = UInt64.ofNat (k + 1) := (UInt64.ofNat_add k 1).symm
    obtain ⟨t, ht, hc⟩ := clearOrderSlot_eq d (UInt64.ofNat k) s'
    obtain ⟨c, hcNat, hcPtr⟩ := slot_off d (UInt64.ofNat k) (by omega)
    rw [hkNat] at hcNat
    have htf : t = { s with mem := t.mem } := by
      rcases ht with rfl | ⟨j, _, _, _, rfl⟩
      · exact hs
      · rw [hs]
        rfl
    have htm : ∀ x, ((x - (d + BookOff.ordersBase)).toNat < 80 * k ∨
        ¬ (x - (d + BookOff.ordersBase)).toNat < 640) → t.mem x = s'.mem x := by
      intro x hx
      rcases ht with rfl | ⟨j, hj, hne, hlive, rfl⟩
      · rfl
      have hj8 : j.toNat < 8 := UInt64.lt_iff_toNat_lt.mp hj
      obtain ⟨cj, hjNat, hjPtr⟩ := slot_off d j hj8
      have hjk : k < j.toNat := by
        rcases Nat.lt_trichotomy j.toNat k with h | h | h
        · refine absurd (hz (orderPtrAt d j) ?_) hlive
          rw [hjPtr, UInt64.add_comm, UInt64.add_sub_cancel, hjNat]
          omega
        · exact absurd (UInt64.toNat_inj.mp (h.trans hkNat.symm)) hne
        · exact h
      have hx4 : x ≠ orderPtrAt d j + 4 := by
        intro h
        have hoff : (x - (d + BookOff.ordersBase)).toNat = 80 * j.toNat + 4 := by
          have e : x - (d + BookOff.ordersBase) = cj + 4 := by
            rw [h, hjPtr, UInt64.add_assoc, UInt64.add_comm, UInt64.add_sub_cancel]
          rw [e, UInt64.toNat_add, hjNat, show (4 : UInt64).toNat = 4 from rfl, Nat.mod_eq_of_lt (by omega)]
        omega
      exact ite_eq_right (fun h => hx4 (beq_iff_eq.mp h))
    have ih := clearLoop_from d s n (k + 1) (by omega) (zeroed t (orderPtrAt d (UInt64.ofNat k)) 80)
      (by
        unfold zeroed
        rw [htf])
      (by
        intro x hx
        show (if _ then _ else _) = _
        split
        · rfl
        rename_i hOut
        rw [hcPtr, toNat_sub_slot, hcNat] at hOut
        have hb := (x - (d + BookOff.ordersBase)).toNat_lt
        have hxk : (x - (d + BookOff.ordersBase)).toNat < 80 * k := by omega
        rw [htm x (Or.inl hxk)]
        exact hz x hxk)
      (by
        intro x hx
        show (if _ then _ else _) = _
        have hb := (x - (d + BookOff.ordersBase)).toNat_lt
        rw [ite_eq_right (by
          rw [hcPtr, toNat_sub_slot, hcNat]
          have mod : (2 ^ 64 - 80 * k + (x - (d + BookOff.ordersBase)).toNat) % 2 ^ 64 =
              (x - (d + BookOff.ordersBase)).toNat - 80 * k := by
            rw [show 2 ^ 64 - 80 * k + (x - (d + BookOff.ordersBase)).toNat =
              (x - (d + BookOff.ordersBase)).toNat - 80 * k + 2 ^ 64 by omega, Nat.add_mod_right,
              Nat.mod_eq_of_lt (by omega)]
          rw [mod]
          omega), htm x (Or.inr hx)]
        exact ho x hx)
    rw [clearAllOrdersLoop.eq_def, dite_eq_left hlt]
    show SolanaM.bind _ _ s' = _
    unfold SolanaM.bind
    rw [hc]
    dsimp only
    rw [hNext]
    exact ih

theorem clearAllOrdersLoop_eq (d : Ptr) (s : SvmState) :
    clearAllOrdersLoop d 0 s = zeroWords (d + BookOff.ordersBase) 0 (UInt64.ofNat 80) s := by
  have h := zeroWords_eq (d + BookOff.ordersBase) 80 (by decide) 0 s
  rw [UInt64.add_zero] at h
  rw [h]
  exact clearLoop_from d s 8 0 rfl s rfl (fun x hx => absurd hx (Nat.not_lt_zero _)) (fun _ _ => rfl)

end Percolator.LimitMatcher.DslEq
