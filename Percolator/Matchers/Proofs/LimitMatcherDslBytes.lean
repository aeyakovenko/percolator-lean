import Percolator.LimitMatcher

/-!
# Percolator.Matchers.Proofs.LimitMatcherDslBytes

Byte-level equalities between the word stores emitted by `Impl/LimitMatcherDsl` and the narrow
stores of the reference handlers, plus the `SolanaM` normalization lemmas used to compare them.
-/
set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace Percolator.LimitMatcher.DslEq

open LeanSVM LeanSVM.Verify LeanSVM.Verify.DslSubWordAndSize

theorem mod32_bit (x : BitVec 64) (i : Nat) (h : i < 64) :
    (x % 4294967296#64)[i] = (decide (i < 32) && x[i]) := by
  rw [← BitVec.getLsbD_eq_getElem, ← BitVec.getLsbD_eq_getElem]
  unfold BitVec.getLsbD
  rw [BitVec.toNat_umod, show (4294967296#64).toNat = 2 ^ 32 from rfl, Nat.testBit_mod_two_pow]

/-- The eight bytes of `readU64` with lane 4 replaced. -/
theorem patch4_bytes (b0 b1 b2 b3 b4 b5 b6 b7 v : UInt8) :
    let w : UInt64 :=
      (b0.toUInt32 ||| (b1.toUInt32 <<< 8) ||| (b2.toUInt32 <<< 16) ||| (b3.toUInt32 <<< 24)).toUInt64 |||
      ((b4.toUInt32 ||| (b5.toUInt32 <<< 8) ||| (b6.toUInt32 <<< 16) ||| (b7.toUInt32 <<< 24)).toUInt64 <<< 32)
    (patchWordU8 w 4 v).toUInt8 = b0 ∧ (patchWordU8 w 4 v >>> 8).toUInt8 = b1 ∧
    (patchWordU8 w 4 v >>> 16).toUInt8 = b2 ∧ (patchWordU8 w 4 v >>> 24).toUInt8 = b3 ∧
    (patchWordU8 w 4 v >>> 32).toUInt8 = v ∧ (patchWordU8 w 4 v >>> 40).toUInt8 = b5 ∧
    (patchWordU8 w 4 v >>> 48).toUInt8 = b6 ∧ (patchWordU8 w 4 v >>> 56).toUInt8 = b7 := by
  intro w
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals
    apply UInt8.toBitVec_inj.mp
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    have h : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 := by omega
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals
      simp [w, patchWordU8, UInt64.toBitVec_toUInt8, UInt32.toBitVec_toUInt64, UInt8.toBitVec_toUInt32,
        UInt8.toBitVec_toUInt64, BitVec.getLsbD_setWidth, BitVec.getLsbD_or, BitVec.getLsbD_and,
        BitVec.getLsbD_shiftLeft, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_not, mod32_bit]

/-- The nested narrowings emitted by `writeU64` are plain byte extractions. -/
theorem narrow_bytes (w : UInt64) :
    w.toUInt32.toUInt16.toUInt8 = w.toUInt8 ∧
    (w.toUInt32.toUInt16 >>> 8).toUInt8 = (w >>> 8).toUInt8 ∧
    (w.toUInt32 >>> 16).toUInt16.toUInt8 = (w >>> 16).toUInt8 ∧
    ((w.toUInt32 >>> 16).toUInt16 >>> 8).toUInt8 = (w >>> 24).toUInt8 ∧
    (w >>> 32).toUInt32.toUInt16.toUInt8 = (w >>> 32).toUInt8 ∧
    ((w >>> 32).toUInt32.toUInt16 >>> 8).toUInt8 = (w >>> 40).toUInt8 ∧
    ((w >>> 32).toUInt32 >>> 16).toUInt16.toUInt8 = (w >>> 48).toUInt8 ∧
    (((w >>> 32).toUInt32 >>> 16).toUInt16 >>> 8).toUInt8 = (w >>> 56).toUInt8 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals
    apply UInt8.toBitVec_inj.mp
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    have h : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 := by omega
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals
      simp [UInt64.toBitVec_toUInt8, UInt32.toBitVec_toUInt64, UInt8.toBitVec_toUInt32, UInt8.toBitVec_toUInt64,
        BitVec.getLsbD_setWidth, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_ushiftRight, mod32_bit]

/-- A lane-4 read-modify-write of the word at `a` is the single byte store at `a + 4`. -/
theorem writeU64_patch4 (s : SvmState) (a : UInt64) (v : UInt8) :
    s.writeU64 a (patchWordU8 (s.readU64 a) 4 v) = s.writeU8 (a + 4) v := by
  have h : let w := patchWordU8 (s.readU64 a) 4 v
      w.toUInt8 = s.mem a ∧ (w >>> 8).toUInt8 = s.mem (a + 1) ∧ (w >>> 16).toUInt8 = s.mem (a + 2) ∧
      (w >>> 24).toUInt8 = s.mem (a + 3) ∧ (w >>> 32).toUInt8 = v ∧ (w >>> 40).toUInt8 = s.mem (a + 4 + 1) ∧
      (w >>> 48).toUInt8 = s.mem (a + 4 + 2) ∧ (w >>> 56).toUInt8 = s.mem (a + 4 + 3) :=
    patch4_bytes (s.mem a) (s.mem (a + 1)) (s.mem (a + 2)) (s.mem (a + 3)) (s.mem (a + 4))
      (s.mem (a + 4 + 1)) (s.mem (a + 4 + 2)) (s.mem (a + 4 + 3)) v
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7⟩ := h
  obtain ⟨n0, n1, n2, n3, n4, n5, n6, n7⟩ := narrow_bytes (patchWordU8 (s.readU64 a) 4 v)
  unfold SvmState.writeU64 SvmState.writeU32 SvmState.writeU16 SvmState.writeU8
  simp only
  congr 1
  funext x
  rw [n0, n1, n2, n3, n4, n5, n6, n7, h0, h1, h2, h3, h4, h5, h6, h7]
  have e3 : a + 2 + 1 = a + 3 := by
    rw [UInt64.add_assoc]
    rfl
  have e6 : a + 4 + 2 + 1 = a + 4 + 3 := by
    rw [UInt64.add_assoc (a + 4)]
    rfl
  rw [e3, e6]
  by_cases c4 : x = a + 4
  · subst c4
    have d1 : (a + 4 == a + 4 + 3) = false := by
      rw [UInt64.add_assoc, beq_eq_false_iff_ne, Ne, UInt64.add_right_inj]
      decide
    have d2 : (a + 4 == a + 4 + 2) = false := by
      rw [UInt64.add_assoc, beq_eq_false_iff_ne, Ne, UInt64.add_right_inj]
      decide
    have d3 : (a + 4 == a + 4 + 1) = false := by
      rw [UInt64.add_assoc, beq_eq_false_iff_ne, Ne, UInt64.add_right_inj]
      decide
    simp only [d1, d2, d3, beq_self_eq_true, Bool.false_eq_true, ↓reduceIte]
  · have hc : (x == a + 4) = false := beq_eq_false_iff_ne.mpr c4
    simp only [hc, Bool.false_eq_true, ↓reduceIte, beq_iff_eq]
    repeat' split
    all_goals simp_all

/-! ### Word 0 of a placed order -/

theorem order_word_bytes (ot mib fl oco : UInt8) :
    let w := Dsl.orderWord0 ot mib fl oco
    w.toUInt8 = 1 ∧ (w >>> 8).toUInt8 = ot ∧ (w >>> 16).toUInt8 = mib ∧ (w >>> 24).toUInt8 = fl ∧
    (w >>> 32).toUInt8 = oco ∧ (w >>> 40).toUInt8 = 0 ∧ (w >>> 48).toUInt8 = 0 ∧ (w >>> 56).toUInt8 = 0 := by
  intro w
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals
    apply UInt8.toBitVec_inj.mp
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    have h : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 := by omega
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals
      simp [w, Dsl.orderWord0, UInt64.toBitVec_toUInt8, UInt8.toBitVec_toUInt64, BitVec.getLsbD_setWidth,
        BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_ushiftRight]

/-- A word write at `a + j` leaves the byte at `a + k` alone when the two ranges do not meet. -/
theorem mem_writeU64_apart (s : SvmState) (a j k v : UInt64)
    (h : ∀ i : UInt64, i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 → k ≠ j + i) :
    (s.writeU64 (a + j) v).mem (a + k) = s.mem (a + k) := by
  have hne : ∀ i : UInt64, i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 →
      (a + k == a + (j + i)) = false := fun i hi =>
    beq_eq_false_iff_ne.mpr fun e => h i hi ((UInt64.add_right_inj a).mp e)
  have e0 : a + j = a + (j + 0) := by rw [UInt64.add_zero]
  have e1 : a + j + 1 = a + (j + 1) := UInt64.add_assoc ..
  have e2 : a + j + 2 = a + (j + 2) := UInt64.add_assoc ..
  have e3 : a + j + 2 + 1 = a + (j + 3) := by
    rw [UInt64.add_assoc, UInt64.add_assoc]
    rfl
  have e4 : a + j + 4 = a + (j + 4) := UInt64.add_assoc ..
  have e5 : a + j + 4 + 1 = a + (j + 5) := by
    rw [UInt64.add_assoc, UInt64.add_assoc]
    rfl
  have e6 : a + j + 4 + 2 = a + (j + 6) := by
    rw [UInt64.add_assoc, UInt64.add_assoc]
    rfl
  have e7 : a + j + 4 + 2 + 1 = a + (j + 7) := by
    rw [UInt64.add_assoc, UInt64.add_assoc, UInt64.add_assoc]
    rfl
  unfold SvmState.writeU64 SvmState.writeU32 SvmState.writeU16 SvmState.writeU8
  simp only
  rw [e7, e6, e5, e4, e3, e2, e1]
  rw [show (a + k == a + j) = false from e0 ▸ hne 0 (Or.inl rfl)]
  simp only [hne 1 (by simp), hne 2 (by simp), hne 3 (by simp), hne 4 (by simp), hne 5 (by simp),
    hne 6 (by simp), hne 7 (by simp), Bool.false_eq_true, ↓reduceIte]

/-- On a word whose three top bytes are already zero, the word write is the five byte stores. -/
theorem writeU64_order (t : SvmState) (a : UInt64) (ot mib fl oco : UInt8)
    (h5 : t.mem (a + 5) = 0) (h6 : t.mem (a + 6) = 0) (h7 : t.mem (a + 7) = 0) :
    t.writeU64 a (Dsl.orderWord0 ot mib fl oco) =
      ((((t.writeU8 a 1).writeU8 (a + 1) ot).writeU8 (a + 2) mib).writeU8 (a + 3) fl).writeU8 (a + 4) oco := by
  obtain ⟨b0, b1, b2, b3, b4, b5, b6, b7⟩ := order_word_bytes ot mib fl oco
  obtain ⟨n0, n1, n2, n3, n4, n5, n6, n7⟩ := narrow_bytes (Dsl.orderWord0 ot mib fl oco)
  have e3 : a + 2 + 1 = a + 3 := by
    rw [UInt64.add_assoc]
    rfl
  have e5 : a + 4 + 1 = a + 5 := by
    rw [UInt64.add_assoc]
    rfl
  have e6 : a + 4 + 2 = a + 6 := by
    rw [UInt64.add_assoc]
    rfl
  have e7 : a + 4 + 2 + 1 = a + 7 := by
    rw [UInt64.add_assoc, UInt64.add_assoc]
    rfl
  unfold SvmState.writeU64 SvmState.writeU32 SvmState.writeU16 SvmState.writeU8
  simp only
  congr 1
  funext x
  rw [n0, n1, n2, n3, n4, n5, n6, n7, b0, b1, b2, b3, b4, b5, b6, b7, e7, e6, e5, e3]
  have pad : ∀ y : UInt64, y = a + 5 ∨ y = a + 6 ∨ y = a + 7 → t.mem y = 0 ∧ y ≠ a + 4 ∧ y ≠ a + 3 ∧
      y ≠ a + 2 ∧ y ≠ a + 1 ∧ y ≠ a := by
    have ne : ∀ i j : UInt64, i ≠ j → a + i ≠ a + j := fun i j h e => h ((UInt64.add_right_inj a).mp e)
    have ne0 : ∀ i : UInt64, i ≠ 0 → a + i ≠ a := fun i h e =>
      ne i 0 h (e.trans (UInt64.add_zero a).symm)
    rintro y (rfl | rfl | rfl)
    · exact ⟨h5, ne _ _ (by decide), ne _ _ (by decide), ne _ _ (by decide), ne _ _ (by decide),
        ne0 _ (by decide)⟩
    · exact ⟨h6, ne _ _ (by decide), ne _ _ (by decide), ne _ _ (by decide), ne _ _ (by decide),
        ne0 _ (by decide)⟩
    · exact ⟨h7, ne _ _ (by decide), ne _ _ (by decide), ne _ _ (by decide), ne _ _ (by decide),
        ne0 _ (by decide)⟩
  by_cases hp : x = a + 5 ∨ x = a + 6 ∨ x = a + 7
  · obtain ⟨hz, h4, h3, h2, h1, h0⟩ := pad x hp
    simp only [beq_iff_eq, h4, h3, h2, h1, h0, hz, ↓reduceIte, ite_self]
  · have p5 : (x == a + 5) = false := beq_eq_false_iff_ne.mpr fun e => hp (Or.inl e)
    have p6 : (x == a + 6) = false := beq_eq_false_iff_ne.mpr fun e => hp (Or.inr (Or.inl e))
    have p7 : (x == a + 7) = false := beq_eq_false_iff_ne.mpr fun e => hp (Or.inr (Or.inr e))
    simp only [p5, p6, p7, Bool.false_eq_true, ↓reduceIte]

/-! ### `SolanaM` application normal forms -/

section Run
variable {α β γ : Type}

theorem pure_app (a : α) (s : SvmState) : (Pure.pure a : SolanaM α) s = .ok a s := rfl

theorem pure_bind_app (a : α) (f : α → SolanaM β) (s : SvmState) : ((Pure.pure a : SolanaM α) >>= f) s = f a s := rfl

theorem bind_assoc_app (m : SolanaM α) (f : α → SolanaM β) (g : β → SolanaM γ) (s : SvmState) :
    ((m >>= f) >>= g) s = (m >>= fun a => f a >>= g) s := by
  show SolanaM.bind (SolanaM.bind m f) g s = SolanaM.bind m (fun a => SolanaM.bind (f a) g) s
  unfold SolanaM.bind
  cases m s
  all_goals rfl

theorem require_bind_app (c : Bool) (e : UInt64) (f : Unit → SolanaM β) (s : SvmState) :
    (SolanaM.require c e >>= f) s = if c then f () s else .err e s := by
  cases c
  all_goals rfl

theorem require_app (c : Bool) (e : UInt64) (s : SvmState) :
    SolanaM.require c e s = if c then .ok () s else .err e s := by
  cases c
  all_goals rfl

theorem loadU8_bind_app (p : Ptr) (o : UInt64) (f : UInt8 → SolanaM β) (s : SvmState) :
    (loadU8 p o >>= f) s = f (s.readU8 (p + o)) s := rfl

theorem loadU32_bind_app (p : Ptr) (o : UInt64) (f : UInt32 → SolanaM β) (s : SvmState) :
    (loadU32 p o >>= f) s = f (s.readU32 (p + o)) s := rfl

theorem loadU64_bind_app (p : Ptr) (o : UInt64) (f : UInt64 → SolanaM β) (s : SvmState) :
    (loadU64 p o >>= f) s = f (s.readU64 (p + o)) s := rfl

theorem storeU8_bind_app (p : Ptr) (o : UInt64) (v : UInt8) (f : Unit → SolanaM β) (s : SvmState) :
    (storeU8 p o v >>= f) s = f () (s.writeU8 (p + o) v) := rfl

theorem storeU32_bind_app (p : Ptr) (o : UInt64) (v : UInt32) (f : Unit → SolanaM β) (s : SvmState) :
    (storeU32 p o v >>= f) s = f () (s.writeU32 (p + o) v) := rfl

theorem storeU64_bind_app (p : Ptr) (o : UInt64) (v : UInt64) (f : Unit → SolanaM β) (s : SvmState) :
    (storeU64 p o v >>= f) s = f () (s.writeU64 (p + o) v) := rfl

theorem isSigner_bind_app (a : AccountView) (f : Bool → SolanaM β) (s : SvmState) :
    (AccountView.isSigner a >>= f) s = f (s.readU8 (a + ABI.accIsSignerOffset) != 0) s := rfl

theorem isWritable_bind_app (a : AccountView) (f : Bool → SolanaM β) (s : SvmState) :
    (AccountView.isWritable a >>= f) s = f (s.readU8 (a + ABI.accIsWritableOffset) != 0) s := rfl

theorem dataLen_bind_app (a : AccountView) (f : UInt64 → SolanaM β) (s : SvmState) :
    (AccountView.dataLen a >>= f) s = f (s.readU64 (a + ABI.accDataLenOffset)) s := rfl

theorem pubkeyEq_bind_app (p q : Ptr) (f : Bool → SolanaM β) (s : SvmState) :
    (pubkeyEq p q >>= f) s = f (decide (readPubkey s p = readPubkey s q)) s := by
  have h : pubkeyEq p q s = .ok (decide (readPubkey s p = readPubkey s q)) s :=
    (LeanSVM.Verify.pubkeyEq_ok_iff p q _ s s).mpr ⟨rfl, rfl⟩
  show SolanaM.bind (pubkeyEq p q) f s = _
  unfold SolanaM.bind
  rw [h]

theorem ite_bind_app (c : Prop) [Decidable c] (a b : SolanaM α) (f : α → SolanaM β) (s : SvmState) :
    ((if c then a else b) >>= f) s = if c then (a >>= f) s else (b >>= f) s := by
  by_cases h : c
  all_goals simp only [h, ↓reduceIte]

theorem ite_app (c : Prop) [Decidable c] (a b : SolanaM α) (s : SvmState) :
    (if c then a else b) s = if c then a s else b s := by
  by_cases h : c
  all_goals simp only [h, ↓reduceIte]

theorem query_pure_run {ι : Type} {l : Nat} (a : α) (p : Query.Cursor ι) :
    (Pure.pure a : Query ι l α).run p = Pure.pure a := rfl

theorem bind_pure_unit (m : SolanaM Unit) : (m >>= fun _ => Pure.pure ()) = m := by
  funext s
  show SolanaM.bind m _ s = m s
  unfold SolanaM.bind
  cases m s
  all_goals rfl

theorem sm_bind_assoc (m : SolanaM α) (f : α → SolanaM β) (g : β → SolanaM γ) :
    (m >>= f) >>= g = m >>= fun a => f a >>= g :=
  funext fun s => bind_assoc_app m f g s

-- Deliberately not `:= rfl`: a definitional rewrite sends the kernel into unfolding the whole handler.
theorem sm_pure_bind (a : α) (f : α → SolanaM β) : (Pure.pure a : SolanaM α) >>= f = f a := by
  funext s
  rfl

theorem require_true (e : UInt64) : SolanaM.require true e = Pure.pure () := rfl

theorem bind_congr_fun (m : SolanaM α) (f g : α → SolanaM β) (h : ∀ a, f a = g a) : m >>= f = m >>= g := by
  rw [funext h]

theorem ite_bind_fun (c : Prop) [Decidable c] (a b : SolanaM α) (f : α → SolanaM β) :
    (if c then a else b) >>= f = if c then a >>= f else b >>= f := by
  by_cases h : c
  all_goals simp only [h, ↓reduceIte]

end Run

end Percolator.LimitMatcher.DslEq
