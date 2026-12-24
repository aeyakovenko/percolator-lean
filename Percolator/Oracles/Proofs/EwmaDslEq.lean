import Percolator.Oracle.Impl.EwmaDsl
import LeanSVM.Verify.Hygiene

/-!
# Percolator.Oracles.Proofs.EwmaDslEq

`handleInitEwmaOracle` is equal, as a function on every input pointer and every `SvmState`, to the
straight-line form kept here (`initRef`). The proofs of the Init promises rewrite with this
equality. Crank and settle are declared handlers and need no such form.
-/

set_option autoImplicit false

namespace Percolator.EwmaOracle

open LeanSVM LeanSVM.Input LeanSVM.Math LeanSVM.CPI Percolator Percolator.OracleAdapter

/-! ### Word-0 patch equals a one-byte `state` store -/

private theorem u32_bytes_roundtrip (b0 b1 b2 b3 : UInt8) :
    let u : UInt32 := b0.toUInt32 ||| (b1.toUInt32 <<< 8) ||| (b2.toUInt32 <<< 16) ||| (b3.toUInt32 <<< 24)
    u.toUInt16.toUInt8 = b0 ∧ (u.toUInt16 >>> 8).toUInt8 = b1 ∧
    (u >>> 16).toUInt16.toUInt8 = b2 ∧ ((u >>> 16).toUInt16 >>> 8).toUInt8 = b3 := by
  have hGe : ∀ (b : UInt8) (k : Nat), 8 ≤ k → b.toBitVec.getLsbD k = false :=
    fun b k hk => BitVec.getLsbD_of_ge b.toBitVec k hk
  refine ⟨?_, ?_, ?_, ?_⟩
  · apply UInt8.toBitVec_inj.mp
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    simp only [UInt16.toBitVec_toUInt8, UInt32.toBitVec_toUInt16, UInt32.toBitVec_or,
      UInt32.toBitVec_shiftLeft, UInt8.toBitVec_toUInt32, BitVec.getLsbD_setWidth,
      BitVec.getLsbD_or, hi, show i < 16 by omega, show i < 32 by omega, decide_true, Bool.true_and]
    simp [hi, show i < 16 by omega, show i < 24 by omega, show i < 32 by omega]
  · apply UInt8.toBitVec_inj.mp
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    simp only [UInt16.toBitVec_toUInt8, UInt16.toBitVec_shiftRight, UInt32.toBitVec_toUInt16,
      UInt32.toBitVec_or, UInt32.toBitVec_shiftLeft, UInt8.toBitVec_toUInt32,
      BitVec.getLsbD_setWidth, hi, decide_true, Bool.true_and]
    simp [hi, show ¬ 8 + i < 8 by omega, show 8 + i < 16 by omega, show i < 16 by omega]
  · apply UInt8.toBitVec_inj.mp
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    simp only [UInt16.toBitVec_toUInt8, UInt32.toBitVec_toUInt16, UInt32.toBitVec_shiftRight,
      UInt32.toBitVec_or, UInt32.toBitVec_shiftLeft, UInt8.toBitVec_toUInt32,
      BitVec.getLsbD_setWidth, hi, show i < 16 by omega, decide_true, Bool.true_and]
    simp [hi, hGe _ (16 + i) (by omega), hGe _ (16 + i - 8) (by omega), show ¬ 16 + i < 8 by omega,
      show ¬ 16 + i < 16 by omega, show 16 + i < 24 by omega, show 16 + i < 32 by omega,
      show i < 32 by omega]
  · apply UInt8.toBitVec_inj.mp
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    simp only [UInt16.toBitVec_toUInt8, UInt16.toBitVec_shiftRight, UInt32.toBitVec_toUInt16,
      UInt32.toBitVec_shiftRight, UInt32.toBitVec_or, UInt32.toBitVec_shiftLeft,
      UInt8.toBitVec_toUInt32, BitVec.getLsbD_setWidth, hi, decide_true, Bool.true_and]
    simp [hi, hGe _ (16 + (8 + i)) (by omega), hGe _ (16 + (8 + i) - 8) (by omega),
      show 8 + i < 16 by omega, show ¬ 16 + (8 + i) < 8 by omega,
      show ¬ 16 + (8 + i) < 16 by omega, show ¬ 16 + (8 + i) < 24 by omega,
      show 16 + (8 + i) < 32 by omega, show 16 + (8 + i) - 24 = i by omega]

private theorem patchStateWord0_halves (lo hi : UInt32) (st : UInt8) :
    let w := patchStateWord0 (lo.toUInt64 ||| (hi.toUInt64 <<< 32)) st
    w.toUInt32 = lo ∧ (w >>> 32).toUInt32 = ((hi &&& 0xFFFFFF00) ||| st.toUInt32) := by
  dsimp only [patchStateWord0]
  have hMaskLow : ∀ (j : Fin 32), (0xFFFFFF00FFFFFFFF#64 : BitVec 64).getLsbD j.val = true := by
    decide
  have hMaskHigh : ∀ (j : Fin 32),
      (0xFFFFFF00FFFFFFFF#64 : BitVec 64).getLsbD (32 + j.val) =
        (0xFFFFFF00#32 : BitVec 32).getLsbD j.val := by
    decide
  constructor
  · apply UInt32.toBitVec_inj.mp
    apply BitVec.eq_of_getLsbD_eq
    intro i hiLt
    simp only [UInt64.toBitVec_toUInt32, UInt64.toBitVec_or, UInt64.toBitVec_and,
      UInt64.toBitVec_shiftLeft, UInt32.toBitVec_toUInt64, UInt8.toBitVec_toUInt64,
      BitVec.getLsbD_setWidth, BitVec.getLsbD_or, BitVec.getLsbD_and,
      hiLt, show i < 64 by omega, decide_true, Bool.true_and]
    simp [hiLt, show i < 64 by omega, hMaskLow ⟨i, hiLt⟩]
  · apply UInt32.toBitVec_inj.mp
    apply BitVec.eq_of_getLsbD_eq
    intro i hiLt
    have hGe32 : (lo.toBitVec).getLsbD (32 + i) = false :=
      BitVec.getLsbD_of_ge lo.toBitVec (32 + i) (by omega)
    have hMH : (0xFFFFFF00FFFFFFFF#64 : BitVec 64)[32 + i]'(by omega) =
        (0xFFFFFF00#32 : BitVec 32)[i]'hiLt := hMaskHigh ⟨i, hiLt⟩
    simp only [UInt64.toBitVec_toUInt32, UInt64.toBitVec_shiftRight, UInt64.toBitVec_or,
      UInt64.toBitVec_and, UInt64.toBitVec_shiftLeft, UInt32.toBitVec_toUInt64,
      UInt8.toBitVec_toUInt64, UInt32.toBitVec_or, UInt32.toBitVec_and, UInt8.toBitVec_toUInt32,
      BitVec.getLsbD_setWidth, BitVec.getLsbD_or, BitVec.getLsbD_and,
      hiLt, decide_true, Bool.true_and]
    simp [hiLt, show ¬ 32 + i < 32 by omega, show 32 + i < 64 by omega,
      show i < 64 by omega, hMH]

private theorem writeU32_readU32_eq (s : SvmState) (p : Ptr) :
    s.writeU32 p (s.readU32 p) = s := by
  have hb := u32_bytes_roundtrip (s.mem p) (s.mem (p + 1)) (s.mem (p + 2)) (s.mem (p + 3))
  have h21 : p + 2 + 1 = p + 3 := by
    rw [UInt64.add_assoc]
    rfl
  cases s with
  | mk mem _ _ _ _ _ _ _ _ _ _ _ =>
    simp only [SvmState.writeU32, SvmState.writeU16, SvmState.writeU8, SvmState.readU32]
    congr 1
    funext a
    rw [h21, hb.1, hb.2.1, hb.2.2.1, hb.2.2.2]
    by_cases h3 : a = p + 3
    · subst h3
      simp
    · by_cases h2 : a = p + 2
      · subst h2
        simp [beq_iff_eq, h3]
      · by_cases h1 : a = p + 1
        · subst h1
          simp [beq_iff_eq, h3, h2]
        · by_cases h0 : a = p
          · subst h0
            simp [beq_iff_eq, h3, h2, h1]
          · simp [beq_iff_eq, h3, h2, h1, h0]

private theorem u32_patch_low_byte (b0 b1 b2 b3 st : UInt8) :
    let u : UInt32 := b0.toUInt32 ||| (b1.toUInt32 <<< 8) ||| (b2.toUInt32 <<< 16) ||| (b3.toUInt32 <<< 24)
    ((u &&& (0xFFFFFF00 : UInt32)) ||| st.toUInt32) =
      st.toUInt32 ||| (b1.toUInt32 <<< 8) ||| (b2.toUInt32 <<< 16) ||| (b3.toUInt32 <<< 24) := by
  have hGe8 : ∀ (b : UInt8) (k : Nat), 8 ≤ k → b.toBitVec.getLsbD k = false :=
    fun b k hk => BitVec.getLsbD_of_ge b.toBitVec k hk
  have hM0 : ∀ (j : Fin 8), (0xFFFFFF00#32 : BitVec 32)[j.val]'(by omega) = false := by decide
  have hM1 : ∀ (j : Fin 32), 8 ≤ j.val → (0xFFFFFF00#32 : BitVec 32)[j.val] = true := by decide
  apply UInt32.toBitVec_inj.mp
  apply BitVec.eq_of_getLsbD_eq
  intro i hiLt
  simp only [UInt32.toBitVec_or, UInt32.toBitVec_and, UInt32.toBitVec_shiftLeft,
    UInt8.toBitVec_toUInt32, BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_setWidth,
    hiLt, decide_true, Bool.true_and]
  by_cases h8 : i < 8
  · simp [hM0 ⟨i, h8⟩, h8, hiLt, show i < 16 by omega, show i < 24 by omega]
  · simp [hM1 ⟨i, hiLt⟩ (show 8 ≤ i by omega), hGe8 _ i (by omega), h8, hiLt]

private theorem writeU64_patchStateWord0_eq_writeU8 (s : SvmState) (p : Ptr) (st : UInt8) :
    s.writeU64 p (patchStateWord0 (s.readU64 p) st) =
      s.writeU8 (p + 4) st := by
  have hh := patchStateWord0_halves (s.readU32 p) (s.readU32 (p + 4)) st
  simp only [SvmState.writeU64, SvmState.readU64]
  rw [hh.1, hh.2, writeU32_readU32_eq]
  have hPatch : ((s.readU32 (p + 4) &&& (0xFFFFFF00 : UInt32)) ||| st.toUInt32) =
      st.toUInt32 ||| ((s.mem (p + 4 + 1)).toUInt32 <<< 8) |||
      ((s.mem (p + 4 + 2)).toUInt32 <<< 16) ||| ((s.mem (p + 4 + 3)).toUInt32 <<< 24) := by
    unfold SvmState.readU32
    exact u32_patch_low_byte _ _ _ _ st
  rw [hPatch]
  have hb := u32_bytes_roundtrip st (s.mem (p + 4 + 1)) (s.mem (p + 4 + 2)) (s.mem (p + 4 + 3))
  have h421 : p + 4 + 2 + 1 = p + 4 + 3 := by
    rw [UInt64.add_assoc]
    rfl
  cases s with
  | mk mem _ _ _ _ _ _ _ _ _ _ _ =>
    simp only [SvmState.writeU32, SvmState.writeU16, SvmState.writeU8]
    congr 1
    funext a
    rw [h421, hb.1, hb.2.1, hb.2.2.1, hb.2.2.2]
    by_cases h3 : a = p + 4 + 3
    · subst h3
      simp [beq_iff_eq, show p + 4 + 3 ≠ p + 4 by
        intro heq
        have := congrArg UInt64.toNat heq
        rw [UInt64.toNat_add] at this
        change ((p + 4).toNat + 3) % 2 ^ 64 = (p + 4).toNat at this
        have hlt := (p + 4).toNat_lt
        omega]
    · by_cases h2 : a = p + 4 + 2
      · subst h2
        simp [beq_iff_eq, h3, show p + 4 + 2 ≠ p + 4 by
          intro heq
          have := congrArg UInt64.toNat heq
          rw [UInt64.toNat_add] at this
          change ((p + 4).toNat + 2) % 2 ^ 64 = (p + 4).toNat at this
          have hlt := (p + 4).toNat_lt
          omega]
      · by_cases h1 : a = p + 4 + 1
        · subst h1
          simp [beq_iff_eq, h3, h2, show p + 4 + 1 ≠ p + 4 by
            intro heq
            have := congrArg UInt64.toNat heq
            rw [UInt64.toNat_add] at this
            change ((p + 4).toNat + 1) % 2 ^ 64 = (p + 4).toNat at this
            have hlt := (p + 4).toNat_lt
            omega]
        · by_cases h0 : a = p + 4
          · subst h0
            simp [beq_iff_eq, h3, h2, h1]
          · simp [beq_iff_eq, h3, h2, h1, h0]

private theorem writeU8_comm (s : SvmState) (a b : UInt64) (v w : UInt8) (h : a ≠ b) :
    (s.writeU8 a v).writeU8 b w = (s.writeU8 b w).writeU8 a v := by
  cases s
  simp only [SvmState.writeU8]
  congr 1
  funext x
  by_cases hb : x = b
  · subst hb
    simp [h.symm]
  · by_cases ha : x = a
    · subst ha
      simp [hb]
    · simp [ha, hb]

/-! ### Commit and normalisation lemmas -/

private theorem state_ne (d : UInt64) (k : UInt64) (hk : k ≠ 4) : d + 4 ≠ d + k := fun h =>
  hk (UInt64.add_right_inj d |>.mp h).symm

theorem ite_bind_dsl {α β : Type} (c : Prop) [Decidable c] (a b : SolanaM α) (f : α → SolanaM β) :
    ((if c then a else b) >>= f) = if c then a >>= f else b >>= f := by
  split
  all_goals rfl

theorem ite_storeU8_dsl (c : Prop) [Decidable c] (d o : UInt64) (a b : UInt8) :
    (if c then storeU8 d o a else storeU8 d o b) = storeU8 d o (if c then a else b) := by
  split
  all_goals rfl

theorem require_len_dsl (n e : UInt64) : SolanaM.require (decide (n ≥ 0)) e = pure () := by
  have h : n ≥ 0 := UInt64.le_iff_toNat_le.mpr (Nat.zero_le _)
  simp only [h, decide_true]
  rfl

theorem bind_done (m : SolanaM Unit) : (m >>= fun _ => pure ()) = m := by
  funext s
  change SolanaM.bind m (fun _ => SolanaM.pure ()) s = m s
  unfold SolanaM.bind SolanaM.pure
  cases m s
  all_goals rfl

theorem live_commit (d a b v : UInt64) (c : Prop) [Decidable c] :
    (if c then
        storeU64 d Rec.Oracle.ewmaPriceOff a >>= fun _ => storeU64 d Rec.Oracle.lastCrankSlotOff b >>= fun _ =>
        storeU64 d Rec.Oracle.lastLivePriceOff v
      else storeU64 d Rec.Oracle.ewmaPriceOff a >>= fun _ => storeU64 d Rec.Oracle.lastCrankSlotOff b) =
    (storeU64 d Rec.Oracle.ewmaPriceOff a >>= fun _ => storeU64 d Rec.Oracle.lastCrankSlotOff b >>= fun _ =>
      if c then storeU64 d Rec.Oracle.lastLivePriceOff v else pure ()) := by
  split
  all_goals simp only [bind_done]

theorem settle_commit (d x : UInt64) (c : Prop) [Decidable c] (u v : UInt8) :
    (loadU64 d >>= fun w =>
      if c then storeU64 d 0 (patchStateWord0 w u) >>= fun _ => storeU64 d Rec.Oracle.settledPriceOff x
      else storeU64 d 0 (patchStateWord0 w v) >>= fun _ => storeU64 d Rec.Oracle.settledPriceOff x) =
    (storeU64 d Rec.Oracle.settledPriceOff x >>= fun _ =>
      if c then storeU8 d Rec.Oracle.stateOff u else storeU8 d Rec.Oracle.stateOff v) := by
  funext s
  have h0 : d + 0 = d := UInt64.add_zero d
  have h4 : d + Rec.Oracle.stateOff = d + 4 := rfl
  by_cases hc : c
  all_goals simp only [hc, ↓reduceIte, Bind.bind, SolanaM.bind, loadU64, rawLoadU64, storeU64,
    rawStoreU64, storeU8, rawStoreU8]
  all_goals rw [h0, h4, writeU64_patchStateWord0_eq_writeU8]
  all_goals unfold Rec.Oracle.settledPriceOff
  all_goals generalize s = t
  all_goals refine congrArg (SvmStep.ok ()) ?_
  all_goals simp only [SvmState.writeU64, SvmState.writeU32, SvmState.writeU16, UInt64.add_assoc]
  all_goals repeat rw [writeU8_comm _ (d + 4) _ _ _ (state_ne d _ (by decide))]

theorem settling_commit (d a b : UInt64) (v : UInt8) (c : Prop) [Decidable c] :
    (loadU64 d >>= fun w =>
      if c then
        storeU64 d 0 (patchStateWord0 w v) >>= fun _ => storeU64 d Rec.Oracle.ewmaPriceOff a >>= fun _ =>
        storeU64 d Rec.Oracle.lastCrankSlotOff b
      else
        storeU64 d Rec.Oracle.ewmaPriceOff a >>= fun _ => storeU64 d Rec.Oracle.lastCrankSlotOff b) =
    (storeU64 d Rec.Oracle.ewmaPriceOff a >>= fun _ => storeU64 d Rec.Oracle.lastCrankSlotOff b >>= fun _ =>
      if c then storeU8 d Rec.Oracle.stateOff v else pure ()) := by
  funext s
  by_cases hc : c
  all_goals simp only [hc, ↓reduceIte, Bind.bind, SolanaM.bind, Pure.pure, SolanaM.pure, loadU64,
    rawLoadU64, storeU64, rawStoreU64, storeU8, rawStoreU8]
  have h0 : d + 0 = d := UInt64.add_zero d
  have h4 : d + Rec.Oracle.stateOff = d + 4 := rfl
  rw [h0, h4, writeU64_patchStateWord0_eq_writeU8]
  unfold Rec.Oracle.ewmaPriceOff Rec.Oracle.lastCrankSlotOff
  generalize s = t
  refine congrArg (SvmStep.ok ()) ?_
  simp only [SvmState.writeU64, SvmState.writeU32, SvmState.writeU16, UInt64.add_assoc]
  repeat rw [writeU8_comm _ (d + 4) _ _ _ (state_ne d _ (by decide))]

#eval LeanSVM.Verify.Hygiene.auditCurrentModule "Percolator.EwmaOracle."

end Percolator.EwmaOracle
