import Percolator.Verify.TypedReduceOnlyForwardPrefix
/-!
Stepping and join-point continuation infrastructure for the forward existence of
`oracleAmmQuoteBody`.  Each block lemma is stated in the source `do` shape with the continuation `K`
and final predicate `P` abstract.  `confPad_cont_ok` unifies after `subst hjp` of the engine's hoisted
else-branch. `ewma_vol_cont_ok` and `ewma_flow_cont_ok` unify directly (after the leg-staleness `if`
is decided and the prefix binds are stepped).  The reducing price/fill block is NOT covered here.
-/

namespace Percolator.Verify.TypedReduceOnlyForwardStep
open LeanSVM LeanSVM.Input LeanSVM.Verify LeanSVM.Verify.TxForward LeanSVM.Verify.MathSpecs
open Percolator Percolator.OracleAmmMatcher Percolator.OracleAdapter
open Percolator.Verify.TypedCompanionSuite Percolator.Verify.TypedReduceOnlyForwardPrefix
open LeanSVM.Verify.ExecAuto

theorem word_meta_clock {s t : SvmState} {r : UInt64 × UInt64} (lo : 40 ≤ s.stackSp.toNat)
    (run : getClockSlotAndTs s = .ok r t) :
    t.slot = s.slot ∧ t.epochStartTimestamp = s.epochStartTimestamp ∧ t.epoch = s.epoch ∧
      t.leaderScheduleEpoch = s.leaderScheduleEpoch ∧ t.unixTimestamp = s.unixTimestamp := by
  unfold getClockSlotAndTs at run
  svm_symexec run
  subst hs₁
  unfold sysGetClock at hclock
  split at hclock
  · cases hclock
    exact ⟨rfl, rfl, rfl, rfl, rfl⟩
  · split at hclock
    · cases hclock
    · cases hclock
      exact ⟨rfl, rfl, rfl, rfl, rfl⟩

theorem fwd_clock (s : SvmState) (lo : 41 ≤ s.stackSp.toNat) (hi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (align : s.stackSp.toNat % 8 = 0) :
    TxExecution (fun _ => False) getClockSlotAndTs s (fun r t => r = (s.slot, s.unixTimestamp) ∧
      s.stackSp.toNat - 40 ≤ t.stackSp.toNat ∧ t.stackSp.toNat ≤ s.stackSp.toNat) := by
  obtain ⟨t, run, step, frame⟩ := getClockSlotAndTs_exists s ⟨lo, hi⟩ align
  have m := word_meta_clock (by omega) run
  exact ⟨_, t, ⟨run, frame, step.2, m.1, m.2.2.2.2, m.2.2.1⟩, rfl, step⟩

theorem fwd_mul (a b d : UInt64) (s : SvmState) (nz : d ≠ 0)
    (fits : floorMulDiv a.toNat b.toNat d.toNat < 2 ^ 64) (lo : 8 ≤ s.stackSp.toNat)
    (hi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat) :
    TxExecution (fun _ => False) (LeanSVM.Math.mulDiv64 a b d) s (fun r t =>
      r.toNat = floorMulDiv a.toNat b.toNat d.toNat ∧
      s.stackSp.toNat - 8 ≤ t.stackSp.toNat ∧ t.stackSp.toNat ≤ s.stackSp.toNat) := by
  obtain ⟨r, t, run, val, _, step, frame, _⟩ := mulDiv64_succeeds_full a b d s nz fits ⟨lo, hi⟩
  exact ⟨r, t, TxExecState.of_meta run (MemStackOr.of_stack_writes _ frame) step.2
    (mulDiv64_preservesMeta a b d), val, step⟩

theorem fwd_mulCeil (a b d : UInt64) (s : SvmState) (nz : d ≠ 0)
    (fits : ceilMulDiv a.toNat b.toNat d.toNat < 2 ^ 64) (lo : 8 ≤ s.stackSp.toNat)
    (hi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat) :
    TxExecution (fun _ => False) (LeanSVM.Math.mulDiv64Ceil a b d) s (fun r t =>
      r.toNat = ceilMulDiv a.toNat b.toNat d.toNat ∧
      s.stackSp.toNat - 8 ≤ t.stackSp.toNat ∧ t.stackSp.toNat ≤ s.stackSp.toNat) := by
  obtain ⟨r, t, run, val, _, step, frame, _⟩ := mulDiv64Ceil_succeeds_full a b d s nz fits ⟨lo, hi⟩
  exact ⟨r, t, TxExecState.of_meta run (MemStackOr.of_stack_writes _ frame) step.2
    (mulDiv64Ceil_preservesMeta a b d), val, step⟩

theorem seq {α : Type} {m : SolanaM α} {f : α → SolanaM Unit} {s : SvmState}
    {Q : α → SvmState → Prop} {P : SvmState → Prop} (h : ∃ r t, m s = .ok r t ∧ Q r t)
    (k : ∀ r t, Q r t → ∃ u, f r t = .ok () u ∧ P u) : ∃ u, (m >>= f) s = .ok () u ∧ P u := by
  obtain ⟨r, t, run, q⟩ := h
  obtain ⟨u, run2, p⟩ := k r t q
  exact ⟨u, (bind_ok_iff ..).mpr ⟨r, t, run, run2⟩, p⟩

theorem clock_cert {s b : SvmState} {cs ct : UInt64} (lo : 41 ≤ s.stackSp.toNat)
    (hi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat) (align : s.stackSp.toNat % 8 = 0)
    (run : getClockSlotAndTs s = .ok (cs, ct) b) :
    cs = s.slot ∧ s.stackSp.toNat - 40 ≤ b.stackSp.toNat ∧ b.stackSp.toNat ≤ s.stackSp.toNat ∧
      TxExecState (fun _ => False) getClockSlotAndTs s (cs, ct) b := by
  obtain ⟨r, t, cert, hr, step⟩ := fwd_clock s lo hi align
  have e := run.symm.trans cert.run
  injection e with e1 e2
  subst e2
  subst e1
  exact ⟨congrArg Prod.fst hr, step.1, step.2, cert⟩

theorem mul_cert {a b d q : UInt64} {s t : SvmState} (lo : 8 ≤ s.stackSp.toNat)
    (hi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat) (run : LeanSVM.Math.mulDiv64 a b d s = .ok q t) :
    q.toNat = floorMulDiv a.toNat b.toNat d.toNat ∧ s.stackSp.toNat - 8 ≤ t.stackSp.toNat ∧
      t.stackSp.toNat ≤ s.stackSp.toNat ∧
      TxExecState (fun _ => False) (LeanSVM.Math.mulDiv64 a b d) s q t := by
  obtain ⟨nz, hq, -⟩ := LeanSVM.Math.mulDiv64_ok_spec a b d q s t lo run
  have fits : floorMulDiv a.toNat b.toNat d.toNat < 2 ^ 64 := by
    have := q.toNat_lt
    simpa only [floorMulDiv, hq] using this
  obtain ⟨r, u, cert, hr, step⟩ := fwd_mul a b d s (by
    intro h
    subst h
    exact absurd nz (by decide)) fits lo hi
  have e := run.symm.trans cert.run
  injection e with e1 e2
  subst e2
  subst e1
  exact ⟨hr, step.1, step.2, cert⟩

/-- The accepted feed with its price and confidence named. -/
def FeedWith (s : SvmState) (slot : Ptr) (feed : AccountView) (p c : UInt64) (st : SvmState) : Prop :=
  ∃ b cs ct mc, getClockSlotAndTs s = .ok (cs, ct) b ∧
    parseOracleFeed feed (slot + AmmSlotOff.feedAccount) (slot + AmmSlotOff.feedOwner)
      (slot + AmmSlotOff.feedId) (b.readU8 (slot + AmmSlotOff.feedType))
      ((b.readU8 (slot + AmmSlotOff.flags) &&& 1) != 0) false
      (b.readU64 (slot + AmmSlotOff.maxFeedAge)) cs ct b = .ok (p, c) b ∧
    LeanSVM.Math.mulDiv64 p (b.readU64 (slot + AmmSlotOff.maxConfBps)) BPS_DEN b = .ok mc st ∧ c ≤ mc

theorem seq_ite {α : Type} {c : Prop} [Decidable c] {A B : SolanaM α} {f : α → SolanaM Unit}
    {s : SvmState} {Q : α → SvmState → Prop} {P : SvmState → Prop}
    (h : ∃ r t, (if c then A else B) s = .ok r t ∧ Q r t)
    (k : ∀ r t, Q r t → ∃ u, f r t = .ok () u ∧ P u) :
    ∃ u, (if c then A >>= f else B >>= f) s = .ok () u ∧ P u := by
  by_cases hc : c
  · simp only [hc, ↓reduceIte] at h ⊢
    exact seq h k
  · simp only [hc, ↓reduceIte] at h ⊢
    exact seq h k

theorem good_have {γ : Type} (F : γ) (body : γ → SolanaM Unit) (s : SvmState)
    (P : SvmState → Prop) (h : ∀ jp, jp = F → ∃ u, body jp s = .ok () u ∧ P u) :
    ∃ u, (have jp := F
      body jp) s = .ok () u ∧ P u := h F rfl

/-- Frame of a pure arithmetic block: bounded stack spend, no memory writes outside the stack. -/
def Fr (s t : SvmState) (n : Nat) : Prop := StackStep s t n ∧ MemStackOr s t (fun _ => False)

theorem Fr.trans {s t u : SvmState} {n m : Nat} (a : Fr s t n) (b : Fr t u m) : Fr s u (n + m) :=
  ⟨a.1.trans b.1, MemStackOr.trans_same a.2 b.2⟩

theorem Fr.refl (s : SvmState) (n : Nat) : Fr s s n := ⟨StackStep.refl s n, MemStackOr.refl _ _⟩

theorem Fr.mono {s t : SvmState} {n m : Nat} (h : Fr s t n) (le : n ≤ m) : Fr s t m :=
  ⟨⟨by
    have := h.1.1
    omega, h.1.2⟩, h.2⟩

theorem seq_mul {a b d : UInt64} {s : SvmState} {K : UInt64 → SolanaM Unit} {P : SvmState → Prop}
    (nz : d ≠ 0) (bound : floorMulDiv a.toNat b.toNat d.toNat < 2 ^ 64) (room : StackRoom s 8)
    (h : ∀ r t, Fr s t 8 → r.toNat = floorMulDiv a.toNat b.toNat d.toNat → ∃ u, K r t = .ok () u ∧ P u) :
    ∃ u, (LeanSVM.Math.mulDiv64 a b d >>= K) s = .ok () u ∧ P u := by
  obtain ⟨r, t, run, val, _, step, frame, _⟩ := mulDiv64_succeeds_full a b d s nz bound room
  exact seq (Q := fun r t' => r.toNat = floorMulDiv a.toNat b.toNat d.toNat ∧ Fr s t' 8)
    ⟨r, t, run, val, step, fun x hx => frame x fun h => hx (Or.inl h)⟩ fun r t' q => h r t' q.2 q.1

theorem seq_mulCeil {a b d : UInt64} {s : SvmState} {K : UInt64 → SolanaM Unit}
    {P : SvmState → Prop} (nz : d ≠ 0) (bound : ceilMulDiv a.toNat b.toNat d.toNat < 2 ^ 64)
    (room : StackRoom s 8)
    (h : ∀ r t, Fr s t 8 → r.toNat = ceilMulDiv a.toNat b.toNat d.toNat → ∃ u, K r t = .ok () u ∧ P u) :
    ∃ u, (LeanSVM.Math.mulDiv64Ceil a b d >>= K) s = .ok () u ∧ P u := by
  obtain ⟨r, t, run, val, _, step, frame, _⟩ := mulDiv64Ceil_succeeds_full a b d s nz bound room
  exact seq (Q := fun r t' => r.toNat = ceilMulDiv a.toNat b.toNat d.toNat ∧ Fr s t' 8)
    ⟨r, t, run, val, step, fun x hx => frame x fun h => hx (Or.inl h)⟩ fun r t' q => h r t' q.2 q.1

theorem seq_pure {α : Type} {v : α} {K : α → SolanaM Unit} {s : SvmState} {P : SvmState → Prop}
    (h : ∃ u, K v s = .ok () u ∧ P u) : ∃ u, (pure v >>= K) s = .ok () u ∧ P u := h

theorem ceilMulDiv_le_left (a b d : Nat) (h : b ≤ d) : ceilMulDiv a b d ≤ a := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · simp only [ceilMulDiv, ceilDiv, Nat.div_zero, Nat.zero_le]
  · have := ceilMulDiv_exact_sandwich a b d hd
    have := Nat.mul_le_mul_left a h
    exact Nat.lt_succ_iff.mp (Nat.lt_of_mul_lt_mul_right (a := d) (by
      rw [Nat.succ_mul]
      omega))

def confPadNat (feedC confMult : UInt64) : Nat :=
  if feedC > 0 ∧ confMult > 0 then ceilMulDiv feedC.toNat confMult.toNat BPS_DEN.toNat else 0

theorem confPad_cont_ok (feedC confMult : UInt64) (s : SvmState) (K : UInt64 → SolanaM Unit)
    (P : SvmState → Prop) (bound : confPadNat feedC confMult < 2 ^ 64) (room : StackRoom s 8)
    (hK : ∀ pad t, Fr s t 8 → pad.toNat = confPadNat feedC confMult → ∃ u, K pad t = .ok () u ∧ P u) :
    ∃ u, (if (decide (feedC > 0) && decide (confMult > 0)) = true then do
        let confPad ← LeanSVM.Math.mulDiv64Ceil feedC confMult BPS_DEN
        K confPad
      else do
        let confPad ← pure 0
        K confPad) s = .ok () u ∧ P u := by
  by_cases c : feedC > 0 ∧ confMult > 0
  · have cb : (decide (feedC > 0) && decide (confMult > 0)) = true := by
      simpa only [Bool.and_eq_true, decide_eq_true_eq] using c
    have b : ceilMulDiv feedC.toNat confMult.toNat BPS_DEN.toNat < 2 ^ 64 := by
      simpa only [confPadNat, c, and_self, ↓reduceIte] using bound
    simp only [cb, ↓reduceIte]
    exact seq_mulCeil (by decide) b room fun r t' fr hr =>
      hK r t' fr (by simpa only [confPadNat, c, and_self, ↓reduceIte] using hr)
  · have cb : ¬ ((decide (feedC > 0) && decide (confMult > 0)) = true) := by
      simpa only [Bool.and_eq_true, decide_eq_true_eq] using c
    simp only [cb]
    refine hK 0 s (Fr.refl s 8) ?_
    simp only [confPadNat, c, ↓reduceIte]
    rfl

theorem gt_ne {x : UInt64} (h : x > 0) : x ≠ 0 := fun e => absurd (e ▸ h) (by decide)

theorem vol_clamp (x : UInt64) :
    (if x < BPS_DEN * VOL_SUB_SCALE then x else BPS_DEN * VOL_SUB_SCALE).toNat ≤ 10 ^ 9 := by
  split
  · rename_i h
    exact Nat.le_of_lt (Nat.lt_of_lt_of_le (UInt64.lt_iff_toNat_lt.mp h) (by decide))
  · exact Nat.le_of_eq (by decide)

theorem sub_le_nat {a b : UInt64} (h : b ≤ a) : (a - b).toNat ≤ a.toNat := by
  rw [UInt64.toNat_sub_of_le a b h]
  exact Nat.sub_le _ _

theorem ewma_vol_cont_ok (decaySlots dt prevVol prevP feedP authMag prevSlot : UInt64) (s : SvmState)
    (K : UInt64 → SolanaM Unit) (P : SvmState → Prop) (room : StackRoom s 16)
    (hv : prevVol.toNat < 2 ^ 32)
    (bound : prevP > 0 ∧ (authMag > 0 ∨ prevSlot ≠ 0 ∧ dt < decaySlots) →
      floorMulDiv (if feedP > prevP then feedP - prevP else prevP - feedP).toNat
        (BPS_DEN * VOL_SUB_SCALE).toNat prevP.toNat < 2 ^ 64)
    (hK : ∀ v t, Fr s t 16 → v.toNat ≤ 10 ^ 9 → ∃ u, K v t = .ok () u ∧ P u) :
    ∃ u, (do
      let curVol ←
        if decaySlots > 0 then do
          let decVol ←
            if dt >= decaySlots then pure 0
            else LeanSVM.Math.mulDiv64Ceil prevVol (decaySlots - dt) decaySlots
          let instVol ←
            if prevP > 0 && (authMag > 0 || (prevSlot != 0 && dt < decaySlots)) then do
              let dP := if feedP > prevP then feedP - prevP else prevP - feedP
              let rawV ← LeanSVM.Math.mulDiv64 dP (BPS_DEN * VOL_SUB_SCALE) prevP
              pure (if rawV < BPS_DEN * VOL_SUB_SCALE then rawV else BPS_DEN * VOL_SUB_SCALE)
            else pure 0
          let v1 := decVol + instVol
          pure (if v1 < BPS_DEN * VOL_SUB_SCALE then v1 else BPS_DEN * VOL_SUB_SCALE)
        else pure 0
      K curVol) s = .ok () u ∧ P u := by
  by_cases hd : decaySlots > 0
  · simp only [hd, ↓reduceIte, pure_bind, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, bne_iff_ne,
      ne_eq]
    by_cases h1 : dt ≥ decaySlots
    · simp only [h1, ↓reduceIte]
      by_cases c : prevP > 0 ∧ (authMag > 0 ∨ ¬prevSlot = 0 ∧ dt < decaySlots)
      · simp only [c, and_self, ↓reduceIte]
        exact seq_mul (gt_ne c.1) (bound c) (room.mono (by omega)) fun r t hf _ => hK _ t (hf.mono (by omega))
          (vol_clamp _)
      · simp only [c, ↓reduceIte]
        exact hK _ s (Fr.refl s 16) (vol_clamp _)
    · have hlt : dt < decaySlots := Nat.lt_of_not_ge h1 |> fun h => UInt64.lt_iff_toNat_lt.mpr h
      simp only [h1, ↓reduceIte]
      have cb : ceilMulDiv prevVol.toNat (decaySlots - dt).toNat decaySlots.toNat < 2 ^ 64 :=
        Nat.lt_of_le_of_lt (ceilMulDiv_le_left _ _ _ (sub_le_nat (Nat.le_of_lt hlt))) (by omega)
      refine seq_mulCeil (gt_ne hd) cb (room.mono (by omega)) fun r t hf _ => ?_
      by_cases c : prevP > 0 ∧ (authMag > 0 ∨ ¬prevSlot = 0 ∧ dt < decaySlots)
      · simp only [c, and_self, ↓reduceIte]
        exact seq_mul (gt_ne c.1) (bound c) (hf.1.room_after room) fun r' t' hf' _ =>
          hK _ t' ((hf.trans hf').mono (by omega)) (vol_clamp _)
      · simp only [c, ↓reduceIte]
        exact hK _ t (hf.mono (by omega)) (vol_clamp _)
  · simp only [hd, ↓reduceIte, pure_bind]
    exact hK 0 s (Fr.refl s 16) (by decide)

theorem ewma_flow_cont_ok (decaySlots dt prevFlow maxInv authMag : UInt64) (authIsBuy : Bool)
    (s : SvmState) (K : UInt64 → SolanaM Unit) (P : SvmState → Prop) (room : StackRoom s 16)
    (hv : prevFlow.toNat < 2 ^ 32) (hm : decaySlots > 0 → authMag > 0 → maxInv > 0)
    (hK : ∀ v t, Fr s t 16 → ∃ u, K v t = .ok () u ∧ P u) :
    ∃ u, (do
      let curFlow ←
        if decaySlots > 0 then do
          let decFlow ←
            if dt >= decaySlots then pure FLOW_ZERO
            else if prevFlow >= FLOW_ZERO then do
              let mag := prevFlow - FLOW_ZERO
              let decMag ← LeanSVM.Math.mulDiv64Ceil mag (decaySlots - dt) decaySlots
              pure (FLOW_ZERO + decMag)
            else do
              let mag := FLOW_ZERO - prevFlow
              let decMag ← LeanSVM.Math.mulDiv64Ceil mag (decaySlots - dt) decaySlots
              pure (FLOW_ZERO - decMag)
          if authMag > 0 then do
            let effAuth := if authMag < maxInv then authMag else maxInv
            let flowStep ← LeanSVM.Math.mulDiv64 effAuth FLOW_ZERO maxInv
            if authIsBuy then
              pure (if flowStep <= FLOW_MAX && decFlow <= FLOW_MAX - flowStep then decFlow + flowStep
                else FLOW_MAX)
            else
              pure (if decFlow >= flowStep then decFlow - flowStep else 0)
          else pure decFlow
        else pure FLOW_ZERO
      K curFlow) s = .ok () u ∧ P u := by
  by_cases hd : decaySlots > 0
  · simp only [hd, ↓reduceIte, pure_bind]
    have auth : ∀ (dF : UInt64) t, Fr s t 8 → StackRoom t 8 → ∃ u, (if authMag > 0 then do
          let flowStep ← LeanSVM.Math.mulDiv64 (if authMag < maxInv then authMag else maxInv) FLOW_ZERO maxInv
          if authIsBuy = true then
            K (if flowStep <= FLOW_MAX && dF <= FLOW_MAX - flowStep then dF + flowStep else FLOW_MAX)
          else K (if dF >= flowStep then dF - flowStep else 0)
        else K dF) t = .ok () u ∧ P u := by
      intro dF t hf rt
      by_cases a : authMag > 0
      · simp only [a, ↓reduceIte]
        refine seq_mul (gt_ne (hm hd a)) ?_ rt fun r t' hf' _ => ?_
        · have le : (if authMag < maxInv then authMag else maxInv).toNat ≤ maxInv.toNat := by
            split
            · exact Nat.le_of_lt (UInt64.lt_iff_toNat_lt.mp ‹_›)
            · exact Nat.le_refl _
          exact Nat.lt_of_le_of_lt (floorMulDiv_le_right _ _ _ le) (by decide)
        · have fr := (hf.trans hf').mono (by omega : 8 + 8 ≤ 16)
          cases authIsBuy
          · exact hK _ t' fr
          · exact hK _ t' fr
      · simp only [a, ↓reduceIte]
        exact hK dF t (hf.mono (by omega))
    by_cases h1 : dt ≥ decaySlots
    · simp only [h1, ↓reduceIte]
      exact auth FLOW_ZERO s (Fr.refl s 8) (room.mono (by omega))
    · have hlt : dt < decaySlots := UInt64.lt_iff_toNat_lt.mpr (Nat.lt_of_not_ge h1)
      have hs := sub_le_nat (Nat.le_of_lt hlt)
      simp only [h1, ↓reduceIte]
      by_cases h2 : prevFlow ≥ FLOW_ZERO
      · simp only [h2, ↓reduceIte]
        have cb : ceilMulDiv (prevFlow - FLOW_ZERO).toNat (decaySlots - dt).toNat decaySlots.toNat < 2 ^ 64 :=
          Nat.lt_of_le_of_lt (ceilMulDiv_le_left (prevFlow - FLOW_ZERO).toNat _ _ hs)
            (Nat.lt_of_le_of_lt (sub_le_nat h2) (by omega))
        exact seq_mulCeil (gt_ne hd) cb (room.mono (by omega)) fun r t hf _ =>
          auth _ t hf (hf.1.room_after room)
      · simp only [h2, ↓reduceIte]
        have h3 : prevFlow ≤ FLOW_ZERO :=
          UInt64.le_iff_toNat_le.mpr (Nat.le_of_lt (UInt64.lt_iff_toNat_lt.mp (Nat.lt_of_not_ge h2)))
        have cb : ceilMulDiv (FLOW_ZERO - prevFlow).toNat (decaySlots - dt).toNat
            decaySlots.toNat < 2 ^ 64 :=
          Nat.lt_of_le_of_lt (ceilMulDiv_le_left (FLOW_ZERO - prevFlow).toNat _ _ hs)
            (Nat.lt_of_le_of_lt (sub_le_nat h3) (by decide))
        exact seq_mulCeil (gt_ne hd) cb (room.mono (by omega)) fun r t hf _ =>
          auth _ t hf (hf.1.room_after room)
  · simp only [hd, ↓reduceIte, pure_bind]
    exact hK _ s (Fr.refl s 16)


theorem seq_wr {m : SolanaM Unit} {W : Ptr → Prop} {s0 s t : SvmState} {K : Unit → SolanaM Unit}
    {P : SvmState → Prop} (run : m s = .ok () t) (wr : WritesWithin W m) (m0 : MemStackOr s0 s W)
    (h : MemStackOr s0 t W → ∃ u, K () t = .ok () u ∧ P u) : ∃ u, (m >>= K) s = .ok () u ∧ P u := by
  obtain ⟨u, run2, p⟩ := h (m0.trans_same (MemStackOr.of_acc_writesWithin wr run))
  exact ⟨u, (bind_ok_iff ..).mpr ⟨(), t, run, run2⟩, p⟩

/-- The legacy/EWMA writebacks into the slot at `sPtr`: every branch succeeds and stays inside `W`. -/
theorem persist_writeback_cont_ok (sPtr : Ptr)
    (decaySlots authMag feedP curSlot prevSlot dt curVol curFlow ammInv : UInt64) (ammSide : UInt8)
    (s : SvmState) (W : Ptr → Prop) (K : Unit → SolanaM Unit) (P : SvmState → Prop)
    (hv : SpanValid sPtr AmmOff.slotStride) (hw : ∀ x, inSpan sPtr AmmOff.slotStride x → W x)
    (hK : ∀ t, MemStackOr s t W → ∃ u, K () t = .ok () u ∧ P u) :
    ∃ u, (do
      if decaySlots > 0 && authMag > 0 then
        storeU64 sPtr AmmSlotOff.lastFeedPrice feedP
        storeU64 sPtr AmmSlotOff.lastQuoteSlot curSlot
        storeU32 sPtr AmmSlotOff.volEwmaBps curVol.toUInt32
        storeU32 sPtr AmmSlotOff.flowEwmaBiased curFlow.toUInt32
        storeU64 sPtr AmmSlotOff.lastAmmInv ammInv
        storeU8 sPtr AmmSlotOff.lastAmmSide ammSide
      else if decaySlots > 0 && prevSlot == 0 then
        storeU64 sPtr AmmSlotOff.lastFeedPrice feedP
      else if decaySlots > 0 && dt >= decaySlots then
        storeU64 sPtr AmmSlotOff.lastFeedPrice feedP
        storeU64 sPtr AmmSlotOff.lastQuoteSlot curSlot
        storeU32 sPtr AmmSlotOff.volEwmaBps 0
        storeU32 sPtr AmmSlotOff.flowEwmaBiased FLOW_ZERO.toUInt32
      K ()) s = .ok () u ∧ P u := by
  have wr (m : SolanaM Unit) (h : WritesWithin (inSpan sPtr AmmOff.slotStride) m) : WritesWithin W m :=
    WritesWithin.weaken hw h
  have w8 (off : UInt64) (v : UInt8) (h : off.toNat + 1 ≤ AmmOff.slotStride.toNat) :=
    wr _ (storeU8_writesWithin (v := v) hv h)
  have w32 (off : UInt64) (v : UInt32) (h : off.toNat + 4 ≤ AmmOff.slotStride.toNat) :=
    wr _ (storeU32_writesWithin (v := v) hv h)
  have w64 (off v : UInt64) (h : off.toNat + 8 ≤ AmmOff.slotStride.toNat) :=
    wr _ (storeU64_writesWithin (v := v) hv h)
  have fp := w64 AmmSlotOff.lastFeedPrice feedP (by decide)
  have qs := w64 AmmSlotOff.lastQuoteSlot curSlot (by decide)
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, ge_iff_le]
  by_cases a : decaySlots > 0 ∧ authMag > 0
  · simp only [a, and_self, ↓reduceIte]
    refine seq_wr (storeU64_self_ok ..) fp (MemStackOr.refl s W) fun m1 => ?_
    refine seq_wr (storeU64_self_ok ..) qs m1 fun m2 => ?_
    refine seq_wr (storeU32_self_ok ..) (w32 AmmSlotOff.volEwmaBps _ (by decide)) m2 fun m3 => ?_
    refine seq_wr (storeU32_self_ok ..) (w32 AmmSlotOff.flowEwmaBiased _ (by decide)) m3 fun m4 => ?_
    refine seq_wr (storeU64_self_ok ..) (w64 AmmSlotOff.lastAmmInv ammInv (by decide)) m4 fun m5 => ?_
    exact seq_wr (storeU8_self_ok ..) (w8 AmmSlotOff.lastAmmSide ammSide (by decide)) m5 (hK _)
  · simp only [a, ↓reduceIte]
    by_cases b : decaySlots > 0 ∧ prevSlot = 0
    · simp only [b]
      exact seq_wr (storeU64_self_ok ..) fp (MemStackOr.refl s W) (hK _)
    · simp only [b, ↓reduceIte]
      by_cases c : decaySlots > 0 ∧ decaySlots ≤ dt
      · simp only [c]
        refine seq_wr (storeU64_self_ok ..) fp (MemStackOr.refl s W) fun m1 => ?_
        refine seq_wr (storeU64_self_ok ..) qs m1 fun m2 => ?_
        refine seq_wr (storeU32_self_ok ..) (w32 AmmSlotOff.volEwmaBps _ (by decide)) m2 fun m3 => ?_
        exact seq_wr (storeU32_self_ok ..) (w32 AmmSlotOff.flowEwmaBiased _ (by decide)) m3 (hK _)
      · simp only [c, ↓reduceIte]
        exact hK s (MemStackOr.refl s W)
/-- The five response-buffer stores that end `oracleAmmQuoteBody` stay inside `W`. -/
theorem response_writes_ok (d : Ptr) (execPrice fillQty reqSeq : UInt64) (s : SvmState)
    (W : Ptr → Prop) (hv : SpanValid d AmmOff.size) (hw : ∀ x, inSpan d AmmOff.size x → W x) :
    ∃ u, (do
      storeU64 d AmmOff.quotesBase execPrice
      storeU64 d (AmmOff.quotesBase + 8) fillQty
      storeU32 d AmmOff.magic MAGIC_MRET
      storeU32 d AmmOff.status 0
      storeU64 d AmmOff.seq reqSeq : SolanaM Unit) s = .ok () u ∧ MemStackOr s u W := by
  refine seq_wr (storeU64_self_ok ..) (WritesWithin.weaken hw (storeU64_writesWithin hv (by decide)))
    (MemStackOr.refl s W) fun m1 => ?_
  refine seq_wr (storeU64_self_ok ..) (WritesWithin.weaken hw (storeU64_writesWithin hv (by decide)))
    m1 fun m2 => ?_
  refine seq_wr (storeU32_self_ok ..) (WritesWithin.weaken hw (storeU32_writesWithin hv (by decide)))
    m2 fun m3 => ?_
  refine seq_wr (storeU32_self_ok ..) (WritesWithin.weaken hw (storeU32_writesWithin hv (by decide)))
    m3 fun m4 => ?_
  exact ⟨_, storeU64_self_ok .., m4.trans_same (MemStackOr.of_acc_writesWithin
    (WritesWithin.weaken hw (storeU64_writesWithin hv (by decide))) (storeU64_self_ok ..))⟩

end Percolator.Verify.TypedReduceOnlyForwardStep

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedReduceOnlyForwardStep."
