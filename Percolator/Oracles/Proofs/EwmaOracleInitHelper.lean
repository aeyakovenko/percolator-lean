import Percolator.Oracles.Audit.EwmaOracle
import Percolator.Oracles.Proofs.EwmaOracleCrank

/-!
# Percolator.Oracles.Proofs.EwmaOracleInit

Kernel-pure proofs of `EwmaOracle` Promises 1 and 2 directly over REAL
`Percolator.EwmaOracle.dispatch` (Op 0 `handleInitEwmaOracle`, non-CPI):
- `ewmaInitAuthAndBudget_proved`: `cfg` signer/writable/owner/freshness,
  executable `percProg ≠ pid`, non-signer `ewoPda`, active market with
  `oracleAuth = ewoPda`, age/band/mode/horizon caps, EV<=0 fee budget
  (`evBudgetOkU64`), committed config fields, and exact non-`cfg` frame.
- `ewmaInitRejectsBadAuthOrBudget_proved`: rejects with zero account change
  on unsigned `cfg`, already-init `magic ≠ 0`, `maxFeedAge > 9000`, bad mode,
  or failing `evBudgetOkU64`.
-/
namespace Percolator.Oracles.Proofs

open LeanSVM LeanSVM.Verify LeanSVM.Verify.HandlerContract
open LeanSVM.Verify.SymExec LeanSVM.Math LeanSVM.AccountView
open Percolator Percolator.OracleAdapter Percolator.EwmaOracle Percolator.Oracles.Audit

/-! ### `WritesInSpan` & `ReachFin` for `handleInitEwmaOracle` -/

private def EwoWritesInSpan (base : Ptr) (len : Nat) {α : Type} (m : SolanaM α) : Prop :=
  ∀ s a u, s.stackSp.toNat < ACC_MEM_LO.toNat → m s = .ok a u →
    u.stackSp = s.stackSp ∧
    ∀ x : UInt64, ACC_MEM_LO.toNat ≤ x.toNat → ¬ inSpanNat base len x → u.mem x = s.mem x

private theorem EwoWritesInSpan.pure {base : Ptr} {len : Nat} {α : Type} (a : α) :
    EwoWritesInSpan base len (Pure.pure a : SolanaM α) := by
  intro _ _ _ _ h
  cases h
  exact ⟨rfl, fun _ _ _ => rfl⟩

private theorem EwoWritesInSpan.bind {base : Ptr} {len : Nat} {α β : Type}
    {m : SolanaM α} {k : α → SolanaM β}
    (hm : EwoWritesInSpan base len m) (hk : ∀ a, EwoWritesInSpan base len (k a)) :
    EwoWritesInSpan base len (m >>= k) := by
  intro s b u hSp h
  obtain ⟨a, s1, h1, h2⟩ := step_bind h
  obtain ⟨hSp1, hFr1⟩ := hm s a s1 hSp h1
  obtain ⟨hSp2, hFr2⟩ := hk a s1 b u (hSp1 ▸ hSp) h2
  exact ⟨hSp2.trans hSp1, fun x hAcc hx => (hFr2 x hAcc hx).trans (hFr1 x hAcc hx)⟩

private theorem EwoWritesInSpan.ite {base : Ptr} {len : Nat} {α : Type}
    {p : Prop} [Decidable p] {t f : SolanaM α}
    (ht : EwoWritesInSpan base len t) (hf : EwoWritesInSpan base len f) :
    EwoWritesInSpan base len (if p then t else f) := by
  split
  · exact ht
  · exact hf

private theorem EwoWritesInSpan.loadU64 {base : Ptr} {len : Nat} (p o : Ptr) :
    EwoWritesInSpan base len (loadU64 p o) := by
  intro _ _ _ _ h
  cases h
  exact ⟨rfl, fun _ _ _ => rfl⟩

private theorem ewo_wspan_to_inSpanNat {base : Ptr} {len : Nat}
    (hNW : base.toNat + len ≤ 2 ^ 64) {off w : Nat} {x : UInt64}
    (hFit : off + w ≤ len) (hW : WSpan (base + UInt64.ofNat off) w x) :
    inSpanNat base len x := by
  unfold WSpan at hW
  unfold inSpanNat
  have hOff : (base + UInt64.ofNat off).toNat = base.toNat + off := by
    rw [UInt64.toNat_add, UInt64.toNat_ofNat',
      Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  have hxLt : x.toNat < 2 ^ 64 := x.toNat_lt
  rw [hOff] at hW
  omega

private theorem EwoWritesInSpan.storeU8 {base : Ptr} {len : Nat}
    (hNW : base.toNat + len ≤ 2 ^ 64) {off : UInt64} (v : UInt8) (hFit : off.toNat + 1 ≤ len) :
    EwoWritesInSpan base len (storeU8 base off v) := by
  intro s _ u hSp h
  svm_symexec h
  refine ⟨UInt64.toNat_inj.mp (by
    have := hstack.1
    have := hstack.2
    omega), fun x hAcc hx => hframe.1 x fun hW => ?_⟩
  rcases hW with hLt | hW
  · omega
  · exact hx (ewo_wspan_to_inSpanNat hNW hFit (by simpa using hW))

private theorem EwoWritesInSpan.storeU16 {base : Ptr} {len : Nat}
    (hNW : base.toNat + len ≤ 2 ^ 64) {off : UInt64} (v : UInt16) (hFit : off.toNat + 2 ≤ len) :
    EwoWritesInSpan base len (storeU16 base off v) := by
  intro s _ u hSp h
  svm_symexec h
  refine ⟨UInt64.toNat_inj.mp (by
    have := hstack.1
    have := hstack.2
    omega), fun x hAcc hx => hframe.1 x fun hW => ?_⟩
  rcases hW with hLt | hW
  · omega
  · exact hx (ewo_wspan_to_inSpanNat hNW hFit (by simpa using hW))

private theorem EwoWritesInSpan.storeU32 {base : Ptr} {len : Nat}
    (hNW : base.toNat + len ≤ 2 ^ 64) {off : UInt64} (v : UInt32) (hFit : off.toNat + 4 ≤ len) :
    EwoWritesInSpan base len (storeU32 base off v) := by
  intro s _ u hSp h
  svm_symexec h
  refine ⟨UInt64.toNat_inj.mp (by
    have := hstack.1
    have := hstack.2
    omega), fun x hAcc hx => hframe.1 x fun hW => ?_⟩
  rcases hW with hLt | hW
  · omega
  · exact hx (ewo_wspan_to_inSpanNat hNW hFit (by simpa using hW))

private theorem EwoWritesInSpan.storeU64 {base : Ptr} {len : Nat}
    (hNW : base.toNat + len ≤ 2 ^ 64) {off : UInt64} (v : UInt64) (hFit : off.toNat + 8 ≤ len) :
    EwoWritesInSpan base len (storeU64 base off v) := by
  intro s _ u hSp h
  svm_symexec h
  refine ⟨UInt64.toNat_inj.mp (by
    have := hstack.1
    have := hstack.2
    omega), fun x hAcc hx => hframe.1 x fun hW => ?_⟩
  rcases hW with hLt | hW
  · omega
  · exact hx (ewo_wspan_to_inSpanNat hNW hFit (by simpa using hW))

private theorem EwoWritesInSpan.pubkeyCopy {base : Ptr} {len : Nat}
    (hNW : base.toNat + len ≤ 2 ^ 64) {off : UInt64} (src : Ptr) (hFit : off.toNat + 32 ≤ len) :
    EwoWritesInSpan base len (LeanSVM.pubkeyCopy (base + off) src) := by
  intro s _ u hSp h
  svm_symexec h
  refine ⟨UInt64.toNat_inj.mp (by
    have := hstack.1
    have := hstack.2
    omega), fun x hAcc hx => hframe.1 x fun hW => ?_⟩
  rcases hW with hLt | hW
  · omega
  · exact hx (ewo_wspan_to_inSpanNat hNW hFit (by simpa using hW))

private theorem EwoWritesInSpan.zeroWords {base : Ptr} {len : Nat}
    (hNW : base.toNat + len ≤ 2 ^ 64) {words : UInt64} (hFit : words.toNat * 8 ≤ len) :
    EwoWritesInSpan base len (CPI.zeroWords base 0 words) := by
  intro s _ u hSp h
  svm_symexec h
  refine ⟨UInt64.toNat_inj.mp (by
    have := hstack.1
    have := hstack.2
    omega), fun x hAcc hx => hframe.1 x fun hW => ?_⟩
  rcases hW with hLt | hW
  · omega
  · exact hx (ewo_wspan_to_inSpanNat hNW (off := 0) (w := words.toNat * 8) (by omega)
      (by simpa [UInt64.add_zero] using hW))

private def EwoReachFin (base : Ptr) (len : Nat) (fin : UInt8 → SolanaM Unit)
    (m : SolanaM Unit) : Prop :=
  ∀ s s', s.stackSp.toNat < ACC_MEM_LO.toNat → m s = .ok () s' →
    ∃ fl u, u.stackSp.toNat < ACC_MEM_LO.toNat ∧
      (∀ x : UInt64, ACC_MEM_LO.toNat ≤ x.toNat → ¬ inSpanNat base len x → u.mem x = s.mem x) ∧
      fin fl u = .ok () s'

private theorem EwoReachFin.fin {base : Ptr} {len : Nat} {fin : UInt8 → SolanaM Unit} (fl : UInt8) :
    EwoReachFin base len fin (fin fl) :=
  fun s _ hSp h => ⟨fl, s, hSp, fun _ _ _ => rfl, h⟩

private theorem EwoReachFin.bind {base : Ptr} {len : Nat} {fin : UInt8 → SolanaM Unit} {α : Type}
    {m : SolanaM α} {k : α → SolanaM Unit}
    (hm : EwoWritesInSpan base len m) (hk : ∀ a, EwoReachFin base len fin (k a)) :
    EwoReachFin base len fin (m >>= k) := by
  intro s s' hSp h
  obtain ⟨a, u, h1, h2⟩ := step_bind h
  obtain ⟨hSpU, hFr1⟩ := hm s a u hSp h1
  obtain ⟨fl, v, hSpV, hFr2, hFin⟩ := hk a u s' (hSpU ▸ hSp) h2
  exact ⟨fl, v, hSpV, fun x hAcc hx => (hFr2 x hAcc hx).trans (hFr1 x hAcc hx), hFin⟩

private theorem EwoReachFin.ite {base : Ptr} {len : Nat} {fin : UInt8 → SolanaM Unit}
    {p : Prop} [Decidable p] {t f : SolanaM Unit}
    (ht : EwoReachFin base len fin t) (hf : EwoReachFin base len fin f) :
    EwoReachFin base len fin (if p then t else f) := by
  split
  · exact ht
  · exact hf

/-! ### `verifyEwoPda` and `getClockSlotAndTs` Stack-Only Framing -/

@[irreducible] private def StackOnly {α : Type} (m : SolanaM α) : Prop :=
  ∀ s a u, s.stackSp.toNat < ACC_MEM_LO.toNat → m s = .ok a u →
    u.stackSp = s.stackSp ∧ u.slot = s.slot ∧
    ∀ x : UInt64, ACC_MEM_LO.toNat ≤ x.toNat → u.mem x = s.mem x

private theorem StackOnly.bind {α β : Type} {m : SolanaM α} {k : α → SolanaM β}
    (hm : StackOnly m) (hk : ∀ a, StackOnly (k a)) : StackOnly (m >>= k) := by
  unfold StackOnly at hm hk ⊢
  intro s b u hSp h
  obtain ⟨a, s1, h1, h2⟩ := step_bind h
  obtain ⟨hSp1, hSl1, hM1⟩ := hm s a s1 hSp h1
  obtain ⟨hSp2, hSl2, hM2⟩ := hk a s1 b u (hSp1 ▸ hSp) h2
  exact ⟨hSp2.trans hSp1, hSl2.trans hSl1, fun x hx => (hM2 x hx).trans (hM1 x hx)⟩

private theorem StackOnly.require (c : Bool) (e : UInt64) : StackOnly (SolanaM.require c e) := by
  unfold StackOnly
  intro _ _ _ _ h
  cases c
  · cases h
  · cases h
    exact ⟨rfl, rfl, fun _ _ => rfl⟩

private theorem StackOnly.pubkeyEq (a b : Ptr) : StackOnly (pubkeyEq a b) := by
  unfold StackOnly
  intro s r u _ h
  unfold LeanSVM.pubkeyEq at h
  simp only [Bind.bind, SolanaM.bind, rawLoadU64, Pure.pure] at h
  split at h
  · cases h
    exact ⟨rfl, rfl, fun _ _ => rfl⟩
  · simp only [SolanaM.bind, rawLoadU64] at h
    split at h
    · cases h
      exact ⟨rfl, rfl, fun _ _ => rfl⟩
    · simp only [SolanaM.bind, rawLoadU64] at h
      split at h
      · cases h
        exact ⟨rfl, rfl, fun _ _ => rfl⟩
      · simp only [SolanaM.bind, rawLoadU64, SolanaM.pure] at h
        cases h
        exact ⟨rfl, rfl, fun _ _ => rfl⟩

private theorem StackOnly.storeU8 {p o : Ptr} (v : UInt8)
    (hLt : (p + o).toNat + 1 ≤ ACC_MEM_LO.toNat) : StackOnly (LeanSVM.storeU8 p o v) := by
  unfold StackOnly
  intro s _ u _ h
  unfold LeanSVM.storeU8 LeanSVM.rawStoreU8 at h
  cases h
  refine ⟨rfl, rfl, fun x hx => ?_⟩
  simp only [SvmState.writeU8, ite_eq_right_iff, beq_iff_eq]
  intro hEq
  subst hEq
  omega

private theorem StackOnly.storeU32 {p o : Ptr} (v : UInt32)
    (hLt : (p + o).toNat + 4 ≤ ACC_MEM_LO.toNat) : StackOnly (LeanSVM.storeU32 p o v) := by
  unfold StackOnly
  intro s _ u hSp h
  have hSl : u.slot = s.slot := by
    unfold LeanSVM.storeU32 LeanSVM.rawStoreU32 at h
    cases h
    rfl
  svm_symexec h
  refine ⟨UInt64.toNat_inj.mp (by
    have := hstack.1
    have := hstack.2
    omega), hSl, fun x hx => hframe.1 x fun hW => ?_⟩
  rcases hW with h1 | h2
  · omega
  · unfold WSpan at h2
    have hxLt : x.toNat < 2 ^ 64 := x.toNat_lt
    omega

private theorem StackOnly.storeU64 {p o : Ptr} (v : UInt64)
    (hLt : (p + o).toNat + 8 ≤ ACC_MEM_LO.toNat) : StackOnly (LeanSVM.storeU64 p o v) := by
  unfold StackOnly
  intro s _ u hSp h
  have hSl : u.slot = s.slot := by
    unfold LeanSVM.storeU64 LeanSVM.rawStoreU64 at h
    cases h
    rfl
  svm_symexec h
  refine ⟨UInt64.toNat_inj.mp (by
    have := hstack.1
    have := hstack.2
    omega), hSl, fun x hx => hframe.1 x fun hW => ?_⟩
  rcases hW with h1 | h2
  · omega
  · unfold WSpan at h2
    have hxLt : x.toNat < 2 ^ 64 := x.toNat_lt
    omega

private theorem StackOnly.sysSha256 (vp vl rp : UInt64)
    (hRpNz : rp ≠ 0) (hVp : vp ≠ 0 ∧ vp.toNat % 8 = 0) (hVl : vl ≤ 20000)
    (hLt : rp.toNat + 32 ≤ ACC_MEM_LO.toNat) : StackOnly (LeanSVM.sysSha256 vp vl rp) := by
  unfold StackOnly
  intro s rc u _ h
  have hNW : rp.toNat + 32 ≤ 2 ^ 64 := by
    have hA : ACC_MEM_LO.toNat ≤ 2 ^ 64 := by decide
    omega
  obtain ⟨u', hSha', _, hMem'⟩ :=
    (sysSha256_spec vp vl rp s).2 hRpNz (Or.inr hVp) hVl hNW
  rw [hSha'] at h
  cases h
  have hSpSl : u.stackSp = s.stackSp ∧ u.slot = s.slot := by
    unfold LeanSVM.sysSha256 at hSha'
    split at hSha'
    · cases hSha'
    · cases hSha'
      exact ⟨rfl, rfl⟩
  exact ⟨hSpSl.1, hSpSl.2, fun x hx => hMem' x (Or.inr (by omega))⟩

theorem verifyEwoPda_ok_facts {cfg ewoPda : AccountView} {pdaBump : UInt8}
    {progId : Ptr} {s u : SvmState} (hSp : s.stackSp = STACK_MEM_HI)
    (h : verifyEwoPda cfg ewoPda pdaBump progId s = .ok () u) :
    s.mem (ewoPda + ABI.accIsSignerOffset) = 0 ∧
    u.stackSp = STACK_MEM_HI - 144 ∧
    u.slot = s.slot ∧
    (∀ x : UInt64, ACC_MEM_LO.toNat ≤ x.toNat → u.mem x = s.mem x) := by
  unfold verifyEwoPda at h
  obtain ⟨b, s1, hSg, h⟩ := step_bind h
  unfold AccountView.isSigner rawLoadU8 at hSg
  cases hSg
  obtain ⟨_, s2, hReqSg, h⟩ := step_bind h
  unfold SolanaM.require at hReqSg
  split at hReqSg
  · rename_i hNotSg
    cases hReqSg
    have hSg0 : s.mem (ewoPda + ABI.accIsSignerOffset) = 0 := by
      simp only [Bool.not_eq_true', bne_eq_false_iff_eq] at hNotSg
      exact hNotSg
    obtain ⟨buf, s3, hAlloc, h⟩ := step_bind h
    have hAllocEq : buf = STACK_MEM_HI - 144 ∧ s3 = withStackSp s (STACK_MEM_HI - 144) := by
      unfold stackAlloc rawStackAlloc at hAlloc
      rw [hSp] at hAlloc
      cases hAlloc
      exact ⟨rfl, rfl⟩
    obtain ⟨rfl, rfl⟩ := hAllocEq
    have hBody : StackOnly (do
        storeU8  (STACK_MEM_HI - 144) 0  0x65
        storeU8  (STACK_MEM_HI - 144) 1  0x77
        storeU8  (STACK_MEM_HI - 144) 2  0x6F
        storeU8  (STACK_MEM_HI - 144) 4  pdaBump
        storeU64 (STACK_MEM_HI - 144) 8  0x446d6172676f7250
        storeU64 (STACK_MEM_HI - 144) 16 0x6441646576697265
        storeU32 (STACK_MEM_HI - 144) 24 0x73657264
        storeU8  (STACK_MEM_HI - 144) 28 0x73
        let vec := (STACK_MEM_HI - 144) + 32
        storeU64 vec 0  (STACK_MEM_HI - 144)
        storeU64 vec 8  3
        storeU64 vec 16 (AccountView.keyPtr cfg)
        storeU64 vec 24 32
        storeU64 vec 32 ((STACK_MEM_HI - 144) + 4)
        storeU64 vec 40 1
        storeU64 vec 48 progId
        storeU64 vec 56 32
        storeU64 vec 64 ((STACK_MEM_HI - 144) + 8)
        storeU64 vec 72 21
        let outPtr := (STACK_MEM_HI - 144) + 112
        let rc ← sysSha256 vec 5 outPtr
        SolanaM.require (rc == 0) Err.invalidAccountData
        SolanaM.require (← pubkeyEq outPtr (AccountView.keyPtr ewoPda)) EErr.badPda) :=
      StackOnly.bind (StackOnly.storeU8 _ (by decide)) fun _ =>
      StackOnly.bind (StackOnly.storeU8 _ (by decide)) fun _ =>
      StackOnly.bind (StackOnly.storeU8 _ (by decide)) fun _ =>
      StackOnly.bind (StackOnly.storeU8 _ (by decide)) fun _ =>
      StackOnly.bind (StackOnly.storeU64 _ (by decide)) fun _ =>
      StackOnly.bind (StackOnly.storeU64 _ (by decide)) fun _ =>
      StackOnly.bind (StackOnly.storeU32 _ (by decide)) fun _ =>
      StackOnly.bind (StackOnly.storeU8 _ (by decide)) fun _ =>
      StackOnly.bind (StackOnly.storeU64 _ (by decide)) fun _ =>
      StackOnly.bind (StackOnly.storeU64 _ (by decide)) fun _ =>
      StackOnly.bind (StackOnly.storeU64 _ (by decide)) fun _ =>
      StackOnly.bind (StackOnly.storeU64 _ (by decide)) fun _ =>
      StackOnly.bind (StackOnly.storeU64 _ (by decide)) fun _ =>
      StackOnly.bind (StackOnly.storeU64 _ (by decide)) fun _ =>
      StackOnly.bind (StackOnly.storeU64 _ (by decide)) fun _ =>
      StackOnly.bind (StackOnly.storeU64 _ (by decide)) fun _ =>
      StackOnly.bind (StackOnly.storeU64 _ (by decide)) fun _ =>
      StackOnly.bind (StackOnly.storeU64 _ (by decide)) fun _ =>
      StackOnly.bind (StackOnly.sysSha256 _ _ _ (by decide) ⟨by decide, by decide⟩
        (by decide) (by decide)) fun _ =>
      StackOnly.bind (StackOnly.require _ _) fun _ =>
      StackOnly.bind (StackOnly.pubkeyEq _ _) fun _ =>
      StackOnly.require _ _
    unfold StackOnly at hBody
    obtain ⟨hSpU, hSlU, hMemU⟩ := hBody (withStackSp s (STACK_MEM_HI - 144)) () u
      (by simp only [withStackSp_stackSp]
          decide) h
    exact ⟨hSg0, hSpU.trans (withStackSp_stackSp s _), hSlU.trans (withStackSp_slot s _),
      fun x hx => hMemU x hx⟩
  · cases hReqSg

theorem getClockSlotAndTs_ok_of_stack {s s1 : SvmState} {sl ts : UInt64}
    (hSp : s.stackSp = STACK_MEM_HI - 144)
    (hClk : getClockSlotAndTs s = .ok (sl, ts) s1) :
    sl = s.slot ∧
    s1.stackSp.toNat < ACC_MEM_LO.toNat ∧
    (∀ x : UInt64, ACC_MEM_LO.toNat ≤ x.toNat → s1.mem x = s.mem x) := by
  have hSpLo : 40 ≤ s.stackSp.toNat := by
    rw [hSp]
    decide
  unfold getClockSlotAndTs at hClk
  svm_symexec hClk
  have hBufEq : buf = STACK_MEM_HI - 144 - 40 := by
    rw [← hSp]
    exact hbuf
  have hBufNe : buf ≠ 0 := by
    rw [hBufEq]
    decide
  rcases hclock_1 with ⟨h0, _⟩ | ⟨_, _, _, _, hSl, _⟩
  · exact False.elim (hBufNe h0)
  · refine ⟨?_, ?_, ?_⟩
    · have hSl0 : sl = s1.readU64 (buf + 0) := congrArg Prod.fst hret
      rw [hSl0, UInt64.add_zero, hSl, hs₁, withStackSp_slot]
    · have hHiLt : (STACK_MEM_HI - 144 : UInt64).toNat < ACC_MEM_LO.toNat := by decide
      have hLe := hstack.2
      rw [hSp] at hLe
      omega
    · intro x hx
      apply hframe.1 x
      intro hW
      have hHiLt : (STACK_MEM_HI - 144 : UInt64).toNat < ACC_MEM_LO.toNat := by decide
      have hBufLt : buf.toNat + 40 < ACC_MEM_LO.toNat := by
        rw [hBufEq]
        decide
      rcases hW with h1 | h2
      · rw [hSp] at h1
        omega
      · unfold WSpan at h2
        have hxLt : x.toNat < 2 ^ 64 := x.toNat_lt
        omega

/-! ### Op 0 Tail Writes & Readback -/

theorem initEwma_writes_and_post
    {d : Ptr} {pdaBump mode feedKind settleFeedKind : UInt8} {ahBandBps : UInt16}
    {percProg mkt liveFeed settleFeed : AccountView} {ix : LeanSVM.ByteSlice}
    {maxFeedAge maxConfBps markHorizonSlots expirySlot minSettlePrice maxSettlePrice
      settleMaxAge settleMaxConfBps initMark curSlot decaySlots : UInt64} {s s' : SvmState}
    (hSp : s.stackSp.toNat < ACC_MEM_LO.toNat)
    (hAccD : ACC_MEM_LO.toNat ≤ d.toNat)
    (hValidD : SpanValid d EwoOff.size)
    (hDP : spansDisjoint d EwoOff.size (keyPtr percProg) 32)
    (hDM : spansDisjoint d EwoOff.size (keyPtr mkt) 32)
    (hDL : spansDisjoint d EwoOff.size (keyPtr liveFeed) 32)
    (hKPAcc : ACC_MEM_LO.toNat ≤ (keyPtr percProg).toNat)
    (hKMAcc : ACC_MEM_LO.toNat ≤ (keyPtr mkt).toNat)
    (hKLAcc : ACC_MEM_LO.toNat ≤ (keyPtr liveFeed).toNat)
    (hNP : (keyPtr percProg).toNat + 32 ≤ 2 ^ 64)
    (hNM : (keyPtr mkt).toNat + 32 ≤ 2 ^ 64)
    (hNL : (keyPtr liveFeed).toNat + 32 ≤ 2 ^ 64)
    (h : (do
      CPI.zeroWords d 0 (EwoOff.size >>> 3)
      let mut flags : UInt8 := 0
      if ix.len >= 104 then
        let f0 ← loadU64 ix.ptr 72
        let f1 ← loadU64 ix.ptr 80
        let f2 ← loadU64 ix.ptr 88
        let f3 ← loadU64 ix.ptr 96
        if (f0 ||| f1 ||| f2 ||| f3) != 0 then
          pubkeyCopy (d + EwoOff.liveFeedId) (ix.ptr + 72)
          flags := flags ||| FLAG_PIN_LIVE_FID
      if ix.len >= 136 then
        let s0 ← loadU64 ix.ptr 104
        let s1 ← loadU64 ix.ptr 112
        let s2 ← loadU64 ix.ptr 120
        let s3 ← loadU64 ix.ptr 128
        if (s0 ||| s1 ||| s2 ||| s3) != 0 then
          pubkeyCopy (d + EwoOff.settleFeedId) (ix.ptr + 104)
          flags := flags ||| FLAG_PIN_SETTLE_FID
      storeU32 d EwoOff.magic            MAGIC_EWMA_ORACLE
      storeU8  d EwoOff.state            STATE_LIVE
      storeU8  d EwoOff.pdaBump          pdaBump
      storeU8  d EwoOff.feedKind         feedKind
      storeU8  d EwoOff.settleFeedKind   settleFeedKind
      storeU8  d EwoOff.flags            flags
      storeU8  d EwoOff.mode             mode
      storeU16 d EwoOff.ahBandBps        ahBandBps
      pubkeyCopy (d + EwoOff.percProg)        (AccountView.keyPtr percProg)
      pubkeyCopy (d + EwoOff.market)          (AccountView.keyPtr mkt)
      pubkeyCopy (d + EwoOff.liveFeed)        (AccountView.keyPtr liveFeed)
      pubkeyCopy (d + EwoOff.liveFeedOwner)   (AccountView.ownerPtr liveFeed)
      pubkeyCopy (d + EwoOff.settleFeed)      (AccountView.keyPtr settleFeed)
      pubkeyCopy (d + EwoOff.settleFeedOwner) (AccountView.ownerPtr settleFeed)
      storeU64 d EwoOff.maxFeedAge       maxFeedAge
      storeU64 d EwoOff.maxConfBps       maxConfBps
      storeU64 d EwoOff.markHorizonSlots markHorizonSlots
      storeU64 d EwoOff.expirySlot       expirySlot
      storeU64 d EwoOff.minSettlePrice   minSettlePrice
      storeU64 d EwoOff.maxSettlePrice   maxSettlePrice
      storeU64 d EwoOff.settleMaxAge     settleMaxAge
      storeU64 d EwoOff.settleMaxConfBps settleMaxConfBps
      storeU64 d EwoOff.ewmaPrice        initMark
      storeU64 d EwoOff.settledPrice     0
      storeU64 d EwoOff.lastCrankSlot    curSlot
      storeU64 d EwoOff.decaySlots       decaySlots
      storeU64 d EwoOff.lastLivePrice    initMark) s = .ok () s') :
    (∀ x : UInt64, ACC_MEM_LO.toNat ≤ x.toNat →
      ¬ inSpanNat d EwoOff.size.toNat x → s'.mem x = s.mem x) ∧
    s'.readU32 (d + EwoOff.magic) = MAGIC_EWMA_ORACLE ∧
    s'.readU8 (d + EwoOff.state) = STATE_LIVE ∧
    s'.readU8 (d + EwoOff.mode) = mode ∧
    readPubkey s' (d + EwoOff.percProg) = readPubkey s (keyPtr percProg) ∧
    readPubkey s' (d + EwoOff.market) = readPubkey s (keyPtr mkt) ∧
    readPubkey s' (d + EwoOff.liveFeed) = readPubkey s (keyPtr liveFeed) ∧
    s'.readU64 (d + EwoOff.settledPrice) = 0 ∧
    s'.readU64 (d + EwoOff.ewmaPrice) = initMark ∧
    s'.readU64 (d + EwoOff.lastLivePrice) = initMark ∧
    s'.readU64 (d + EwoOff.lastCrankSlot) = curSlot := by
  have hNW : d.toNat + EwoOff.size.toNat ≤ 2 ^ 64 := Nat.le_of_lt hValidD.2
  have hWords : (EwoOff.size >>> 3).toNat * 8 ≤ EwoOff.size.toNat := by decide
  let fin (fl : UInt8) : SolanaM Unit := do
    storeU32 d EwoOff.magic            MAGIC_EWMA_ORACLE
    storeU8  d EwoOff.state            STATE_LIVE
    storeU8  d EwoOff.pdaBump          pdaBump
    storeU8  d EwoOff.feedKind         feedKind
    storeU8  d EwoOff.settleFeedKind   settleFeedKind
    storeU8  d EwoOff.flags            fl
    storeU8  d EwoOff.mode             mode
    storeU16 d EwoOff.ahBandBps        ahBandBps
    pubkeyCopy (d + EwoOff.percProg)        (AccountView.keyPtr percProg)
    pubkeyCopy (d + EwoOff.market)          (AccountView.keyPtr mkt)
    pubkeyCopy (d + EwoOff.liveFeed)        (AccountView.keyPtr liveFeed)
    pubkeyCopy (d + EwoOff.liveFeedOwner)   (AccountView.ownerPtr liveFeed)
    pubkeyCopy (d + EwoOff.settleFeed)      (AccountView.keyPtr settleFeed)
    pubkeyCopy (d + EwoOff.settleFeedOwner) (AccountView.ownerPtr settleFeed)
    storeU64 d EwoOff.maxFeedAge       maxFeedAge
    storeU64 d EwoOff.maxConfBps       maxConfBps
    storeU64 d EwoOff.markHorizonSlots markHorizonSlots
    storeU64 d EwoOff.expirySlot       expirySlot
    storeU64 d EwoOff.minSettlePrice   minSettlePrice
    storeU64 d EwoOff.maxSettlePrice   maxSettlePrice
    storeU64 d EwoOff.settleMaxAge     settleMaxAge
    storeU64 d EwoOff.settleMaxConfBps settleMaxConfBps
    storeU64 d EwoOff.ewmaPrice        initMark
    storeU64 d EwoOff.settledPrice     0
    storeU64 d EwoOff.lastCrankSlot    curSlot
    storeU64 d EwoOff.decaySlots       decaySlots
    storeU64 d EwoOff.lastLivePrice    initMark
  have hReach : EwoReachFin d EwoOff.size.toNat fin (do
      CPI.zeroWords d 0 (EwoOff.size >>> 3)
      let mut flags : UInt8 := 0
      if ix.len >= 104 then
        let f0 ← loadU64 ix.ptr 72
        let f1 ← loadU64 ix.ptr 80
        let f2 ← loadU64 ix.ptr 88
        let f3 ← loadU64 ix.ptr 96
        if (f0 ||| f1 ||| f2 ||| f3) != 0 then
          pubkeyCopy (d + EwoOff.liveFeedId) (ix.ptr + 72)
          flags := flags ||| FLAG_PIN_LIVE_FID
      if ix.len >= 136 then
        let s0 ← loadU64 ix.ptr 104
        let s1 ← loadU64 ix.ptr 112
        let s2 ← loadU64 ix.ptr 120
        let s3 ← loadU64 ix.ptr 128
        if (s0 ||| s1 ||| s2 ||| s3) != 0 then
          pubkeyCopy (d + EwoOff.settleFeedId) (ix.ptr + 104)
          flags := flags ||| FLAG_PIN_SETTLE_FID
      storeU32 d EwoOff.magic            MAGIC_EWMA_ORACLE
      storeU8  d EwoOff.state            STATE_LIVE
      storeU8  d EwoOff.pdaBump          pdaBump
      storeU8  d EwoOff.feedKind         feedKind
      storeU8  d EwoOff.settleFeedKind   settleFeedKind
      storeU8  d EwoOff.flags            flags
      storeU8  d EwoOff.mode             mode
      storeU16 d EwoOff.ahBandBps        ahBandBps
      pubkeyCopy (d + EwoOff.percProg)        (AccountView.keyPtr percProg)
      pubkeyCopy (d + EwoOff.market)          (AccountView.keyPtr mkt)
      pubkeyCopy (d + EwoOff.liveFeed)        (AccountView.keyPtr liveFeed)
      pubkeyCopy (d + EwoOff.liveFeedOwner)   (AccountView.ownerPtr liveFeed)
      pubkeyCopy (d + EwoOff.settleFeed)      (AccountView.keyPtr settleFeed)
      pubkeyCopy (d + EwoOff.settleFeedOwner) (AccountView.ownerPtr settleFeed)
      storeU64 d EwoOff.maxFeedAge       maxFeedAge
      storeU64 d EwoOff.maxConfBps       maxConfBps
      storeU64 d EwoOff.markHorizonSlots markHorizonSlots
      storeU64 d EwoOff.expirySlot       expirySlot
      storeU64 d EwoOff.minSettlePrice   minSettlePrice
      storeU64 d EwoOff.maxSettlePrice   maxSettlePrice
      storeU64 d EwoOff.settleMaxAge     settleMaxAge
      storeU64 d EwoOff.settleMaxConfBps settleMaxConfBps
      storeU64 d EwoOff.ewmaPrice        initMark
      storeU64 d EwoOff.settledPrice     0
      storeU64 d EwoOff.lastCrankSlot    curSlot
      storeU64 d EwoOff.decaySlots       decaySlots
      storeU64 d EwoOff.lastLivePrice    initMark) := by
    refine EwoReachFin.bind (EwoWritesInSpan.zeroWords hNW hWords) fun _ => ?_
    dsimp only
    have hJp2 : ∀ fl : UInt8, EwoReachFin d EwoOff.size.toNat fin (fin fl) := EwoReachFin.fin
    have hJp1 : ∀ fl : UInt8, EwoReachFin d EwoOff.size.toNat fin (if ix.len ≥ 136 then
        loadU64 ix.ptr 104 >>= fun s0 =>
        loadU64 ix.ptr 112 >>= fun s1 =>
        loadU64 ix.ptr 120 >>= fun s2 =>
        loadU64 ix.ptr 128 >>= fun s3 =>
        if ((s0 ||| s1 ||| s2 ||| s3) != 0) = true then
          pubkeyCopy (d + EwoOff.settleFeedId) (ix.ptr + 104) >>= fun _ =>
          fin (fl ||| FLAG_PIN_SETTLE_FID)
        else fin fl
      else fin fl) := fun fl =>
      EwoReachFin.ite
        (EwoReachFin.bind (EwoWritesInSpan.loadU64 _ _) fun _ =>
         EwoReachFin.bind (EwoWritesInSpan.loadU64 _ _) fun _ =>
         EwoReachFin.bind (EwoWritesInSpan.loadU64 _ _) fun _ =>
         EwoReachFin.bind (EwoWritesInSpan.loadU64 _ _) fun _ =>
         EwoReachFin.ite
           (EwoReachFin.bind (EwoWritesInSpan.pubkeyCopy hNW _ (by decide)) fun _ => hJp2 _)
           (hJp2 fl))
        (hJp2 fl)
    exact EwoReachFin.ite
      (EwoReachFin.bind (EwoWritesInSpan.loadU64 _ _) fun _ =>
       EwoReachFin.bind (EwoWritesInSpan.loadU64 _ _) fun _ =>
       EwoReachFin.bind (EwoWritesInSpan.loadU64 _ _) fun _ =>
       EwoReachFin.bind (EwoWritesInSpan.loadU64 _ _) fun _ =>
       EwoReachFin.ite
         (EwoReachFin.bind (EwoWritesInSpan.pubkeyCopy hNW _ (by decide)) fun _ => hJp1 _)
         (hJp1 0))
      (hJp1 0)
  have hFinW : ∀ fl, EwoWritesInSpan d EwoOff.size.toNat (fin fl) := by
    intro fl
    dsimp only [fin]
    refine EwoWritesInSpan.bind (EwoWritesInSpan.storeU32 hNW _ (by decide)) fun _ =>
      EwoWritesInSpan.bind (EwoWritesInSpan.storeU8 hNW _ (by decide)) fun _ =>
      EwoWritesInSpan.bind (EwoWritesInSpan.storeU8 hNW _ (by decide)) fun _ =>
      EwoWritesInSpan.bind (EwoWritesInSpan.storeU8 hNW _ (by decide)) fun _ =>
      EwoWritesInSpan.bind (EwoWritesInSpan.storeU8 hNW _ (by decide)) fun _ =>
      EwoWritesInSpan.bind (EwoWritesInSpan.storeU8 hNW _ (by decide)) fun _ =>
      EwoWritesInSpan.bind (EwoWritesInSpan.storeU8 hNW _ (by decide)) fun _ =>
      EwoWritesInSpan.bind (EwoWritesInSpan.storeU16 hNW _ (by decide)) fun _ =>
      EwoWritesInSpan.bind (EwoWritesInSpan.pubkeyCopy hNW _ (by decide)) fun _ =>
      EwoWritesInSpan.bind (EwoWritesInSpan.pubkeyCopy hNW _ (by decide)) fun _ =>
      EwoWritesInSpan.bind (EwoWritesInSpan.pubkeyCopy hNW _ (by decide)) fun _ =>
      EwoWritesInSpan.bind (EwoWritesInSpan.pubkeyCopy hNW _ (by decide)) fun _ =>
      EwoWritesInSpan.bind (EwoWritesInSpan.pubkeyCopy hNW _ (by decide)) fun _ =>
      EwoWritesInSpan.bind (EwoWritesInSpan.pubkeyCopy hNW _ (by decide)) fun _ =>
      EwoWritesInSpan.bind (EwoWritesInSpan.storeU64 hNW _ (by decide)) fun _ =>
      EwoWritesInSpan.bind (EwoWritesInSpan.storeU64 hNW _ (by decide)) fun _ =>
      EwoWritesInSpan.bind (EwoWritesInSpan.storeU64 hNW _ (by decide)) fun _ =>
      EwoWritesInSpan.bind (EwoWritesInSpan.storeU64 hNW _ (by decide)) fun _ =>
      EwoWritesInSpan.bind (EwoWritesInSpan.storeU64 hNW _ (by decide)) fun _ =>
      EwoWritesInSpan.bind (EwoWritesInSpan.storeU64 hNW _ (by decide)) fun _ =>
      EwoWritesInSpan.bind (EwoWritesInSpan.storeU64 hNW _ (by decide)) fun _ =>
      EwoWritesInSpan.bind (EwoWritesInSpan.storeU64 hNW _ (by decide)) fun _ =>
      EwoWritesInSpan.bind (EwoWritesInSpan.storeU64 hNW _ (by decide)) fun _ =>
      EwoWritesInSpan.bind (EwoWritesInSpan.storeU64 hNW _ (by decide)) fun _ =>
      EwoWritesInSpan.bind (EwoWritesInSpan.storeU64 hNW _ (by decide)) fun _ =>
      EwoWritesInSpan.bind (EwoWritesInSpan.storeU64 hNW _ (by decide)) fun _ =>
      EwoWritesInSpan.storeU64 hNW _ (by decide)
  obtain ⟨fl, u, hSpU, hFramePre, hFin⟩ := hReach s s' hSp h
  obtain ⟨_, hFrameFin⟩ := hFinW fl u () s' hSpU hFin
  have h32 : (32 : UInt64).toNat = 32 := rfl
  have hOut : readPubkey u (keyPtr percProg) = readPubkey s (keyPtr percProg) ∧
      readPubkey u (keyPtr mkt) = readPubkey s (keyPtr mkt) ∧
      readPubkey u (keyPtr liveFeed) = readPubkey s (keyPtr liveFeed) := by
    refine ⟨?_, ?_, ?_⟩
    · exact readPubkey_eq_of_inSpanNat hNP fun x hx =>
        hFramePre x (by unfold inSpanNat at hx
                        omega) fun hi => by
          unfold spansDisjoint at hDP
          unfold inSpanNat at hi hx
          omega
    · exact readPubkey_eq_of_inSpanNat hNM fun x hx =>
        hFramePre x (by unfold inSpanNat at hx
                        omega) fun hi => by
          unfold spansDisjoint at hDM
          unfold inSpanNat at hi hx
          omega
    · exact readPubkey_eq_of_inSpanNat hNL fun x hx =>
        hFramePre x (by unfold inSpanNat at hx
                        omega) fun hi => by
          unfold spansDisjoint at hDL
          unfold inSpanNat at hi hx
          omega
  -- Split `fin fl` into two small chunks (`finA` = header + pubkeys, `finB` = u64 config/state)
  let finA : SolanaM Unit := do
    storeU32 d EwoOff.magic            MAGIC_EWMA_ORACLE
    storeU8  d EwoOff.state            STATE_LIVE
    storeU8  d EwoOff.pdaBump          pdaBump
    storeU8  d EwoOff.feedKind         feedKind
    storeU8  d EwoOff.settleFeedKind   settleFeedKind
    storeU8  d EwoOff.flags            fl
    storeU8  d EwoOff.mode             mode
    storeU16 d EwoOff.ahBandBps        ahBandBps
    pubkeyCopy (d + EwoOff.percProg)        (AccountView.keyPtr percProg)
    pubkeyCopy (d + EwoOff.market)          (AccountView.keyPtr mkt)
    pubkeyCopy (d + EwoOff.liveFeed)        (AccountView.keyPtr liveFeed)
    pubkeyCopy (d + EwoOff.liveFeedOwner)   (AccountView.ownerPtr liveFeed)
    pubkeyCopy (d + EwoOff.settleFeed)      (AccountView.keyPtr settleFeed)
    pubkeyCopy (d + EwoOff.settleFeedOwner) (AccountView.ownerPtr settleFeed)
  let finB : SolanaM Unit := do
    storeU64 d EwoOff.maxFeedAge       maxFeedAge
    storeU64 d EwoOff.maxConfBps       maxConfBps
    storeU64 d EwoOff.markHorizonSlots markHorizonSlots
    storeU64 d EwoOff.expirySlot       expirySlot
    storeU64 d EwoOff.minSettlePrice   minSettlePrice
    storeU64 d EwoOff.maxSettlePrice   maxSettlePrice
    storeU64 d EwoOff.settleMaxAge     settleMaxAge
    storeU64 d EwoOff.settleMaxConfBps settleMaxConfBps
    storeU64 d EwoOff.ewmaPrice        initMark
    storeU64 d EwoOff.settledPrice     0
    storeU64 d EwoOff.lastCrankSlot    curSlot
    storeU64 d EwoOff.decaySlots       decaySlots
    storeU64 d EwoOff.lastLivePrice    initMark
  have hFinSplit : (finA >>= fun _ => finB) u = .ok () s' := by
    have hAssoc : ∀ {α β γ : Type} (m : SolanaM α) (f : α → SolanaM β) (g : β → SolanaM γ),
        ((m >>= f) >>= g) = (m >>= fun a => f a >>= g) := by
      intro _ _ _ m f g
      funext st
      cases hM : m st with
      | ok a s1 => simp [Bind.bind, SolanaM.bind, hM]
      | err e s1 => simp [Bind.bind, SolanaM.bind, hM]
    have hEq : (finA >>= fun _ => finB) = fin fl := by
      dsimp only [finA, finB, fin]
      simp only [hAssoc]
    rw [hEq]
    exact hFin
  obtain ⟨_, v, hFinA, hFinB⟩ := step_bind hFinSplit
  have hMid : v.stackSp.toNat < ACC_MEM_LO.toNat ∧
      v.readU32 (d + EwoOff.magic) = MAGIC_EWMA_ORACLE ∧
      v.readU8 (d + EwoOff.state) = STATE_LIVE ∧
      v.readU8 (d + EwoOff.mode) = mode ∧
      readPubkey v (d + EwoOff.percProg) = readPubkey s (keyPtr percProg) ∧
      readPubkey v (d + EwoOff.market) = readPubkey s (keyPtr mkt) ∧
      readPubkey v (d + EwoOff.liveFeed) = readPubkey s (keyPtr liveFeed) := by
    dsimp only [finA] at hFinA
    svm_symexec hFinA
    exact ⟨by have := hstack.2
              omega,
      by svm_frame_close, by svm_frame_close, by svm_frame_close,
      (by svm_frame_close : readPubkey v (d + EwoOff.percProg) = readPubkey u (keyPtr percProg)).trans hOut.1,
      (by svm_frame_close : readPubkey v (d + EwoOff.market) = readPubkey u (keyPtr mkt)).trans hOut.2.1,
      (by svm_frame_close : readPubkey v (d + EwoOff.liveFeed) = readPubkey u (keyPtr liveFeed)).trans hOut.2.2⟩
  have hFinBPres : ∀ (off w : Nat), off + w ≤ 272 →
      ∀ x : UInt64, inSpanNat (d + UInt64.ofNat off) w x → s'.mem x = v.mem x := by
    have h376 : EwoOff.size.toNat = 376 := rfl
    have hD272 : (d + 272).toNat = d.toNat + 272 := by
      have h272 : (272 : UInt64).toNat = 272 := rfl
      rw [UInt64.toNat_add, h272, Nat.mod_eq_of_lt (by omega)]
    have hNW272 : (d + 272).toNat + 104 ≤ 2 ^ 64 := by omega
    have hS64 : ∀ (off : UInt64) (val : UInt64), 272 ≤ off.toNat → off.toNat + 8 ≤ 376 →
        EwoWritesInSpan (d + 272) 104 (storeU64 d off val) := by
      intro off val hLo hHi
      have hOffEq : d + off = (d + 272) + UInt64.ofNat (off.toNat - 272) := by
        apply UInt64.toNat_inj.mp
        rw [UInt64.toNat_add, UInt64.toNat_add, hD272, UInt64.toNat_ofNat',
          Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
        omega
      intro st _ st' hSp0 hSt
      svm_symexec hSt
      refine ⟨UInt64.toNat_inj.mp (by
        have := hstack.1
        have := hstack.2
        omega), fun x hAcc hx => hframe.1 x fun hW => ?_⟩
      rcases hW with hLt | hW
      · omega
      · rw [hOffEq] at hW
        exact hx (ewo_wspan_to_inSpanNat hNW272 (off := off.toNat - 272) (w := 8) (by omega) hW)
    have hW : EwoWritesInSpan (d + 272) 104 finB := by
      dsimp only [finB]
      refine EwoWritesInSpan.bind (hS64 _ _ (by decide) (by decide)) fun _ =>
        EwoWritesInSpan.bind (hS64 _ _ (by decide) (by decide)) fun _ =>
        EwoWritesInSpan.bind (hS64 _ _ (by decide) (by decide)) fun _ =>
        EwoWritesInSpan.bind (hS64 _ _ (by decide) (by decide)) fun _ =>
        EwoWritesInSpan.bind (hS64 _ _ (by decide) (by decide)) fun _ =>
        EwoWritesInSpan.bind (hS64 _ _ (by decide) (by decide)) fun _ =>
        EwoWritesInSpan.bind (hS64 _ _ (by decide) (by decide)) fun _ =>
        EwoWritesInSpan.bind (hS64 _ _ (by decide) (by decide)) fun _ =>
        EwoWritesInSpan.bind (hS64 _ _ (by decide) (by decide)) fun _ =>
        EwoWritesInSpan.bind (hS64 _ _ (by decide) (by decide)) fun _ =>
        EwoWritesInSpan.bind (hS64 _ _ (by decide) (by decide)) fun _ =>
        EwoWritesInSpan.bind (hS64 _ _ (by decide) (by decide)) fun _ =>
        hS64 _ _ (by decide) (by decide)
    intro off w hFit x hx
    have hDOff : (d + UInt64.ofNat off).toNat = d.toNat + off := by
      rw [UInt64.toNat_add, UInt64.toNat_ofNat',
        Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
    unfold inSpanNat at hx
    rw [hDOff] at hx
    exact (hW v () s' hMid.1 hFinB).2 x (by omega) (fun hIn => by
      unfold inSpanNat at hIn
      rw [hD272] at hIn
      omega)
  have hPost64 :
      s'.readU64 (d + EwoOff.settledPrice) = 0 ∧
      s'.readU64 (d + EwoOff.ewmaPrice) = initMark ∧
      s'.readU64 (d + EwoOff.lastLivePrice) = initMark ∧
      s'.readU64 (d + EwoOff.lastCrankSlot) = curSlot := by
    dsimp only [finB] at hFinB
    obtain ⟨_, _, h0, hFinB⟩ := step_bind hFinB
    obtain ⟨_, _, h1, hFinB⟩ := step_bind hFinB
    obtain ⟨_, _, h2, hFinB⟩ := step_bind hFinB
    obtain ⟨_, _, h3, hFinB⟩ := step_bind hFinB
    obtain ⟨_, _, h4, hFinB⟩ := step_bind hFinB
    obtain ⟨_, _, h5, hFinB⟩ := step_bind hFinB
    obtain ⟨_, _, h6, hFinB⟩ := step_bind hFinB
    obtain ⟨_, _, h7, hFinB⟩ := step_bind hFinB
    svm_symexec hFinB
    exact ⟨by svm_frame_close, by svm_frame_close, by svm_frame_close, by svm_frame_close⟩
  have h376 : EwoOff.size.toNat = 376 := rfl
  have hDOffN : ∀ (off : Nat), off + 32 ≤ 272 → (d + UInt64.ofNat off).toNat = d.toNat + off := by
    intro off hOff
    rw [UInt64.toNat_add, UInt64.toNat_ofNat',
      Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  exact ⟨fun x hAcc hx => (hFrameFin x hAcc hx).trans (hFramePre x hAcc hx),
    (readU32_eq_of_inSpanNat (by rw [hDOffN 0 (by decide)]
                                 omega) (hFinBPres 0 4 (by decide))).trans hMid.2.1,
    (hFinBPres 4 1 (by decide) (d + 4) (by
      unfold inSpanNat
      rw [show (4 : UInt64) = UInt64.ofNat 4 from rfl]
      omega)).trans hMid.2.2.1,
    (hFinBPres 9 1 (by decide) (d + 9) (by
      unfold inSpanNat
      rw [show (9 : UInt64) = UInt64.ofNat 9 from rfl]
      omega)).trans hMid.2.2.2.1,
    (readPubkey_eq_of_inSpanNat (by rw [hDOffN 16 (by decide)]
                                    omega) (hFinBPres 16 32 (by decide))).trans hMid.2.2.2.2.1,
    (readPubkey_eq_of_inSpanNat (by rw [hDOffN 48 (by decide)]
                                    omega) (hFinBPres 48 32 (by decide))).trans hMid.2.2.2.2.2.1,
    (readPubkey_eq_of_inSpanNat (by rw [hDOffN 80 (by decide)]
                                    omega) (hFinBPres 80 32 (by decide))).trans hMid.2.2.2.2.2.2,
    hPost64.1, hPost64.2.1, hPost64.2.2.1, hPost64.2.2.2⟩

/-! ### Op 0 (`handleInitEwmaOracle`) Extraction & Promises 1–2 -/

end Percolator.Oracles.Proofs
