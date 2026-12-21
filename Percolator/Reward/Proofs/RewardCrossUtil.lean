import Percolator.Reward.Proofs.RewardCrossFwd
import Percolator.Reward.Proofs.RewardClaimLivenessPrep

/-!
# Percolator.Reward.Proofs.RewardCrossUtil

Helper lemmas for `RewardCrossExec`: memory-only transfer of `Input.parseIxOnly` / `skipAccounts` /
`nextCursor`, plus the 7-slot stack-array allocation specification `store_accs7_spec`.
-/
namespace Percolator.Reward.Proofs

open LeanSVM LeanSVM.Verify LeanSVM.Verify.ConstructiveChainAuto
open LeanSVM.Verify.TxForward LeanSVM.Verify.MathSpecs
open LeanSVM.Verify.CheckedDispatch (bind_ok)
open Percolator Percolator.RewardModule

theorem nextCursor_mem_eq {p q : Ptr} {s1 s2 : SvmState} (hMem : s1.mem = s2.mem)
    (h : AccountView.nextCursor p s1 = .ok q s1) :
    AccountView.nextCursor p s2 = .ok q s2 := by
  have hU8 : s2.readU8 p = s1.readU8 p := by
    change s2.mem p = s1.mem p
    rw [hMem]
  have hU64 : s2.readU64 (p + ABI.accDataLenOffset) = s1.readU64 (p + ABI.accDataLenOffset) := by
    change memReadU64 s2.mem _ = memReadU64 s1.mem _
    rw [hMem]
  unfold AccountView.nextCursor rawLoadU64 rawLoadU8 at h ⊢
  simp only [Bind.bind, SolanaM.bind, Pure.pure] at h ⊢
  rw [hU8]
  by_cases hD : (s1.readU8 p == ABI.nonDupMarker) = true
  · rw [ite_eq_left hD] at h ⊢
    simp only [SolanaM.bind, SolanaM.pure] at h ⊢
    rw [hU64]
    cases h
    rfl
  · rw [ite_eq_right hD] at h ⊢
    cases h
    rfl

private theorem nextCursor_st_eq {p q : Ptr} {s1 s2 : SvmState}
    (h : AccountView.nextCursor p s1 = .ok q s2) : s2 = s1 := by
  unfold AccountView.nextCursor rawLoadU64 rawLoadU8 at h
  simp only [Bind.bind, SolanaM.bind, Pure.pure] at h
  split at h
  · cases h
    rfl
  · cases h
    rfl

private theorem skipAccounts_st_eq :
    ∀ (k : Nat) (cur : Ptr) (rem : UInt64) (u v : SvmState) (r : Ptr),
      rem.toNat = k → Input.skipAccounts cur rem u = .ok r v → v = u
  | 0, cur, rem, u, v, r, hk, hs => by
    have h0 : rem = 0 := UInt64.toNat_inj.mp hk
    subst h0
    rw [Input.skipAccounts] at hs
    simp only [↓reduceDIte] at hs
    cases hs
    rfl
  | k + 1, cur, rem, u, v, r, hk, hs => by
    have hNe : rem ≠ 0 := fun h0 => by
      subst h0
      exact Nat.succ_ne_zero k hk.symm
    have hSub : (rem - 1).toNat = k := by
      have h1 : (1 : UInt64).toNat = 1 := rfl
      rw [UInt64.toNat_sub_of_le rem 1 (UInt64.le_iff_toNat_le.mpr (by omega)), hk, h1]
      omega
    rw [Input.skipAccounts, dite_eq_right hNe] at hs
    obtain ⟨nxt, u', hNc, hR⟩ := (bind_ok_iff ..).mp hs
    have hU' : u' = u := nextCursor_st_eq hNc
    rw [hU'] at hR
    exact skipAccounts_st_eq k nxt (rem - 1) u v r hSub hR

private theorem skipAccounts_mem_eq :
    ∀ (n : Nat) (cur q : Ptr) (rem : UInt64) (s1 s2 : SvmState), rem.toNat = n →
      s1.mem = s2.mem → Input.skipAccounts cur rem s1 = .ok q s1 →
      Input.skipAccounts cur rem s2 = .ok q s2
  | 0, cur, q, rem, s1, s2, hn, _, h => by
    have h0 : rem = 0 := UInt64.toNat_inj.mp hn
    subst h0
    rw [Input.skipAccounts] at h ⊢
    simp only [↓reduceDIte] at h ⊢
    cases h
    rfl
  | n + 1, cur, q, rem, s1, s2, hn, hMem, h => by
    have hNe : rem ≠ 0 := fun h0 => by
      subst h0
      exact Nat.succ_ne_zero n hn.symm
    have hSub : (rem - 1).toNat = n := by
      have h1 : (1 : UInt64).toNat = 1 := rfl
      rw [UInt64.toNat_sub_of_le rem 1 (UInt64.le_iff_toNat_le.mpr (by omega)), hn, h1]
      omega
    rw [Input.skipAccounts] at h ⊢
    rw [dite_eq_right hNe] at h ⊢
    obtain ⟨nxt, s1', hNc, hRec⟩ := (bind_ok_iff ..).mp h
    have hS1' : s1' = s1 := nextCursor_st_eq hNc
    rw [hS1'] at hNc hRec
    rw [bind_ok (nextCursor_mem_eq hMem hNc)]
    exact skipAccounts_mem_eq n nxt q (rem - 1) s1 s2 hSub hMem hRec

theorem parseIxOnly_mem_eq {input n a0 pid : Ptr} {ix : LeanSVM.ByteSlice} {s1 s2 : SvmState}
    (hMem : s1.mem = s2.mem)
    (h : Input.parseIxOnly input s1 = .ok (n, a0, ix, pid) s1) :
    Input.parseIxOnly input s2 = .ok (n, a0, ix, pid) s2 := by
  unfold Input.parseIxOnly Input.numAccounts at h ⊢
  obtain ⟨n', sA, hN, h⟩ := (bind_ok_iff ..).mp h
  cases hN
  obtain ⟨aft, sB, hSk, h⟩ := (bind_ok_iff ..).mp h
  have hSB : sB = s1 := skipAccounts_st_eq _ _ _ _ _ _ rfl hSk
  rw [hSB] at hSk h
  have hRdN : s2.readU64 input = s1.readU64 input := by
    change memReadU64 s2.mem input = memReadU64 s1.mem input
    rw [hMem]
  have hRdL : s2.readU64 aft = s1.readU64 aft := by
    change memReadU64 s2.mem aft = memReadU64 s1.mem aft
    rw [hMem]
  rw [bind_ok (rfl : rawLoadU64 input s2 = .ok (s2.readU64 input) s2),
    hRdN, bind_ok (skipAccounts_mem_eq _ _ _ _ s1 s2 rfl hMem hSk),
    bind_ok (rfl : rawLoadU64 aft s2 = .ok (s2.readU64 aft) s2), hRdL]
  cases h
  rfl

private theorem readU64_writeU64_disj (s : SvmState) (p q v : UInt64)
    (hp : p.toNat + 8 ≤ 2 ^ 64) (hq : q.toNat + 8 ≤ 2 ^ 64) (hDisj : spansDisjoint p 8 q 8) :
    (s.writeU64 q v).readU64 p = s.readU64 p :=
  readU64_eq_of_memEqRange hp fun x hx =>
    mem_writeU64_outside_span s q x v hq fun hqIn => by
      unfold spansDisjoint at hDisj
      unfold inSpan at hx hqIn
      omega

theorem store_accs7_spec (p2 p3 p4 p5 p6 p7 p8 : Ptr) (s0 : SvmState)
    (hSp0 : s0.stackSp = STACK_MEM_HI) :
    ∃ a7 sA7,
      (∀ (f : Ptr → SolanaM Unit),
        (do
          let accs7 ← stackAlloc 56
          storeU64 accs7 0 p2
          storeU64 accs7 8 p3
          storeU64 accs7 16 p4
          storeU64 accs7 24 p5
          storeU64 accs7 32 p6
          storeU64 accs7 40 p7
          storeU64 accs7 48 p8
          f accs7) s0 = f a7 sA7) ∧
      sA7.readU64 a7 = p2 ∧ sA7.readU64 (a7 + 8) = p3 ∧ sA7.readU64 (a7 + 16) = p4 ∧
      sA7.readU64 (a7 + 24) = p5 ∧ sA7.readU64 (a7 + 32) = p6 ∧ sA7.readU64 (a7 + 40) = p7 ∧
      sA7.readU64 (a7 + 48) = p8 ∧
      (∀ x : Ptr, STACK_MEM_HI.toNat ≤ x.toNat → sA7.mem x = s0.mem x) ∧
      sA7.stackSp = STACK_MEM_HI - 56 ∧
      sA7.cpiHandler = s0.cpiHandler ∧
      sA7.linkedCalleeProgs = s0.linkedCalleeProgs ∧
      sA7.cpiBaselineMem = s0.cpiBaselineMem ∧
      sA7.txDataAllocated = s0.txDataAllocated ∧
      sA7.callerProgramId = s0.callerProgramId ∧
      sA7.callerSlotPrivileges = s0.callerSlotPrivileges ∧
      sA7.callerSlotOrigDataLens = s0.callerSlotOrigDataLens ∧
      sA7.slot = s0.slot := by
  let a7 : Ptr := STACK_MEM_HI - 56
  have hA7Nat : a7.toNat = STACK_MEM_HI.toNat - 56 := by decide
  have hStLo : 1024 ≤ STACK_MEM_HI.toNat := by decide
  have hStMax : STACK_MEM_HI.toNat < 2 ^ 64 := by decide
  have hOff (k : UInt64) (hk : k.toNat ≤ 48) : (a7 + k).toNat = a7.toNat + k.toNat :=
    u64_add_toNat_noWrap (by omega)
  have hFit (k : UInt64) (hk : k.toNat ≤ 48) : (a7 + k).toNat + 8 < 2 ^ 64 := by
    have := hOff k hk
    omega
  have hFitLe (k : UInt64) (hk : k.toNat ≤ 48) : (a7 + k).toNat + 8 ≤ 2 ^ 64 :=
    Nat.le_of_lt (hFit k hk)
  have hDisj (a b : UInt64) (ha : a.toNat ≤ 48) (hb : b.toNat ≤ 48)
      (hd : a.toNat + 8 ≤ b.toNat ∨ b.toNat + 8 ≤ a.toNat) :
      spansDisjoint (a7 + a) 8 (a7 + b) 8 := by
    unfold spansDisjoint
    have := hOff a ha
    have := hOff b hb
    have h8 : (8 : UInt64).toNat = 8 := rfl
    omega
  have hDisj0 (b : UInt64) (hb : 8 ≤ b.toNat ∧ b.toNat ≤ 48) : spansDisjoint a7 8 (a7 + b) 8 := by
    simpa [UInt64.add_zero] using hDisj 0 b (by decide) hb.2 (Or.inl hb.1)
  let sA7 : SvmState :=
    (((((((({ s0 with stackSp := a7 }).writeU64 (a7 + 0) p2).writeU64 (a7 + 8) p3).writeU64
      (a7 + 16) p4).writeU64 (a7 + 24) p5).writeU64 (a7 + 32) p6).writeU64
      (a7 + 40) p7).writeU64 (a7 + 48) p8)
  refine ⟨a7, sA7, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  · intro f
    have hAlloc : stackAlloc 56 s0 = .ok a7 { s0 with stackSp := a7 } := by
      unfold stackAlloc rawStackAlloc
      rw [hSp0]
      rfl
    rw [bind_ok hAlloc]
    rfl
  · dsimp only [sA7]
    rw [readU64_writeU64_disj _ _ _ _ (by omega) (hFitLe 48 (by decide)) (hDisj0 48 (by decide)),
      readU64_writeU64_disj _ _ _ _ (by omega) (hFitLe 40 (by decide)) (hDisj0 40 (by decide)),
      readU64_writeU64_disj _ _ _ _ (by omega) (hFitLe 32 (by decide)) (hDisj0 32 (by decide)),
      readU64_writeU64_disj _ _ _ _ (by omega) (hFitLe 24 (by decide)) (hDisj0 24 (by decide)),
      readU64_writeU64_disj _ _ _ _ (by omega) (hFitLe 16 (by decide)) (hDisj0 16 (by decide)),
      readU64_writeU64_disj _ _ _ _ (by omega) (hFitLe 8 (by decide)) (hDisj0 8 (by decide))]
    simp [UInt64.add_zero]
  · dsimp only [sA7]
    rw [readU64_writeU64_disj _ _ _ _ (hFitLe 8 (by decide)) (hFitLe 48 (by decide))
          (hDisj 8 48 (by decide) (by decide) (Or.inl (by decide))),
      readU64_writeU64_disj _ _ _ _ (hFitLe 8 (by decide)) (hFitLe 40 (by decide))
          (hDisj 8 40 (by decide) (by decide) (Or.inl (by decide))),
      readU64_writeU64_disj _ _ _ _ (hFitLe 8 (by decide)) (hFitLe 32 (by decide))
          (hDisj 8 32 (by decide) (by decide) (Or.inl (by decide))),
      readU64_writeU64_disj _ _ _ _ (hFitLe 8 (by decide)) (hFitLe 24 (by decide))
          (hDisj 8 24 (by decide) (by decide) (Or.inl (by decide))),
      readU64_writeU64_disj _ _ _ _ (hFitLe 8 (by decide)) (hFitLe 16 (by decide))
          (hDisj 8 16 (by decide) (by decide) (Or.inl (by decide)))]
    exact SvmState.readU64_writeU64_same _ _ _
  · dsimp only [sA7]
    rw [readU64_writeU64_disj _ _ _ _ (hFitLe 16 (by decide)) (hFitLe 48 (by decide))
          (hDisj 16 48 (by decide) (by decide) (Or.inl (by decide))),
      readU64_writeU64_disj _ _ _ _ (hFitLe 16 (by decide)) (hFitLe 40 (by decide))
          (hDisj 16 40 (by decide) (by decide) (Or.inl (by decide))),
      readU64_writeU64_disj _ _ _ _ (hFitLe 16 (by decide)) (hFitLe 32 (by decide))
          (hDisj 16 32 (by decide) (by decide) (Or.inl (by decide))),
      readU64_writeU64_disj _ _ _ _ (hFitLe 16 (by decide)) (hFitLe 24 (by decide))
          (hDisj 16 24 (by decide) (by decide) (Or.inl (by decide)))]
    exact SvmState.readU64_writeU64_same _ _ _
  · dsimp only [sA7]
    rw [readU64_writeU64_disj _ _ _ _ (hFitLe 24 (by decide)) (hFitLe 48 (by decide))
          (hDisj 24 48 (by decide) (by decide) (Or.inl (by decide))),
      readU64_writeU64_disj _ _ _ _ (hFitLe 24 (by decide)) (hFitLe 40 (by decide))
          (hDisj 24 40 (by decide) (by decide) (Or.inl (by decide))),
      readU64_writeU64_disj _ _ _ _ (hFitLe 24 (by decide)) (hFitLe 32 (by decide))
          (hDisj 24 32 (by decide) (by decide) (Or.inl (by decide)))]
    exact SvmState.readU64_writeU64_same _ _ _
  · dsimp only [sA7]
    rw [readU64_writeU64_disj _ _ _ _ (hFitLe 32 (by decide)) (hFitLe 48 (by decide))
          (hDisj 32 48 (by decide) (by decide) (Or.inl (by decide))),
      readU64_writeU64_disj _ _ _ _ (hFitLe 32 (by decide)) (hFitLe 40 (by decide))
          (hDisj 32 40 (by decide) (by decide) (Or.inl (by decide)))]
    exact SvmState.readU64_writeU64_same _ _ _
  · dsimp only [sA7]
    rw [readU64_writeU64_disj _ _ _ _ (hFitLe 40 (by decide)) (hFitLe 48 (by decide))
          (hDisj 40 48 (by decide) (by decide) (Or.inl (by decide)))]
    exact SvmState.readU64_writeU64_same _ _ _
  · exact SvmState.readU64_writeU64_same _ _ _
  · intro x hx
    have hN (k : UInt64) (hk : k.toNat ≤ 48) : ¬ inSpan (a7 + k) 8 x := fun hi => by
      unfold inSpan at hi
      have := hOff k hk
      have h8 : (8 : UInt64).toNat = 8 := rfl
      omega
    dsimp only [sA7]
    rw [mem_writeU64_outside_span _ _ _ _ (hFitLe 48 (by decide)) (hN 48 (by decide)),
      mem_writeU64_outside_span _ _ _ _ (hFitLe 40 (by decide)) (hN 40 (by decide)),
      mem_writeU64_outside_span _ _ _ _ (hFitLe 32 (by decide)) (hN 32 (by decide)),
      mem_writeU64_outside_span _ _ _ _ (hFitLe 24 (by decide)) (hN 24 (by decide)),
      mem_writeU64_outside_span _ _ _ _ (hFitLe 16 (by decide)) (hN 16 (by decide)),
      mem_writeU64_outside_span _ _ _ _ (hFitLe 8 (by decide)) (hN 8 (by decide)),
      mem_writeU64_outside_span _ _ _ _ (hFitLe 0 (by decide)) (hN 0 (by decide))]

end Percolator.Reward.Proofs
