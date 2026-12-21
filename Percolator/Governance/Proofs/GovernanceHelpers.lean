import Percolator.Governance.Proofs.Helpers
import LeanSVM.Verify.Footprint
import LeanSVM.Verify.TxCpiWallAuto
import LeanSVM.Verify.Hygiene

/-!
# Percolator.Governance.Proofs.GovernanceHelpers

Shared memory-read, metadata-preservation, `derivePda`, and canonical-slot helpers reused
across `GovernanceLock`, `GovernanceEscrowExcl`, and `GovernanceEscrowLedger`.
-/
namespace Percolator.Governance.Proofs

open LeanSVM
open LeanSVM.Svm.Decl
open LeanSVM.Verify
open LeanSVM.Verify.HandlerContract
open LeanSVM.Verify.ConstructiveChainAuto
open LeanSVM.Verify.TxForward
open LeanSVM.Verify.TxCommitFrame
open LeanSVM.Verify.TxCpiWallAuto
open LeanSVM.Verify.TxCpiFrameAuto
open LeanSVM.Verify.VerifiedHandler
open Percolator.GovernanceModule
open Percolator.Governance.Impl
open Percolator.Governance.Audit

theorem mem_eq_u32 {s1 s2 : SvmState} {p : Ptr}
    (h0 : s1.mem p = s2.mem p) (h1 : s1.mem (p + 1) = s2.mem (p + 1))
    (h2 : s1.mem (p + 2) = s2.mem (p + 2)) (h3 : s1.mem (p + 3) = s2.mem (p + 3)) :
    s1.readU32 p = s2.readU32 p := by
  unfold SvmState.readU32
  rw [h0, h1, h2, h3]

theorem mem_eq_u64_span {s1 s2 : SvmState} {p : Ptr}
    (hNW : p.toNat + 8 ≤ 2 ^ 64)
    (h : ∀ x, inSpan p 8 x → s1.mem x = s2.mem x) :
    s1.readU64 p = s2.readU64 p := by
  have hAt : ∀ k : UInt64, k.toNat < 8 → s1.mem (p + k) = s2.mem (p + k) := by
    intro k hk
    apply h
    unfold inSpan
    rw [UInt64.toNat_add, Nat.mod_eq_of_lt (by omega)]
    have : (8 : UInt64).toNat = 8 := rfl
    omega
  have h0 : s1.mem p = s2.mem p := by
    have := hAt 0 (by decide)
    simpa using this
  have hL : s1.readU32 p = s2.readU32 p :=
    mem_eq_u32 h0 (hAt 1 (by decide)) (hAt 2 (by decide)) (hAt 3 (by decide))
  have hP4 : ∀ k : UInt64, k.toNat < 4 → s1.mem (p + 4 + k) = s2.mem (p + 4 + k) := by
    intro k hk
    have hEq : p + 4 + k = p + (4 + k) := UInt64.add_assoc p 4 k
    rw [hEq]
    apply hAt
    have : (4 : UInt64).toNat = 4 := rfl
    rw [UInt64.toNat_add, Nat.mod_eq_of_lt (by omega)]
    omega
  have h40 : s1.mem (p + 4) = s2.mem (p + 4) := by
    have := hP4 0 (by decide)
    simpa using this
  have hH : s1.readU32 (p + 4) = s2.readU32 (p + 4) :=
    mem_eq_u32 h40 (hP4 1 (by decide)) (hP4 2 (by decide)) (hP4 3 (by decide))
  unfold SvmState.readU64
  rw [hL, hH]

theorem mem_eq_pubkey_span {s1 s2 : SvmState} {p : Ptr}
    (hNW : p.toNat + 32 ≤ 2 ^ 64)
    (h : ∀ x, inSpan p 32 x → s1.mem x = s2.mem x) :
    readPubkey s1 p = readPubkey s2 p := by
  have hW : ∀ off : UInt64, off.toNat + 8 ≤ 32 → s1.readU64 (p + off) = s2.readU64 (p + off) := by
    intro off hFit
    have hP : (p + off).toNat = p.toNat + off.toNat := by
      rw [UInt64.toNat_add, Nat.mod_eq_of_lt (by omega)]
    exact mem_eq_u64_span (by omega) fun x hx => h x (by
      unfold inSpan at hx ⊢
      have : (8 : UInt64).toNat = 8 := rfl
      have : (32 : UInt64).toNat = 32 := rfl
      rw [hP] at hx
      omega)
  unfold readPubkey
  have h0 : s1.readU64 p = s2.readU64 p := by
    have := hW 0 (by decide)
    simpa using this
  rw [h0, hW 8 (by decide), hW 16 (by decide), hW 24 (by decide)]

theorem slot_u64_eq {s1 s2 : SvmState} {p off : Ptr} {sz : Nat}
    (hFits : p.toNat + 88 + sz < 2 ^ 64)
    (hOff : off.toNat + 8 ≤ 88 + sz)
    (hMem : ∀ x, p.toNat ≤ x.toNat → x.toNat < p.toNat + 88 + sz → s1.mem x = s2.mem x) :
    s1.readU64 (p + off) = s2.readU64 (p + off) := by
  have hP : (p + off).toNat = p.toNat + off.toNat := by
    rw [UInt64.toNat_add, Nat.mod_eq_of_lt (by omega)]
  refine mem_eq_u64_span (by omega) fun x hx => hMem x ?_ ?_
  · unfold inSpan at hx
    omega
  · unfold inSpan at hx
    have : (8 : UInt64).toNat = 8 := rfl
    omega

theorem slot_pubkey_eq {s1 s2 : SvmState} {p off : Ptr} {sz : Nat}
    (hFits : p.toNat + 88 + sz < 2 ^ 64)
    (hOff : off.toNat + 32 ≤ 88 + sz)
    (hMem : ∀ x, p.toNat ≤ x.toNat → x.toNat < p.toNat + 88 + sz → s1.mem x = s2.mem x) :
    readPubkey s1 (p + off) = readPubkey s2 (p + off) := by
  have hP : (p + off).toNat = p.toNat + off.toNat := by
    rw [UInt64.toNat_add, Nat.mod_eq_of_lt (by omega)]
  refine mem_eq_pubkey_span (by omega) fun x hx => hMem x ?_ ?_
  · unfold inSpan at hx
    omega
  · unfold inSpan at hx
    have : (32 : UInt64).toNat = 32 := rfl
    omega

theorem slot_u32_eq {s1 s2 : SvmState} {p off : Ptr} {sz : Nat}
    (hFits : p.toNat + 88 + sz < 2 ^ 64)
    (hOff : off.toNat + 4 ≤ 88 + sz)
    (hMem : ∀ x, p.toNat ≤ x.toNat → x.toNat < p.toNat + 88 + sz → s1.mem x = s2.mem x) :
    s1.readU32 (p + off) = s2.readU32 (p + off) := by
  have hAt : ∀ k : UInt64, k.toNat < 4 → s1.mem (p + off + k) = s2.mem (p + off + k) := by
    intro k hk
    have hP : (p + off).toNat = p.toNat + off.toNat := by
      rw [UInt64.toNat_add, Nat.mod_eq_of_lt (by omega)]
    have hQ : (p + off + k).toNat = p.toNat + off.toNat + k.toNat := by
      rw [UInt64.toNat_add, hP, Nat.mod_eq_of_lt (by omega)]
    exact hMem _ (by omega) (by omega)
  have h0 : s1.mem (p + off) = s2.mem (p + off) := by
    have := hAt 0 (by decide)
    simpa using this
  exact mem_eq_u32 h0 (hAt 1 (by decide)) (hAt 2 (by decide)) (hAt 3 (by decide))

theorem writeU32_meta (s : SvmState) (p : Ptr) (v : UInt32) :
    (s.writeU32 p v).cpiHandler = s.cpiHandler ∧
    (s.writeU32 p v).callerSlotPrivileges = s.callerSlotPrivileges ∧
    (s.writeU32 p v).stackSp = s.stackSp :=
  ⟨rfl, rfl, rfl⟩

theorem writeU64_meta (s : SvmState) (p : Ptr) (v : UInt64) :
    (s.writeU64 p v).cpiHandler = s.cpiHandler ∧
    (s.writeU64 p v).callerSlotPrivileges = s.callerSlotPrivileges ∧
    (s.writeU64 p v).stackSp = s.stackSp :=
  ⟨rfl, rfl, rfl⟩

theorem pubkeyCopy_preserves_meta {dst src : Ptr} {s s' : SvmState}
    (h : pubkeyCopy dst src s = .ok () s') :
    s'.cpiHandler = s.cpiHandler ∧
    s'.callerSlotPrivileges = s.callerSlotPrivileges ∧
    s'.stackSp = s.stackSp := by
  unfold pubkeyCopy at h
  svm_symexec h
  rw [hs₄, hs₃, hs₂, hs₁]
  exact ⟨rfl, rfl, rfl⟩

theorem slot_nonDup_all {c : Chain} {pid : Pubkey} {ms : List TxAccMeta}
    {sg : List Pubkey} {ix : ByteArray} (hB : GovTxBounds c ms sg ix) :
    ∀ j : Fin ms.length, (canonical hB.1 pid).nonDup j = true := by
  intro j
  have := (strictPrefix (n := ms.length) (pid := pid) hB).full j j.isLt
  simpa [strictPrefix, StrictInput.Prefix.slots] using this

theorem slot_isDup_false {c : Chain} {pid : Pubkey} {ms : List TxAccMeta}
    {sg : List Pubkey} {ix : ByteArray} (hB : GovTxBounds c ms sg ix)
    {j : Nat} (hj : j < ms.length) :
    ((txAccSpecs c ms sg)[j]'(txAcc_len hj)).isDup = false := by
  have h := slot_nonDup_all (pid := pid) hB ⟨j, hj⟩
  change !((txAccSpecs c ms sg)[j]'(txAcc_len hj)).isDup = true at h
  cases hD : ((txAccSpecs c ms sg)[j]'(txAcc_len hj)).isDup
  · rfl
  · rw [hD] at h
    exact Bool.noConfusion h

private theorem writeBytes_callerSlotPrivileges (bs : List UInt8) (s : SvmState) (p : Ptr) :
    (s.writeBytes p bs).callerSlotPrivileges = s.callerSlotPrivileges := by
  induction bs generalizing s p with
  | nil => rfl
  | cons b tl ih => exact ih (s.writeU8 p b) (p + 1)

theorem tryFindProgramAddress_preserves_callerPriv
    {seedsPtr seedsLen programIdPtr addressPtr bumpPtr : UInt64} {s s' : SvmState} {rc : UInt64}
    (h : LeanSVM.tryFindProgramAddress seedsPtr seedsLen programIdPtr addressPtr bumpPtr s = .ok rc s') :
    s'.callerSlotPrivileges = s.callerSlotPrivileges := by
  unfold LeanSVM.tryFindProgramAddress sysTryFindProgramAddress at h
  split at h
  · cases h
  · split at h
    · cases h
    · split at h
      · cases h
        rfl
      · rename_i seedBytes _ _
        unfold tryFindPdaDecoded at h
        dsimp only at h
        cases hFind : tryFindPda seedBytes (s.readBytes programIdPtr 32) with
        | none =>
          rw [hFind] at h
          cases h
          rfl
        | some p =>
          rcases p with ⟨digest, bump⟩
          rw [hFind] at h
          dsimp only [applyPdaResult] at h
          split at h
          · cases h
          · cases h
            exact writeBytes_callerSlotPrivileges _ _ _

/-- `derivePda` only writes inside the stack region `< STACK_MEM_HI ≤ ACC_MEM_LO`, decreases
    `stackSp` by at most `104`, and preserves `cpiHandler` and `callerSlotPrivileges`. -/
theorem derivePda_ok {tag : UInt32} {k1 k2 k2Len progId : Ptr} {s s' : SvmState} {buf : Ptr}
    (hLo : STACK_MEM_LO.toNat + 104 ≤ s.stackSp.toNat) (hHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (hRun : derivePda tag k1 k2 k2Len progId s = .ok buf s') :
    s'.cpiHandler = s.cpiHandler ∧
    s'.callerSlotPrivileges = s.callerSlotPrivileges ∧
    s.stackSp.toNat - 104 ≤ s'.stackSp.toNat ∧
    s'.stackSp.toNat ≤ s.stackSp.toNat ∧
    (∀ x, ACC_MEM_LO.toNat ≤ x.toNat → s'.mem x = s.mem x) := by
  unfold derivePda at hRun
  svm_symexec hRun
  obtain ⟨rc, sPda, hFind, hTail⟩ := (bind_ok_iff ..).mp hRun
  svm_symexec hTail
  subst hpost
  subst hret
  have hCmp : STACK_MEM_HI.toNat ≤ ACC_MEM_LO.toNat := by decide
  have h10Meta : s₁₀.cpiHandler = s.cpiHandler ∧
      s₁₀.callerSlotPrivileges = s.callerSlotPrivileges ∧
      s₁₀.stackSp = buf := by
    rw [hs₁₀, hs₉, hs₈, hs₇, hs₆, hs₅, hs₄, hs₃, hs₂, hs₁]
    exact ⟨rfl, rfl, rfl⟩
  have hAddrNoWrap : (buf + 72).toNat + 32 ≤ 2 ^ 64 := by
    have h72 : (72 : UInt64).toNat = 72 := rfl
    have : STACK_MEM_HI.toNat < 2 ^ 64 := by decide
    rw [UInt64.toNat_add, h72, Nat.mod_eq_of_lt (by omega)]
    omega
  have hPdaMeta := tryFindProgramAddress_preservesMeta _ _ _ _ _ s₁₀ rc s' hFind
  have hPdaPriv := tryFindProgramAddress_preserves_callerPriv hFind
  have hPdaSp := tryFindProgramAddress_preservesStackSp _ _ _ _ _ s₁₀ rc s' hFind
  refine ⟨hPdaMeta.2.2.2.2.2.2.2.trans h10Meta.1,
    hPdaPriv.trans h10Meta.2.1,
    by
      rw [hPdaSp, h10Meta.2.2]
      omega,
    by
      rw [hPdaSp]
      exact hframe.spLe,
    fun x hx => ?_⟩
  have h1 : s'.mem x = s₁₀.mem x := by
    refine WritesWithin.tryFindProgramAddress _ _ _ _ _ hAddrNoWrap s₁₀ rc s' hFind x ?_
    intro hIn
    rcases hIn with hA | hB
    · unfold inSpan at hA
      have h72 : (72 : UInt64).toNat = 72 := rfl
      have : (32 : UInt64).toNat = 32 := rfl
      have hP : (buf + 72).toNat = buf.toNat + 72 := by
        rw [UInt64.toNat_add, h72, Nat.mod_eq_of_lt (by
          have : STACK_MEM_HI.toNat < 2 ^ 64 := by decide
          omega)]
      omega
    · unfold inSpan at hB
      have h4 : (4 : UInt64).toNat = 4 := rfl
      have : (1 : UInt64).toNat = 1 := rfl
      have hP : (buf + 4).toNat = buf.toNat + 4 := by
        rw [UInt64.toNat_add, h4, Nat.mod_eq_of_lt (by
          have : STACK_MEM_HI.toNat < 2 ^ 64 := by decide
          omega)]
      omega
  have h2 : s₁₀.mem x = s.mem x := hframe.mem x (by
    intro hW
    grind [SymExec.WSpan])
  exact h1.trans h2

#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Governance.Proofs."

end Percolator.Governance.Proofs
