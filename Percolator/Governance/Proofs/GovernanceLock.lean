import Percolator.Governance.Proofs.GovernanceHelpers
import LeanSVM.Verify.SplTokenSpecs
import LeanSVM.Verify.TxCpiWallAuto

/-!
# Percolator.Governance.Proofs.GovernanceLock

Kernel-checked universal proof of `LockVoteCoinsExactCredit` (Op 1 exact escrow credit and exact
SPL `TransferChecked` `voterTok → vault` over REAL `Percolator.GovernanceModule.dispatch`), plus
reusable Op 1 step facts for multi-op escrow ledger solvency and byte-mutation exclusivity.
-/
namespace Percolator.Governance.Proofs

open LeanSVM
open LeanSVM.Verify
open LeanSVM.Verify.VerifiedHandler
open LeanSVM.Verify.HandlerContract
open LeanSVM.Verify.ConstructiveChainAuto
open LeanSVM.Verify.TxCommitFrame
open LeanSVM.Verify.CheckedDispatch
open LeanSVM.Verify.TxCpiWallAuto
open LeanSVM.Verify.TxCpiFrameAuto
open LeanSVM.Verify.SplTokenSpecs
open Percolator.GovernanceModule
open Percolator.Governance.Impl
open Percolator.Governance.Audit

/-! ### 1. Reusable `lockPrefix` Symbolic Spec (Fresh & Existing Escrow Branches) -/

/-- Symbolic post-state facts of a succeeding `lockPrefix` on a canonical `GovTxBounds` transaction. -/
structure LockPrefixFacts {c : Chain} {pid : Pubkey}
    {realm escrow voter voterTok mint vault tok : TxAccMeta} {rest : List TxAccMeta}
    {sg : List Pubkey} {ix : ByteArray}
    (hB : GovTxBounds c (realm :: escrow :: voter :: voterTok :: mint :: vault :: tok :: rest) sg ix)
    (mid : SvmState) : Prop where
  ixLen : 9 ≤ ix.size
  voterSig : voter.key ∈ sg
  amtPos : 0 < byteArrayReadU64 ix 1
  realmOwn : (c.acctOrEmpty realm.key).owner = pid
  realmSz : (c.acctOrEmpty realm.key).data.size = GovRealm.size.toNat
  realmMag : (GovRealm.readBytes (c.acctOrEmpty realm.key).data).magic = GOV_REALM_MAGIC
  realmMint : (GovRealm.readBytes (c.acctOrEmpty realm.key).data).mint = mint.key
  realmVault : (GovRealm.readBytes (c.acctOrEmpty realm.key).data).escrowVault = vault.key
  escOwn : (c.acctOrEmpty escrow.key).owner = pid
  escSz : (c.acctOrEmpty escrow.key).data.size = VoteEscrow.size.toNat
  escWr : metaIsWritable (realm :: escrow :: voter :: voterTok :: mint :: vault :: tok :: rest)
    escrow.key = true
  mintSz : (c.acctOrEmpty mint.key).data.size = 82
  vaultSz : (c.acctOrEmpty vault.key).data.size = 165
  tokKey : tok.key = splTokenProgId
  freshSig : (VoteEscrow.readBytes (c.acctOrEmpty escrow.key).data).magic = 0 → escrow.key ∈ sg
  existCheck : (VoteEscrow.readBytes (c.acctOrEmpty escrow.key).data).magic ≠ 0 →
    (VoteEscrow.readBytes (c.acctOrEmpty escrow.key).data).magic = GOV_ESCROW_MAGIC ∧
    (VoteEscrow.readBytes (c.acctOrEmpty escrow.key).data).realm = realm.key ∧
    (VoteEscrow.readBytes (c.acctOrEmpty escrow.key).data).owner = voter.key
  cpiHandler : mid.cpiHandler = defaultCpiHandler
  callerPriv : mid.callerSlotPrivileges = (canonical hB.1 pid).sPre.callerSlotPrivileges
  spLo : 376 ≤ mid.stackSp.toNat
  spHi : mid.stackSp.toNat ≤ STACK_MEM_HI.toNat
  memOutside : ∀ x, ACC_MEM_LO.toNat ≤ x.toNat →
    ¬ inSpan (AccountView.dataPtr ((canonical hB.1 pid).slotPtr 1)) VoteEscrow.size x →
    mid.mem x = (canonical hB.1 pid).sPre.mem x
  midMagic : (VoteEscrow.read mid (AccountView.dataPtr ((canonical hB.1 pid).slotPtr 1))).magic =
    GOV_ESCROW_MAGIC
  midRealm : (VoteEscrow.read mid (AccountView.dataPtr ((canonical hB.1 pid).slotPtr 1))).realm =
    realm.key
  midOwner : (VoteEscrow.read mid (AccountView.dataPtr ((canonical hB.1 pid).slotPtr 1))).owner =
    voter.key
  midUnlock : (VoteEscrow.read mid (AccountView.dataPtr ((canonical hB.1 pid).slotPtr 1))).unlockSlot =
    (if (VoteEscrow.readBytes (c.acctOrEmpty escrow.key).data).magic = 0 then 0
     else (VoteEscrow.readBytes (c.acctOrEmpty escrow.key).data).unlockSlot)
  midAmt : (VoteEscrow.read mid (AccountView.dataPtr ((canonical hB.1 pid).slotPtr 1))).amount.toNat =
    (if (VoteEscrow.readBytes (c.acctOrEmpty escrow.key).data).magic = 0 then 0
     else (VoteEscrow.readBytes (c.acctOrEmpty escrow.key).data).amount.toNat) +
    (byteArrayReadU64 ix 1).toNat

/-- Abstract symbolic spec of `lockPrefix` over arbitrary `SvmState` `s` with stack bounds. -/
private theorem lockPrefix_sym (input : Ptr) (s mid : SvmState)
    (args : AccountView × AccountView × AccountView × AccountView × AccountView × UInt64 × UInt8)
    (hLo : STACK_MEM_LO.toNat + 104 ≤ s.stackSp.toNat) (hHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (hPre : lockPrefix input s = .ok args mid) :
    ∃ (n : UInt64) (realm : AccountView) (ix : LeanSVM.ByteSlice) (progId : Ptr)
      (escrow voter voterTok mint vault tokProg : AccountView),
      Input.parseIxOnly input s = .ok (n, realm, ix, progId) s ∧
      AccountView.nextCursor realm s = .ok escrow s ∧
      AccountView.nextCursor escrow s = .ok voter s ∧
      AccountView.nextCursor voter s = .ok voterTok s ∧
      AccountView.nextCursor voterTok s = .ok mint s ∧
      AccountView.nextCursor mint s = .ok vault s ∧
      AccountView.nextCursor vault s = .ok tokProg s ∧
      args.1 = tokProg ∧ args.2.1 = voterTok ∧ args.2.2.1 = mint ∧
      args.2.2.2.1 = vault ∧ args.2.2.2.2.1 = voter ∧
      args.2.2.2.2.2.1 = s.readU64 (ix.ptr + 1) ∧
      9 ≤ ix.len.toNat ∧
      0 < s.readU64 (ix.ptr + 1) ∧
      readPubkey s (AccountView.ownerPtr realm) = readPubkey s progId ∧
      s.readU64 (realm + ABI.accDataLenOffset) = GovRealm.size ∧
      s.readU32 (AccountView.dataPtr realm) = GOV_REALM_MAGIC ∧
      readPubkey s (AccountView.dataPtr realm + GovRealm.mintOff) = readPubkey s (AccountView.keyPtr mint) ∧
      readPubkey s (AccountView.dataPtr realm + GovRealm.escrowVaultOff) = readPubkey s (AccountView.keyPtr vault) ∧
      readPubkey s (AccountView.ownerPtr escrow) = readPubkey s progId ∧
      s.readU64 (escrow + ABI.accDataLenOffset) = VoteEscrow.size ∧
      s.readU8 (escrow + ABI.accIsWritableOffset) ≠ 0 ∧
      s.readU8 (voter + ABI.accIsSignerOffset) ≠ 0 ∧
      s.readU64 (mint + ABI.accDataLenOffset) = 82 ∧
      (ACC_MEM_LO.toNat ≤ vault.toNat → vault.toNat + 88 < 2 ^ 64 →
        s.readU64 (vault + ABI.accDataLenOffset) = 165) ∧
      readPubkey s (AccountView.keyPtr tokProg) = splTokenProgId ∧
      ((VoteEscrow.read s (AccountView.dataPtr escrow)).magic = 0 →
        s.readU8 (escrow + ABI.accIsSignerOffset) ≠ 0) ∧
      ((VoteEscrow.read s (AccountView.dataPtr escrow)).magic ≠ 0 →
        (VoteEscrow.read s (AccountView.dataPtr escrow)).magic = GOV_ESCROW_MAGIC ∧
        (VoteEscrow.read s (AccountView.dataPtr escrow)).realm = readPubkey s (AccountView.keyPtr realm) ∧
        (VoteEscrow.read s (AccountView.dataPtr escrow)).owner = readPubkey s (AccountView.keyPtr voter)) ∧
      mid.cpiHandler = s.cpiHandler ∧
      mid.callerSlotPrivileges = s.callerSlotPrivileges ∧
      s.stackSp.toNat - 104 ≤ mid.stackSp.toNat ∧
      mid.stackSp.toNat ≤ s.stackSp.toNat ∧
      (SpanValid (AccountView.dataPtr escrow) VoteEscrow.size →
        ACC_MEM_LO.toNat ≤ (AccountView.dataPtr escrow).toNat →
        (∀ x, ACC_MEM_LO.toNat ≤ x.toNat → ¬ inSpan (AccountView.dataPtr escrow) VoteEscrow.size x →
          mid.mem x = s.mem x) ∧
        (VoteEscrow.read mid (AccountView.dataPtr escrow)).magic = GOV_ESCROW_MAGIC ∧
        (VoteEscrow.read mid (AccountView.dataPtr escrow)).unlockSlot =
          (if (VoteEscrow.read s (AccountView.dataPtr escrow)).magic = 0 then 0
           else (VoteEscrow.read s (AccountView.dataPtr escrow)).unlockSlot) ∧
        (VoteEscrow.read mid (AccountView.dataPtr escrow)).amount.toNat =
          (if (VoteEscrow.read s (AccountView.dataPtr escrow)).magic = 0 then 0
           else (VoteEscrow.read s (AccountView.dataPtr escrow)).amount.toNat) +
          (s.readU64 (ix.ptr + 1)).toNat ∧
        (spansDisjoint (AccountView.dataPtr escrow) VoteEscrow.size (AccountView.keyPtr realm) 32 →
          ACC_MEM_LO.toNat ≤ (AccountView.keyPtr realm).toNat →
          (AccountView.keyPtr realm).toNat + 32 < 2 ^ 64 →
          (VoteEscrow.read mid (AccountView.dataPtr escrow)).realm =
            readPubkey s (AccountView.keyPtr realm)) ∧
        (spansDisjoint (AccountView.dataPtr escrow) VoteEscrow.size (AccountView.keyPtr voter) 32 →
          ACC_MEM_LO.toNat ≤ (AccountView.keyPtr voter).toNat →
          (AccountView.keyPtr voter).toNat + 32 < 2 ^ 64 →
          (VoteEscrow.read mid (AccountView.dataPtr escrow)).owner =
            readPubkey s (AccountView.keyPtr voter))) := by
  unfold lockPrefix checkRec checkSized checkSplMint checkSplAccount checkUserSplAccount at hPre
  svm_symexec +split hPre
  · -- Branch 1: fresh escrow (`magic = 0`)
    obtain ⟨buf, sPda, hPda, hTail⟩ := (bind_ok_iff ..).mp hPre
    obtain ⟨hPdaCpi, hPdaPriv, hPdaSpLo, hPdaSpHi, hPdaMem⟩ := derivePda_ok hLo hHi hPda
    rw [ite_eq_left (beq_iff_eq.mpr hc)] at hTail
    svm_symexec hTail
    subst hret
    have hM1 := pubkeyCopy_preserves_meta hcopy
    have hM2 := pubkeyCopy_preserves_meta hcopy_1
    have hMidMeta : mid.cpiHandler = sPda.cpiHandler ∧
        mid.callerSlotPrivileges = sPda.callerSlotPrivileges ∧
        mid.stackSp = sPda.stackSp := by
      have hA : mid.cpiHandler = sPda₃.cpiHandler ∧
          mid.callerSlotPrivileges = sPda₃.callerSlotPrivileges ∧
          mid.stackSp = sPda₃.stackSp := by
        rw [hsPda₅, hsPda₄]
        exact ⟨rfl, rfl, rfl⟩
      have hB : sPda₁.cpiHandler = sPda.cpiHandler ∧
          sPda₁.callerSlotPrivileges = sPda.callerSlotPrivileges ∧
          sPda₁.stackSp = sPda.stackSp := by
        rw [hsPda₁]
        exact ⟨rfl, rfl, rfl⟩
      exact ⟨hA.1.trans (hM2.1.trans (hM1.1.trans hB.1)),
        hA.2.1.trans (hM2.2.1.trans (hM1.2.1.trans hB.2.1)),
        hA.2.2.trans (hM2.2.2.trans (hM1.2.2.trans hB.2.2))⟩
    refine ⟨n, realm, ix, progId, escrow, voter, voterTok, mint, vault, tokProg,
      hparse, hcursor, hcursor_1, hcursor_2, hcursor_3, hcursor_4, hcursor_5,
      rfl, rfl, rfl, rfl, rfl, rfl,
      UInt64.le_iff_toNat_le.mp hreq.2, hreq_12,
      hreq_1, hreq_2, by simpa using hreq_3, hkey, hkey_1,
      hreq_5, hreq_6, hreq_4, hreq_7, hreq_9, ?_, htokProg,
      fun _ => hreq_14, fun hNe => (hNe hc).elim,
      hMidMeta.1.trans hPdaCpi,
      hMidMeta.2.1.trans hPdaPriv,
      by
        rw [hMidMeta.2.2]
        exact hPdaSpLo,
      by
        rw [hMidMeta.2.2]
        exact hPdaSpHi,
      fun valid hEscLo => ?_⟩
    · intro hVLo hVFit
      have hLenEq : sPda.readU64 (vault + ABI.accDataLenOffset) =
          s.readU64 (vault + ABI.accDataLenOffset) := by
        have h80 : ABI.accDataLenOffset.toNat = 80 := rfl
        have hP : (vault + ABI.accDataLenOffset).toNat = vault.toNat + 80 := by
          rw [UInt64.toNat_add, h80, Nat.mod_eq_of_lt (by omega)]
        refine mem_eq_u64_span (by omega) fun x hx => hPdaMem x ?_
        unfold inSpan at hx
        omega
      exact hLenEq.symm.trans hreq_18
    · have h88 : VoteEscrow.size.toNat = 88 := rfl
      have hOff8 : VoteEscrow.realmOff.toNat = 8 := rfl
      have hOff40 : VoteEscrow.ownerOff.toNat = 40 := rfl
      have hOff72 : VoteEscrow.amountOff.toNat = 72 := rfl
      have hOff80 : VoteEscrow.unlockSlotOff.toNat = 80 := rfl
      have hFitsE : (AccountView.dataPtr escrow).toNat + 88 < 2 ^ 64 := by
        have := valid.2
        omega
      have hAddE : ∀ off : UInt64, off.toNat ≤ 88 →
          (AccountView.dataPtr escrow + off).toNat = (AccountView.dataPtr escrow).toNat + off.toNat := by
        intro off ho
        rw [UInt64.toNat_add, Nat.mod_eq_of_lt (by omega)]
      have hCmp : STACK_MEM_HI.toNat ≤ ACC_MEM_LO.toNat := by decide
      have hM0 : (VoteEscrow.read s (AccountView.dataPtr escrow)).magic = 0 := hc
      have hNotW : ∀ (off : UInt64) (w : Nat) {x : UInt64}, off.toNat + w ≤ 88 →
          (x.toNat < (AccountView.dataPtr escrow).toNat + off.toNat ∨
            (AccountView.dataPtr escrow).toNat + off.toNat + w ≤ x.toNat) →
          ¬ SymExec.WSpan (AccountView.dataPtr escrow + off) w x := by
        intro off w x hFit hOut hW
        unfold SymExec.WSpan at hW
        rw [hAddE off (by omega)] at hW
        have := x.toNat_lt
        omega
      have hStep5 : ∀ y, (y.toNat < (AccountView.dataPtr escrow).toNat + 72 ∨
            (AccountView.dataPtr escrow).toNat + 80 ≤ y.toNat) → mid.mem y = sPda₄.mem y := by
        intro y hy
        rw [hsPda₅]
        exact SymExec.mem_writeU64_of_not_wspan _ _ (hNotW VoteEscrow.amountOff 8 (by decide) (by omega))
      have hStep4 : ∀ y, (y.toNat < (AccountView.dataPtr escrow).toNat + 80 ∨
            (AccountView.dataPtr escrow).toNat + 88 ≤ y.toNat) → sPda₄.mem y = sPda₃.mem y := by
        intro y hy
        rw [hsPda₄]
        exact SymExec.mem_writeU64_of_not_wspan _ _ (hNotW VoteEscrow.unlockSlotOff 8 (by decide) (by omega))
      have hStep3 : ∀ y, ACC_MEM_LO.toNat ≤ y.toNat →
          (y.toNat < (AccountView.dataPtr escrow).toNat + 40 ∨
            (AccountView.dataPtr escrow).toNat + 72 ≤ y.toNat) → sPda₃.mem y = sPda₂.mem y := by
        intro y hLoY hy
        refine hF₃.mem y ?_
        rintro (hSt | hW)
        · have hSp2 : sPda₂.stackSp.toNat ≤ STACK_MEM_HI.toNat := by
            rw [hM1.2.2, hsPda₁]
            exact Nat.le_trans hPdaSpHi hHi
          omega
        · exact hNotW VoteEscrow.ownerOff 32 (by decide) (by omega) hW
      have hStep2 : ∀ y, ACC_MEM_LO.toNat ≤ y.toNat →
          (y.toNat < (AccountView.dataPtr escrow).toNat + 8 ∨
            (AccountView.dataPtr escrow).toNat + 40 ≤ y.toNat) → sPda₂.mem y = sPda₁.mem y := by
        intro y hLoY hy
        refine hF₂.mem y ?_
        rintro (hSt | hW)
        · have hSp1 : sPda₁.stackSp.toNat ≤ STACK_MEM_HI.toNat := by
            rw [hsPda₁]
            exact Nat.le_trans hPdaSpHi hHi
          omega
        · exact hNotW VoteEscrow.realmOff 32 (by decide) (by omega) hW
      have hStep1 : ∀ y, (y.toNat < (AccountView.dataPtr escrow).toNat ∨
            (AccountView.dataPtr escrow).toNat + 4 ≤ y.toNat) → sPda₁.mem y = sPda.mem y := by
        intro y hy
        rw [hsPda₁]
        exact SymExec.mem_writeU32_of_not_wspan _ _ (hNotW VoteEscrow.magicOff 4 (by decide) (by
          have : VoteEscrow.magicOff.toNat = 0 := rfl
          omega))
      have hFit80 : (AccountView.dataPtr escrow + VoteEscrow.unlockSlotOff).toNat + 8 ≤ 2 ^ 64 := by
        rw [hAddE _ (by omega)]
        omega
      have hFit8 : (AccountView.dataPtr escrow + VoteEscrow.realmOff).toNat + 32 ≤ 2 ^ 64 := by
        rw [hAddE _ (by omega)]
        omega
      have hFit40 : (AccountView.dataPtr escrow + VoteEscrow.ownerOff).toNat + 32 ≤ 2 ^ 64 := by
        rw [hAddE _ (by omega)]
        omega
      refine ⟨fun x hLoX hOut => ?_, ?_, ?_, ?_, fun hDisj hRLo hRNW => ?_, fun hDisj hVLo hVNW => ?_⟩
      · have hOutNat : x.toNat < (AccountView.dataPtr escrow).toNat ∨
            (AccountView.dataPtr escrow).toNat + 88 ≤ x.toNat := by
          unfold inSpan at hOut
          omega
        have h1 := hStep5 x (by omega)
        have h2 := hStep4 x (by omega)
        have h3 := hStep3 x hLoX (by omega)
        have h4 := hStep2 x hLoX (by omega)
        have h5 := hStep1 x (by omega)
        exact h1.trans (h2.trans (h3.trans (h4.trans (h5.trans (hPdaMem x hLoX)))))
      · change mid.readU32 (AccountView.dataPtr escrow + VoteEscrow.magicOff) = GOV_ESCROW_MAGIC
        have hByte : ∀ k : UInt64, k.toNat < 4 →
            mid.mem (AccountView.dataPtr escrow + k) = sPda₁.mem (AccountView.dataPtr escrow + k) := by
          intro k hk
          have hP : (AccountView.dataPtr escrow + k).toNat = (AccountView.dataPtr escrow).toNat + k.toNat :=
            hAddE k (by omega)
          exact (hStep5 _ (by omega)).trans ((hStep4 _ (by omega)).trans
            ((hStep3 _ (by omega) (by omega)).trans (hStep2 _ (by omega) (by omega))))
        have hEq : mid.readU32 (AccountView.dataPtr escrow + VoteEscrow.magicOff) =
            sPda₁.readU32 (AccountView.dataPtr escrow + VoteEscrow.magicOff) := by
          change mid.readU32 (AccountView.dataPtr escrow + 0) = sPda₁.readU32 (AccountView.dataPtr escrow + 0)
          simp only [UInt64.add_zero]
          have h0 : mid.mem (AccountView.dataPtr escrow) = sPda₁.mem (AccountView.dataPtr escrow) := by
            have := hByte 0 (by decide)
            simpa using this
          exact mem_eq_u32 h0 (hByte 1 (by decide)) (hByte 2 (by decide)) (hByte 3 (by decide))
        rw [hEq, hsPda₁, readU32_writeU32_same]
      · simp only [hM0, ↓reduceIte]
        change mid.readU64 (AccountView.dataPtr escrow + VoteEscrow.unlockSlotOff) = 0
        have hEq : mid.readU64 (AccountView.dataPtr escrow + VoteEscrow.unlockSlotOff) =
            sPda₄.readU64 (AccountView.dataPtr escrow + VoteEscrow.unlockSlotOff) :=
          mem_eq_u64_span hFit80 fun y hy => hStep5 y (by
            unfold inSpan at hy
            rw [hAddE _ (by omega)] at hy
            omega)
        rw [hEq, hsPda₄, readU64_writeU64_same']
      · simp only [hM0, ↓reduceIte, Nat.zero_add]
        change (mid.readU64 (AccountView.dataPtr escrow + VoteEscrow.amountOff)).toNat = _
        rw [hsPda₅, ite_eq_left (beq_iff_eq.mpr hc), readU64_writeU64_same', UInt64.zero_add]
      · change readPubkey mid (AccountView.dataPtr escrow + VoteEscrow.realmOff) =
            readPubkey s (AccountView.keyPtr realm)
        have hR2 : readPubkey mid (AccountView.dataPtr escrow + VoteEscrow.realmOff) =
            readPubkey sPda₂ (AccountView.dataPtr escrow + VoteEscrow.realmOff) :=
          mem_eq_pubkey_span hFit8 fun y hy => by
            unfold inSpan at hy
            rw [hAddE _ (by omega)] at hy
            have : (32 : UInt64).toNat = 32 := rfl
            exact (hStep5 y (by omega)).trans ((hStep4 y (by omega)).trans
              (hStep3 y (by omega) (by omega)))
        have hD : spansDisjoint (AccountView.dataPtr escrow + VoteEscrow.realmOff) 32
            (AccountView.keyPtr realm) 32 := by
          unfold spansDisjoint at hDisj ⊢
          rw [hAddE _ (by omega)]
          have : (32 : UInt64).toNat = 32 := rfl
          omega
        have hWr := (pubkeyCopy_ok_iff _ _ _ _ hD hFit8 (Nat.le_of_lt hRNW)).mp hcopy
        have hCopyEq : readPubkey sPda₂ (AccountView.dataPtr escrow + VoteEscrow.realmOff) =
            readPubkey sPda₁ (AccountView.keyPtr realm) :=
          SymExec.readPubkey_of_written hWr hFit8 (fun _ _ => rfl)
        have hPreKey : readPubkey sPda₁ (AccountView.keyPtr realm) = readPubkey s (AccountView.keyPtr realm) :=
          mem_eq_pubkey_span (by omega) fun y hy => by
            unfold inSpan at hy
            unfold spansDisjoint at hDisj
            have : (32 : UInt64).toNat = 32 := rfl
            exact (hStep1 y (by omega)).trans (hPdaMem y (by omega))
        exact hR2.trans (hCopyEq.trans hPreKey)
      · change readPubkey mid (AccountView.dataPtr escrow + VoteEscrow.ownerOff) =
            readPubkey s (AccountView.keyPtr voter)
        have hR3 : readPubkey mid (AccountView.dataPtr escrow + VoteEscrow.ownerOff) =
            readPubkey sPda₃ (AccountView.dataPtr escrow + VoteEscrow.ownerOff) :=
          mem_eq_pubkey_span hFit40 fun y hy => by
            unfold inSpan at hy
            rw [hAddE _ (by omega)] at hy
            have : (32 : UInt64).toNat = 32 := rfl
            exact (hStep5 y (by omega)).trans (hStep4 y (by omega))
        have hD : spansDisjoint (AccountView.dataPtr escrow + VoteEscrow.ownerOff) 32
            (AccountView.keyPtr voter) 32 := by
          unfold spansDisjoint at hDisj ⊢
          rw [hAddE _ (by omega)]
          have : (32 : UInt64).toNat = 32 := rfl
          omega
        have hWr := (pubkeyCopy_ok_iff _ _ _ _ hD hFit40 (Nat.le_of_lt hVNW)).mp hcopy_1
        have hCopyEq : readPubkey sPda₃ (AccountView.dataPtr escrow + VoteEscrow.ownerOff) =
            readPubkey sPda₂ (AccountView.keyPtr voter) :=
          SymExec.readPubkey_of_written hWr hFit40 (fun _ _ => rfl)
        have hPreKey : readPubkey sPda₂ (AccountView.keyPtr voter) = readPubkey s (AccountView.keyPtr voter) :=
          mem_eq_pubkey_span (by omega) fun y hy => by
            unfold inSpan at hy
            unfold spansDisjoint at hDisj
            have : (32 : UInt64).toNat = 32 := rfl
            exact (hStep2 y (by omega) (by omega)).trans ((hStep1 y (by omega)).trans (hPdaMem y (by omega)))
        exact hR3.trans (hCopyEq.trans hPreKey)
  · -- Branch 2: existing escrow (`magic ≠ 0`)
    obtain ⟨buf, sPda, hPda, hTail⟩ := (bind_ok_iff ..).mp hPre
    obtain ⟨hPdaCpi, hPdaPriv, hPdaSpLo, hPdaSpHi, hPdaMem⟩ := derivePda_ok hLo hHi hPda
    rw [ite_eq_right (mt beq_iff_eq.mp hc)] at hTail
    svm_symexec hTail
    subst hret
    have hMidMeta : mid.cpiHandler = sPda.cpiHandler ∧
        mid.callerSlotPrivileges = sPda.callerSlotPrivileges ∧
        mid.stackSp = sPda.stackSp := by
      rw [hsPda₁]
      exact ⟨rfl, rfl, rfl⟩
    refine ⟨n, realm, ix, progId, escrow, voter, voterTok, mint, vault, tokProg,
      hparse, hcursor, hcursor_1, hcursor_2, hcursor_3, hcursor_4, hcursor_5,
      rfl, rfl, rfl, rfl, rfl, rfl,
      UInt64.le_iff_toNat_le.mp hreq.2, hreq_12,
      hreq_1, hreq_2, by simpa using hreq_3, hkey, hkey_1,
      hreq_5, hreq_6, hreq_4, hreq_7, hreq_9, ?_, htokProg,
      fun h0 => (hc h0).elim,
      fun _ => ⟨hreq_13.resolve_left hc, hreq_14.resolve_left hc, hreq_15.resolve_left hc⟩,
      hMidMeta.1.trans hPdaCpi,
      hMidMeta.2.1.trans hPdaPriv,
      by
        rw [hMidMeta.2.2]
        exact hPdaSpLo,
      by
        rw [hMidMeta.2.2]
        exact hPdaSpHi,
      fun valid hEscLo => ?_⟩
    · intro hVLo hVFit
      have hLenEq : sPda.readU64 (vault + ABI.accDataLenOffset) =
          s.readU64 (vault + ABI.accDataLenOffset) := by
        have h80 : ABI.accDataLenOffset.toNat = 80 := rfl
        have hP : (vault + ABI.accDataLenOffset).toNat = vault.toNat + 80 := by
          rw [UInt64.toNat_add, h80, Nat.mod_eq_of_lt (by omega)]
        refine mem_eq_u64_span (by omega) fun x hx => hPdaMem x ?_
        unfold inSpan at hx
        omega
      exact hLenEq.symm.trans hreq_17
    · have h88 : VoteEscrow.size.toNat = 88 := rfl
      have hOff72 : VoteEscrow.amountOff.toNat = 72 := rfl
      have hFitsE : (AccountView.dataPtr escrow).toNat + 88 < 2 ^ 64 := by
        have := valid.2
        omega
      have hAdd72 : (AccountView.dataPtr escrow + VoteEscrow.amountOff).toNat =
          (AccountView.dataPtr escrow).toNat + 72 := by
        rw [UInt64.toNat_add, hOff72, Nat.mod_eq_of_lt (by omega)]
      have hStep1 : ∀ y, (y.toNat < (AccountView.dataPtr escrow).toNat + 72 ∨
            (AccountView.dataPtr escrow).toNat + 80 ≤ y.toNat) → mid.mem y = sPda.mem y := by
        intro y hy
        rw [hsPda₁]
        refine SymExec.mem_writeU64_of_not_wspan _ _ ?_
        intro hW
        unfold SymExec.WSpan at hW
        rw [hAdd72] at hW
        have := y.toNat_lt
        omega
      have hMNe : (VoteEscrow.read s (AccountView.dataPtr escrow)).magic ≠ 0 := hc
      refine ⟨fun x hLoX hOut => ?_, ?_, ?_, ?_, fun _ _ _ => ?_, fun _ _ _ => ?_⟩
      · have hOutNat : x.toNat < (AccountView.dataPtr escrow).toNat ∨
            (AccountView.dataPtr escrow).toNat + 88 ≤ x.toNat := by
          unfold inSpan at hOut
          omega
        exact (hStep1 x (by omega)).trans (hPdaMem x hLoX)
      · change mid.readU32 (AccountView.dataPtr escrow + VoteEscrow.magicOff) = GOV_ESCROW_MAGIC
        have hByte : ∀ k : UInt64, k.toNat < 4 →
            mid.mem (AccountView.dataPtr escrow + k) = s.mem (AccountView.dataPtr escrow + k) := by
          intro k hk
          have hP : (AccountView.dataPtr escrow + k).toNat = (AccountView.dataPtr escrow).toNat + k.toNat := by
            rw [UInt64.toNat_add, Nat.mod_eq_of_lt (by omega)]
          exact (hStep1 _ (by omega)).trans (hPdaMem _ (by omega))
        have hEq : mid.readU32 (AccountView.dataPtr escrow + VoteEscrow.magicOff) =
            s.readU32 (AccountView.dataPtr escrow + VoteEscrow.magicOff) := by
          change mid.readU32 (AccountView.dataPtr escrow + 0) = s.readU32 (AccountView.dataPtr escrow + 0)
          simp only [UInt64.add_zero]
          have h0 : mid.mem (AccountView.dataPtr escrow) = s.mem (AccountView.dataPtr escrow) := by
            have := hByte 0 (by decide)
            simpa using this
          exact mem_eq_u32 h0 (hByte 1 (by decide)) (hByte 2 (by decide)) (hByte 3 (by decide))
        exact hEq.trans (hreq_13.resolve_left hc)
      · simp only [hMNe, ↓reduceIte]
        change mid.readU64 (AccountView.dataPtr escrow + VoteEscrow.unlockSlotOff) =
            s.readU64 (AccountView.dataPtr escrow + VoteEscrow.unlockSlotOff)
        have hOff80 : VoteEscrow.unlockSlotOff.toNat = 80 := rfl
        have hAdd80 : (AccountView.dataPtr escrow + VoteEscrow.unlockSlotOff).toNat =
            (AccountView.dataPtr escrow).toNat + 80 := by
          rw [UInt64.toNat_add, hOff80, Nat.mod_eq_of_lt (by omega)]
        refine mem_eq_u64_span (by omega) fun y hy => ?_
        unfold inSpan at hy
        rw [hAdd80] at hy
        exact (hStep1 y (by omega)).trans (hPdaMem y (by omega))
      · simp only [hMNe, ↓reduceIte]
        change (mid.readU64 (AccountView.dataPtr escrow + VoteEscrow.amountOff)).toNat =
            (s.readU64 (AccountView.dataPtr escrow + VoteEscrow.amountOff)).toNat +
            (s.readU64 (ix.ptr + 1)).toNat
        rw [hsPda₁, ite_eq_right (mt beq_iff_eq.mp hc), readU64_writeU64_same',
          UInt64.toNat_add, Nat.mod_eq_of_lt]
        simp only [hc, ↓reduceIte] at hadd
        exact hadd
      · change readPubkey mid (AccountView.dataPtr escrow + VoteEscrow.realmOff) =
            readPubkey s (AccountView.keyPtr realm)
        have hOff8 : VoteEscrow.realmOff.toNat = 8 := rfl
        have hAdd8 : (AccountView.dataPtr escrow + VoteEscrow.realmOff).toNat =
            (AccountView.dataPtr escrow).toNat + 8 := by
          rw [UInt64.toNat_add, hOff8, Nat.mod_eq_of_lt (by omega)]
        have hEq : readPubkey mid (AccountView.dataPtr escrow + VoteEscrow.realmOff) =
            readPubkey s (AccountView.dataPtr escrow + VoteEscrow.realmOff) := by
          refine mem_eq_pubkey_span (by omega) fun y hy => ?_
          unfold inSpan at hy
          rw [hAdd8] at hy
          have : (32 : UInt64).toNat = 32 := rfl
          exact (hStep1 y (by omega)).trans (hPdaMem y (by omega))
        exact hEq.trans (hreq_14.resolve_left hc)
      · change readPubkey mid (AccountView.dataPtr escrow + VoteEscrow.ownerOff) =
            readPubkey s (AccountView.keyPtr voter)
        have hOff40 : VoteEscrow.ownerOff.toNat = 40 := rfl
        have hAdd40 : (AccountView.dataPtr escrow + VoteEscrow.ownerOff).toNat =
            (AccountView.dataPtr escrow).toNat + 40 := by
          rw [UInt64.toNat_add, hOff40, Nat.mod_eq_of_lt (by omega)]
        have hEq : readPubkey mid (AccountView.dataPtr escrow + VoteEscrow.ownerOff) =
            readPubkey s (AccountView.dataPtr escrow + VoteEscrow.ownerOff) := by
          refine mem_eq_pubkey_span (by omega) fun y hy => ?_
          unfold inSpan at hy
          rw [hAdd40] at hy
          have : (32 : UInt64).toNat = 32 := rfl
          exact (hStep1 y (by omega)).trans (hPdaMem y (by omega))
        exact hEq.trans (hreq_15.resolve_left hc)

theorem lockPrefix_facts {c : Chain} {pid : Pubkey}
    {realm escrow voter voterTok mint vault tok : TxAccMeta} {rest : List TxAccMeta}
    {sg : List Pubkey} {ix : ByteArray}
    (hB : GovTxBounds c (realm :: escrow :: voter :: voterTok :: mint :: vault :: tok :: rest) sg ix)
    {args : AccountView × AccountView × AccountView × AccountView × AccountView × UInt64 × UInt8}
    {mid : SvmState}
    (hPre : lockPrefix ACC_MEM_LO (canonical hB.1 pid).sPre = .ok args mid) :
    args.1 = (canonical hB.1 pid).slotPtr 6 ∧
    args.2.1 = (canonical hB.1 pid).slotPtr 3 ∧
    args.2.2.1 = (canonical hB.1 pid).slotPtr 4 ∧
    args.2.2.2.1 = (canonical hB.1 pid).slotPtr 5 ∧
    args.2.2.2.2.1 = (canonical hB.1 pid).slotPtr 2 ∧
    args.2.2.2.2.2.1 = byteArrayReadU64 ix 1 ∧
    LockPrefixFacts (pid := pid) hB mid := by
  let ms := realm :: escrow :: voter :: voterTok :: mint :: vault :: tok :: rest
  let b := canonical hB.1 pid
  have hNd := slot_nonDup_all (pid := pid) hB
  have hF0 : SlotFacts b 0 (by simp) := slotFacts b (by simp) (hNd ⟨0, by simp⟩)
  have hF1 : SlotFacts b 1 (by simp) := slotFacts b (by simp) (hNd ⟨1, by simp⟩)
  have hF2 : SlotFacts b 2 (by simp) := slotFacts b (by simp) (hNd ⟨2, by simp⟩)
  have hF4 : SlotFacts b 4 (by simp) := slotFacts b (by simp) (hNd ⟨4, by simp⟩)
  have hF5 : SlotFacts b 5 (by simp) := slotFacts b (by simp) (hNd ⟨5, by simp⟩)
  have hF6 : SlotFacts b 6 (by simp) := slotFacts b (by simp) (hNd ⟨6, by simp⟩)
  have hSpLo : STACK_MEM_LO.toNat + 104 ≤ b.sPre.stackSp.toNat := by
    change STACK_MEM_LO.toNat + 104 ≤ STACK_MEM_HI.toNat
    decide
  have hSpHi : b.sPre.stackSp.toNat ≤ STACK_MEM_HI.toNat := Nat.le_refl _
  obtain ⟨_, realmV, ixV, progIdV, escrowV, voterV, voterTokV, mintV, vaultV, tokProgV,
    hP, hC0, hC1, hC2, hC3, hC4, hC5, hA1, hA2, hA3, hA4, hA5, hA6,
    hIxLenRaw, hAmtPosRaw, hROwnRaw, hRSzRaw, hRMagRaw, hRMintRaw, hRVaultRaw,
    hEOwnRaw, hESzRaw, hEWrRaw, hVSigRaw, hMSzRaw, hVSzRaw, hTokRaw,
    hFreshRaw, hExistRaw, hCpiH, hPriv, hMidSpGe, hMidSpLe, hValid⟩ :=
    lockPrefix_sym ACC_MEM_LO b.sPre mid args hSpLo hSpHi hPre
  cases hP.symm.trans (TxForward.fwd_parseIxOnly b).run
  cases hC0.symm.trans (TxForward.fwd_nextCursor b (i := 0) (by simp)).run
  cases hC1.symm.trans (TxForward.fwd_nextCursor b (i := 1) (by simp)).run
  cases hC2.symm.trans (TxForward.fwd_nextCursor b (i := 2) (by simp)).run
  cases hC3.symm.trans (TxForward.fwd_nextCursor b (i := 3) (by simp)).run
  cases hC4.symm.trans (TxForward.fwd_nextCursor b (i := 4) (by simp)).run
  cases hC5.symm.trans (TxForward.fwd_nextCursor b (i := 5) (by simp)).run
  have hIxLen : 9 ≤ ix.size := by
    have hL : (TxBuilderAuto.ixSlice b).len.toNat = ix.size := b.ixSlice_len_toNat
    omega
  have hAmtEq : b.sPre.readU64 ((TxBuilderAuto.ixSlice b).ptr + 1) = byteArrayReadU64 ix 1 :=
    TxBuilderAuto.readIxWord b 1 (by
      have : (1 : UInt64).toNat = 1 := rfl
      omega)
  have hRSz : (c.acctOrEmpty realm.key).data.size = GovRealm.size.toNat := by
    have hU : UInt64.ofNat (c.acctOrEmpty realm.key).data.size = GovRealm.size :=
      hF0.dataLen.symm.trans hRSzRaw
    have hLt := acct_size_lt_pow64 hB.1 (m := realm) (by simp)
    simpa [UInt64.toNat_ofNat', Nat.mod_eq_of_lt hLt] using congrArg UInt64.toNat hU
  have hESz : (c.acctOrEmpty escrow.key).data.size = VoteEscrow.size.toNat := by
    have hU : UInt64.ofNat (c.acctOrEmpty escrow.key).data.size = VoteEscrow.size :=
      hF1.dataLen.symm.trans hESzRaw
    have hLt := acct_size_lt_pow64 hB.1 (m := escrow) (by simp)
    simpa [UInt64.toNat_ofNat', Nat.mod_eq_of_lt hLt] using congrArg UInt64.toNat hU
  have hMSz : (c.acctOrEmpty mint.key).data.size = 82 := by
    have hU : UInt64.ofNat (c.acctOrEmpty mint.key).data.size = 82 :=
      hF4.dataLen.symm.trans hMSzRaw
    have hLt := acct_size_lt_pow64 hB.1 (m := mint) (by simp)
    simpa [UInt64.toNat_ofNat', Nat.mod_eq_of_lt hLt] using congrArg UInt64.toNat hU
  have hVSz : (c.acctOrEmpty vault.key).data.size = 165 := by
    have hVLo : ACC_MEM_LO.toNat ≤ (b.slotPtr 5).toNat := (b.slot_info (hNd ⟨5, by simp⟩)).1
    have hVFit : (b.slotPtr 5).toNat + 88 < 2 ^ 64 := by
      have := hF5.fits
      omega
    have hU : UInt64.ofNat (c.acctOrEmpty vault.key).data.size = 165 :=
      hF5.dataLen.symm.trans (hVSzRaw hVLo hVFit)
    have hLt := acct_size_lt_pow64 hB.1 (m := vault) (by simp)
    simpa [UInt64.toNat_ofNat', Nat.mod_eq_of_lt hLt] using congrArg UInt64.toNat hU
  have hESz88 : (c.acctOrEmpty escrow.key).data.size = 88 := hESz
  have hRSz88 : (c.acctOrEmpty realm.key).data.size = 88 := hRSz
  have hSv1 : SpanValid (AccountView.dataPtr (b.slotPtr 1)) VoteEscrow.size :=
    hF1.spanValid (w := 88) (Nat.le_of_eq hESz.symm)
  have hMaxInc : ABI.maxPermittedDataIncrease.toNat = 10240 := rfl
  have hDataOff : ABI.accDataOffset.toNat = 88 := rfl
  have hKeyOff : ABI.accKeyOffset.toNat = 8 := rfl
  have hDp1 : (AccountView.dataPtr (b.slotPtr 1)).toNat = (b.slotPtr 1).toNat + 88 := by
    unfold AccountView.dataPtr
    have := hF1.fits
    rw [UInt64.toNat_add, hDataOff, Nat.mod_eq_of_lt (by omega)]
  have hEscLo : ACC_MEM_LO.toNat ≤ (AccountView.dataPtr (b.slotPtr 1)).toNat := by
    have h1 : ACC_MEM_LO.toNat ≤ (b.slotPtr 1).toNat := (b.slot_info (hNd ⟨1, by simp⟩)).1
    omega
  obtain ⟨hMemOut, hMidMag, hMidUnl, hMidAmt, hMidRealm, hMidOwner⟩ := hValid hSv1 hEscLo
  have hReadPre : VoteEscrow.read b.sPre (AccountView.dataPtr (b.slotPtr 1)) =
      VoteEscrow.readBytes (c.acctOrEmpty escrow.key).data := by
    unfold VoteEscrow.read VoteEscrow.readBytes
    have hM := hF1.readU32 0 (by
      change 4 ≤ (c.acctOrEmpty escrow.key).data.size
      omega)
    have hR := hF1.readPubkey 8 (by
      change 40 ≤ (c.acctOrEmpty escrow.key).data.size
      omega)
    have hO := hF1.readPubkey 40 (by
      change 72 ≤ (c.acctOrEmpty escrow.key).data.size
      omega)
    have hA := hF1.readU64 72 (by
      change 80 ≤ (c.acctOrEmpty escrow.key).data.size
      omega)
    have hU := hF1.readU64 80 (by
      change 88 ≤ (c.acctOrEmpty escrow.key).data.size
      omega)
    simp only [VoteEscrow.magicOff, VoteEscrow.realmOff, VoteEscrow.ownerOff,
      VoteEscrow.amountOff, VoteEscrow.unlockSlotOff, UInt64.add_zero] at *
    rw [hM, hR, hO, hA, hU]
    rfl
  have hIsDupP : ∀ (j : Nat) (hj : j < ms.length),
      ((txAccSpecs c ms sg)[j]'(txAcc_len hj)).isDup = false :=
    fun _ hj => slot_isDup_false (pid := pid) hB hj
  have hKp0 : (AccountView.keyPtr (b.slotPtr 0)).toNat = (b.slotPtr 0).toNat + 8 := by
    unfold AccountView.keyPtr
    have := hF0.fits
    rw [UInt64.toNat_add, hKeyOff, Nat.mod_eq_of_lt (by omega)]
  have hKp2 : (AccountView.keyPtr (b.slotPtr 2)).toNat = (b.slotPtr 2).toNat + 8 := by
    unfold AccountView.keyPtr
    have := hF2.fits
    rw [UInt64.toNat_add, hKeyOff, Nat.mod_eq_of_lt (by omega)]
  have hDisj01 : spansDisjoint (AccountView.dataPtr (b.slotPtr 1)) VoteEscrow.size
      (AccountView.keyPtr (b.slotPtr 0)) 32 := by
    unfold spansDisjoint
    have hDj := serializeTx_nonDup_disj_slots c ms sg ix pid hB.1
      (by simp [ms] : 1 < ms.length) (by simp [ms] : 0 < ms.length) (by decide)
      (hIsDupP 1 (by simp [ms])) (hIsDupP 0 (by simp [ms]))
    change ((b.slotPtr 1).toNat + 88 + (c.acctOrEmpty escrow.key).data.size +
        ABI.maxPermittedDataIncrease.toNat ≤ (b.slotPtr 0).toNat ∨
      (b.slotPtr 0).toNat + 88 + (c.acctOrEmpty realm.key).data.size +
        ABI.maxPermittedDataIncrease.toNat ≤ (b.slotPtr 1).toNat) at hDj
    have : VoteEscrow.size.toNat = 88 := rfl
    have : (32 : UInt64).toNat = 32 := rfl
    rcases hDj with h1 | h2
    · exact .inl (by omega)
    · exact .inr (by omega)
  have hDisj21 : spansDisjoint (AccountView.dataPtr (b.slotPtr 1)) VoteEscrow.size
      (AccountView.keyPtr (b.slotPtr 2)) 32 := by
    unfold spansDisjoint
    have hDj := serializeTx_nonDup_disj_slots c ms sg ix pid hB.1
      (by simp [ms] : 1 < ms.length) (by simp [ms] : 2 < ms.length) (by decide)
      (hIsDupP 1 (by simp [ms])) (hIsDupP 2 (by simp [ms]))
    change ((b.slotPtr 1).toNat + 88 + (c.acctOrEmpty escrow.key).data.size +
        ABI.maxPermittedDataIncrease.toNat ≤ (b.slotPtr 2).toNat ∨
      (b.slotPtr 2).toNat + 88 + (c.acctOrEmpty voter.key).data.size +
        ABI.maxPermittedDataIncrease.toNat ≤ (b.slotPtr 1).toNat) at hDj
    have : VoteEscrow.size.toNat = 88 := rfl
    have : (32 : UInt64).toNat = 32 := rfl
    rcases hDj with h1 | h2
    · exact .inl (by omega)
    · exact .inr (by omega)
  have hMidR : (VoteEscrow.read mid (AccountView.dataPtr (b.slotPtr 1))).realm = realm.key := by
    have hLo0 : ACC_MEM_LO.toNat ≤ (b.slotPtr 0).toNat := (b.slot_info (hNd ⟨0, by simp⟩)).1
    have hFit0 := hF0.fits
    have hRLo : ACC_MEM_LO.toNat ≤ (AccountView.keyPtr (b.slotPtr 0)).toNat := by omega
    have hRNW : (AccountView.keyPtr (b.slotPtr 0)).toNat + 32 < 2 ^ 64 := by omega
    exact (hMidRealm hDisj01 hRLo hRNW).trans hF0.key
  have hMidO : (VoteEscrow.read mid (AccountView.dataPtr (b.slotPtr 1))).owner = voter.key := by
    have hLo2 : ACC_MEM_LO.toNat ≤ (b.slotPtr 2).toNat := (b.slot_info (hNd ⟨2, by simp⟩)).1
    have hFit2 := hF2.fits
    have hVLo : ACC_MEM_LO.toNat ≤ (AccountView.keyPtr (b.slotPtr 2)).toNat := by omega
    have hVNW : (AccountView.keyPtr (b.slotPtr 2)).toNat + 32 < 2 ^ 64 := by omega
    exact (hMidOwner hDisj21 hVLo hVNW).trans hF2.key
  refine ⟨hA1, hA2, hA3, hA4, hA5, hA6.trans hAmtEq,
    ⟨hIxLen,
     by
       have hKey2 : b.key ⟨2, by simp⟩ = voter.key := rfl
       rw [← hKey2]
       exact hF2.signer.mp hVSigRaw,
     hAmtEq ▸ hAmtPosRaw,
     hF0.owner.symm.trans (hROwnRaw.trans b.lift_progId),
     hRSz,
     (hF0.readU32 0 (by
       change 4 ≤ (c.acctOrEmpty realm.key).data.size
       omega)).symm.trans (by simpa using hRMagRaw),
     (hF0.readPubkey 8 (by
       change 40 ≤ (c.acctOrEmpty realm.key).data.size
       omega)).symm.trans (hRMintRaw.trans hF4.key),
     (hF0.readPubkey 56 (by
       change 88 ≤ (c.acctOrEmpty realm.key).data.size
       omega)).symm.trans (hRVaultRaw.trans hF5.key),
     hF1.owner.symm.trans (hEOwnRaw.trans b.lift_progId),
     hESz,
     by
       have hKey1 : b.key ⟨1, by simp⟩ = escrow.key := rfl
       rw [← hKey1]
       exact hF1.writable.mp hEWrRaw,
     hMSz, hVSz, hF6.key.symm.trans hTokRaw,
     fun h0 => by
       have hKey1 : b.key ⟨1, by simp⟩ = escrow.key := rfl
       rw [← hKey1]
       exact hF1.signer.mp (hFreshRaw (hReadPre.symm ▸ h0)),
     fun hNe => by
       obtain ⟨hM, hR, hO⟩ := hExistRaw (hReadPre.symm ▸ hNe)
       exact ⟨hReadPre ▸ hM, (hReadPre ▸ hR).trans hF0.key, (hReadPre ▸ hO).trans hF2.key⟩,
     hCpiH, hPriv,
     by
       change STACK_MEM_HI.toNat - 104 ≤ mid.stackSp.toNat at hMidSpGe
       have : 376 ≤ STACK_MEM_HI.toNat - 145 := by decide
       omega,
     hMidSpLe, hMemOut, hMidMag, hMidR, hMidO,
     by rwa [hReadPre] at hMidUnl,
     by rwa [hReadPre, hAmtEq] at hMidAmt⟩⟩

/-! ### 2. Main Theorem (`LockVoteCoinsExactCredit`) -/

theorem lockVoteCoinsExactCredit_proved : LockVoteCoinsExactCredit := by
  intro c pid realm escrow voter voterTok mint vault tok rest sg ix ms hB hLive hPos hOp hOk
  let b := canonical hB.1 pid
  have hS : b.sPre = serializeTx c ms sg ix pid := rfl
  cases hDisp : GovernanceModule.dispatch ACC_MEM_LO b.sPre with
  | err _ _ =>
    unfold govOk at hOk
    rw [← hS, hDisp] at hOk
    exact Bool.noConfusion hOk
  | ok u sPost =>
    cases u
    have hCommit : runGov c pid ms sg ix = commitTx c ms sg sPost := by
      unfold runGov executeChainTxn
      dsimp only
      rw [← hS, hDisp]
    have hLockRun : handleLockVoteCoins ACC_MEM_LO b.sPre = .ok () sPost := by
      rw [dispatch_eq_of_tag hB.1 hPos, hOp] at hDisp
      exact hDisp
    unfold handleLockVoteCoins at hLockRun
    obtain ⟨args, mid, hPre, hCpi⟩ := (bind_ok_iff ..).mp hLockRun
    obtain ⟨hA1, hA2, hA3, hA4, hA5, hA6, F⟩ := lockPrefix_facts hB hPre
    rcases args with ⟨a1, a2, a3, a4, a5, a6, a7⟩
    dsimp only at hA1 hA2 hA3 hA4 hA5 hA6 hCpi
    rw [hA1, hA2, hA3, hA4, hA5, hA6] at hCpi
    have hNd := slot_nonDup_all (pid := pid) hB
    have hF1 : SlotFacts b 1 (by simp [ms]) := slotFacts b (by simp [ms]) (hNd ⟨1, by simp [ms]⟩)
    have hF2 : SlotFacts b 2 (by simp [ms]) := slotFacts b (by simp [ms]) (hNd ⟨2, by simp [ms]⟩)
    have hF3 : SlotFacts b 3 (by simp [ms]) := slotFacts b (by simp [ms]) (hNd ⟨3, by simp [ms]⟩)
    have hF4 : SlotFacts b 4 (by simp [ms]) := slotFacts b (by simp [ms]) (hNd ⟨4, by simp [ms]⟩)
    have hF5 : SlotFacts b 5 (by simp [ms]) := slotFacts b (by simp [ms]) (hNd ⟨5, by simp [ms]⟩)
    have hF6 : SlotFacts b 6 (by simp [ms]) := slotFacts b (by simp [ms]) (hNd ⟨6, by simp [ms]⟩)
    have hPol := defaultCpiHandler_satisfies_cpiPolicyAgave pid
    have hMaxInc : ABI.maxPermittedDataIncrease.toNat = 10240 := rfl
    have hAccDataOff : ABI.accDataOffset.toNat = 88 := rfl
    have hAccKeyOff : ABI.accKeyOffset.toNat = 8 := rfl
    have hAccOwnOff : ABI.accOwnerOffset.toNat = 40 := rfl
    have hAccLamOff : ABI.accLamportsOffset.toNat = 72 := rfl
    have hAccLenOff : ABI.accDataLenOffset.toNat = 80 := rfl
    have hIsDup : ∀ (j : Nat) (hj : j < ms.length),
        ((txAccSpecs c ms sg)[j]'(txAcc_len hj)).isDup = false :=
      fun _ hj => slot_isDup_false (pid := pid) hB hj
    have hSlotLo : ∀ (j : Nat) (hj : j < ms.length), ACC_MEM_LO.toNat ≤ (b.slotPtr j).toNat :=
      fun j hj => (b.slot_info (hNd ⟨j, hj⟩)).1
    have hSlotDisj : ∀ (j k : Nat) (hj : j < ms.length) (hk : k < ms.length), j ≠ k →
        ∀ x : Ptr, (b.slotPtr j).toNat ≤ x.toNat →
          x.toNat < (b.slotPtr j).toNat + 88 + (b.acct ⟨j, hj⟩).data.size + 10240 →
          (b.slotPtr k).toNat ≤ x.toNat →
          x.toNat < (b.slotPtr k).toNat + 88 + (b.acct ⟨k, hk⟩).data.size + 10240 → False := by
      intro j k hj hk hne x hJ1 hJ2 hK1 hK2
      have hDj := serializeTx_nonDup_disj_slots c ms sg ix pid hB.1 hj hk hne
        (hIsDup j hj) (hIsDup k hk)
      change ((b.slotPtr j).toNat + 88 + (b.acct ⟨j, hj⟩).data.size +
          ABI.maxPermittedDataIncrease.toNat ≤ (b.slotPtr k).toNat ∨
        (b.slotPtr k).toNat + 88 + (b.acct ⟨k, hk⟩).data.size +
          ABI.maxPermittedDataIncrease.toNat ≤ (b.slotPtr j).toNat) at hDj
      rcases hDj with h1 | h2
      · omega
      · omega
    have hMidSlot : ∀ (j : Nat) (hj : j < ms.length), j ≠ 1 →
        ∀ x, (b.slotPtr j).toNat ≤ x.toNat →
          x.toNat < (b.slotPtr j).toNat + 88 + (b.acct ⟨j, hj⟩).data.size →
          mid.mem x = b.sPre.mem x := by
      intro j hj hne x hxLo hxHi
      have hXLo : ACC_MEM_LO.toNat ≤ x.toNat := Nat.le_trans (hSlotLo j hj) hxLo
      refine F.memOutside x hXLo ?_
      change ¬ inSpan (AccountView.dataPtr (b.slotPtr 1)) VoteEscrow.size x
      intro hIn1
      unfold inSpan at hIn1
      have hDp1 : (AccountView.dataPtr (b.slotPtr 1)).toNat = (b.slotPtr 1).toNat + 88 := by
        unfold AccountView.dataPtr
        have := hF1.fits
        rw [UInt64.toNat_add, hAccDataOff, Nat.mod_eq_of_lt (by omega)]
      have hEscW : VoteEscrow.size.toNat = 88 := rfl
      have hEscS : (b.acct ⟨1, by simp [ms]⟩).data.size = 88 := F.escSz
      exact hSlotDisj j 1 hj (by simp [ms]) hne x hxLo (by omega) (by omega) (by omega)
    have hTokId : accKey mid (b.slotPtr 6) = splTokenProgId := by
      have hK := slot_pubkey_eq (off := ABI.accKeyOffset) (by
        have := hF6.fits
        omega) (by omega)
        (hMidSlot 6 (by simp [ms]) (by decide))
      exact hK.trans (hF6.key.trans F.tokKey)
    have hDistinct : accKey mid (b.slotPtr 3) ≠ accKey mid (b.slotPtr 5) := by
      have hK3 : accKey mid (b.slotPtr 3) = voterTok.key :=
        (slot_pubkey_eq (off := ABI.accKeyOffset) (by
          have := hF3.fits
          omega) (by omega)
          (hMidSlot 3 (by simp [ms]) (by decide))).trans hF3.key
      have hK5 : accKey mid (b.slotPtr 5) = vault.key :=
        (slot_pubkey_eq (off := ABI.accKeyOffset) (by
          have := hF5.fits
          omega) (by omega)
          (hMidSlot 5 (by simp [ms]) (by decide))).trans hF5.key
      rw [hK3, hK5]
      have hNdMs := hB.2
      simp only [ms, List.map_cons, List.nodup_cons, List.mem_cons, not_or] at hNdMs
      exact hNdMs.2.2.2.1.2.1
    have hLen3Mid : mid.readU64 (b.slotPtr 3 + ABI.accDataLenOffset) =
        b.sPre.readU64 (b.slotPtr 3 + ABI.accDataLenOffset) :=
      slot_u64_eq (off := ABI.accDataLenOffset) (by
        have := hF3.fits
        omega) (by omega)
        (hMidSlot 3 (by simp [ms]) (by decide))
    have hLen5Mid : mid.readU64 (b.slotPtr 5 + ABI.accDataLenOffset) =
        b.sPre.readU64 (b.slotPtr 5 + ABI.accDataLenOffset) :=
      slot_u64_eq (off := ABI.accDataLenOffset) (by
        have := hF5.fits
        omega) (by omega)
        (hMidSlot 5 (by simp [ms]) (by decide))
    have hDisj35 : spansDisjoint (b.slotPtr 3) 253 (b.slotPtr 5) 253 := by
      unfold spansDisjoint
      have hDj := serializeTx_nonDup_disj_slots c ms sg ix pid hB.1
        (by simp [ms] : 3 < ms.length) (by simp [ms] : 5 < ms.length) (by decide)
        (hIsDup 3 (by simp [ms])) (hIsDup 5 (by simp [ms]))
      change ((b.slotPtr 3).toNat + 88 + (b.acct ⟨3, by simp [ms]⟩).data.size +
          ABI.maxPermittedDataIncrease.toNat ≤ (b.slotPtr 5).toNat ∨
        (b.slotPtr 5).toNat + 88 + (b.acct ⟨5, by simp [ms]⟩).data.size +
          ABI.maxPermittedDataIncrease.toNat ≤ (b.slotPtr 3).toNat) at hDj
      have : (253 : UInt64).toNat = 253 := rfl
      rcases hDj with h1 | h2
      · exact .inl (by omega)
      · exact .inr (by omega)
    obtain ⟨_, _, _, _, hDebit, hCredit, hSrcAmt, hDstAmt, _, _, hSrcLenPost, hDstLenPost,
      _, _, _, _, _, _, _, _, _, _, _, _, hSrcWr, hDstWr, _, hCpiFrame, _, _, _,
      hSrcLenMid, hDstLenMid, _, _, hLamSpec⟩ :=
      SplTokenSpecs.tokenTransferChecked_general_ok hPol F.cpiHandler F.spLo F.spHi
        (hSlotLo 6 (by simp [ms])) (by
          have := hF6.fits
          omega) hTokId
        (hSlotLo 3 (by simp [ms])) (by
          change (b.slotPtr 3).toNat + 88 +
            (mid.readU64 (b.slotPtr 3 + ABI.accDataLenOffset)).toNat + 10240 < 2 ^ 64
          rw [hLen3Mid, hF3.dataLen]
          have hF3Fits : (b.slotPtr 3).toNat + 88 + (c.acctOrEmpty voterTok.key).data.size +
              ABI.maxPermittedDataIncrease.toNat < 2 ^ 64 := hF3.fits
          have hLt := acct_size_lt_pow64 hB.1 (m := voterTok) (by simp [ms])
          change (b.slotPtr 3).toNat + 88 +
            (UInt64.ofNat (c.acctOrEmpty voterTok.key).data.size).toNat + 10240 < 2 ^ 64
          rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt hLt]
          omega)
        (hSlotLo 5 (by simp [ms])) (by
          change (b.slotPtr 5).toNat + 88 +
            (mid.readU64 (b.slotPtr 5 + ABI.accDataLenOffset)).toNat + 10240 < 2 ^ 64
          rw [hLen5Mid, hF5.dataLen]
          have hF5Fits : (b.slotPtr 5).toNat + 88 + (c.acctOrEmpty vault.key).data.size +
              ABI.maxPermittedDataIncrease.toNat < 2 ^ 64 := hF5.fits
          have hLt := acct_size_lt_pow64 hB.1 (m := vault) (by simp [ms])
          change (b.slotPtr 5).toNat + 88 +
            (UInt64.ofNat (c.acctOrEmpty vault.key).data.size).toNat + 10240 < 2 ^ 64
          rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt hLt]
          omega)
        (hSlotLo 4 (by simp [ms])) (by
          have := hF4.fits
          have := F.mintSz
          omega)
        (hSlotLo 2 (by simp [ms])) (by
          have := hF2.fits
          omega)
        hDistinct hDisj35 hCpi
    have hSrcSz : (c.acctOrEmpty voterTok.key).data.size = 165 := by
      have hU : UInt64.ofNat (c.acctOrEmpty voterTok.key).data.size = 165 :=
        hF3.dataLen.symm.trans (hLen3Mid.symm.trans hSrcLenMid)
      have hLt := acct_size_lt_pow64 hB.1 (m := voterTok) (by simp [ms])
      simpa [UInt64.toNat_ofNat', Nat.mod_eq_of_lt hLt] using congrArg UInt64.toNat hU
    have hSrcBalMid : splBalance mid (b.slotPtr 3) = (c.acctOrEmpty voterTok.key).splAmount := by
      have hAdd : AccountView.dataPtr (b.slotPtr 3) + 64 = b.slotPtr 3 + 152 := by
        unfold AccountView.dataPtr ABI.accDataOffset
        rw [UInt64.add_assoc]
        rfl
      have hEq : splBalance mid (b.slotPtr 3) = splBalance b.sPre (b.slotPtr 3) := by
        unfold splBalance
        rw [hAdd]
        exact slot_u64_eq (off := 152) (by
          have := hF3.fits
          omega) (by
          have : (152 : UInt64).toNat = 152 := rfl
          change (152 : UInt64).toNat + 8 ≤ 88 + (c.acctOrEmpty voterTok.key).data.size
          omega) (hMidSlot 3 (by simp [ms]) (by decide))
      exact hEq.trans (hF3.splAmount (by
        change 72 ≤ (c.acctOrEmpty voterTok.key).data.size
        omega))
    have hDstBalMid : splBalance mid (b.slotPtr 5) = (c.acctOrEmpty vault.key).splAmount := by
      have hAdd : AccountView.dataPtr (b.slotPtr 5) + 64 = b.slotPtr 5 + 152 := by
        unfold AccountView.dataPtr ABI.accDataOffset
        rw [UInt64.add_assoc]
        rfl
      have hVSz165 : (c.acctOrEmpty vault.key).data.size = 165 := F.vaultSz
      have hEq : splBalance mid (b.slotPtr 5) = splBalance b.sPre (b.slotPtr 5) := by
        unfold splBalance
        rw [hAdd]
        exact slot_u64_eq (off := 152) (by
          have := hF5.fits
          omega) (by
          have : (152 : UInt64).toNat = 152 := rfl
          change (152 : UInt64).toNat + 8 ≤ 88 + (c.acctOrEmpty vault.key).data.size
          omega) (hMidSlot 5 (by simp [ms]) (by decide))
      exact hEq.trans (hF5.splAmount (by
        change 72 ≤ (c.acctOrEmpty vault.key).data.size
        omega))
    have hPostOut35 : ∀ (j : Nat) (hj : j < ms.length), j ≠ 3 → j ≠ 5 →
        ∀ x, (b.slotPtr j).toNat ≤ x.toNat →
          x.toNat < (b.slotPtr j).toNat + 88 + (b.acct ⟨j, hj⟩).data.size →
          sPost.mem x = mid.mem x := by
      intro j hj hne3 hne5 x hxLo hxHi
      refine hCpiFrame x (Nat.le_trans (hSlotLo j hj) hxLo) ?_
      intro hFp
      unfold SplTransferFootprintGen at hFp
      have hDp3 : (AccountView.dataPtr (b.slotPtr 3)).toNat = (b.slotPtr 3).toNat + 88 := by
        unfold AccountView.dataPtr
        have := hF3.fits
        rw [UInt64.toNat_add, hAccDataOff, Nat.mod_eq_of_lt (by omega)]
      have hDp5 : (AccountView.dataPtr (b.slotPtr 5)).toNat = (b.slotPtr 5).toNat + 88 := by
        unfold AccountView.dataPtr
        have := hF5.fits
        rw [UInt64.toNat_add, hAccDataOff, Nat.mod_eq_of_lt (by omega)]
      have hS3 : (b.acct ⟨3, by simp [ms]⟩).data.size = 165 := hSrcSz
      have hS5 : (b.acct ⟨5, by simp [ms]⟩).data.size = 165 := F.vaultSz
      rcases hFp with h1 | h2 | h3 | h4
      · unfold inSpan at h1
        have := hF3.fits
        have hP3 : (AccountView.dataPtr (b.slotPtr 3) + 64).toNat = (b.slotPtr 3).toNat + 152 := by
          have h64 : (64 : UInt64).toNat = 64 := rfl
          rw [UInt64.toNat_add, hDp3, h64, Nat.mod_eq_of_lt (by omega)]
        have : (65 : UInt64).toNat = 65 := rfl
        exact hSlotDisj j 3 hj (by simp [ms]) hne3 x hxLo (by omega) (by omega) (by omega)
      · unfold inSpan at h2
        have := hF5.fits
        have hP5 : (AccountView.dataPtr (b.slotPtr 5) + 64).toNat = (b.slotPtr 5).toNat + 152 := by
          have h64 : (64 : UInt64).toNat = 64 := rfl
          rw [UInt64.toNat_add, hDp5, h64, Nat.mod_eq_of_lt (by omega)]
        have : (8 : UInt64).toNat = 8 := rfl
        exact hSlotDisj j 5 hj (by simp [ms]) hne5 x hxLo (by omega) (by omega) (by omega)
      · unfold inSpan at h3
        have := hF3.fits
        have hL3 : (b.slotPtr 3 + ABI.accLamportsOffset).toNat = (b.slotPtr 3).toNat + 72 := by
          rw [UInt64.toNat_add, hAccLamOff, Nat.mod_eq_of_lt (by omega)]
        have : (8 : UInt64).toNat = 8 := rfl
        exact hSlotDisj j 3 hj (by simp [ms]) hne3 x hxLo (by omega) (by omega) (by omega)
      · unfold inSpan at h4
        have := hF5.fits
        have hL5 : (b.slotPtr 5 + ABI.accLamportsOffset).toNat = (b.slotPtr 5).toNat + 72 := by
          rw [UInt64.toNat_add, hAccLamOff, Nat.mod_eq_of_lt (by omega)]
        have : (8 : UInt64).toNat = 8 := rfl
        exact hSlotDisj j 5 hj (by simp [ms]) hne5 x hxLo (by omega) (by omega) (by omega)
    refine ⟨F.ixLen, F.voterSig, F.amtPos, F.realmMint, F.realmVault,
      F.freshSig, F.existCheck, ?_,
      hSrcBalMid ▸ hDebit, hDstBalMid ▸ hCredit, ?_, ?_, ?_, ?_⟩
    · -- Escrow post-state (slot 1)
      intro hEscLam
      rw [hCommit]
      have hEscS : (b.acct ⟨1, by simp [ms]⟩).data.size = 88 := F.escSz
      have hEscPost : ∀ x, (b.slotPtr 1).toNat ≤ x.toNat →
          x.toNat < (b.slotPtr 1).toNat + 88 + 88 → sPost.mem x = mid.mem x :=
        fun x h1 h2 => hPostOut35 1 (by simp [ms]) (by decide) (by decide) x h1 (by omega)
      have hEscHdr : ∀ x, (b.slotPtr 1).toNat ≤ x.toNat →
          x.toNat < (b.slotPtr 1).toNat + 88 → sPost.mem x = b.sPre.mem x := by
        intro x h1 h2
        have hStep1 := hEscPost x h1 (by omega)
        have hStep2 := F.memOutside x (Nat.le_trans (hSlotLo 1 (by simp [ms])) h1) (by
          change ¬ inSpan (AccountView.dataPtr (b.slotPtr 1)) VoteEscrow.size x
          unfold inSpan
          have hDp1 : (AccountView.dataPtr (b.slotPtr 1)).toNat = (b.slotPtr 1).toNat + 88 := by
            unfold AccountView.dataPtr
            have := hF1.fits
            rw [UInt64.toNat_add, hAccDataOff, Nat.mod_eq_of_lt (by omega)]
          omega)
        exact hStep1.trans hStep2
      have hLam1 : sPost.readU64 (b.slotPtr 1 + ABI.accLamportsOffset) = (c.acctOrEmpty escrow.key).lamports :=
        (slot_u64_eq (sz := 0) (off := ABI.accLamportsOffset) (by
          have := hF1.fits
          omega) (by omega)
          (fun x h1 h2 => hEscHdr x h1 (by omega))).trans hF1.lamports
      have hLen1 : sPost.readU64 (b.slotPtr 1 + ABI.accDataLenOffset) = VoteEscrow.size := by
        have hEq := slot_u64_eq (sz := 0) (off := ABI.accDataLenOffset) (by
          have := hF1.fits
          omega) (by omega)
          (fun x h1 h2 => hEscHdr x h1 (by omega))
        rw [hEq, hF1.dataLen]
        change UInt64.ofNat (c.acctOrEmpty escrow.key).data.size = VoteEscrow.size
        rw [F.escSz]
        rfl
      have hOwn1 : readPubkey sPost (AccountView.ownerPtr (b.slotPtr 1)) = pid :=
        (slot_pubkey_eq (sz := 0) (off := ABI.accOwnerOffset) (by
          have := hF1.fits
          omega) (by omega)
          (fun x h1 h2 => hEscHdr x h1 (by omega))).trans (hF1.owner.trans F.escOwn)
      have hC1 : WritableSlotCommit c ms sg sPost 1 (by simp [ms]) := by
        refine commit_writable_slot (by simp [ms]) (hIsDup 1 (by simp [ms])) F.escWr ?_
        change sPost.readU64 (b.slotPtr 1 + ABI.accLamportsOffset) ≠ 0
        rw [hLam1]
        exact hEscLam
      have hSv1 := hF1.spanValid (w := 88) (Nat.le_of_eq F.escSz.symm)
      have hL1Nat : (sPost.readU64 (accPtr ACC_MEM_LO (txAccSpecs c ms sg) 1 + ABI.accDataLenOffset)).toNat = 88 := by
        change (sPost.readU64 (b.slotPtr 1 + ABI.accDataLenOffset)).toNat = 88
        rw [hLen1]
        rfl
      have hNW1 : (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c ms sg) 1)).toNat +
          (sPost.readU64 (accPtr ACC_MEM_LO (txAccSpecs c ms sg) 1 + ABI.accDataLenOffset)).toNat < 2 ^ 64 := by
        rw [hL1Nat]
        exact hSv1.2
      have hEscPostFits : (b.slotPtr 1).toNat + 88 + 88 < 2 ^ 64 := by
        have := hF1.fits
        omega
      refine ⟨_, hC1.lookup, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · have hO := hC1.owner
        rw [hC1.acct] at hO
        exact hO.trans hOwn1
      · have hSz := hC1.size
        rw [hC1.acct] at hSz
        exact hSz.trans hL1Nat
      · have hR := hC1.readU32 0 (by omega) hNW1
        rw [hC1.acct] at hR
        change byteArrayReadU32 _ 0 = GOV_ESCROW_MAGIC
        rw [hR]
        have hEq : sPost.readU32 (AccountView.dataPtr (b.slotPtr 1) + 0) =
            mid.readU32 (AccountView.dataPtr (b.slotPtr 1) + 0) := by
          simp only [UInt64.add_zero]
          exact slot_u32_eq (sz := 88) (off := ABI.accDataOffset) hEscPostFits (by omega) hEscPost
        exact hEq.trans F.midMagic
      · have hR := hC1.readPubkey 8 (by omega) hNW1
        rw [hC1.acct] at hR
        change byteArrayReadPubkey _ 8 = realm.key
        rw [hR]
        have hA : AccountView.dataPtr (b.slotPtr 1) + 8 = b.slotPtr 1 + 96 := by
          unfold AccountView.dataPtr ABI.accDataOffset
          rw [UInt64.add_assoc]
          rfl
        have hEq : readPubkey sPost (AccountView.dataPtr (b.slotPtr 1) + 8) =
            readPubkey mid (AccountView.dataPtr (b.slotPtr 1) + 8) := by
          rw [hA]
          exact slot_pubkey_eq (sz := 88) (off := 96) hEscPostFits (by decide) hEscPost
        exact hEq.trans F.midRealm
      · have hR := hC1.readPubkey 40 (by omega) hNW1
        rw [hC1.acct] at hR
        change byteArrayReadPubkey _ 40 = voter.key
        rw [hR]
        have hA : AccountView.dataPtr (b.slotPtr 1) + 40 = b.slotPtr 1 + 128 := by
          unfold AccountView.dataPtr ABI.accDataOffset
          rw [UInt64.add_assoc]
          rfl
        have hEq : readPubkey sPost (AccountView.dataPtr (b.slotPtr 1) + 40) =
            readPubkey mid (AccountView.dataPtr (b.slotPtr 1) + 40) := by
          rw [hA]
          exact slot_pubkey_eq (sz := 88) (off := 128) hEscPostFits (by decide) hEscPost
        exact hEq.trans F.midOwner
      · have hR := hC1.readU64 80 (by omega) (by
          have := hSv1.2
          have : (88 : UInt64).toNat = 88 := rfl
          change (AccountView.dataPtr (b.slotPtr 1)).toNat + 80 + 8 ≤ 2 ^ 64
          omega)
        rw [hC1.acct] at hR
        change byteArrayReadU64 _ 80 = _
        rw [hR]
        have hA : AccountView.dataPtr (b.slotPtr 1) + 80 = b.slotPtr 1 + 168 := by
          unfold AccountView.dataPtr ABI.accDataOffset
          rw [UInt64.add_assoc]
          rfl
        have hEq : sPost.readU64 (AccountView.dataPtr (b.slotPtr 1) + 80) =
            mid.readU64 (AccountView.dataPtr (b.slotPtr 1) + 80) := by
          rw [hA]
          exact slot_u64_eq (sz := 88) (off := 168) hEscPostFits (by decide) hEscPost
        exact hEq.trans F.midUnlock
      · have hR := hC1.readU64 72 (by omega) (by
          have := hSv1.2
          have : (88 : UInt64).toNat = 88 := rfl
          change (AccountView.dataPtr (b.slotPtr 1)).toNat + 72 + 8 ≤ 2 ^ 64
          omega)
        rw [hC1.acct] at hR
        change (byteArrayReadU64 _ 72).toNat = _
        rw [hR]
        have hA : AccountView.dataPtr (b.slotPtr 1) + 72 = b.slotPtr 1 + 160 := by
          unfold AccountView.dataPtr ABI.accDataOffset
          rw [UInt64.add_assoc]
          rfl
        have hEq : sPost.readU64 (AccountView.dataPtr (b.slotPtr 1) + 72) =
            mid.readU64 (AccountView.dataPtr (b.slotPtr 1) + 72) := by
          rw [hA]
          exact slot_u64_eq (sz := 88) (off := 160) hEscPostFits (by decide) hEscPost
        change (sPost.readU64 (AccountView.dataPtr (b.slotPtr 1) + 72)).toNat = _
        rw [hEq]
        exact F.midAmt
    · -- Any surviving voterTok has exact debited splAmount
      intro vt' hAt
      rw [hCommit] at hAt
      have hWr3 : metaIsWritable ms voterTok.key = true :=
        (SplTokenSpecs.accCallerWritable_iff_metaIsWritable c ms sg ix pid hB.1 F.callerPriv
          (by simp [ms] : 3 < ms.length) (hIsDup 3 (by simp [ms]))).mp hSrcWr
      have hLam3Nz : sPost.readU64 (b.slotPtr 3 + ABI.accLamportsOffset) ≠ 0 := by
        intro hZ
        have hNone := commitTx_slot_reaped c ms sg sPost hWr3 (by simp [ms] : 3 < ms.length)
          rfl (hIsDup 3 (by simp [ms])) hZ
        rw [hNone] at hAt
        cases hAt
      have hC3 : WritableSlotCommit c ms sg sPost 3 (by simp [ms]) :=
        commit_writable_slot (by simp [ms]) (hIsDup 3 (by simp [ms])) hWr3 hLam3Nz
      have hEqVt : vt' = (commitTx c ms sg sPost).acctOrEmpty voterTok.key := by
        rw [Chain.acctOrEmpty, hAt]
      rw [hEqVt]
      have hL3 : (sPost.readU64 (accPtr ACC_MEM_LO (txAccSpecs c ms sg) 3 + ABI.accDataLenOffset)).toNat = 165 := by
        change (sPost.readU64 (b.slotPtr 3 + ABI.accDataLenOffset)).toNat = 165
        rw [hSrcLenPost]
        rfl
      have hNW3 : (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c ms sg) 3)).toNat + 64 + 8 ≤ 2 ^ 64 := by
        have := (hF3.spanValid (w := 165) (Nat.le_of_eq hSrcSz.symm)).2
        have : (165 : UInt64).toNat = 165 := rfl
        change (AccountView.dataPtr (b.slotPtr 3)).toNat + 64 + 8 ≤ 2 ^ 64
        omega
      have hR3 := hC3.readU64 64 (by omega) hNW3
      change byteArrayReadU64 ((commitTx c ms sg sPost).acctOrEmpty (ms[3]'(by simp [ms])).key).data 64 = _
      rw [hR3]
      change splBalance sPost (b.slotPtr 3) = _
      rw [hSrcAmt, hSrcBalMid]
    · -- Non-native live voterTok is guaranteed to survive with exact debited splAmount
      intro hNonNat hVtLam
      rw [hCommit]
      have hWr3 : metaIsWritable ms voterTok.key = true :=
        (SplTokenSpecs.accCallerWritable_iff_metaIsWritable c ms sg ix pid hB.1 F.callerPriv
          (by simp [ms] : 3 < ms.length) (hIsDup 3 (by simp [ms]))).mp hSrcWr
      have hNatMid : mid.readU32 (AccountView.dataPtr (b.slotPtr 3) + 109) = 0 := by
        have hA : AccountView.dataPtr (b.slotPtr 3) + 109 = b.slotPtr 3 + 197 := by
          unfold AccountView.dataPtr ABI.accDataOffset
          rw [UInt64.add_assoc]
          rfl
        have hEq : mid.readU32 (AccountView.dataPtr (b.slotPtr 3) + 109) =
            b.sPre.readU32 (AccountView.dataPtr (b.slotPtr 3) + 109) := by
          rw [hA]
          exact slot_u32_eq (off := 197) (by
            have := hF3.fits
            omega) (by
            have : (197 : UInt64).toNat = 197 := rfl
            change (197 : UInt64).toNat + 4 ≤ 88 + (c.acctOrEmpty voterTok.key).data.size
            omega) (hMidSlot 3 (by simp [ms]) (by decide))
        exact hEq.trans ((hF3.readU32 109 (by
          change 113 ≤ (c.acctOrEmpty voterTok.key).data.size
          omega)).trans hNonNat)
      have hLam3Mid : mid.readU64 (b.slotPtr 3 + ABI.accLamportsOffset) =
          (c.acctOrEmpty voterTok.key).lamports :=
        (slot_u64_eq (off := ABI.accLamportsOffset) (by
          have := hF3.fits
          omega) (by omega)
          (hMidSlot 3 (by simp [ms]) (by decide))).trans hF3.lamports
      have hLam3Post : sPost.readU64 (b.slotPtr 3 + ABI.accLamportsOffset) ≠ 0 := by
        unfold SplTransferLamports TransferLamports at hLamSpec
        rw [hNatMid] at hLamSpec
        simp only [↓reduceIte, Nat.add_zero] at hLamSpec
        intro hZ
        have h0 : (sPost.readU64 (b.slotPtr 3 + ABI.accLamportsOffset)).toNat = 0 :=
          congrArg UInt64.toNat hZ
        have hM : (mid.readU64 (b.slotPtr 3 + ABI.accLamportsOffset)).toNat =
            (c.acctOrEmpty voterTok.key).lamports.toNat := congrArg UInt64.toNat hLam3Mid
        have hNat : (c.acctOrEmpty voterTok.key).lamports.toNat = 0 := by omega
        exact hVtLam (UInt64.eq_of_toBitVec_eq (BitVec.eq_of_toNat_eq hNat))
      have hC3 : WritableSlotCommit c ms sg sPost 3 (by simp [ms]) :=
        commit_writable_slot (by simp [ms]) (hIsDup 3 (by simp [ms])) hWr3 hLam3Post
      have hL3 : (sPost.readU64 (accPtr ACC_MEM_LO (txAccSpecs c ms sg) 3 + ABI.accDataLenOffset)).toNat = 165 := by
        change (sPost.readU64 (b.slotPtr 3 + ABI.accDataLenOffset)).toNat = 165
        rw [hSrcLenPost]
        rfl
      have hNW3 : (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c ms sg) 3)).toNat + 64 + 8 ≤ 2 ^ 64 := by
        have := (hF3.spanValid (w := 165) (Nat.le_of_eq hSrcSz.symm)).2
        have : (165 : UInt64).toNat = 165 := rfl
        change (AccountView.dataPtr (b.slotPtr 3)).toNat + 64 + 8 ≤ 2 ^ 64
        omega
      have hR3 := hC3.readU64 64 (by omega) hNW3
      change byteArrayReadU64 ((commitTx c ms sg sPost).acctOrEmpty (ms[3]'(by simp [ms])).key).data 64 = _
      rw [hR3]
      change splBalance sPost (b.slotPtr 3) = _
      rw [hSrcAmt, hSrcBalMid]
    · -- Vault SPL credit (unconditional for any live vault!)
      intro hVLam
      rw [hCommit]
      have hWr5 : metaIsWritable ms vault.key = true :=
        (SplTokenSpecs.accCallerWritable_iff_metaIsWritable c ms sg ix pid hB.1 F.callerPriv
          (by simp [ms] : 5 < ms.length) (hIsDup 5 (by simp [ms]))).mp hDstWr
      have hLam5Mid : mid.readU64 (b.slotPtr 5 + ABI.accLamportsOffset) =
          (c.acctOrEmpty vault.key).lamports :=
        (slot_u64_eq (off := ABI.accLamportsOffset) (by
          have := hF5.fits
          omega) (by omega)
          (hMidSlot 5 (by simp [ms]) (by decide))).trans hF5.lamports
      have hLam5Post : sPost.readU64 (b.slotPtr 5 + ABI.accLamportsOffset) ≠ 0 := by
        unfold SplTransferLamports TransferLamports at hLamSpec
        intro hZ
        have h0 : (sPost.readU64 (b.slotPtr 5 + ABI.accLamportsOffset)).toNat = 0 :=
          congrArg UInt64.toNat hZ
        have hM : (mid.readU64 (b.slotPtr 5 + ABI.accLamportsOffset)).toNat =
            (c.acctOrEmpty vault.key).lamports.toNat := congrArg UInt64.toNat hLam5Mid
        have hNat : (c.acctOrEmpty vault.key).lamports.toNat = 0 := by omega
        exact hVLam (UInt64.eq_of_toBitVec_eq (BitVec.eq_of_toNat_eq hNat))
      have hC5 : WritableSlotCommit c ms sg sPost 5 (by simp [ms]) :=
        commit_writable_slot (by simp [ms]) (hIsDup 5 (by simp [ms])) hWr5 hLam5Post
      have hL5 : (sPost.readU64 (accPtr ACC_MEM_LO (txAccSpecs c ms sg) 5 + ABI.accDataLenOffset)).toNat = 165 := by
        change (sPost.readU64 (b.slotPtr 5 + ABI.accDataLenOffset)).toNat = 165
        rw [hDstLenPost]
        rfl
      have hNW5 : (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c ms sg) 5)).toNat + 64 + 8 ≤ 2 ^ 64 := by
        have := (hF5.spanValid (w := 165) (Nat.le_of_eq F.vaultSz.symm)).2
        have : (165 : UInt64).toNat = 165 := rfl
        change (AccountView.dataPtr (b.slotPtr 5)).toNat + 64 + 8 ≤ 2 ^ 64
        omega
      have hR5 := hC5.readU64 64 (by omega) hNW5
      change byteArrayReadU64 ((commitTx c ms sg sPost).acctOrEmpty (ms[5]'(by simp [ms])).key).data 64 = _
      rw [hR5]
      change splBalance sPost (b.slotPtr 5) = _
      rw [hDstAmt, hDstBalMid]
    · -- All other live accounts unchanged
      intro k a hNeE hNeVT hNeV hOld hLam
      rw [hCommit]
      refine (commit_slot_kept (progId := pid) (hCpi := defaultCpiHandler) (linked := [])
        hB.1 hOld (fun _ => hLam) ?_).1
      intro j hj hk _ x y hy
      have hj1 : j ≠ 1 := by
        intro hEq
        subst hEq
        exact hNeE hk.symm
      have hj3 : j ≠ 3 := by
        intro hEq
        subst hEq
        exact hNeVT hk.symm
      have hj5 : j ≠ 5 := by
        intro hEq
        subst hEq
        exact hNeV hk.symm
      have hFj := slotFacts b hj (hNd ⟨j, hj⟩)
      have hEqA : (b.acct ⟨j, hj⟩).data.size = a.data.size := by
        change (c.acctOrEmpty (ms[j]'hj).key).data.size = a.data.size
        rw [hk, Chain.acctOrEmpty, hOld]
      have hP : (x + 40).toNat = (b.slotPtr j).toNat + 40 := by
        change (b.slotPtr j + 40).toNat = _
        have := hFj.fits
        have : (40 : UInt64).toNat = 40 := rfl
        rw [UInt64.toNat_add, Nat.mod_eq_of_lt (by omega)]
        omega
      unfold inSpanNat at hy
      rw [hP] at hy
      exact (hPostOut35 j hj hj3 hj5 y (by omega) (by omega)).trans
        (hMidSlot j hj hj1 y (by omega) (by omega))

#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Governance.Proofs."

end Percolator.Governance.Proofs
