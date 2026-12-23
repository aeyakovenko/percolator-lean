/-
  Percolator.Verify.Promise6ProgGovIncExtra — Compiled CPI-free footprints & direct `CoreRely`
  discharge for `GovernanceModule` Op 5 (`FinalizeProposal`), `GovernanceModule` Op 10
  (`VetoProposal`), and `IncentivesModule` Op 8 (`VetoPendingActivation`)
  (ZERO `CoreRely` premise, #220 Stage 2 / #176 M10).
-/
import Percolator.Verify.Promise6ProgGovIncSteps
import Percolator.Governance.Proofs.Decide
import Percolator.Governance.Proofs.Helpers
import Percolator.Incentives.Proofs.IncentivesDslEq

set_option autoImplicit false
namespace Percolator.Verify.Promise6ProgGovIncExtra

open LeanSVM LeanSVM.Verify LeanSVM.Verify.SymExec LeanSVM.Verify.MathSpecs LeanSVM.Input
open LeanSVM.Verify.TxCpiFrameAuto LeanSVM.Verify.ExitViewAuto
open LeanSVM.Verify.Query LeanSVM.Verify.VerifiedHandler
open LeanSVM.Verify.DslEvent LeanSVM.Verify.DslMultiWrite LeanSVM.Verify.DslBranch
open Percolator.Verify.TypedChainComposition Percolator.Verify.PromiseCompanionFootprints
open Percolator.Verify.Promise6ProgRg Percolator.Verify.Promise6ProgCompanionKit
open Percolator.Verify.Promise6ProgGovIncSteps
open Percolator.GovernanceModule Percolator.IncentivesModule

private theorem pure_isWritable {acc : AccountView} : PureM (AccountView.isWritable acc) :=
  PureM.bind (fun _ _ _ h => PureM.rawLoadU8 _ _ _ _ h) fun b => PureM.pure (b != 0)

/-! ## 1. `GovernanceModule` Op 5 (`FinalizeProposal`) & Op 10 (`VetoProposal`) -/

/-- Op 5 is a declared handler without a call. -/
theorem gov_op5_coreRely {w : TypedWorld} {pid : Pubkey} {c : Chain} {ms : List TxAccMeta}
    {sg : List Pubkey} {ix : ByteArray} {hCpi : VerifyCpiHandler}
    (hNe : pid ≠ w.progId) (hSys : pid ≠ Pubkey.zero) (hSpl : pid ≠ splTokenProgId)
    (hB : AgaveTxBounds c ms sg ix) (live : ExistingFunded c ms) :
    CoreRely w c (executeChainTxnWithCpi c pid Percolator.GovernanceModule.handleFinalizeProposal ms sg ix hCpi) :=
  Percolator.Governance.Proofs.Decide.finalize_eq ▸ HandlerExternal.coreRely_of_exactly hB
    (HandlerExternal.coreRely_of_handler Percolator.GovernanceModule.finalizeHandler
      (Percolator.Governance.Proofs.Decide.finalize_safe _) (Percolator.Governance.Proofs.Decide.finalize_bounded _)
      (fun _ _ _ => rfl) hNe hSys hSpl hB live)

/-- Op 10 is a declared handler without a call. -/
theorem gov_op10_coreRely {w : TypedWorld} {pid : Pubkey} {c : Chain} {ms : List TxAccMeta}
    {sg : List Pubkey} {ix : ByteArray} {hCpi : VerifyCpiHandler}
    (hNe : pid ≠ w.progId) (hSys : pid ≠ Pubkey.zero) (hSpl : pid ≠ splTokenProgId)
    (hB : AgaveTxBounds c ms sg ix) (live : ExistingFunded c ms) :
    CoreRely w c (executeChainTxnWithCpi c pid Percolator.GovernanceModule.handleVetoProposal ms sg ix hCpi) :=
  Percolator.Governance.Proofs.Decide.veto_eq ▸ HandlerExternal.coreRely_of_exactly hB
    (HandlerExternal.coreRely_of_handler Percolator.GovernanceModule.vetoHandler
      (Percolator.Governance.Proofs.Decide.veto_safe _) (Percolator.Governance.Proofs.Decide.veto_bounded _)
      (fun _ _ _ => rfl) hNe hSys hSpl hB live)

/-! ## 2. `IncentivesModule` Op 8 (`handleVetoPendingActivation`) -/

private theorem mem_unchanged_above_sp {s t : SvmState} {p : Ptr}
    (hFr : SymFrame (fun _ => False) s t) (hGe : s.stackSp.toNat ≤ p.toNat) :
    t.mem p = s.mem p :=
  hFr.mem p fun h => h.elim (fun hlt => by omega) False.elim

private theorem readU64_unchanged_above_sp {s t : SvmState} {p : Ptr}
    (hFr : SymFrame (fun _ => False) s t)
    (hGe : ∀ i < 8, s.stackSp.toNat ≤ (p + UInt64.ofNat i).toNat) :
    t.readU64 p = s.readU64 p := by
  have h0 : t.mem p = s.mem p := by
    simpa only [show UInt64.ofNat 0 = 0 from rfl, u64_add_0] using
      mem_unchanged_above_sp hFr (hGe 0 (by decide))
  have h1 : t.mem (p + 1) = s.mem (p + 1) := mem_unchanged_above_sp hFr (hGe 1 (by decide))
  have h2 : t.mem (p + 2) = s.mem (p + 2) := mem_unchanged_above_sp hFr (hGe 2 (by decide))
  have h3 : t.mem (p + 3) = s.mem (p + 3) := mem_unchanged_above_sp hFr (hGe 3 (by decide))
  have h4 : t.mem (p + 4) = s.mem (p + 4) := mem_unchanged_above_sp hFr (hGe 4 (by decide))
  have h5 : t.mem (p + 4 + 1) = s.mem (p + 4 + 1) := by
    rw [u64_add_assoc]
    exact mem_unchanged_above_sp hFr (hGe 5 (by decide))
  have h6 : t.mem (p + 4 + 2) = s.mem (p + 4 + 2) := by
    rw [u64_add_assoc]
    exact mem_unchanged_above_sp hFr (hGe 6 (by decide))
  have h7 : t.mem (p + 4 + 3) = s.mem (p + 4 + 3) := by
    rw [u64_add_assoc]
    exact mem_unchanged_above_sp hFr (hGe 7 (by decide))
  unfold SvmState.readU64 SvmState.readU32
  rw [h0, h1, h2, h3, h4, h5, h6, h7]

private theorem readPubkey_unchanged_above_sp {s t : SvmState} {p : Ptr}
    (hFr : SymFrame (fun _ => False) s t)
    (hGe : ∀ i < 32, s.stackSp.toNat ≤ (p + UInt64.ofNat i).toNat) :
    readPubkey t p = readPubkey s p := by
  have h0 := readU64_unchanged_above_sp hFr (p := p) (fun i hi => hGe i (by omega))
  have h1 := readU64_unchanged_above_sp hFr (p := p + 8) (fun i hi => by
    have := hGe (8 + i) (by omega)
    simpa [u64_add_assoc] using this)
  have h2 := readU64_unchanged_above_sp hFr (p := p + 16) (fun i hi => by
    have := hGe (16 + i) (by omega)
    simpa [u64_add_assoc] using this)
  have h3 := readU64_unchanged_above_sp hFr (p := p + 24) (fun i hi => by
    have := hGe (24 + i) (by omega)
    simpa [u64_add_assoc] using this)
  unfold readPubkey
  rw [h0, h1, h2, h3]

private theorem footLam_of_ownFrame {s t : SvmState} {input : Ptr} {accs : List SerializedAccSpec}
    {ixLen : UInt64} (hv : ValidSerializedInput s input accs ixLen)
    (hSpHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (hFr : SymFrame (OwnData s input accs ixLen) s t) :
    SymFrame (OwnOrLam s input accs ixLen) s t ∧
    (∀ k (hk : k < accs.length), (accs[k]'hk).isDup = false →
      readPubkey s (AccountView.ownerPtr (accPtr input accs k)) ≠
        readPubkey s (afterAccsPtr input accs + 8 + ixLen) →
      (s.readU64 (accPtr input accs k + 72)).toNat ≤ (t.readU64 (accPtr input accs k + 72)).toNat) ∧
    ∀ k (hk : k < accs.length), (accs[k]'hk).isDup = false →
      readPubkey s (AccountView.ownerPtr (accPtr input accs k)) =
        readPubkey s (afterAccsPtr input accs + 8 + ixLen) →
      readPubkey t (AccountView.ownerPtr (accPtr input accs k)) =
        readPubkey s (afterAccsPtr input accs + 8 + ixLen) ∨
      t.readU64 (accPtr input accs k + ABI.accDataLenOffset) = 0 := by
  have header : ∀ k (hk : k < accs.length), (accs[k]'hk).isDup = false → ∀ x : UInt64,
      (accPtr input accs k).toNat ≤ x.toNat → x.toNat < (accPtr input accs k).toNat + 88 → t.mem x = s.mem x := by
    intro k hk nd x lo hi
    have hStr := slot_nonDup_stride hv hk nd
    have hStackLo : STACK_MEM_HI.toNat ≤ ACC_MEM_LO.toNat := by decide
    refine hFr.mem _ fun hBad => ?_
    rcases hBad with hLt | ⟨j, hj, ndj, _, hIn⟩
    · omega
    · have hStrJ := slot_nonDup_stride hv hj ndj
      have hDp : (AccountView.dataPtr (accPtr input accs j)).toNat = (accPtr input accs j).toNat + 88 :=
        dataPtr_toNat_of_lt (by omega)
      rw [hStrJ.2.2.2, UInt64.toNat_sub] at hIn
      have hXlt := x.toNat_lt
      by_cases hEq : j = k
      · subst hEq
        omega
      · rcases slot_nonDup_disj hv hj hk hEq ndj nd with hDisj | hDisj
        · omega
        · omega
  refine ⟨hFr.weaken fun _ hx => Or.inl hx, fun k hk nd _ => ?_, fun k hk nd own => .inl (Eq.trans ?_ own)⟩
  · have hStr := slot_nonDup_stride hv hk nd
    have h72n : (72 : UInt64).toNat = 72 := rfl
    have h8 : (8 : UInt64).toNat = 8 := rfl
    have h72 := u64_add_toNat_noWrap (a := accPtr input accs k) (b := 72) (by omega)
    rw [readU64_eq_of_memEqRange (s1 := t) (s2 := s) (by omega) fun x hx => header k hk nd x (by
      unfold inSpan at hx
      omega) (by
      unfold inSpan at hx
      omega)]
    exact Nat.le_refl _
  · have hStr := slot_nonDup_stride hv hk nd
    have h32 : (32 : UInt64).toNat = 32 := rfl
    have h40 := ownerPtr_toNat_of_lt (a := accPtr input accs k) (by omega)
    exact readPubkey_eq_of_memEqRange (by omega) fun x hx => header k hk nd x (by
      unfold inSpan at hx
      omega) (by
      unfold inSpan at hx
      omega)

theorem inc_op8_footLam : HandlerFootLam 200 Percolator.IncentivesModule.handleVetoPendingActivation := by
  intro input accs ixLen s t hv hr hSpHi h
  refine footLam_of_ownFrame hv hSpHi ?_
  simp only [Percolator.IncentivesModule.handleVetoPendingActivation_eq] at h
  obtain ⟨⟨n, cfg, ix, pid⟩, s1, hp, h1⟩ := (bind_ok_iff ..).mp h
  have hS1 := PureM.parseIxOnly _ _ _ _ hp
  rw [hS1] at h1 hp
  obtain ⟨_, s2, hReq, h2⟩ := (bind_ok_iff ..).mp h1
  obtain ⟨hReqB, hS2⟩ := (require_ok_iff ..).mp hReq
  rw [hS2] at h2
  have hGe3 : 3 ≤ n.toNat := by
    have : (3 : UInt64).toNat = 3 := rfl
    have := UInt64.le_iff_toNat_le.mp (by simpa only [ge_iff_le, decide_eq_true_eq] using hReqB)
    omega
  obtain ⟨origProp, s3, hNx1, h3⟩ := (bind_ok_iff ..).mp h2
  have hS3 := PureM.nextCursor _ _ _ _ hNx1
  rw [hS3] at h3 hNx1
  obtain ⟨target, s4, hNx2, h4⟩ := (bind_ok_iff ..).mp h3
  have hS4 := PureM.nextCursor _ _ _ _ hNx2
  rw [hS4] at h4 hNx2
  obtain ⟨_, s5, hRec0, h5⟩ := (bind_ok_iff ..).mp h4
  obtain ⟨hS5, hNd0, hOwn0, hSz0⟩ := checkRec_props hRec0
  rw [hS5] at h5
  obtain ⟨hlen, e0, ep, nd0⟩ := slot0_of_ge hv hp hGe3 hNd0
  subst e0 ep
  have e1 := slot_next_of 0 1 rfl hv (by omega) hNx1
  subst e1
  have e2 := slot_next_of 1 2 rfl hv (by omega) hNx2
  subst e2
  unfold Percolator.IncentivesModule.IncentiveConfig.get_epochLenSlots
    Percolator.IncentivesModule.IncentiveConfig.get_genesisSlot
    Percolator.IncentivesModule.IncentiveConfig.get_pendingMintActivateEpoch
    Percolator.IncentivesModule.IncentiveConfig.get_pendingMintPropId
    Percolator.IncentivesModule.IncentiveConfig.set_pendingMintBps
    Percolator.IncentivesModule.IncentiveConfig.set_pendingMintActivateEpoch
    Percolator.IncentivesModule.IncentiveConfig.set_pendingMintPropId
    Percolator.IncentivesModule.IncentiveConfig.get_weightReserve
    Percolator.IncentivesModule.IncentiveConfig.set_weightReserve
    Percolator.IncentivesModule.IncentiveConfig.get_targetCount
    Percolator.IncentivesModule.IncentiveConfig.set_targetCount
    Percolator.IncentivesModule.IncentiveTarget.require_cfg
    Percolator.IncentivesModule.IncentiveTarget.get_pendingActivateEpoch
    Percolator.IncentivesModule.IncentiveTarget.get_pendingPropId
    Percolator.IncentivesModule.IncentiveTarget.get_activeWeight
    Percolator.IncentivesModule.IncentiveTarget.get_pendingWeight
    Percolator.IncentivesModule.IncentiveTarget.set_magic
    Percolator.IncentivesModule.IncentiveTarget.set_pendingWeight
    Percolator.IncentivesModule.IncentiveTarget.set_pendingActivateEpoch
    Percolator.IncentivesModule.IncentiveTarget.set_pendingPropId
    Percolator.GovernanceModule.GovProposal.get_magic
    Percolator.GovernanceModule.GovProposal.get_passed
    Percolator.GovernanceModule.GovProposal.get_actionKind
    Percolator.GovernanceModule.GovProposal.get_proposalId at h5
  obtain ⟨_, s6a, hWr0, h6a⟩ := (bind_ok_iff ..).mp h5
  rw [pure_isWritable _ _ _ hWr0] at h6a
  obtain ⟨_, s6, hW0r, h6⟩ := (bind_ok_iff ..).mp h6a
  rw [PureM.require _ _ _ _ _ hW0r] at h6
  obtain ⟨_, s7, hNd1, h7⟩ := (bind_ok_iff ..).mp h6
  rw [PureM.requireNonDup _ _ _ _ _ hNd1] at h7
  obtain ⟨_, s8a, hO1a, h8a⟩ := (bind_ok_iff ..).mp h7
  rw [PureM.pubkeyEq _ _ _ _ _ hO1a] at h8a
  obtain ⟨_, s8, hO1b, h8⟩ := (bind_ok_iff ..).mp h8a
  rw [PureM.require _ _ _ _ _ hO1b] at h8
  obtain ⟨_, s9a, hL1a, h9a⟩ := (bind_ok_iff ..).mp h8
  rw [PureM.dataLen _ _ _ _ hL1a] at h9a
  obtain ⟨_, s9, hL1b, h9⟩ := (bind_ok_iff ..).mp h9a
  rw [PureM.require _ _ _ _ _ hL1b] at h9
  obtain ⟨_, s10a, hM1a, h10a⟩ := (bind_ok_iff ..).mp h9
  rw [PureM.loadU32 _ _ _ _ _ hM1a] at h10a
  obtain ⟨_, s10, hM1b, h10⟩ := (bind_ok_iff ..).mp h10a
  rw [PureM.require _ _ _ _ _ hM1b] at h10
  obtain ⟨_, s11a, hR1a, h11a⟩ := (bind_ok_iff ..).mp h10
  rw [PureM.pubkeyEq _ _ _ _ _ hR1a] at h11a
  obtain ⟨_, s11, hR1b, h11⟩ := (bind_ok_iff ..).mp h11a
  rw [PureM.require _ _ _ _ _ hR1b] at h11
  obtain ⟨_, s12a, hP1a, h12a⟩ := (bind_ok_iff ..).mp h11
  rw [PureM.loadU8 _ _ _ _ _ hP1a] at h12a
  obtain ⟨_, s12, hP1b, h12⟩ := (bind_ok_iff ..).mp h12a
  rw [PureM.require _ _ _ _ _ hP1b] at h12
  obtain ⟨ak, s13, hAk, h13⟩ := (bind_ok_iff ..).mp h12
  rw [PureM.loadU8 _ _ _ _ _ hAk] at h13
  obtain ⟨pid0, s14, hPid0, h14⟩ := (bind_ok_iff ..).mp h13
  rw [PureM.loadU64 _ _ _ _ _ hPid0] at h14
  obtain ⟨el, s15, hEl, h15⟩ := (bind_ok_iff ..).mp h14
  rw [PureM.loadU64 _ _ _ _ _ hEl] at h15
  obtain ⟨gen, s16, hGen, h16⟩ := (bind_ok_iff ..).mp h15
  rw [PureM.loadU64 _ _ _ _ _ hGen] at h16
  obtain ⟨nowS, sPre, hClk, h17⟩ := (bind_ok_iff ..).mp h16
  have hClkF := govClock_act (W := fun _ => False) s nowS sPre (by omega) hClk
  have hFrPre : SymFrame (fun _ => False) s sPre := hClkF.toSymFrame
  have hSpPre : 160 ≤ sPre.stackSp.toNat := by
    have := hClkF.stack.1
    omega
  obtain ⟨_, s18, hEp, hTail⟩ := (bind_ok_iff ..).mp h17
  rw [PureM.require _ _ _ _ _ hEp] at hTail
  by_cases hAk2 : (ak == 2) = true
  · simp only [hAk2, ↓reduceIte] at hTail
    have hFr2 : SymFrame (Rec (AccountView.dataPtr (accPtr input accs 0)) IncentiveConfig.size.toNat) sPre t := by
      refine ((?_ : ActFrame _ 0 _) sPre () t (Nat.zero_le _) hTail).toSymFrame
      exact ActFrame.bind (k₁ := 0) (k₂ := 0) (ActFrame.of_pureM fun _ _ _ h => PureM.loadU64 _ _ _ _ _ h) fun _ =>
        ActFrame.bind (k₁ := 0) (k₂ := 0) (ActFrame.of_pureM fun _ _ _ h => PureM.loadU64 _ _ _ _ _ h) fun _ =>
        ActFrame.bind (k₁ := 0) (k₂ := 0) (ActFrame.of_pureM fun _ _ _ h => PureM.require _ _ _ _ _ h) fun _ =>
        ActFrame.bind (k₁ := 0) (k₂ := 0) (ActFrame.of_pureM fun _ _ _ h => PureM.require _ _ _ _ _ h) fun _ =>
        ActFrame.bind (k₁ := 0) (k₂ := 0)
          (ActFrame.storeU64 _ IncentiveConfig.pendingMintBpsOff 0 fun _ hx => off_rec (by decide) hx) fun _ =>
        ActFrame.bind (k₁ := 0) (k₂ := 0)
          (ActFrame.storeU64 _ IncentiveConfig.pendingMintActivateEpochOff 0 fun _ hx =>
            off_rec (by decide) hx) fun _ =>
        ActFrame.storeU64 _ IncentiveConfig.pendingMintPropIdOff 0 fun _ hx => off_rec (by decide) hx
    exact (hFrPre.trans hFr2).weaken fun _ hx => hx.elim False.elim fun h =>
      ⟨0, by omega, nd0 (by omega), hOwn0, hSz0.symm ▸ Rec.iff_sub.mp h⟩
  · simp only [Bool.eq_false_iff.mpr hAk2, Bool.false_eq_true, ↓reduceIte] at hTail
    by_cases hAk01 : (ak == 0 || ak == 1) = true
    · simp only [hAk01, ↓reduceIte] at hTail
      obtain ⟨_, sT1, hRec2, hT1⟩ := (bind_ok_iff ..).mp hTail
      obtain ⟨hST1, hNd2, hOwn2Pre, hSz2Pre⟩ := checkRec_props hRec2
      rw [hST1] at hT1
      have hSpLo : s.stackSp.toNat ≤ ACC_MEM_LO.toNat := by
        have : STACK_MEM_HI.toNat ≤ ACC_MEM_LO.toNat := by decide
        omega
      have hAcc2Ge : ACC_MEM_LO.toNat ≤ (accPtr input accs 2).toNat := by
        rw [hv.accPtr_toNat (by omega)]
        have := hv.aboveAccLo
        omega
      have hM2 : sPre.mem (accPtr input accs 2) = s.mem (accPtr input accs 2) :=
        mem_unchanged_above_sp hFrPre (by omega)
      have nd2 : (accs[2]'(by omega)).isDup = false :=
        nonDup_of_marker_on_validInput hv (by omega) (hM2 ▸ hNd2)
      have hStr2 := slot_nonDup_stride hv (by omega) nd2
      have hNext2 : (accPtr input accs 3).toNat < 2 ^ 64 := (accPtr input accs 3).toNat_lt
      have hAcc2NoWr : (accPtr input accs 2).toNat + 88 < 2 ^ 64 := by omega
      have hOwn2 : readPubkey s (AccountView.ownerPtr (accPtr input accs 2)) =
          readPubkey s (afterAccsPtr input accs + 8 + ixLen) := by
        have hEqO : readPubkey sPre (AccountView.ownerPtr (accPtr input accs 2)) =
            readPubkey s (AccountView.ownerPtr (accPtr input accs 2)) :=
          readPubkey_unchanged_above_sp hFrPre (fun i hi => by
            unfold AccountView.ownerPtr
            have h40 : (accPtr input accs 2 + ABI.accOwnerOffset).toNat = (accPtr input accs 2).toNat + 40 := by
              rw [u64_add_toNat_noWrap (by
                have : ABI.accOwnerOffset.toNat = 40 := rfl
                omega)]
              rfl
            rw [u64_add_ofNat_toNat_noWrap (by omega), h40]
            omega)
        have hEqP : readPubkey sPre (afterAccsPtr input accs + 8 + ixLen) =
            readPubkey s (afterAccsPtr input accs + 8 + ixLen) :=
          readPubkey_unchanged_above_sp hFrPre (fun i hi => by
            have hAft : (afterAccsPtr input accs).toNat = input.toNat + 8 + totalAccsBytes accs :=
              hv.accPtr_toNat (k := accs.length) (Nat.le_refl _)
            have hNo := hv.noWrap
            have hLo := hv.aboveAccLo
            have hA8 : (afterAccsPtr input accs + 8).toNat = (afterAccsPtr input accs).toNat + 8 := by
              rw [u64_add_toNat_noWrap (by
                have : (8 : UInt64).toNat = 8 := rfl
                omega)]
              rfl
            have hPI : (afterAccsPtr input accs + 8 + ixLen).toNat =
                (afterAccsPtr input accs).toNat + 8 + ixLen.toNat := by
              rw [u64_add_toNat_noWrap (by omega), hA8]
            rw [u64_add_ofNat_toNat_noWrap (by omega), hPI]
            omega)
        exact hEqO.symm.trans (hOwn2Pre.trans hEqP)
      have hSz2 : s.readU64 (accPtr input accs 2 + ABI.accDataLenOffset) = IncentiveTarget.size := by
        have hEqS : sPre.readU64 (accPtr input accs 2 + ABI.accDataLenOffset) =
            s.readU64 (accPtr input accs 2 + ABI.accDataLenOffset) :=
          readU64_unchanged_above_sp hFrPre (fun i hi => by
            have h80 : (accPtr input accs 2 + ABI.accDataLenOffset).toNat = (accPtr input accs 2).toNat + 80 := by
              rw [u64_add_toNat_noWrap (by
                have : ABI.accDataLenOffset.toNat = 80 := rfl
                omega)]
              rfl
            rw [u64_add_ofNat_toNat_noWrap (by omega), h80]
            omega)
        exact hEqS.symm.trans hSz2Pre
      unfold requireKeyEq at hT1
      have hSubPure : ∀ (a b e : UInt64), PureM (checkedSub64 a b e) := fun a b e =>
        PureM.bind (fun _ _ _ h => PureM.require _ _ _ _ _ h) fun _ => PureM.pure (a - b)
      have hAddPure : ∀ (a b : UInt64), PureM (checkedAdd64 a b) := fun a b =>
        PureM.bind (fun _ _ _ h => PureM.require _ _ _ _ _ h) fun _ => PureM.pure (a + b)
      let W2 : Ptr → Prop := fun x =>
        Rec (AccountView.dataPtr (accPtr input accs 0)) IncentiveConfig.size.toNat x ∨
        Rec (AccountView.dataPtr (accPtr input accs 2)) IncentiveTarget.size.toNat x
      have pB : ∀ {α : Type} {k : Nat} {m : SolanaM α} {f : α → SolanaM Unit},
          PureM m → (∀ a, ActFrame W2 k (f a)) → ActFrame W2 k (m >>= f) := fun hm hf =>
        (ActFrame.bind (k₁ := 0) (k₂ := _) (ActFrame.of_pureM hm) hf).start (by omega)
      have s64_0 : ∀ (o v : UInt64), o.toNat + 8 ≤ IncentiveConfig.size.toNat →
          ActFrame W2 0 (storeU64 (AccountView.dataPtr (accPtr input accs 0)) o v) := fun o v ho =>
        ActFrame.storeU64 _ o v fun _ hx => Or.inl (off_rec ho hx)
      have s64_2 : ∀ (o v : UInt64), o.toNat + 8 ≤ IncentiveTarget.size.toNat →
          ActFrame W2 0 (storeU64 (AccountView.dataPtr (accPtr input accs 2)) o v) := fun o v ho =>
        ActFrame.storeU64 _ o v fun _ hx => Or.inr (off_rec ho hx)
      have s32_2 : ∀ (o : UInt64) (v : UInt32), o.toNat + 4 ≤ IncentiveTarget.size.toNat →
          ActFrame W2 0 (storeU32 (AccountView.dataPtr (accPtr input accs 2)) o v) := fun o v ho =>
        ActFrame.storeU32 _ o v fun _ hx => Or.inr (off_rec ho hx)
      have hFr2 : SymFrame W2 sPre t := by
        have hL : ∀ p o, PureM (loadU64 p o) := fun _ _ _ _ _ h => PureM.loadU64 _ _ _ _ _ h
        have hR : ∀ b e, PureM (SolanaM.require b e) := fun _ _ _ _ _ h => PureM.require _ _ _ _ _ h
        have hP : ∀ a b, PureM (pubkeyEq a b) := fun _ _ _ _ _ h => PureM.pubkeyEq _ _ _ _ _ h
        by_cases hAk0 : (ak == 0) = true
        · simp only [hAk0, ↓reduceIte] at hT1
          refine ((?_ : ActFrame W2 104 _) sPre () t (by omega) hT1).toSymFrame
          exact pB pure_isWritable fun _ => pB (hR _ _) fun _ =>
            pB (PureM.bind (hP _ _) fun _ => hR _ _) fun _ =>
            ActFrame.bind (k₁ := 104) (k₂ := 0) checkPdaKey_act fun _ =>
            pB (hL _ _) fun _ => pB (hL _ _) fun _ => pB (hR _ _) fun _ => pB (hR _ _) fun _ =>
            pB (hL _ _) fun _ => pB (hL _ _) fun _ => pB (hL _ _) fun _ => pB (hL _ _) fun _ =>
            pB (hL _ _) fun _ => pB (hR _ _) fun _ => pB (hSubPure _ _ _) fun _ =>
            ActFrame.bind (k₁ := 0) (k₂ := 0) (s32_2 IncentiveTarget.magicOff 0 (by decide)) fun _ =>
            ActFrame.bind (k₁ := 0) (k₂ := 0) (s64_2 IncentiveTarget.pendingWeightOff 0 (by decide)) fun _ =>
            ActFrame.bind (k₁ := 0) (k₂ := 0) (s64_2 IncentiveTarget.pendingActivateEpochOff 0 (by decide)) fun _ =>
            ActFrame.bind (k₁ := 0) (k₂ := 0) (s64_2 IncentiveTarget.pendingPropIdOff 0 (by decide)) fun _ =>
            ActFrame.bind (k₁ := 0) (k₂ := 0) (s64_0 IncentiveConfig.targetCountOff _ (by decide)) fun _ =>
            pB (hSubPure _ _ _) fun _ => pB (hAddPure _ _) fun _ =>
            s64_0 IncentiveConfig.weightReserveOff _ (by decide)
        · simp only [Bool.eq_false_iff.mpr hAk0, Bool.false_eq_true, ↓reduceIte] at hT1
          refine ((?_ : ActFrame W2 0 _) sPre () t (Nat.zero_le _) hT1).toSymFrame
          exact pB pure_isWritable fun _ => pB (hR _ _) fun _ =>
            pB (PureM.bind (hP _ _) fun _ => hR _ _) fun _ =>
            pB (hP _ _) fun _ => pB (hR _ _) fun _ =>
            pB (hL _ _) fun _ => pB (hL _ _) fun _ => pB (hR _ _) fun _ => pB (hR _ _) fun _ =>
            pB (hL _ _) fun _ => pB (hL _ _) fun _ => pB (hL _ _) fun _ =>
            ActFrame.bind (k₁ := 0) (k₂ := 0) (s64_2 IncentiveTarget.pendingWeightOff 0 (by decide)) fun _ =>
            ActFrame.bind (k₁ := 0) (k₂ := 0) (s64_2 IncentiveTarget.pendingActivateEpochOff 0 (by decide)) fun _ =>
            ActFrame.bind (k₁ := 0) (k₂ := 0) (s64_2 IncentiveTarget.pendingPropIdOff 0 (by decide)) fun _ =>
            pB (hSubPure _ _ _) fun _ => pB (hAddPure _ _) fun _ =>
            s64_0 IncentiveConfig.weightReserveOff _ (by decide)
      exact (hFrPre.trans hFr2).weaken fun _ hx => hx.elim False.elim fun h => h.elim
        (fun h0 => ⟨0, by omega, nd0 (by omega), hOwn0, hSz0.symm ▸ Rec.iff_sub.mp h0⟩)
        (fun h2 => ⟨2, by omega, nd2, hOwn2, hSz2.symm ▸ Rec.iff_sub.mp h2⟩)
    · simp only [Bool.eq_false_iff.mpr hAk01, Bool.false_eq_true, ↓reduceIte, SolanaM.fail] at hTail
      cases hTail

theorem inc_op8_coreRely {w : TypedWorld} {pid : Pubkey} {c : Chain} {ms : List TxAccMeta}
    {sg : List Pubkey} {ix : ByteArray} {hCpi : VerifyCpiHandler}
    (hNe : pid ≠ w.progId) (hSpl : pid ≠ splTokenProgId)
    (hB : AgaveTxBounds c ms sg ix) (live : ExistingFunded c ms) :
    CoreRely w c (executeChainTxnWithCpi c pid Percolator.IncentivesModule.handleVetoPendingActivation ms sg ix hCpi) :=
  coreRely_of_footLam inc_op8_footLam (by decide) hNe hSpl hB live

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM
  (Hygiene.auditNamespace "Percolator.Verify.Promise6ProgGovIncExtra.")

end Percolator.Verify.Promise6ProgGovIncExtra
