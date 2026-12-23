/-
  Percolator.Verify.Promise6ProgCompanionSteps — Compiled companion handler footprints and
  direct `CoreRely` discharge (ZERO `CoreRely` premise!) for non-Core-CPI companion ops (#220 Stage 2 / #176 M10).
-/
import Percolator.Insurance.Proofs.ExitFrames
import Percolator.Insurance.Proofs.InsuranceOpFrames
import Percolator.Verify.Promise6ProgCompanionKit
import Percolator.Reward.Proofs.RewardDslEq
import Percolator.InsuranceModule
import Percolator.RewardModule

set_option autoImplicit false
namespace Percolator.Verify.Promise6ProgCompanionSteps

open LeanSVM LeanSVM.Verify LeanSVM.Verify.SymExec LeanSVM.Verify.MathSpecs LeanSVM.Input
open LeanSVM.Verify.TxCpiFrameAuto LeanSVM.Verify.ExitViewAuto
open Percolator.Verify.TypedChainComposition Percolator.Verify.PromiseCompanionFootprints
open Percolator.Verify.Promise6ProgRg Percolator.Verify.Promise6ProgCompanionKit

/-! ## 1. Shared pure/stack `ActFrame` helpers (linear-time, zero branch blowup) -/
private theorem verifyRewAuthPda_act {W : Ptr → Prop} {cfg rewAuthPda : AccountView} {bump : UInt8} {pid : Ptr} :
    ActFrame W 144 (Percolator.RewardModule.verifyRewAuthPda cfg rewAuthPda bump pid) := by
  intro s r t hr h
  unfold Percolator.RewardModule.verifyRewAuthPda at h
  svm_symexec +split h
  obtain ⟨rc, s', e₁, e₂⟩ := (bind_ok_iff _ _ _ _ _).mp h
  have := s.stackSp.toNat_lt
  have ⟨f, st⟩ := sha_frame (o := buf + 112) (by
    simp only [UInt64.toNat_add, UInt64.toNat_ofNat]
    omega) e₁
  have hCfg : CfgEq s s' := by
    unfold sysSha256 at e₁
    split at e₁
    · cases e₁
    · cases e₁
      apply CfgEq.trans _ (CfgEq.writeBytes _ _ _)
      subst_vars
      exact CfgEq.refl _
  svm_symexec e₂
  subst hpost
  have st' := hstack.trans st
  refine ⟨AccountFrameAuto.StepFrame.of_symexec ((hframe.trans f).weaken_below fun x hx => Or.inl ?_) st', hCfg⟩
  have := x.toNat_lt
  revert hx
  repeat' with_reducible refine or_imp.mpr ⟨?_, ?_⟩
  all_goals
    intro hx
    simp only [WSpan, UInt64.toNat_add, UInt64.toNat_ofNat] at hx
    omega
private theorem reqColMint_act {W : Ptr → Prop} {mint tokProg : AccountView} {dec : UInt8} {kyc : Bool}
    {e1 e2 e3 e4 : UInt64} :
    ActFrame W 0 (LeanSVM.Token2022.requireCollateralMint mint tokProg dec kyc e1 e2 e3 e4) :=
  fun s _ t _ h => by
    obtain ⟨rfl, -⟩ := Token2022Specs.requireCollateralMint_ok_iff.mp h
    exact ⟨AccountFrameAuto.StepFrame.refl W 0 t, CfgEq.refl _⟩
private theorem rejectMintExt_act {W : Ptr → Prop} {tmData mintLen : UInt64} {ext : UInt16} :
    ActFrame W 0 (Percolator.RewardModule.rejectMintExt tmData mintLen ext) := by
  unfold Percolator.RewardModule.rejectMintExt
  apply ActFrame.start
  case h => foot_go
  case hk => decide
private theorem checkT22MintTlv_act {W : Ptr → Prop} {tmData mintLen : UInt64} :
    ActFrame W 0 (Percolator.RewardModule.checkToken2022MintTlv tmData mintLen) := by
  unfold Percolator.RewardModule.checkToken2022MintTlv
  apply ActFrame.start
  case h => foot_go [rejectMintExt_act]
  case hk => decide
private theorem slotIx_ge {input : Ptr} {accs : List SerializedAccSpec} {ixLen n : UInt64} {a0 pid : Ptr}
    {ix : LeanSVM.ByteSlice} {s s' : SvmState} (hv : ValidSerializedInput s input accs ixLen)
    (h : parseIxOnly input s = .ok (n, a0, ix, pid) s') (hn : 0 < n.toNat)
    (m0 : s.readU8 a0 = ABI.nonDupMarker) : Slot0 input accs ixLen a0 pid := by
  rw [hv.parseIxOnly_valid] at h
  cases h
  have hk : 0 < accs.length := Nat.pos_of_ne_zero fun e => by
    have : (UInt64.ofNat accs.length).toNat = 0 := by
      rw [e]
      rfl
    omega
  exact ⟨hk, rfl, rfl, nonDup_of_marker_on_validInput hv hk m0⟩
private theorem own_of_act {k j sz : Nat} {m : SolanaM Unit} {s t : SvmState}
    {input : Ptr} {accs : List SerializedAccSpec} {ixLen : UInt64}
    (hk : j < accs.length) (nd : (accs[j]'hk).isDup = false)
    (own : readPubkey s (AccountView.ownerPtr (accPtr input accs j)) =
      readPubkey s (afterAccsPtr input accs + 8 + ixLen))
    (hle : sz ≤ (s.readU64 (accPtr input accs j + ABI.accDataLenOffset)).toNat)
    (hr : k ≤ s.stackSp.toNat) (run : m s = .ok () t)
    (hAct : ActFrame (Rec (AccountView.dataPtr (accPtr input accs j)) sz) k m) :
    SymFrame (OwnData s input accs ixLen) s t :=
  own_frame (hAct s () t hr run).toSymFrame hk nd own rfl hle fun _ hx => hx

/-! ## 2. `InsuranceModule` Ops 4, 5 & 6 (`RequestWithdraw`, `CancelWithdraw`, `Forfeit`) -/

/-- `InsuranceModule` Ops 4, 5 and 6 satisfy `CoreRely` unconditionally. -/
theorem insurance_exit_coreRely {w : TypedWorld} {pid : Pubkey} {c : Chain} {ms : List TxAccMeta}
    {sg : List Pubkey} {ix : ByteArray} {hCpi : VerifyCpiHandler}
    (hNe : pid ≠ w.progId) (hSpl : pid ≠ splTokenProgId) (hB : AgaveTxBounds c ms sg ix)
    (live : ExistingFunded c ms) (long : 0 < ix.size)
    (op : byteArrayRead ix 0 = 4 ∨ byteArrayRead ix 0 = 5 ∨ byteArrayRead ix 0 = 6) :
    CoreRely w c (executeChainTxnWithCpi c pid Percolator.InsuranceModule.dispatch ms sg ix hCpi) := by
  refine executeChainTxnWithCpi_preserves (coreRely_of_accts_eq rfl) fun sPost run => ?_
  have ok : Percolator.Insurance.Audit.insCpiOkL c pid ms sg ix hCpi [] = true := by
    change LeanSVM.Verify.HandlerContract.Contract.succeeded
      (Percolator.InsuranceModule.dispatch ACC_MEM_LO (serializeTxWithCpi c ms sg ix pid hCpi)) = true
    rw [run]
    rfl
  have owned := (Percolator.Insurance.Proofs.ExitFrames.exit_of_ok live hB long op ok).owned
  have after : Percolator.Insurance.Audit.runInsCpiL c pid ms sg ix hCpi [] = commitTx c ms sg sPost := by
    change executeChainTxnWithCpi c pid Percolator.InsuranceModule.dispatch ms sg ix hCpi = _
    simp only [executeChainTxnWithCpi, run]
  rw [after] at owned
  refine coreRely_of_external hNe ⟨Nat.le_refl _, fun k a get other => ?_, ?_, fun h => absurd h hSpl⟩
  · refine ⟨a.lamports, Nat.le_refl _, ?_⟩
    rcases owned k with same | ⟨b, _, old, own, _⟩
    · exact same.trans get
    · cases old.symm.trans get
      exact absurd own other
  · intro prog k b other before get own
    rcases owned k with same | ⟨a, b', _, _, now, own', _⟩
    · rcases before with none_ | ⟨a, old, ne⟩
      · cases (none_.symm.trans same.symm).trans get
      · cases (old.symm.trans same.symm).trans get
        exact absurd own ne
    · cases now.symm.trans get
      exact absurd (own.symm.trans own') other

/-! ## 3. `RewardModule` Op 0 (`handleInitReward`) -/

theorem reward_op0_foot : HandlerFoot 256 Percolator.RewardModule.handleInitReward := by
  intro input accs ixLen s t hv hr h
  rw [Percolator.RewardModule.handleInitReward_eq] at h
  unfold Percolator.RewardModule.requireNonDup
    AccountView.requireNonDup at h
  svm_symexec h
  obtain ⟨hk, e0, ep, nd⟩ := slotIx_ge hv hparse (by
    have := UInt64.le_iff_toNat_le.mp hreq.1
    have : (12 : UInt64).toNat = 12 := rfl
    omega) hreq_1
  subst e0 ep
  refine own_of_act (k := 256) (sz := Percolator.RewardModule.RewOff.size.toNat) hk nd hreq_11
    (hreq_13 ▸ Nat.le_refl _) (by omega) h ?_
  unfold LeanSVM.Token2022.checkTokenOr2022ProgWithErr
    LeanSVM.CPI.checkTokenOr2022Prog Percolator.RewardModule.checkInitializedTokAcc
    Percolator.RewardModule.isNativeMint
  apply ActFrame.start
  case h => foot_go [verifyRewAuthPda_act, reqColMint_act, checkT22MintTlv_act, rejectMintExt_act]
  case hk => decide

/-- `RewardModule` Op 0 (`InitReward`) satisfies `CoreRely` unconditionally. -/
theorem reward_op0_coreRely {w : TypedWorld} {pid : Pubkey} {c : Chain} {ms : List TxAccMeta}
    {sg : List Pubkey} {ix : ByteArray} {hCpi : VerifyCpiHandler}
    (hNe : pid ≠ w.progId) (hSys : pid ≠ Pubkey.zero) (hSpl : pid ≠ splTokenProgId)
    (hB : AgaveTxBounds c ms sg ix) (live : ExistingFunded c ms) :
    CoreRely w c (executeChainTxnWithCpi c pid Percolator.RewardModule.handleInitReward ms sg ix hCpi) :=
  coreRely_of_foot reward_op0_foot (by decide) hNe hSys hSpl hB live

/-! ## 4. `InsuranceModule` Op 3 (`CloseReceipt`) -/

/-- `InsuranceModule` Op 3 (`CloseReceipt`) satisfies `CoreRely` unconditionally. -/
theorem insurance_op3_coreRely {w : TypedWorld} {pid : Pubkey} {c : Chain} {ms : List TxAccMeta}
    {sg : List Pubkey} {ix : ByteArray} {hCpi : VerifyCpiHandler}
    (hNe : pid ≠ w.progId) (hSpl : pid ≠ splTokenProgId) (hB : AgaveTxBounds c ms sg ix)
    (live : ExistingFunded c ms) (long : 0 < ix.size) (op : byteArrayRead ix 0 = 3) :
    CoreRely w c (executeChainTxnWithCpi c pid Percolator.InsuranceModule.dispatch ms sg ix hCpi) := by
  refine executeChainTxnWithCpi_preserves (coreRely_of_accts_eq rfl) fun sPost run => ?_
  have ok : Percolator.Insurance.Audit.insCpiOkL c pid ms sg ix hCpi [] = true := by
    change LeanSVM.Verify.HandlerContract.Contract.succeeded
      (Percolator.InsuranceModule.dispatch ACC_MEM_LO (serializeTxWithCpi c ms sg ix pid hCpi)) = true
    rw [run]
    rfl
  have after : Percolator.Insurance.Audit.runInsCpiL c pid ms sg ix hCpi [] = commitTx c ms sg sPost := by
    change executeChainTxnWithCpi c pid Percolator.InsuranceModule.dispatch ms sg ix hCpi = _
    simp only [executeChainTxnWithCpi, run]
  obtain ⟨receipt, owner, q, rfl, S⟩ := Percolator.Insurance.Proofs.close_shape hB long op ok
  have out := Percolator.Insurance.Proofs.close_outcome S op hCpi []
  rw [after] at out
  refine coreRely_of_external hNe ⟨Nat.le_refl _, fun k a get other => ?_,
    fun prog k a' ne before get own i small => ?_, fun h => absurd h hSpl⟩
  · exact out.keep_credit (PromiseInsBufDelayedExitFwd.close_foreign other.symm) live k a get rfl
  · have source := out.protects (PromiseInsBufDelayedExitFwd.close_foreign ne.symm) live
    by_cases empty : a'.data = ByteArray.empty
    · rw [empty] at small
      exact absurd small (Nat.not_lt_zero _)
    · obtain ⟨old, _, found, eq⟩ := source.source k a' get own empty
      rcases before with none_ | ⟨b, found', other⟩
      · cases none_.symm.trans found
      · cases found'.symm.trans found
        exact absurd ((congrArg ChainAcct.owner eq).symm.trans own) other

end Percolator.Verify.Promise6ProgCompanionSteps
#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.Promise6ProgCompanionSteps."
