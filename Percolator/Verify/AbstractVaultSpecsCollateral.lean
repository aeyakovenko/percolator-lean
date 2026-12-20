import Percolator.Verify.AbstractVaultSpecsFinalize
namespace Percolator.Verify.AbstractVaultSpecs
open LeanSVM.Verify.CpiReadback
open LeanSVM LeanSVM.Verify LeanSVM.Verify.MathSpecs LeanSVM.Verify.SplTokenSpecs LeanSVM.Verify.SplTransferAuto
open LeanSVM.Verify.Query LeanSVM.Verify.VerifiedCpiHandler LeanSVM.Verify.HandlerContract
open TypedArrayAuto WireAuto.CpiBufAuto Percolator.Core.VaultOps Percolator.Core.Impl
open Percolator.Verify.AbstractToken2022VaultCpi
private abbrev Slots (c : Chain) (metas : List TxAccMeta) (signers : List Pubkey)
    (ix : ByteArray) (pid : Pubkey) := TxSlotBundle c metas signers ix pid 7
variable {c : Chain} {metas : List TxAccMeta} {signers : List Pubkey}
  {ix : ByteArray} {pid : Pubkey} {hCpi : VerifyCpiHandler}

/-- Map `VaultSlot` to its canonical `Fin 7` position in `VaultTransferAccs`. -/
def vaultSlotFin : VaultSlot → Fin 7
  | .dex => 0 | .state => 1 | .auth => 2 | .tok => 3 | .mint => 4 | .vault => 5 | .tokProg => 6

/-- Lift `VaultSlot` into `Fin n` for any `7 ≤ n`. -/
def vaultIndex {n : Nat} (h : 7 ≤ n) (s : VaultSlot) : Fin n :=
  ⟨(vaultSlotFin s).val, Nat.lt_of_lt_of_le (vaultSlotFin s).isLt h⟩

theorem pubkeyEq_iff (a b : Pubkey) : Core.Impl.pubkeyEq a b = true ↔ a = b := by
  cases a
  cases b
  simp [Core.Impl.pubkeyEq, Bool.and_eq_true, beq_iff_eq, and_assoc]

theorem checkOwnedMagicQuery_bounded {l : Nat} (i : VaultSlot) (sz : UInt64) (magic : UInt32)
    (hSz4 : 4 ≤ sz.toNat) (x : Query.Inputs VaultSlot) :
    (checkOwnedMagicQuery (l := l) i sz magic).bounded x := by
  unfold checkOwnedMagicQuery
  simp only [Query.bounded_bind, Query.same, Query.check, Query.size, Query.tag, Query.Key.fits,
    Query.Fits, Except.ok.injEq, succeeds_test, beq_iff_eq,
    and_true, true_and, forall_const, implies_true]
  intro _ _ _ a ha hEq
  subst hEq
  change 0 + 4 ≤ (UInt64.ofNat (x.acct i).data.size).toNat
  rw [ha]
  exact hSz4

theorem checkOwnedMagicQuery_eval_ok_iff {l : Nat} (i : VaultSlot) (sz : UInt64) (magic : UInt32)
    (x : Query.Inputs VaultSlot) :
    (checkOwnedMagicQuery (l := l) i sz magic).eval x = .ok () ↔
      (x.acct i).owner = x.pid ∧ UInt64.ofNat (x.acct i).data.size = sz ∧
      byteArrayReadU32 (x.acct i).data 0 = magic := by
  unfold checkOwnedMagicQuery
  svm_query_ok [Query.same]
  exact ⟨fun ⟨hO, hS, hM⟩ => ⟨of_decide_eq_true hO, hS, hM⟩,
    fun ⟨hO, hS, hM⟩ => ⟨decide_eq_true hO, hS, hM⟩⟩

theorem checkDexVaultAndMintQuery_bounded {l : Nat} (x : Query.Inputs VaultSlot)
    (hDexSz : UInt64.ofNat (x.acct .dex).data.size = Dex.size) :
    (checkDexVaultAndMintQuery (l := l)).bounded x := by
  unfold checkDexVaultAndMintQuery
  simp only [Query.bounded_bind, readKey, Query.same, Query.check, Query.Key.fits, Query.Fits,
    Except.ok.injEq, forall_eq', true_and, forall_const, implies_true]
  intro _ _
  refine ⟨⟨?_, trivial⟩, fun _ _ => ⟨⟨?_, trivial⟩, trivial⟩⟩
  · change Dex.quoteMintOff.toNat + 32 ≤ (UInt64.ofNat (x.acct .dex).data.size).toNat
    rw [hDexSz]
    decide
  · change Dex.vaultPdaOff.toNat + 32 ≤ (UInt64.ofNat (x.acct .dex).data.size).toNat
    rw [hDexSz]
    decide

theorem checkDexVaultAndMintQuery_eval_ok_iff {l : Nat} (x : Query.Inputs VaultSlot) :
    (checkDexVaultAndMintQuery (l := l)).eval x = .ok () ↔
      (x.key .tokProg = splTokenProgId ∨ x.key .tokProg = splToken2022ProgId) ∧
      byteArrayReadPubkey (x.acct .dex).data Dex.quoteMintOff.toNat = x.key .mint ∧
      byteArrayReadPubkey (x.acct .dex).data Dex.vaultPdaOff.toNat = x.key .vault ∧
      (x.acct .mint).owner = x.key .tokProg ∧ (x.acct .vault).owner = x.key .tokProg := by
  unfold checkDexVaultAndMintQuery
  svm_query_ok [readKey]
  constructor
  · rintro ⟨hTok, hMint, hVault, hMO, hVO⟩
    refine ⟨?_, of_decide_eq_true hMint, of_decide_eq_true hVault,
      of_decide_eq_true hMO, of_decide_eq_true hVO⟩
    rcases Bool.or_eq_true _ _ |>.mp hTok with h1 | h2
    · exact Or.inl ((pubkeyEq_iff ..).mp h1)
    · exact Or.inr ((pubkeyEq_iff ..).mp h2)
  · rintro ⟨hTok, hMint, hVault, hMO, hVO⟩
    refine ⟨?_, decide_eq_true hMint, decide_eq_true hVault,
      decide_eq_true hMO, decide_eq_true hVO⟩
    rcases hTok with h1 | h2
    · exact Bool.or_eq_true _ _ |>.mpr (Or.inl ((pubkeyEq_iff ..).mpr h1))
    · exact Bool.or_eq_true _ _ |>.mpr (Or.inr ((pubkeyEq_iff ..).mpr h2))

theorem depositHandler_bounded (stateSize : UInt64) (stateMagic : UInt32) (stateDexOff : UInt64)
    (stateBucketOff dexBucketOff : UInt64) (isMarket : Bool)
    (hSz4 : 4 ≤ stateSize.toNat)
    (hDexFit : stateDexOff.toNat + 32 ≤ stateSize.toNat)
    (hStFit : stateBucketOff.toNat + 8 ≤ stateSize.toNat)
    (hDexBFit : dexBucketOff.toNat + 8 ≤ Dex.size.toNat)
    (hStatFit : isMarket = true → Market.statusOff.toNat + 1 ≤ stateSize.toNat) :
    (depositHandler stateSize stateMagic stateDexOff stateBucketOff dexBucketOff isMarket).Bounded := by
  intro x _
  unfold depositHandler
  dsimp only
  cases isMarket
  · simp only [Bool.false_eq_true, ↓reduceIte, Query.bounded_bind, Query.signer, Query.writable,
      Query.check, Query.same, Query.arg, Query.word, Query.byte, Query.pure, Pure.pure,
      Query.Key.fits, Query.Fits, Except.ok.injEq, forall_eq', true_and, forall_const, implies_true]
    intro _ _ _ _ _ _
    refine ⟨checkOwnedMagicQuery_bounded .dex Dex.size MAGIC_DEX (by decide) x, fun _ hDex =>
      ⟨checkOwnedMagicQuery_bounded .state stateSize stateMagic hSz4 x, fun _ hSt => ?_⟩⟩
    have hDexSz : UInt64.ofNat (x.acct .dex).data.size = Dex.size :=
      ((checkOwnedMagicQuery_eval_ok_iff .dex Dex.size MAGIC_DEX x).mp hDex).2.1
    have hStSz : UInt64.ofNat (x.acct .state).data.size = stateSize :=
      ((checkOwnedMagicQuery_eval_ok_iff .state stateSize stateMagic x).mp hSt).2.1
    refine fun _ _ => ⟨⟨?_, trivial⟩, fun _ _ => ⟨checkDexVaultAndMintQuery_bounded x hDexSz, fun _ _ _ _ =>
      ⟨?_, ?_, ?_, ?_, trivial⟩⟩⟩
    · change stateDexOff.toNat + 32 ≤ (UInt64.ofNat (x.acct .state).data.size).toNat
      rw [hStSz]
      exact hDexFit
    · change stateBucketOff.toNat + 8 ≤ (UInt64.ofNat (x.acct .state).data.size).toNat
      rw [hStSz]
      exact hStFit
    · change dexBucketOff.toNat + 8 ≤ (UInt64.ofNat (x.acct .dex).data.size).toNat
      rw [hDexSz]
      exact hDexBFit
    · change Dex.vaultBalanceOff.toNat + 8 ≤ (UInt64.ofNat (x.acct .dex).data.size).toNat
      rw [hDexSz]
      decide
    · change Dex.decimalsOff.toNat + 1 ≤ (UInt64.ofNat (x.acct .dex).data.size).toNat
      rw [hDexSz]
      decide
  · simp only [↓reduceIte, Query.bounded_bind, Query.signer, Query.writable,
      Query.check, Query.same, Query.arg, Query.word, Query.byte, Query.pure, Pure.pure,
      Query.Key.fits, Query.Fits, Except.ok.injEq, forall_eq', true_and, forall_const, implies_true]
    intro _ _ _ _ _ _ _ _ _ _
    refine ⟨checkOwnedMagicQuery_bounded .dex Dex.size MAGIC_DEX (by decide) x, fun _ hDex =>
      ⟨checkOwnedMagicQuery_bounded .state stateSize stateMagic hSz4 x, fun _ hSt => ?_⟩⟩
    have hDexSz : UInt64.ofNat (x.acct .dex).data.size = Dex.size :=
      ((checkOwnedMagicQuery_eval_ok_iff .dex Dex.size MAGIC_DEX x).mp hDex).2.1
    have hStSz : UInt64.ofNat (x.acct .state).data.size = stateSize :=
      ((checkOwnedMagicQuery_eval_ok_iff .state stateSize stateMagic x).mp hSt).2.1
    refine fun _ _ => ⟨⟨?_, trivial⟩, fun _ _ => ⟨checkDexVaultAndMintQuery_bounded x hDexSz, fun _ _ _ _ =>
      ⟨?_, fun _ _ => ⟨?_, ?_, ?_, ?_, trivial⟩⟩⟩⟩
    · change stateDexOff.toNat + 32 ≤ (UInt64.ofNat (x.acct .state).data.size).toNat
      rw [hStSz]
      exact hDexFit
    · change Market.statusOff.toNat + 1 ≤ (UInt64.ofNat (x.acct .state).data.size).toNat
      rw [hStSz]
      exact hStatFit rfl
    · change stateBucketOff.toNat + 8 ≤ (UInt64.ofNat (x.acct .state).data.size).toNat
      rw [hStSz]
      exact hStFit
    · change dexBucketOff.toNat + 8 ≤ (UInt64.ofNat (x.acct .dex).data.size).toNat
      rw [hDexSz]
      exact hDexBFit
    · change Dex.vaultBalanceOff.toNat + 8 ≤ (UInt64.ofNat (x.acct .dex).data.size).toNat
      rw [hDexSz]
      decide
    · change Dex.decimalsOff.toNat + 1 ≤ (UInt64.ofNat (x.acct .dex).data.size).toNat
      rw [hDexSz]
      decide

theorem depositHandler_eval_ok_iff (stateSize : UInt64) (stateMagic : UInt32) (stateDexOff : UInt64)
    (stateBucketOff dexBucketOff : UInt64) (isMarket : Bool)
    (x : Query.Inputs VaultSlot) (slot : UInt64)
    (r : DepositRead) (res : UInt64 × UInt64 × UInt64) (fs₁ fs₂ : Contract.Words) :
    (depositHandler stateSize stateMagic stateDexOff stateBucketOff dexBucketOff isMarket).eval x slot =
      .ok (r, res, fs₁, fs₂) ↔
      9 ≤ x.ix.size ∧
      x.signer .auth = true ∧ x.writable .dex = true ∧ x.writable .state = true ∧
      (isMarket = true → x.writable .tok = true ∧ x.writable .vault = true) ∧
      (x.acct .dex).owner = x.pid ∧ UInt64.ofNat (x.acct .dex).data.size = Dex.size ∧
      byteArrayReadU32 (x.acct .dex).data 0 = MAGIC_DEX ∧
      (x.acct .state).owner = x.pid ∧ UInt64.ofNat (x.acct .state).data.size = stateSize ∧
      byteArrayReadU32 (x.acct .state).data 0 = stateMagic ∧
      x.key .dex ≠ x.key .state ∧
      byteArrayReadPubkey (x.acct .state).data stateDexOff.toNat = x.key .dex ∧
      (x.key .tokProg = splTokenProgId ∨ x.key .tokProg = splToken2022ProgId) ∧
      byteArrayReadPubkey (x.acct .dex).data Dex.quoteMintOff.toNat = x.key .mint ∧
      byteArrayReadPubkey (x.acct .dex).data Dex.vaultPdaOff.toNat = x.key .vault ∧
      (x.acct .mint).owner = x.key .tokProg ∧ (x.acct .vault).owner = x.key .tokProg ∧
      x.key .tok ≠ x.key .vault ∧
      (isMarket = true →
        byteArrayRead (x.acct .state).data Market.statusOff.toNat = STATUS_ACTIVE ∨
        byteArrayRead (x.acct .state).data Market.statusOff.toNat = STATUS_WINDDOWN) ∧
      r = ⟨ byteArrayReadU64 x.ix 1
          , byteArrayReadU64 (x.acct .state).data stateBucketOff.toNat
          , byteArrayReadU64 (x.acct .dex).data dexBucketOff.toNat
          , byteArrayReadU64 (x.acct .dex).data Dex.vaultBalanceOff.toNat
          , byteArrayRead (x.acct .dex).data Dex.decimalsOff.toNat ⟩ ∧
      0 < r.amount ∧
      r.stBucket.toNat + r.amount.toNat < 2 ^ 64 ∧
      r.dexBucket.toNat + r.amount.toNat < 2 ^ 64 ∧
      r.vaultBal.toNat + r.amount.toNat < 2 ^ 64 ∧
      res = (r.stBucket + r.amount, r.dexBucket + r.amount, r.vaultBal + r.amount) ∧
      fs₁ = [(stateBucketOff, res.1)] ∧
      fs₂ = [(dexBucketOff, res.2.1), (Dex.vaultBalanceOff, res.2.2)] := by
  rw [Query.CpiUpdate2.eval_ok]
  unfold depositHandler
  dsimp only
  cases isMarket
  · simp only [Bool.false_eq_true, ↓reduceIte, false_implies, true_and]
    svm_query_ok [Scalar.eval_ok_require, checkOwnedMagicQuery_eval_ok_iff,
      checkDexVaultAndMintQuery_eval_ok_iff]
    constructor
    · rintro ⟨hIx, ⟨hSg, hW0, hW1, ⟨hO0, hSz0, hM0⟩, ⟨hO1, hSz1, hM1⟩, hNe01, hDex,
        ⟨hTok, hMint, hVault, hMO, hVO⟩, hNe35, hr⟩,
        ⟨hPos, s1, hAdd1, s2, hAdd2, s3, hAdd3, hRes⟩, rfl, rfl⟩
      simp only [Scalar.add] at hAdd1 hAdd2 hAdd3
      split at hAdd1
      · rename_i hF1
        cases hAdd1
        split at hAdd2
        · rename_i hF2
          cases hAdd2
          split at hAdd3
          · rename_i hF3
            cases hAdd3
            exact ⟨hIx, hSg, hW0, hW1, hO0, hSz0, hM0, hO1, hSz1, hM1,
              of_decide_eq_false ((Bool.not_eq_true' _).mp hNe01), of_decide_eq_true hDex,
              hTok, hMint, hVault, hMO, hVO,
              of_decide_eq_false ((Bool.not_eq_true' _).mp hNe35), hr.symm, hPos, hF1, hF2, hF3,
              hRes.symm, rfl, rfl⟩
          · cases hAdd3
        · cases hAdd2
      · cases hAdd1
    · rintro ⟨hIx, hSg, hW0, hW1, hO0, hSz0, hM0, hO1, hSz1, hM1, hNe01, hDex,
        hTok, hMint, hVault, hMO, hVO, hNe35, rfl, hPos, hF1, hF2, hF3, rfl, rfl, rfl⟩
      refine ⟨hIx, ⟨hSg, hW0, hW1, ⟨hO0, hSz0, hM0⟩, ⟨hO1, hSz1, hM1⟩,
        (Bool.not_eq_true' _).mpr (decide_eq_false hNe01),
        decide_eq_true hDex, ⟨hTok, hMint, hVault, hMO, hVO⟩,
        (Bool.not_eq_true' _).mpr (decide_eq_false hNe35), rfl⟩,
        ⟨hPos, _, by simp [Scalar.add, hF1], _, by simp [Scalar.add, hF2], _,
          by simp [Scalar.add, hF3], rfl⟩, rfl, rfl⟩
  · simp only [↓reduceIte, forall_const]
    svm_query_ok [Scalar.eval_ok_require, checkOwnedMagicQuery_eval_ok_iff,
      checkDexVaultAndMintQuery_eval_ok_iff]
    constructor
    · rintro ⟨hIx, ⟨hSg, hW0, hW1, hW3, hW5, ⟨hO0, hSz0, hM0⟩, ⟨hO1, hSz1, hM1⟩, hNe01, hDex,
        ⟨hTok, hMint, hVault, hMO, hVO⟩, hNe35, hSt, hr⟩,
        ⟨hPos, s1, hAdd1, s2, hAdd2, s3, hAdd3, hRes⟩, rfl, rfl⟩
      simp only [Scalar.add] at hAdd1 hAdd2 hAdd3
      split at hAdd1
      · rename_i hF1
        cases hAdd1
        split at hAdd2
        · rename_i hF2
          cases hAdd2
          split at hAdd3
          · rename_i hF3
            cases hAdd3
            have hSt' : byteArrayRead (x.acct .state).data Market.statusOff.toNat = STATUS_ACTIVE ∨
                byteArrayRead (x.acct .state).data Market.statusOff.toNat = STATUS_WINDDOWN :=
              ((Bool.or_eq_true _ _).mp hSt).imp beq_iff_eq.mp beq_iff_eq.mp
            exact ⟨hIx, hSg, hW0, hW1, ⟨hW3, hW5⟩, hO0, hSz0, hM0, hO1, hSz1, hM1,
              of_decide_eq_false ((Bool.not_eq_true' _).mp hNe01), of_decide_eq_true hDex,
              hTok, hMint, hVault, hMO, hVO,
              of_decide_eq_false ((Bool.not_eq_true' _).mp hNe35), hSt', hr.symm, hPos, hF1, hF2, hF3,
              hRes.symm, rfl, rfl⟩
          · cases hAdd3
        · cases hAdd2
      · cases hAdd1
    · rintro ⟨hIx, hSg, hW0, hW1, ⟨hW3, hW5⟩, hO0, hSz0, hM0, hO1, hSz1, hM1, hNe01, hDex,
        hTok, hMint, hVault, hMO, hVO, hNe35, hSt, rfl, hPos, hF1, hF2, hF3, rfl, rfl, rfl⟩
      have hStB : (byteArrayRead (x.acct .state).data Market.statusOff.toNat == STATUS_ACTIVE ||
          byteArrayRead (x.acct .state).data Market.statusOff.toNat == STATUS_WINDDOWN) = true :=
        (Bool.or_eq_true _ _).mpr (hSt.imp beq_iff_eq.mpr beq_iff_eq.mpr)
      refine ⟨hIx, ⟨hSg, hW0, hW1, hW3, hW5, ⟨hO0, hSz0, hM0⟩, ⟨hO1, hSz1, hM1⟩,
        (Bool.not_eq_true' _).mpr (decide_eq_false hNe01), decide_eq_true hDex,
        ⟨hTok, hMint, hVault, hMO, hVO⟩,
        (Bool.not_eq_true' _).mpr (decide_eq_false hNe35), hStB, rfl⟩,
        ⟨hPos, _, by simp [Scalar.add, hF1], _, by simp [Scalar.add, hF2], _,
          by simp [Scalar.add, hF3], rfl⟩, rfl, rfl⟩

private def bundleFull (b : Slots c metas signers ix pid) :
    TxSlotBundle c metas signers ix pid metas.length where
  hB := b.hB
  hLen := Nat.le_refl _
  nonDup := fun i => !((txAccSpecs c metas signers)[i.val]'(by
    rw [txAccSpecs_length]
    exact i.isLt)).isDup
  hNonDup := fun i hi => by simpa [Bool.not_eq_true'] using hi

private theorem bundleFull_nd (b : Slots c metas signers ix pid) (nd : ∀ i, b.nonDup i = true)
    (s : VaultSlot) : (bundleFull b).nonDup (vaultIndex b.hLen s) = true := by
  have h := b.hNonDup (vaultSlotFin s) (nd (vaultSlotFin s))
  simpa [bundleFull, vaultIndex] using h

theorem deposit_postWrite_unified {α : Type} (codec : TypedStructCodec α)
    (b : Slots c metas signers ix pid) (nd : ∀ i, b.nonDup i = true)
    (d : StateSlot b 0 Dex.size) (a : StateSlot b 1 codec.size)
    {sMid post : SvmState} {amount : UInt64} {dec : UInt8} {du : Dex → Dex} {au : α → α}
    (funds : ExitViewAuto.TransferFunds c metas)
    (auth : Authorization b vaultSlots) (hPol : CpiPolicyAgave pid hCpi) (hNe22 : pid ≠ splToken2022ProgId)
    (fw : MemStackOr b.sPre sMid (TxCommitFrame.dirtyData b [1, 0]))
    (hCpiS : sMid.cpiHandler = hCpi) (hCaller : sMid.callerProgramId = pubkeyToBytes pid)
    (hPriv : sMid.callerSlotPrivileges = b.sPre.callerSlotPrivileges)
    (hSp : 376 ≤ sMid.stackSp.toNat ∧ sMid.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (hXfer : CPI.tokenTransferChecked (b.slotPtr 6) (b.slotPtr 3) (b.slotPtr 4)
      (b.slotPtr 5) (b.slotPtr 2) amount dec sMid = .ok () post)
    (hd : Dex.read sMid (b.dataPtr 0) = du (Dex.read b.sPre (b.dataPtr 0)))
    (ha : codec.read sMid (b.dataPtr 1) = au (codec.read b.sPre (b.dataPtr 1)))
    (hCon : Conserves (Dex.read b.sPre (b.dataPtr 0)) → Conserves (du (Dex.read b.sPre (b.dataPtr 0)))) :
    FrameSlots b 3 5 b.sPre post ∧
    (b.key 6 = splTokenProgId → (b.acct 3).splOwner = b.key 2 ∨ (b.acct 3).splDelegateOpt = 1) ∧
    VaultResult codec b 3 5 4 amount du au hCpi post ∧
    (∀ x, ACC_MEM_LO.toNat ≤ x.toNat → ¬ b.inDirtySlots [3, 5] x → post.mem x = sMid.mem x) := by
  rcases auth.tokenProgram with hTok | hTok22
  · have eff := transfer_effect_user_post b nd hTok hPol fw (by decide) (by decide) hCpiS hCaller hPriv hSp hXfer
    have postD := xfer_keeps_state (svm_codec Dex) nd eff d (by decide) (by decide)
    have postA := xfer_keeps_state codec nd eff a (by decide) (by decide)
    have frameAll := withdraw_frame b eff fw (by decide)
    exact ⟨frameGen_to_slots b nd frameAll, fun _ => eff.auth,
      finalizeGen codec b nd d a funds hTok eff (by decide) (by decide) frameAll
        (fun _ _ => rfl) (fun _ _ => rfl) (postD.trans hd) (postA.trans ha) hCon,
      eff_frame_slots nd eff⟩
  · obtain ⟨frSlots, hFr, hRes⟩ := deposit_tok22_postWrite codec b nd funds.existing d a hTok22 hPol hNe22
      fw hCpiS hCaller hSp.1 hSp.2 hXfer hd ha hCon
    exact ⟨frSlots, fun hSpl => absurd (hSpl.symm.trans hTok22) (by decide), hRes, hFr⟩

private theorem writeWords_deposit_eq (p1 p0 o1 o2 o3 v1 v2 v3 : UInt64) (s : SvmState) :
    Contract.writeWords p0 (Contract.writeWords p1 s [(o1, v1)]) [(o2, v2), (o3, v3)] =
      ((s.writeU64 (p1 + o1) v1).writeU64 (p0 + o2) v2).writeU64 (p0 + o3) v3 := rfl

private theorem storeU64_write_eq (p off v : UInt64) (s : SvmState) :
    storeU64 p off v s = .ok () (s.writeU64 (p + off) v) := rfl

theorem peel_depositHandler {ctx : SvmState} {post : SvmState}
    (hB : AgaveTxBounds c metas signers ix)
    (stateSize : UInt64) (stateMagic : UInt32) (stateDexOff stateBucketOff dexBucketOff : UInt64)
    (isMarket : Bool) (hSz4 : 4 ≤ stateSize.toNat)
    (hDexFit : stateDexOff.toNat + 32 ≤ stateSize.toNat)
    (hStFit : stateBucketOff.toNat + 8 ≤ stateSize.toNat)
    (hDexBFit : dexBucketOff.toNat + 8 ≤ Dex.size.toNat)
    (hStatFit : isMarket = true → Market.statusOff.toNat + 1 ≤ stateSize.toNat)
    (hRun : runVault7 (depositHandler stateSize stateMagic stateDexOff stateBucketOff dexBucketOff isMarket)
      ACC_MEM_LO (withFrame ctx (serializeTxWithCpi c metas signers ix pid hCpi)) = .ok () post) :
    ∃ (b : Slots c metas signers ix pid) (s0 s1 s2 sMid : SvmState),
      (∀ i, b.nonDup i = true) ∧
      9 ≤ ix.size ∧
      StateSlot b 0 Dex.size ∧
      ((b.acct 0).data.size = Dex.size.toNat ∧ (b.acct 0).owner = pid ∧
        byteArrayReadU32 (b.acct 0).data 0 = MAGIC_DEX) ∧
      StateSlot b 1 stateSize ∧
      ((b.acct 1).data.size = stateSize.toNat ∧ (b.acct 1).owner = pid ∧
        byteArrayReadU32 (b.acct 1).data 0 = stateMagic) ∧
      Authorization b vaultSlots ∧
      byteArrayReadPubkey (b.acct 1).data stateDexOff.toNat = b.key 0 ∧
      (isMarket = true →
        byteArrayRead (b.acct 1).data Market.statusOff.toNat = STATUS_ACTIVE ∨
        byteArrayRead (b.acct 1).data Market.statusOff.toNat = STATUS_WINDDOWN) ∧
      let amt := byteArrayReadU64 ix 1
      let st0 := byteArrayReadU64 (b.acct 1).data stateBucketOff.toNat
      let dex0 := byteArrayReadU64 (b.acct 0).data dexBucketOff.toNat
      let vb0 := byteArrayReadU64 (b.acct 0).data Dex.vaultBalanceOff.toNat
      let dec := byteArrayRead (b.acct 0).data Dex.decimalsOff.toNat
      0 < amt ∧ st0.toNat + amt.toNat < 2 ^ 64 ∧ dex0.toNat + amt.toNat < 2 ^ 64 ∧
      vb0.toNat + amt.toNat < 2 ^ 64 ∧
      s0 = withFrame ctx (b.sPreCpi hCpi) ∧
      storeU64 (b.dataPtr 1) stateBucketOff (st0 + amt) s0 = .ok () s1 ∧
      storeU64 (b.dataPtr 0) dexBucketOff (dex0 + amt) s1 = .ok () s2 ∧
      storeU64 (b.dataPtr 0) Dex.vaultBalanceOff (vb0 + amt) s2 = .ok () sMid ∧
      sMid.cpiHandler = hCpi ∧ sMid.callerProgramId = pubkeyToBytes pid ∧
      sMid.callerSlotPrivileges = b.sPre.callerSlotPrivileges ∧
      376 ≤ sMid.stackSp.toNat ∧ sMid.stackSp.toNat ≤ STACK_MEM_HI.toNat ∧
      CPI.tokenTransferChecked (b.slotPtr 6) (b.slotPtr 3) (b.slotPtr 4) (b.slotPtr 5) (b.slotPtr 2)
        amt dec sMid = .ok () post := by
  simp only [runVault7, VaultTransferAccs.unpack, unpack7, bind_assoc, pure_bind] at hRun
  obtain ⟨b, nd, hRun⟩ := peel_vault_prefix hB hRun
  dsimp only at hRun
  let bFull := bundleFull b
  let idx := vaultIndex b.hLen
  let x := Query.inputs c metas signers ix pid idx
  let cur : Query.Cursor VaultSlot := Query.slotCursor bFull idx
  have hRunCur : (depositHandler stateSize stateMagic stateDexOff stateBucketOff dexBucketOff isMarket).run
      (pure 0) cur (withFrame ctx (b.sPreCpi hCpi)) = .ok () post := by
    rw [← hRun]
    congr 2
    dsimp only [cur, Query.slotCursor, bFull, bundleFull, idx, vaultIndex, vaultSlotFin]
    congr 1
    funext i
    cases i
    all_goals rfl
  have hIxFit : ix.size < 2 ^ 64 := by
    have := b.hB.2.2
    omega
  have hPacket : cur.ix.len.toNat = x.ix.size := by
    change (UInt64.ofNat ix.size).toNat = ix.size
    rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt hIxFit]
  have hReads : 9 ≤ x.ix.size → Query.Decodes 9 x cur (withFrame ctx (b.sPreCpi hCpi)) := fun h9 =>
    Query.decodeSlots bFull idx (bundleFull_nd b nd) (fun _ _ => rfl) h9
  have hBound := depositHandler_bounded stateSize stateMagic stateDexOff stateBucketOff dexBucketOff
    isMarket hSz4 hDexFit hStFit hDexBFit hStatFit
  have hPerf := (depositHandler stateSize stateMagic stateDexOff stateBucketOff dexBucketOff isMarket).performs
    hBound hPacket hReads (rfl : (pure (0 : UInt64) : SolanaM UInt64) (withFrame ctx (b.sPreCpi hCpi)) =
      .ok 0 (withFrame ctx (b.sPreCpi hCpi)))
  cases hEv : (depositHandler stateSize stateMagic stateDexOff stateBucketOff dexBucketOff isMarket).eval x 0 with
  | error e =>
    rw [hEv] at hPerf
    obtain ⟨_, hErr⟩ := hPerf
    rw [hRunCur] at hErr
    cases hErr
  | ok tup =>
    obtain ⟨r, res, fs₁, fs₂⟩ := tup
    rw [hEv] at hPerf
    rw [hRunCur] at hPerf
    have hAfter := VerifiedHandler.wordStores_ok_tail (VerifiedHandler.wordStores_ok_tail hPerf.symm)
    obtain ⟨hIx, hSg, hW0, hW1, _, hO0, hSz0, hM0, hO1, hSz1, hM1, _, hDex,
      hTok, hMint, hVault, hMO, hVO, hNe35, hSt, rfl, hPos, hF1, hF2, hF3, rfl, rfl, rfl⟩ :=
      (depositHandler_eval_ok_iff stateSize stateMagic stateDexOff stateBucketOff dexBucketOff isMarket
        x 0 r res fs₁ fs₂).mp hEv
    have hSz0Nat : (b.acct 0).data.size = Dex.size.toNat := by
      have hBnd := b.hB.2.1 (metas[0]'(Nat.lt_of_lt_of_le (by decide) b.hLen)) (List.getElem_mem _)
      have hFit : (b.acct 0).data.size < 2 ^ 64 := Nat.lt_of_le_of_lt (Nat.le_add_right _ _) hBnd
      have hEq := congrArg UInt64.toNat hSz0
      change (UInt64.ofNat (b.acct 0).data.size).toNat = Dex.size.toNat at hEq
      rwa [UInt64.toNat_ofNat', Nat.mod_eq_of_lt hFit] at hEq
    have hSz1Nat : (b.acct 1).data.size = stateSize.toNat := by
      have hBnd := b.hB.2.1 (metas[1]'(Nat.lt_of_lt_of_le (by decide) b.hLen)) (List.getElem_mem _)
      have hFit : (b.acct 1).data.size < 2 ^ 64 := Nat.lt_of_le_of_lt (Nat.le_add_right _ _) hBnd
      have hEq := congrArg UInt64.toNat hSz1
      change (UInt64.ofNat (b.acct 1).data.size).toNat = stateSize.toNat at hEq
      rwa [UInt64.toNat_ofNat', Nat.mod_eq_of_lt hFit] at hEq
    have hPresent0 : c.accts (b.key 0) = some (b.acct 0) :=
      present_of_data_size_pos (by
        change 0 < (b.acct 0).data.size
        rw [hSz0Nat]
        decide)
    have hPresent1 : c.accts (b.key 1) = some (b.acct 1) := by
      apply present_of_data_size_pos
      change 0 < (b.acct 1).data.size
      rw [hSz1Nat]
      omega
    have hSpan0 : SpanValid (b.dataPtr 0) Dex.size :=
      FrameAuto.slot_spanValid (b := b) (i := 0) (p := b.dataPtr 0) (w := Dex.size)
        (FrameAuto.slot_data_span (b := b) (i := 0) (w := Dex.size) (nd 0)
          (Nat.le_trans (Nat.le_of_eq hSz0Nat.symm) (Nat.le_add_right _ _))) (nd 0)
    have hSpan1 : SpanValid (b.dataPtr 1) stateSize :=
      FrameAuto.slot_spanValid (b := b) (i := 1) (p := b.dataPtr 1) (w := stateSize)
        (FrameAuto.slot_data_span (b := b) (i := 1) (w := stateSize) (nd 1)
          (Nat.le_trans (Nat.le_of_eq hSz1Nat.symm) (Nat.le_add_right _ _))) (nd 1)
    have dSlot : StateSlot b 0 Dex.size := ⟨hPresent0, Nat.le_of_eq hSz0Nat.symm, hSpan0, hW0⟩
    have aSlot : StateSlot b 1 stateSize := ⟨hPresent1, Nat.le_of_eq hSz1Nat.symm, hSpan1, hW1⟩
    have hRdD : Dex.readBytes (b.acct 0).data = Dex.read b.sPre (b.dataPtr 0) :=
      Dex.readBytes_eq_read_pre b (nd 0) dSlot.fits
    have hSgMem : b.key 2 ∈ signers := by
      change decide (b.key 2 ∈ signers) = true at hSg
      exact of_decide_eq_true hSg
    have hAuth : Authorization b vaultSlots :=
      ⟨hSgMem, hTok,
        (by
          have h1 : (Dex.readBytes (b.acct 0).data).quoteMint = b.key 4 := hMint
          exact (congrArg Dex.quoteMint hRdD ▸ h1).symm),
        (by
          have h1 : (Dex.readBytes (b.acct 0).data).vaultPda = b.key 5 := hVault
          exact (congrArg Dex.vaultPda hRdD ▸ h1).symm),
        hMO, hVO, hNe35⟩
    rw [writeWords_deposit_eq] at hAfter
    refine ⟨b, withFrame ctx (b.sPreCpi hCpi), _, _, _, nd, hIx, dSlot, ⟨hSz0Nat, hO0, hM0⟩,
      aSlot, ⟨hSz1Nat, hO1, hM1⟩, hAuth, hDex, hSt, hPos, hF1, hF2, hF3, rfl,
      storeU64_write_eq _ _ _ _, storeU64_write_eq _ _ _ _, storeU64_write_eq _ _ _ _,
      rfl, rfl, rfl, show 376 ≤ STACK_MEM_HI.toNat by decide, Nat.le_refl _, hAfter⟩

theorem deposit_unified {fr : SvmState} {α : Type} (codec : TypedStructCodec α)
    (b : Slots c metas signers ix pid) (nd : ∀ i, b.nonDup i = true)
    (d : StateSlot b 0 Dex.size) (a : StateSlot b 1 codec.size)
    {t post : SvmState} {amount : UInt64} {du : Dex → Dex} {au : α → α}
    (funds : ExitViewAuto.TransferFunds c metas)
    (auth : Authorization b vaultSlots) (hPol : CpiPolicyAgave pid hCpi) (hNe22 : pid ≠ splToken2022ProgId)
    (hXfer : CPI.tokenTransferChecked (b.slotPtr 6) (b.slotPtr 3) (b.slotPtr 4)
      (b.slotPtr 5) (b.slotPtr 2) amount (Dex.read (withFrame fr (b.sPreCpi hCpi)) (b.dataPtr 0)).decimals
      (withFrame fr (b.sPreCpi hCpi)) = .ok () t)
    {dirty : List (Fin 7)} (tail : MemStackOr t post (TxCommitFrame.dirtyData b dirty))
    (sub : ∀ n ∈ dirty, n ∈ [0, 1])
    (hd : Dex.read post (b.dataPtr 0) = du (Dex.read t (b.dataPtr 0)))
    (ha : codec.read post (b.dataPtr 1) = au (codec.read t (b.dataPtr 1)))
    (hCon : Dex.read t (b.dataPtr 0) = Dex.read b.sPre (b.dataPtr 0) →
      Conserves (Dex.read b.sPre (b.dataPtr 0)) → Conserves (du (Dex.read b.sPre (b.dataPtr 0)))) :
    FrameSlots b 3 5 b.sPre post ∧
    (b.key 6 = splTokenProgId → (b.acct 3).splOwner = b.key 2 ∨ (b.acct 3).splDelegateOpt = 1) ∧
    Dex.read t (b.dataPtr 0) = Dex.read b.sPre (b.dataPtr 0) ∧
    codec.read t (b.dataPtr 1) = codec.read b.sPre (b.dataPtr 1) ∧
    VaultResult codec b 3 5 4 amount du au hCpi post ∧
    ((b.acct 1).data.size = portfolioLayout.totalSize.toNat → ∀ j : Nat, j < 8 →
      Leg.read t (b.dataPtr 1 + 144 + UInt64.ofNat j * 104) =
        Leg.read b.sPre (b.dataPtr 1 + 144 + UInt64.ofNat j * 104)) := by
  rcases auth.tokenProgram with hTok | hTok22
  · have eff := transfer_effect_user b nd hTok hPol hXfer
    obtain ⟨frameAll, sameS, sameD⟩ := deposit_frame b nd eff tail sub
    have preD := xfer_keeps_state (svm_codec Dex) nd eff d (by decide) (by decide)
    have preA := xfer_keeps_state codec nd eff a (by decide) (by decide)
    exact ⟨frameGen_to_slots b nd frameAll, fun _ => eff.auth, preD, preA,
      finalizeGen codec b nd d a funds hTok eff (by decide) (by decide) frameAll sameS sameD
        (hd.trans (congrArg du preD)) (ha.trans (congrArg au preA)) (hCon preD),
      fun hsz => legs_of_slots_transfer nd (Nat.le_of_eq hsz.symm) (eff_frame_slots nd eff)⟩
  · have tk : accKey (withFrame fr (b.sPreCpi hCpi)) (b.slotPtr 6) = splToken2022ProgId := by
      unfold accKey
      rw [frameKey]
      exact (keyAt b 6 (nd 6)).trans hTok22
    obtain ⟨frSlots, hFr, preD, preA, hRes⟩ := deposit_tok22_common codec b nd funds.existing d a (du := du) (au := au)
      (s := withFrame fr (b.sPreCpi hCpi)) hTok22 hPol hNe22 rfl rfl rfl rfl
      tk hXfer tail sub hd ha hCon
    exact ⟨frSlots, fun hSpl => absurd (hSpl.symm.trans hTok22) (by decide), preD, preA, hRes,
      fun hsz => legs_of_slots_transfer (s := b.sPre) (t := t) (src := 3) (dst := 5) nd
        (Nat.le_of_eq hsz.symm) hFr (by decide) (by decide)⟩
private theorem legs_of_hdr_write {b : Slots c metas signers ix pid}
    {aFull : StateSlot b 1 portfolioLayout.totalSize} {s t : SvmState} {off : UInt64}
    (hOff : off.toNat + 8 ≤ PortfolioHeader.size.toNat)
    (hw : StructMemWrites (b.dataPtr 1) [⟨off, 8⟩] s t) : SameLegs b s t := fun _ hj =>
  legLens.readElem_eq_of_hdr_structWrites aFull.span hj (fun _ hg => (List.mem_singleton.mp hg) ▸ hOff) hw
variable (hB : AgaveTxBounds c metas signers ix) {hCpi : VerifyCpiHandler} (hPol : CpiPolicyAgave pid hCpi)
  (hNe22 : pid ≠ splToken2022ProgId) {post : SvmState}
  (funds : ExitViewAuto.TransferFunds c metas)
include hB hPol hNe22 funds
theorem marketTransfers (ctx : SvmState := .empty) :
    MarketTransferSpecs c metas signers ix pid hCpi post ctx := by
  refine ⟨?creditInsurance, ?creditBuffer, ?insurance, ?buffer, ?reward⟩
  case creditInsurance =>
    intro run
    unfold handleDepositInsurance depositInsuranceHandler at run
    obtain ⟨b, s0, s1, s2, sMid, nd, _, d, fd, a, fa, auth, hLink, hSt, hPos, hOvM, hOvD, hOvV,
      hs0, hSt1, hSt2, hSt3, hCpiS, hCalS, hPrivS, hSpLo, hSpHi, hXfer⟩ :=
      peel_depositHandler hB Market.size MAGIC_MARKET Market.dexOff Market.insuranceOff
        Dex.totalInsuranceOff true (by decide) (by decide) (by decide) (by decide) (fun _ => by decide) run
    have hPre := pre_gen (svm_codec Market) nd d a fd fa
    let amt := byteArrayReadU64 ix 1
    obtain ⟨hM1Raw, hW1⟩ := Market.read_after_set_insurance (b.dataPtr 1) _ s0 s1 a.span hSt1
    obtain ⟨hD2Raw, hW2⟩ := Dex.read_after_set_totalInsurance (b.dataPtr 0) _ s1 s2 d.span hSt2
    obtain ⟨hD3Raw, hW3⟩ := Dex.read_after_set_vaultBalance (b.dataPtr 0) _ s2 sMid d.span hSt3
    have fm : MemStackOr s0 s1 (TxCommitFrame.dirtyData b [1]) :=
      b.dirty_of_fieldWrite (nd 1) (by decide) a.span a.fits (by decide) hW1
    have fd2 : MemStackOr s1 s2 (TxCommitFrame.dirtyData b [0]) :=
      b.dirty_of_fieldWrite (nd 0) (by decide) d.span d.fits (by decide) hW2
    have fd3 : MemStackOr s2 sMid (TxCommitFrame.dirtyData b [0]) :=
      b.dirty_of_fieldWrite (nd 0) (by decide) d.span d.fits (by decide) hW3
    have fdv := fd2.trans_same fd3
    have fw : MemStackOr b.sPre sMid (TxCommitFrame.dirtyData b [1, 0]) := fun x hnot =>
      (writes_join fm fdv x hnot).trans (hs0 ▸ congrFun (b.sPreCpi_mem hCpi) x)
    have hInsEq : byteArrayReadU64 (b.acct 1).data Market.insuranceOff.toNat =
        (Market.read b.sPre (b.dataPtr 1)).insurance := congrArg Market.insurance hPre.stRead
    have hTiEq : byteArrayReadU64 (b.acct 0).data Dex.totalInsuranceOff.toNat =
        (Dex.read b.sPre (b.dataPtr 0)).totalInsurance := congrArg Dex.totalInsurance hPre.dexRead
    have hVbEq : byteArrayReadU64 (b.acct 0).data Dex.vaultBalanceOff.toNat =
        (Dex.read b.sPre (b.dataPtr 0)).vaultBalance := congrArg Dex.vaultBalance hPre.dexRead
    have hRdM1 : Market.read s1 (b.dataPtr 1) =
        { Market.read b.sPre (b.dataPtr 1) with
            insurance := (Market.read b.sPre (b.dataPtr 1)).insurance + amt } := by
      rw [hs0, frameMarket, readCpi Market.read b, hInsEq] at hM1Raw
      exact hM1Raw
    have hRdMMid : Market.read sMid (b.dataPtr 1) =
        { Market.read b.sPre (b.dataPtr 1) with
            insurance := (Market.read b.sPre (b.dataPtr 1)).insurance + amt } :=
      (a.keep (svm_codec Market) (nd 1) fdv (by decide)).trans hRdM1
    have hRdD1 : Dex.read s1 (b.dataPtr 0) = Dex.read b.sPre (b.dataPtr 0) :=
      (d.keep (svm_codec Dex) (nd 0) fm (by decide)).trans (hs0 ▸ (frameDex ..).trans (readCpi Dex.read b _))
    have hRdD2 : Dex.read s2 (b.dataPtr 0) =
        { Dex.read b.sPre (b.dataPtr 0) with
            totalInsurance := (Dex.read b.sPre (b.dataPtr 0)).totalInsurance + amt } := by
      rw [hRdD1, hTiEq] at hD2Raw
      exact hD2Raw
    have hRdDMid : Dex.read sMid (b.dataPtr 0) =
        { Dex.read b.sPre (b.dataPtr 0) with
            vaultBalance := (Dex.read b.sPre (b.dataPtr 0)).vaultBalance + amt
            totalInsurance := (Dex.read b.sPre (b.dataPtr 0)).totalInsurance + amt } := by
      rw [hRdD2, hVbEq] at hD3Raw
      exact hD3Raw
    obtain ⟨_, hAuth, hRes, _⟩ := deposit_postWrite_unified (svm_codec Market) b nd d a
      (du := fun d => { d with vaultBalance := d.vaultBalance + amt, totalInsurance := d.totalInsurance + amt })
      (au := fun m => { m with insurance := m.insurance + amt })
      funds auth hPol hNe22 fw hCpiS hCalS hPrivS ⟨hSpLo, hSpHi⟩ hXfer hRdDMid hRdMMid
      (fun hCon => by
        dsimp only [Conserves] at hCon ⊢
        have hOvD' : (Dex.read b.sPre (b.dataPtr 0)).totalInsurance.toNat + amt.toNat < 2 ^ 64 := hTiEq ▸ hOvD
        have hOvV' : (Dex.read b.sPre (b.dataPtr 0)).vaultBalance.toNat + amt.toNat < 2 ^ 64 := hVbEq ▸ hOvV
        rw [u64_add_toNat_noWrap hOvD', u64_add_toNat_noWrap hOvV']
        omega)
    exact ⟨b, auth, hPos, (congrArg Market.dex hPre.stRead).symm.trans hLink,
      (hSt rfl).imp (fun h => (congrArg Market.status hPre.stRead).symm.trans h)
        (fun h => (congrArg Market.status hPre.stRead).symm.trans h),
      hAuth, hPre, hRes.1, hOvM, hOvV⟩
  case creditBuffer =>
    intro run
    unfold handleDepositBuffer depositBufferHandler at run
    obtain ⟨b, s0, s1, s2, sMid, nd, _, d, fd, a, fa, auth, hLink, hSt, hPos, hOvM, hOvD, hOvV,
      hs0, hSt1, hSt2, hSt3, hCpiS, hCalS, hPrivS, hSpLo, hSpHi, hXfer⟩ :=
      peel_depositHandler hB Market.size MAGIC_MARKET Market.dexOff Market.bufferOff
        Dex.totalBufferOff true (by decide) (by decide) (by decide) (by decide) (fun _ => by decide) run
    have hPre := pre_gen (svm_codec Market) nd d a fd fa
    let amt := byteArrayReadU64 ix 1
    obtain ⟨hM1Raw, hW1⟩ := Market.read_after_set_buffer (b.dataPtr 1) _ s0 s1 a.span hSt1
    obtain ⟨hD2Raw, hW2⟩ := Dex.read_after_set_totalBuffer (b.dataPtr 0) _ s1 s2 d.span hSt2
    obtain ⟨hD3Raw, hW3⟩ := Dex.read_after_set_vaultBalance (b.dataPtr 0) _ s2 sMid d.span hSt3
    have fm : MemStackOr s0 s1 (TxCommitFrame.dirtyData b [1]) :=
      b.dirty_of_fieldWrite (nd 1) (by decide) a.span a.fits (by decide) hW1
    have fd2 : MemStackOr s1 s2 (TxCommitFrame.dirtyData b [0]) :=
      b.dirty_of_fieldWrite (nd 0) (by decide) d.span d.fits (by decide) hW2
    have fd3 : MemStackOr s2 sMid (TxCommitFrame.dirtyData b [0]) :=
      b.dirty_of_fieldWrite (nd 0) (by decide) d.span d.fits (by decide) hW3
    have fdv := fd2.trans_same fd3
    have fw : MemStackOr b.sPre sMid (TxCommitFrame.dirtyData b [1, 0]) := fun x hnot =>
      (writes_join fm fdv x hnot).trans (hs0 ▸ congrFun (b.sPreCpi_mem hCpi) x)
    have hBufEq : byteArrayReadU64 (b.acct 1).data Market.bufferOff.toNat =
        (Market.read b.sPre (b.dataPtr 1)).buffer := congrArg Market.buffer hPre.stRead
    have hTbEq : byteArrayReadU64 (b.acct 0).data Dex.totalBufferOff.toNat =
        (Dex.read b.sPre (b.dataPtr 0)).totalBuffer := congrArg Dex.totalBuffer hPre.dexRead
    have hVbEq : byteArrayReadU64 (b.acct 0).data Dex.vaultBalanceOff.toNat =
        (Dex.read b.sPre (b.dataPtr 0)).vaultBalance := congrArg Dex.vaultBalance hPre.dexRead
    have hRdM1 : Market.read s1 (b.dataPtr 1) =
        { Market.read b.sPre (b.dataPtr 1) with
            buffer := (Market.read b.sPre (b.dataPtr 1)).buffer + amt } := by
      rw [hs0, frameMarket, readCpi Market.read b, hBufEq] at hM1Raw
      exact hM1Raw
    have hRdMMid : Market.read sMid (b.dataPtr 1) =
        { Market.read b.sPre (b.dataPtr 1) with
            buffer := (Market.read b.sPre (b.dataPtr 1)).buffer + amt } :=
      (a.keep (svm_codec Market) (nd 1) fdv (by decide)).trans hRdM1
    have hRdD1 : Dex.read s1 (b.dataPtr 0) = Dex.read b.sPre (b.dataPtr 0) :=
      (d.keep (svm_codec Dex) (nd 0) fm (by decide)).trans (hs0 ▸ (frameDex ..).trans (readCpi Dex.read b _))
    have hRdD2 : Dex.read s2 (b.dataPtr 0) =
        { Dex.read b.sPre (b.dataPtr 0) with
            totalBuffer := (Dex.read b.sPre (b.dataPtr 0)).totalBuffer + amt } := by
      rw [hRdD1, hTbEq] at hD2Raw
      exact hD2Raw
    have hRdDMid : Dex.read sMid (b.dataPtr 0) =
        { Dex.read b.sPre (b.dataPtr 0) with
            vaultBalance := (Dex.read b.sPre (b.dataPtr 0)).vaultBalance + amt
            totalBuffer := (Dex.read b.sPre (b.dataPtr 0)).totalBuffer + amt } := by
      rw [hRdD2, hVbEq] at hD3Raw
      exact hD3Raw
    obtain ⟨_, hAuth, hRes, _⟩ := deposit_postWrite_unified (svm_codec Market) b nd d a
      (du := fun d => { d with vaultBalance := d.vaultBalance + amt, totalBuffer := d.totalBuffer + amt })
      (au := fun m => { m with buffer := m.buffer + amt })
      funds auth hPol hNe22 fw hCpiS hCalS hPrivS ⟨hSpLo, hSpHi⟩ hXfer hRdDMid hRdMMid
      (fun hCon => by
        dsimp only [Conserves] at hCon ⊢
        have hOvD' : (Dex.read b.sPre (b.dataPtr 0)).totalBuffer.toNat + amt.toNat < 2 ^ 64 := hTbEq ▸ hOvD
        have hOvV' : (Dex.read b.sPre (b.dataPtr 0)).vaultBalance.toNat + amt.toNat < 2 ^ 64 := hVbEq ▸ hOvV
        rw [u64_add_toNat_noWrap hOvD', u64_add_toNat_noWrap hOvV']
        omega)
    exact ⟨b, auth, hPos, (congrArg Market.dex hPre.stRead).symm.trans hLink,
      (hSt rfl).imp (fun h => (congrArg Market.status hPre.stRead).symm.trans h)
        (fun h => (congrArg Market.status hPre.stRead).symm.trans h),
      hAuth, hPre, hRes.1, hOvM, hOvV⟩
  all_goals
    intro run
    simp only [handleWithdrawInsurance, handleWithdrawBuffer,
      handleClaimReward, VaultTransferAccs.unpack, RewardTransferAccs.unpack, unpack7, bind_assoc, pure_bind] at run
    obtain ⟨b, nd, run⟩ := peel_vault_prefix hB run
    obtain ⟨len, run⟩ := SvmPeel.bind_require_ok run
    obtain ⟨sig, wd, wa, run⟩ := vaultFlags b nd run
    obtain ⟨_, run⟩ := PeelFrameAuto.bind_checkWritable_ok run
    obtain ⟨_, run⟩ := PeelFrameAuto.bind_checkWritable_ok run
    obtain ⟨d, fd, run⟩ := checkedStateSlot (nd 0) wd (by decide) run
    obtain ⟨a, fa, run⟩ := checkedStateSlot (nd 1) wa (by decide) run
    obtain ⟨hlink, run⟩ := PeelFrameAuto.bind_requireKeyEq_ok run
    simp only [frameKey] at hlink
  case' insurance | buffer =>
    obtain ⟨hnon, hauth, run⟩ := checkedAuthority run
    rw [frameKey, b.sPreCpi_readPubkey] at hnon
    simp only [frameKey] at hauth
    obtain ⟨auth, run⟩ := checkedTransfer nd vaultSlots sig (by decide) run
    obtain ⟨hpos, run⟩ := checkedAmount b (of_decide_eq_true len) run
    svm_step_one run
    obtain ⟨hfund, run⟩ := SvmPeel.bind_require_ok run
    rw [frameMarket, readCpi Market.read b] at hfund
    let sl := vaultSlots
    let amt := byteArrayReadU64 ix 1
  case' reward =>
    obtain ⟨auth, run⟩ := checkedTransfer nd rewardSlots sig (by decide) run
    obtain ⟨hnon, hauth, run⟩ := checkedAuthority run
    rw [frameKey, b.sPreCpi_readPubkey] at hnon
    simp only [frameKey] at hauth
    replace run := SvmPeel.bind_loadU64_ok run
    rw [frameWord, amount_read b (of_decide_eq_true len)] at run
    svm_step_one run
    obtain ⟨hb, run⟩ := SvmPeel.bind_require_ok run
    obtain ⟨hpos, hfund⟩ := (Bool.and_eq_true_iff).mp hb
    replace hpos := of_decide_eq_true hpos
    have hP1 : AccountView.dataPtr (b.slotPtr 1) = b.dataPtr 1 := rfl
    simp only [hP1, frameMarket, readCpi Market.read b] at hpos hfund run
    let sl := rewardSlots
    let amt := if byteArrayReadU64 ix 1 == 0 then (Market.read b.sPre (b.dataPtr 1)).rewardAccrued
      else byteArrayReadU64 ix 1
  case' insurance =>
    let dNew : Dex → Dex := fun d =>
      {d with vaultBalance := d.vaultBalance - amt, totalInsurance := d.totalInsurance - amt}
    let mNew : Market → Market := fun m => {m with insurance := m.insurance - amt}
    have marketWrite := Market.read_after_sub_insurance (b.dataPtr 1)
    have dexWrite := Dex.read_after_sub_totalInsurance (b.dataPtr 0)
  case' buffer =>
    let dNew : Dex → Dex := fun d =>
      {d with vaultBalance := d.vaultBalance - amt, totalBuffer := d.totalBuffer - amt}
    let mNew : Market → Market := fun m => {m with buffer := m.buffer - amt}
    have marketWrite := Market.read_after_sub_buffer (b.dataPtr 1)
    have dexWrite := Dex.read_after_sub_totalBuffer (b.dataPtr 0)
  case' reward =>
    let dNew : Dex → Dex := fun d =>
      {d with vaultBalance := d.vaultBalance - amt, totalRewards := d.totalRewards - amt}
    let mNew : Market → Market := fun m => {m with rewardAccrued := m.rewardAccrued - amt}
    have marketWrite := Market.read_after_sub_rewardAccrued (b.dataPtr 1)
    have dexWrite := Dex.read_after_sub_totalRewards (b.dataPtr 0)
  all_goals
    have signer : VaultSigner hCpi pid b.sPre.callerSlotPrivileges b.sPre.callerSlotOrigDataLens
        (withFrame ctx (b.sPreCpi hCpi)) :=
      ⟨hPol, rfl, rfl, rfl, rfl, show 449 ≤ STACK_MEM_HI.toNat by decide, Nat.le_refl _⟩
    obtain ⟨_, _, ma, _, fm, _, wm, run⟩ := fieldStep (nd 1) a run (fun v t => marketWrite _ _ v _ t a.span)
    obtain ⟨_, _, da, leD, fd', _, wd', run⟩ := fieldStep (nd 0) d run (fun v t => dexWrite _ _ v _ t d.span)
    obtain ⟨_, _, va, leV, fv, _, wv, run⟩ := fieldStep (nd 0) d run
      (fun v t => Dex.read_after_sub_vaultBalance (b.dataPtr 0) _ _ v _ t d.span)
    rw [frameMarket] at ma
    have signer := ((signer.sub wm).sub wd').sub wv
    svm_peel_body run
    have fdv := fd'.trans_same fv
    have fwCpi : MemStackOr (withFrame ctx (b.sPreCpi hCpi)) _ (TxCommitFrame.dirtyData b [1, 0]) := writes_join fm fdv
    have fw : MemStackOr b.sPre _ (TxCommitFrame.dirtyData b [1, 0]) :=
      fun x hnot => (fwCpi x hnot).trans (congrFun (b.sPreCpi_mem hCpi) x)
    have midD : Dex.read _ (b.dataPtr 0) = Dex.read b.sPre (b.dataPtr 0) :=
      (d.keep (svm_codec Dex) (nd 0) fm (by decide)).trans ((frameDex ..).trans (readCpi Dex.read b _))
    have midM := a.keep (svm_codec Market) (nd 1) fdv (by decide)
    have hPre := pre_gen (svm_codec Market) nd d a fd fa
    have hleV' := hPre.dexRead ▸ midD ▸ da ▸ leV
    have hCon : Conserves (Dex.read b.sPre (b.dataPtr 0)) → Conserves (dNew (Dex.read b.sPre (b.dataPtr 0))) := by
      simp only [da, midD, Conserves, dNew, amt] at leV leD ⊢
      rw [u64_sub_toNat_noWrap leV, u64_sub_toNat_noWrap leD]
      omega
    suffices key : _ ∧ VaultResult (svm_codec Market) b sl.vault sl.counterparty sl.mint amt dNew mNew hCpi post from
      ⟨b, auth, linkKey Market.read Market.dex (j := 1) (nd 0) hlink, hnon,
        linkKey Market.read _ (j := 1) (nd 2) hauth, hpos, of_decide_eq_true hfund, key.1, hleV', hPre,
        by first | exact key.2.1 | exact key.2⟩
    rcases auth.tokenProgram with hTok | hTok22
    · obtain ⟨eff, hpda⟩ := transfer_effect_signed b nd (src := sl.vault) (dst := sl.counterparty)
        (mint := sl.mint) (auth := sl.vault) (by decide) hTok fw (by decide) (by decide) signer run
      have postD := xfer_keeps_state (svm_codec Dex) nd eff d (by decide) (by decide)
      have postM := xfer_keeps_state (svm_codec Market) nd eff a (by decide) (by decide)
      dsimp only [Fin.val_zero, Fin.val_one] at postD
      exact ⟨pda_from_dex_key (nd 0) fw hpda, finalizeGen (svm_codec Market) b nd d a funds hTok eff (by decide)
        (by decide) (withdraw_frame b eff fw (by decide)) (fun _ _ => rfl) (fun _ _ => rfl)
        (by rw [postD, va, da, midD])
        (postM.trans (midM.trans (ma.trans (congrArg mNew (readCpi Market.read b (b.dataPtr 1)))))) hCon⟩
    · exact marketWithdraw_tok22_res (sl := sl) b nd funds.existing d a hTok22 hPol hNe22 (by decide) (by decide)
        signer fw midD midM
        (by rw [va, da]) ma hCon run
theorem handleDepositInsurance_gen_noWrap
    (h : handleDepositInsurance ACC_MEM_LO (serializeTxWithCpi c metas signers ix pid hCpi) = .ok () post) :
    type_of% ((marketTransfers hB hPol hNe22 funds).creditInsurance h) :=
      (marketTransfers hB hPol hNe22 funds).creditInsurance h
theorem handleWithdrawInsurance_gen
    (h : handleWithdrawInsurance ACC_MEM_LO (serializeTxWithCpi c metas signers ix pid hCpi) = .ok () post) :
    type_of% ((marketTransfers hB hPol hNe22 funds).insurance h) := (marketTransfers hB hPol hNe22 funds).insurance h
theorem handleDepositBuffer_gen_noWrap
    (h : handleDepositBuffer ACC_MEM_LO (serializeTxWithCpi c metas signers ix pid hCpi) = .ok () post) :
    type_of% ((marketTransfers hB hPol hNe22 funds).creditBuffer h) :=
      (marketTransfers hB hPol hNe22 funds).creditBuffer h
theorem handleDepositBuffer_gen
    (h : handleDepositBuffer ACC_MEM_LO (serializeTxWithCpi c metas signers ix pid hCpi) = .ok () post) :
    ∃ b : Slots c metas signers ix pid, MarketDepositFacts b fun amount =>
      MarketDepositGeneral b (PostGen (svm_codec Market) b 3 5 4 amount
        (fun d => {d with vaultBalance := d.vaultBalance + amount, totalBuffer := d.totalBuffer + amount})
        (fun m => {m with buffer := m.buffer + amount}) hCpi post) := by
  obtain ⟨b, auth, pos, link, status, signer, pre, result, -, -⟩ :=
    handleDepositBuffer_gen_noWrap hB hPol hNe22 funds h
  exact ⟨b, auth, pos, link, status, signer, pre, result⟩
theorem handleWithdrawBuffer_gen
    (h : handleWithdrawBuffer ACC_MEM_LO (serializeTxWithCpi c metas signers ix pid hCpi) = .ok () post) :
    type_of% ((marketTransfers hB hPol hNe22 funds).buffer h) := (marketTransfers hB hPol hNe22 funds).buffer h
theorem handleClaimReward_complete
    (h : handleClaimReward ACC_MEM_LO (serializeTxWithCpi c metas signers ix pid hCpi) = .ok () post) :
    type_of% ((marketTransfers hB hPol hNe22 funds).reward h) := (marketTransfers hB hPol hNe22 funds).reward h
theorem handleDepositCollateral_complete_noWrap
    (h : handleDepositCollateral ACC_MEM_LO (serializeTxWithCpi c metas signers ix pid hCpi) = .ok () post) :
    ∃ b : Slots c metas signers ix pid,
      let amount := byteArrayReadU64 ix 1
      Authorization b vaultSlots ∧ 0 < amount ∧ (PortfolioHeader.read b.sPre (b.dataPtr 1)).dex = b.key 0 ∧
      (b.key 6 = splTokenProgId → (b.acct 3).splOwner = b.key 2 ∨ (b.acct 3).splDelegateOpt = 1) ∧
      PreGen (svm_codec PortfolioHeader) b portfolioLayout.totalSize MAGIC_PORTFOLIO ∧
      VaultResult (svm_codec PortfolioHeader) b 3 5 4 amount
        (fun d => {d with vaultBalance := d.vaultBalance + amount, totalCapital := d.totalCapital + amount})
        (fun p => {p with capital := p.capital + amount}) hCpi post ∧
      (∃ a, (commitTx c metas signers post).accts (b.key 1) = some a ∧ ∀ j : Nat, j < 8 →
        portfolioLayout.readSlotBytes a.data j = portfolioLayout.readSlotBytes (b.acct 1).data j) ∧
      (PortfolioHeader.readBytes (b.acct 1).data).capital.toNat + amount.toNat < 2 ^ 64 ∧
      (Dex.readBytes (b.acct 0).data).vaultBalance.toNat + amount.toNat < 2 ^ 64 := by
  have hFr : handleDepositCollateral ACC_MEM_LO
      (withFrame .empty (serializeTxWithCpi c metas signers ix pid hCpi)) = .ok () post := h
  unfold handleDepositCollateral depositCollateralHandler at hFr
  obtain ⟨b, s0, s1, s2, sMid, nd, _, d, fd, aFull, fa, auth, hLink, _, hPos, hOvP, hOvD, hOvV,
    hs0, hSt1, hSt2, hSt3, hCpiS, hCalS, hPrivS, hSpLo, hSpHi, hXfer⟩ :=
    peel_depositHandler hB PflOff.size MAGIC_PORTFOLIO PortfolioHeader.dexOff PortfolioHeader.capitalOff
      Dex.totalCapitalOff false (by decide) (by decide) (by decide) (by decide) (fun h => by cases h) hFr
  have aFull' : StateSlot b 1 portfolioLayout.totalSize := aFull
  let a := portfolioHeaderSlot aFull'
  have hPre := pre_gen (svm_codec PortfolioHeader) nd d a fd fa
  let amt := byteArrayReadU64 ix 1
  obtain ⟨hP1Raw, hW1⟩ := PortfolioHeader.read_after_set_capital (b.dataPtr 1) _ s0 s1 a.span hSt1
  obtain ⟨hD2Raw, hW2⟩ := Dex.read_after_set_totalCapital (b.dataPtr 0) _ s1 s2 d.span hSt2
  obtain ⟨hD3Raw, hW3⟩ := Dex.read_after_set_vaultBalance (b.dataPtr 0) _ s2 sMid d.span hSt3
  have fp : MemStackOr s0 s1 (TxCommitFrame.dirtyData b [1]) :=
    b.dirty_of_fieldWrite (nd 1) (by decide) a.span a.fits (by decide) hW1
  have fd2 : MemStackOr s1 s2 (TxCommitFrame.dirtyData b [0]) :=
    b.dirty_of_fieldWrite (nd 0) (by decide) d.span d.fits (by decide) hW2
  have fd3 : MemStackOr s2 sMid (TxCommitFrame.dirtyData b [0]) :=
    b.dirty_of_fieldWrite (nd 0) (by decide) d.span d.fits (by decide) hW3
  have fdv := fd2.trans_same fd3
  have fw : MemStackOr b.sPre sMid (TxCommitFrame.dirtyData b [1, 0]) := fun x hnot =>
    (writes_join fp fdv x hnot).trans (hs0 ▸ congrFun (b.sPreCpi_mem hCpi) x)
  have hCapEq : byteArrayReadU64 (b.acct 1).data PortfolioHeader.capitalOff.toNat =
      (PortfolioHeader.read b.sPre (b.dataPtr 1)).capital := congrArg PortfolioHeader.capital hPre.stRead
  have hTcEq : byteArrayReadU64 (b.acct 0).data Dex.totalCapitalOff.toNat =
      (Dex.read b.sPre (b.dataPtr 0)).totalCapital := congrArg Dex.totalCapital hPre.dexRead
  have hVbEq : byteArrayReadU64 (b.acct 0).data Dex.vaultBalanceOff.toNat =
      (Dex.read b.sPre (b.dataPtr 0)).vaultBalance := congrArg Dex.vaultBalance hPre.dexRead
  have hRdP1 : PortfolioHeader.read s1 (b.dataPtr 1) =
      { PortfolioHeader.read b.sPre (b.dataPtr 1) with
          capital := (PortfolioHeader.read b.sPre (b.dataPtr 1)).capital + amt } := by
    rw [hs0, show PortfolioHeader.read (withFrame .empty (b.sPreCpi hCpi)) (b.dataPtr 1) =
        PortfolioHeader.read b.sPre (b.dataPtr 1) from readCpi PortfolioHeader.read b _, hCapEq] at hP1Raw
    exact hP1Raw
  have hRdPMid : PortfolioHeader.read sMid (b.dataPtr 1) =
      { PortfolioHeader.read b.sPre (b.dataPtr 1) with
          capital := (PortfolioHeader.read b.sPre (b.dataPtr 1)).capital + amt } :=
    (a.keep (svm_codec PortfolioHeader) (nd 1) fdv (by decide)).trans hRdP1
  have hRdD1 : Dex.read s1 (b.dataPtr 0) = Dex.read b.sPre (b.dataPtr 0) :=
    (d.keep (svm_codec Dex) (nd 0) fp (by decide)).trans (hs0 ▸ (frameDex ..).trans (readCpi Dex.read b _))
  have hRdD2 : Dex.read s2 (b.dataPtr 0) =
      { Dex.read b.sPre (b.dataPtr 0) with
          totalCapital := (Dex.read b.sPre (b.dataPtr 0)).totalCapital + amt } := by
    rw [hRdD1, hTcEq] at hD2Raw
    exact hD2Raw
  have hRdDMid : Dex.read sMid (b.dataPtr 0) =
      { Dex.read b.sPre (b.dataPtr 0) with
          vaultBalance := (Dex.read b.sPre (b.dataPtr 0)).vaultBalance + amt
          totalCapital := (Dex.read b.sPre (b.dataPtr 0)).totalCapital + amt } := by
    rw [hRdD2, hVbEq] at hD3Raw
    exact hD3Raw
  obtain ⟨frSlots, hAuth, hRes, hFrPost⟩ := deposit_postWrite_unified (svm_codec PortfolioHeader) b nd d a
    (du := fun d => { d with vaultBalance := d.vaultBalance + amt, totalCapital := d.totalCapital + amt })
    (au := fun p => { p with capital := p.capital + amt })
    funds auth hPol hNe22 fw hCpiS hCalS hPrivS ⟨hSpLo, hSpHi⟩ hXfer hRdDMid hRdPMid
    (fun hCon => by
      dsimp only [Conserves] at hCon ⊢
      have hOvD' : (Dex.read b.sPre (b.dataPtr 0)).totalCapital.toNat + amt.toNat < 2 ^ 64 := hTcEq ▸ hOvD
      have hOvV' : (Dex.read b.sPre (b.dataPtr 0)).vaultBalance.toNat + amt.toNat < 2 ^ 64 := hVbEq ▸ hOvV
      rw [u64_add_toNat_noWrap hOvD', u64_add_toNat_noWrap hOvV']
      omega)
  have fit := Nat.le_of_eq hPre.stSize.symm
  have hLegsMid : SameLegs b b.sPre sMid := fun j hj =>
    (legs_of_clean (nd 1) fit fdv (by decide) j hj).trans
      ((legs_of_hdr_write (aFull := aFull') (by decide) hW1 j hj).trans
        (by
          rw [hs0]
          exact readCpi Leg.read b _))
  refine ⟨b, auth, hPos, (congrArg PortfolioHeader.dex hPre.stRead).symm.trans hLink,
    hAuth, hPre, hRes, ?_, hOvP, hOvV⟩
  exact commit_legs (core_readback_slots b nd frSlots (by decide) (by decide) a.writable
    (funds.existing _ a.writable _ a.present)) fit fun j hj =>
    (legs_of_slots_transfer (src := 3) (dst := 5) nd fit hFrPost (by decide) (by decide) j hj).trans (hLegsMid j hj)
theorem handleDepositCollateral_complete
    (h : handleDepositCollateral ACC_MEM_LO (serializeTxWithCpi c metas signers ix pid hCpi) = .ok () post) :
    ∃ b : Slots c metas signers ix pid,
      let amount := byteArrayReadU64 ix 1
      Authorization b vaultSlots ∧ 0 < amount ∧ (PortfolioHeader.read b.sPre (b.dataPtr 1)).dex = b.key 0 ∧
      (b.key 6 = splTokenProgId → (b.acct 3).splOwner = b.key 2 ∨ (b.acct 3).splDelegateOpt = 1) ∧
      PreGen (svm_codec PortfolioHeader) b portfolioLayout.totalSize MAGIC_PORTFOLIO ∧
      VaultResult (svm_codec PortfolioHeader) b 3 5 4 amount
        (fun d => {d with vaultBalance := d.vaultBalance + amount, totalCapital := d.totalCapital + amount})
        (fun p => {p with capital := p.capital + amount}) hCpi post ∧
      (∃ a, (commitTx c metas signers post).accts (b.key 1) = some a ∧ ∀ j : Nat, j < 8 →
        portfolioLayout.readSlotBytes a.data j = portfolioLayout.readSlotBytes (b.acct 1).data j) := by
  obtain ⟨b, auth, pos, link, authority, pre, post, legs, -, -⟩ :=
    handleDepositCollateral_complete_noWrap hB hPol hNe22 funds h
  exact ⟨b, auth, pos, link, authority, pre, post, legs⟩
/-- Op 6 credits the depositing portfolio, the capital bucket, and the vault. -/
theorem handleDepositCollateral_spec
    (h : handleDepositCollateral ACC_MEM_LO (serializeTxWithCpi c metas signers ix pid hCpi) = .ok () post) :
    ∃ b : Slots c metas signers ix pid,
      let amount := byteArrayReadU64 ix 1
      Authorization b vaultSlots ∧ 0 < amount ∧ (PortfolioHeader.read b.sPre (b.dataPtr 1)).dex = b.key 0 ∧
      (StandardTransfer b 3 5 4 → VaultPost (svm_codec PortfolioHeader) b 3 5 amount
          (fun d => {d with vaultBalance := d.vaultBalance + amount, totalCapital := d.totalCapital + amount})
          (fun p => {p with capital := p.capital + amount}) post) := by
  obtain ⟨b, auth, pos, link, _, _, facts, _⟩ := handleDepositCollateral_complete hB hPol hNe22 funds h
  exact ⟨b, auth, pos, link,
    fun hStd => facts.2 (auth.vaultOwner.symm.trans hStd.destination.1)⟩
theorem handleWithdrawCollateral_complete (ctx : SvmState)
    (h : handleWithdrawCollateral ACC_MEM_LO
      (withFrame ctx (serializeTxWithCpi c metas signers ix pid hCpi)) = .ok () post) :
    ∃ b : Slots c metas signers ix pid,
      let amount := byteArrayReadU64 ix 1
      let p := PortfolioHeader.read b.sPre (b.dataPtr 1)
      let count := UInt64.ofNat (b.specs.length - 7)
      let start := if count > 0 then nthCursorAt ACC_MEM_LO b.specs 7 else 0
      Authorization b vaultSlots ∧ 0 < amount ∧ amount ≤ p.capital ∧ (b.key 5 ∉ signers → ∃ bump : UInt8,
        pdaDerive (pda3SeedsBytes TAG_DEX_VAULT (b.key 0) bump) (pubkeyToBytes pid) = pubkeyToBytes (b.key 5)) ∧
      amount.toNat ≤ (Dex.readBytes (b.acct 0).data).vaultBalance.toNat ∧
      PreGen (svm_codec PortfolioHeader) b portfolioLayout.totalSize MAGIC_PORTFOLIO ∧
      VaultResult (svm_codec PortfolioHeader) b 5 3 4 amount
        (fun d => {d with vaultBalance := d.vaultBalance - amount, totalCapital := d.totalCapital - amount})
        (fun p => {p with capital := p.capital - amount}) hCpi post ∧
      (∃ a', (commitTx c metas signers post).accts (b.key 1) = some a' ∧
        ∀ j : Nat, j < 8 → portfolioLayout.readSlotBytes a'.data j = portfolioLayout.readSlotBytes (b.acct 1).data j) ∧
      p.dex = b.key 0 ∧ p.owner = b.key 2 ∧ p.totalIm.toNat ≤ p.capital.toNat - amount.toNat + p.totalLockedMm.toNat ∧
      SiblingsFresh b.sPre (b.dataPtr 1) b.progIdPtr start count c.slot 0 := by
  obtain ⟨⟨_, _, _, _, _, _, _, _, _, _, _⟩, _, hp, h⟩ := (bind_ok_iff ..).mp h
  obtain ⟨rfl, b, nd, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, _, rfl, rfl⟩ :=
    parseStrict7Trail_bundle (s := withFrame ctx (serializeTxWithCpi c metas signers ix pid hCpi))
      (progId := pid) hB rfl hp
  obtain ⟨len, h⟩ := SvmPeel.bind_require_ok h
  obtain ⟨sig, wd, wa, h⟩ := vaultFlags (ctx := ctx) (hCpi := hCpi) b nd h
  obtain ⟨d, fd, h⟩ := checkedStateSlot (nd 0) wd (by decide) h
  obtain ⟨aFull, fa, h⟩ := checkedStateSlot (nd 1) wa (by decide) h
  let a := portfolioHeaderSlot aFull
  obtain ⟨hLink, h⟩ := PeelFrameAuto.bind_requireKeyEq_ok h
  obtain ⟨hOwner, h⟩ := PeelFrameAuto.bind_requireKeyEq_ok h
  rw [frameKey, frameKey] at hLink hOwner
  obtain ⟨auth, h⟩ := checkedTransfer nd vaultSlots sig (by decide) h
  obtain ⟨hpos, h⟩ := checkedAmount b (of_decide_eq_true len) h
  obtain ⟨fresh, prep, _, hSpLo, hSpHi, hCpiF, hCalF, hPrivF, hLensF, hfresh, h⟩ :=
    withdraw_fresh ctx (hCpi := hCpi) aFull.span h
  have hPre := pre_gen (svm_codec PortfolioHeader) nd d a fd fa
  have signer : VaultSigner hCpi pid b.sPre.callerSlotPrivileges b.sPre.callerSlotOrigDataLens fresh :=
    ⟨hPol, hCpiF, hCalF, hPrivF, hLensF, hSpLo, hSpHi⟩
  have preP := empty_frame_read (svm_codec PortfolioHeader) prep a.span
  have preD := empty_frame_read (svm_codec Dex) prep d.span
  dsimp only [Fin.val_zero, Fin.val_one] at preP preD
  replace h := HandlerStepAuto.step_get (PortfolioHeader.get_capital_ok_iff (b.dataPtr 1)) h
  obtain ⟨hsub, subNat, h⟩ := HandlerStepAuto.step_sub h
  replace h := HandlerStepAuto.step_get (PortfolioHeader.get_totalLockedMm_ok_iff (b.dataPtr 1)) h
  obtain ⟨_, addNat, h⟩ := HandlerStepAuto.step_add h
  replace h := HandlerStepAuto.step_get (PortfolioHeader.get_totalIm_ok_iff (b.dataPtr 1)) h
  obtain ⟨hreq, h⟩ := SvmPeel.bind_require_ok h
  have hcap := preP ▸ UInt64.le_iff_toNat_le.mpr hsub
  have hmargin := preP ▸ subNat ▸ addNat ▸ UInt64.le_iff_toNat_le.mp (of_decide_eq_true hreq)
  obtain ⟨_, sp, hset, h⟩ := (bind_ok_iff ..).mp h
  obtain ⟨hpPost, hpWrite⟩ := PortfolioHeader.read_after_set_capital _ _ _ sp a.span hset
  replace signer : VaultSigner hCpi pid b.sPre.callerSlotPrivileges b.sPre.callerSlotOrigDataLens sp :=
    (storeU64_ok_iff ..).mp hset ▸ signer
  have fp : MemStackOr fresh sp (TxCommitFrame.dirtyData b [1]) :=
    b.dirty_of_fieldWrite (nd 1) (by decide) a.span a.fits (by decide) hpWrite
  obtain ⟨_, sc, ca, leD, fd', _, wc, h⟩ := fieldStep (nd 0) d h
    (fun v t => Dex.read_after_sub_totalCapital (b.dataPtr 0) _ _ v _ t d.span)
  obtain ⟨_, s4, va, leV, fv, _, wv, h⟩ := fieldStep (nd 0) d h
    (fun v t => Dex.read_after_sub_vaultBalance (b.dataPtr 0) _ _ v _ t d.span)
  have signer := (signer.sub wc).sub wv
  have fdv := fd'.trans_same fv
  svm_peel_body h
  have fw : MemStackOr b.sPre s4 (TxCommitFrame.dirtyData b [1, 0]) := fun x hnot =>
    (writes_join fp fdv x hnot).trans (prep x fun hOr => hOr.elim (hnot ∘ Or.inl) fun ⟨_, hi, _⟩ => by simp at hi)
  have midD := d.keep (svm_codec Dex) (nd 0) fp (by decide)
  have midP := a.keep (svm_codec PortfolioHeader) (nd 1) fdv (by decide)
  dsimp only [Fin.val_zero, Fin.val_one] at midD midP hpPost
  have hleV' := hPre.dexRead ▸ preD ▸ midD ▸ ca ▸ leV
  have fit := Nat.le_of_eq hPre.stSize.symm
  have hLegsPre : SameLegs b b.sPre s4 := fun j hj => (legs_of_clean (nd 1) fit fdv (by decide) j hj).trans
    ((legs_of_hdr_write (aFull := aFull) (by decide) hpWrite j hj).trans
      (legs_of_clean (nd 1) fit prep (by decide) j hj))
  suffices key : _ ∧ _ ∧ _ from ⟨b, auth, hpos, hcap, key.1, hleV', hPre, key.2.1, key.2.2,
    linkKey (hCpi := hCpi) PortfolioHeader.read PortfolioHeader.dex (j := 1) (nd 0) hLink,
    linkKey (hCpi := hCpi) PortfolioHeader.read PortfolioHeader.owner (j := 1) (nd 2) hOwner, hmargin, hfresh⟩
  rcases auth.tokenProgram with hTok | hTok22
  · obtain ⟨eff, hpda⟩ := transfer_effect_signed b nd (src := 5) (dst := 3) (mint := 4) (auth := 5) (by decide)
      hTok fw (by decide) (by decide) signer h
    have postD := xfer_keeps_state (svm_codec Dex) nd eff d (by decide) (by decide)
    have postP := xfer_keeps_state (svm_codec PortfolioHeader) nd eff a (by decide) (by decide)
    dsimp only [Fin.val_zero, Fin.val_one] at postD postP
    have frameAll := withdraw_frame b eff fw (by decide)
    exact ⟨pda_from_dex_key (nd 0) fw hpda,
      finalizeGen (svm_codec PortfolioHeader) b nd d a funds hTok eff (by decide) (by decide) frameAll
        (fun _ _ => rfl) (fun _ _ => rfl) (by rw [postD, va, ca, midD, preD])
        (postP.trans (midP.trans (hpPost.trans (by rw [preP])))) (fun hCon => by grind [Conserves]),
      commit_legs (core_readback_slots b nd (frameGen_to_slots b nd frameAll) (by decide) (by decide) a.writable
        (funds.existing _ a.writable _ a.present)) fit fun j hj =>
        (legs_of_slots_transfer nd fit (eff_frame_slots nd eff) (by decide) (by decide) j hj).trans
          (hLegsPre j hj)⟩
  · exact withdrawCollateral_tok22_res b nd funds.existing d a hTok22 hPol hNe22 signer fw
      preD preP (midP.trans hpPost) (by rw [va, ca, midD]) (fun hCon => by grind [Conserves]) fit hLegsPre h
/-- Op 7 checks all open legs with the entire parsed trailing account list before debiting capital. -/
theorem handleWithdrawCollateral_spec
    (h : handleWithdrawCollateral ACC_MEM_LO (serializeTxWithCpi c metas signers ix pid hCpi) = .ok () post) :
    ∃ b : Slots c metas signers ix pid,
      let amount := byteArrayReadU64 ix 1
      let p := PortfolioHeader.read b.sPre (b.dataPtr 1)
      let count := UInt64.ofNat (b.specs.length - 7)
      let start := if count > 0 then nthCursorAt ACC_MEM_LO b.specs 7 else 0
      Authorization b vaultSlots ∧ p.dex = b.key 0 ∧ p.owner = b.key 2 ∧ 0 < amount ∧ amount ≤ p.capital ∧
      p.totalIm.toNat ≤ p.capital.toNat - amount.toNat + p.totalLockedMm.toNat ∧
      SiblingsFresh b.sPre (b.dataPtr 1) b.progIdPtr start count c.slot 0 ∧ (StandardTransfer b 5 3 4 →
        VaultPost (svm_codec PortfolioHeader) b 5 3 amount
          (fun d => {d with vaultBalance := d.vaultBalance - amount, totalCapital := d.totalCapital - amount})
          (fun p => {p with capital := p.capital - amount}) post) := by
  obtain ⟨b, auth, pos, funded, _, _, _, facts, _, link, owner, margin, fresh⟩ :=
    handleWithdrawCollateral_complete hB hPol hNe22 funds .empty h
  exact ⟨b, auth, link, owner, pos, funded, margin, fresh,
    fun hStd => facts.2 (auth.vaultOwner.symm.trans hStd.source.1)⟩
end Percolator.Verify.AbstractVaultSpecs
#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractVaultSpecs."
