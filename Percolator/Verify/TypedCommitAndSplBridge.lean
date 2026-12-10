import LeanSVM
import LeanSVM.Verify.SymExec
import Percolator.Layout
import Percolator.Core.Kernels
import Percolator.Verify.TypedKernelSpecs
import Percolator.Verify.TypedKernelInvMkt
import Percolator.Verify.TypedChainComposition

namespace Percolator.Verify.TypedCommitAndSplBridge

open LeanSVM LeanSVM.Verify LeanSVM.Math LeanSVM.Verify.MathSpecs Percolator Percolator.Core.Kernels

theorem serializeTxWithCpi_stackRoom (c : Chain) (metas : List TxAccMeta) (signers : List Pubkey)
    (ix : ByteArray) (pid : Pubkey) (hCpi : VerifyCpiHandler) {k : Nat} (hk : k ≤ 2048) :
    StackRoom (serializeTxWithCpi c metas signers ix pid hCpi) k :=
  ⟨Nat.le_trans hk (by decide : 2048 ≤ STACK_MEM_HI.toNat), Nat.le_refl _⟩

@[irreducible] private def KeepsSp {α : Type} (act : SolanaM α) : Prop :=
  ∀ s a t, act s = .ok a t → t.stackSp = s.stackSp

private theorem KeepsSp.mk {α : Type} {act : SolanaM α} (p : ∀ s a t, act s = .ok a t → t.stackSp = s.stackSp) :
    KeepsSp act := by
  unfold KeepsSp
  exact p

theorem settleFirewallLoss_sp (d m p lp : Ptr) (pp ls : UInt64) (ab : Bool) {sa sb : SvmState}
    {x : UInt64 × UInt64} (h : settleFirewallLoss d m p lp pp ls ab sa = .ok x sb) : sb.stackSp = sa.stackSp := by
  have kBind {α β : Type} {act : SolanaM α} {f : α → SolanaM β}
      (ha : KeepsSp act) (hf : ∀ a, KeepsSp (f a)) : KeepsSp (act >>= f) :=
    KeepsSp.mk fun s b t run =>
      let ⟨a, u, h₁, h₂⟩ := (bind_ok_iff ..).mp run
      have h1 : u.stackSp = s.stackSp := by
        unfold KeepsSp at ha
        exact ha s a u h₁
      have h2 : t.stackSp = u.stackSp := by
        have hf' := hf a
        unfold KeepsSp at hf'
        exact hf' u b t h₂
      h2.trans h1
  have kIte {α : Type} (c : Prop) [Decidable c] {a b : SolanaM α}
      (ha : KeepsSp a) (hb : KeepsSp b) : KeepsSp (if c then a else b) := by split <;> assumption
  have kPure {α : Type} {act : SolanaM α} (hp : PureM act) : KeepsSp act :=
    KeepsSp.mk fun s a t r => congrArg SvmState.stackSp (hp s a t r)
  have kAdd (b o d e : UInt64) : KeepsSp (addU64AtErr b o d e) :=
    KeepsSp.mk fun _ _ _ r => Percolator.Core.Kernels.Specs.kAddU64AtErr_sp r
  have kSub (b o d e : UInt64) : KeepsSp (subU64At b o d e) :=
    KeepsSp.mk fun _ _ _ r => Percolator.Core.Kernels.Specs.kSubU64At_sp r
  have kStore (b o v : UInt64) : KeepsSp (storeU64 b o v) :=
    KeepsSp.mk fun _ _ _ r => Percolator.Core.Kernels.Specs.storeU64_sp r
  have kept : KeepsSp (settleFirewallLoss d m p lp pp ls ab) := by
    unfold settleFirewallLoss writeOffShortfall creditMarketFromLoser
    simp only [Market.get_insFronted, Market.sub_insFronted, Market.add_insurance, Dex.add_totalInsurance,
      Market.get_cumRepaid, Market.set_cumRepaid, Market.add_realizedPool, Dex.add_totalResidual,
      Market.sub_totalPosPnl, PortfolioHeader.get_capital, PortfolioHeader.set_capital, Leg.get_lockedMm,
      Leg.set_lockedMm, PortfolioHeader.sub_totalLockedMm, Market.get_buffer, Market.sub_buffer,
      Dex.sub_totalBuffer, Market.get_cumBadDebtPaid, Market.set_cumBadDebtPaid, Dex.sub_totalCapital]
    repeat' first
      | intro _ | apply kBind | apply kIte | exact kAdd .. | exact kSub .. | exact kStore ..
      | exact kPure (PureM.loadU64 _ _) | exact kPure (PureM.pure _) | exact kPure (PureM.fail _)
  unfold KeepsSp at kept
  exact kept sa x sb h

open SymExec in
theorem realizeWinnerPnl_stackStep (d m p : Ptr) (pp : UInt64) {sa sb : SvmState} {x : UInt64}
    (hr : StackRoom sa 8) (h : realizeWinnerPnl d m p pp sa = .ok x sb) : StackStep sa sb 8 := by
  unfold realizeWinnerPnl realizeFrontedPnl at h
  simp only [Market.get_realizedPool, Market.get_totalPosPnl, Market.get_status, Market.sub_realizedPool,
    Dex.sub_totalResidual, PortfolioHeader.add_capital, Dex.add_totalCapital, Market.sub_totalPosPnl,
    Market.get_maxFrontBps, Market.get_insurance, Market.get_insFronted, Market.get_cumFronted,
    Market.set_cumFronted, Market.sub_insurance, Dex.sub_totalInsurance, Market.add_insFronted] at h
  svm_symexec +split h
  all_goals simp_all only [stackSp_writeU64, StackStep, Nat.sub_le, Nat.le_refl, and_true]

theorem settleAndRefreshLeg_hSF_hRW_discharge (d m p : Ptr) (slotIdx : UInt64) (ab : Bool) :
    (∀ pp ls sa sb x, settleFirewallLoss d m p (legPtrAt p slotIdx) pp ls ab sa = .ok x sb →
      sb.stackSp = sa.stackSp) ∧
    (∀ pp' sa sb x, StackRoom sa 8 → realizeWinnerPnl d m p pp' sa = .ok x sb → StackStep sa sb 8) :=
  ⟨fun _ _ _ _ _ h => settleFirewallLoss_sp _ _ _ _ _ _ _ h,
   fun pp' _ _ _ hr h => realizeWinnerPnl_stackStep d m p pp' hr h⟩

open Percolator.Verify.TypedChainComposition (pflOf legOf PflMmExact TypedWorld)

def svmActiveLegSum (s : SvmState) (p : Ptr) : Nat :=
  ((List.range 8).map fun j =>
    if (Leg.read s (legPtrAt p (UInt64.ofNat j))).active = 0 then 0
    else (Leg.read s (legPtrAt p (UInt64.ofNat j))).lockedMm.toNat).sum

theorem pflMmExact_of_svmActiveLegSum {a : ChainAcct} {s : SvmState} {p : Ptr}
    (hH : pflOf a = PortfolioHeader.read s p)
    (hL : ∀ j : Nat, j < 8 → legOf a j = Leg.read s (legPtrAt p (UInt64.ofNat j)))
    (hSum : (PortfolioHeader.read s p).totalLockedMm.toNat = svmActiveLegSum s p) :
    PflMmExact a := by
  unfold PflMmExact Percolator.Verify.TypedChainComposition.legSum
  rw [hH, hSum]
  unfold svmActiveLegSum
  exact congrArg List.sum (List.map_congr_left fun j hj => by rw [hL j (List.mem_range.mp hj)])

open LeanSVM.Verify.SplTokenSpecs

def MidAgrees (c : Chain) (metas : List TxAccMeta) (signers : List Pubkey) (ix : ByteArray) (progId : Pubkey)
    (sMid : SvmState) (k : Pubkey) (a : ChainAcct) : Prop :=
  ∀ (j : Nat) (hj : j < metas.length), (metas[j]'hj).key = k →
    ((txAccSpecs c metas signers)[j]'(by simpa only [txAccSpecs_length] using hj)).isDup = false →
    ∀ x, inSpanNat (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j + 40) (48 + a.data.size) x →
      sMid.mem x = (serializeTx c metas signers ix progId).mem x

structure VaultXfer (w : TypedWorld) (c : Chain) (metas : List TxAccMeta) (signers : List Pubkey)
    (ix : ByteArray) (hCpi : VerifyCpiHandler) (sMid sPost : SvmState) where
  hB : AgaveTxBounds c metas signers ix
  hPol : CpiPolicyAgave w.progId hCpi
  hOnCurve : UserSignersOnCurve w.isOffCurve signers
  hProgNeSpl : w.progId ≠ splTokenProgId
  S : SplTransferSlots c metas signers ix w.progId sMid
  hHand : sMid.cpiHandler = hCpi
  hCaller : sMid.callerProgramId = pubkeyToBytes w.progId
  hSpLo : 449 ≤ sMid.stackSp.toNat
  hSpHi : sMid.stackSp.toNat ≤ STACK_MEM_HI.toNat
  amount : UInt64
  dec : UInt8
  keySeedPtr : Ptr
  bump : UInt8
  hSeedDomain : w.vaultSeedDomain (pda3SeedsBytes TAG_DEX_VAULT (readPubkey sMid keySeedPtr) bump)
  hSeedLo : ACC_MEM_LO.toNat ≤ keySeedPtr.toNat
  hSeedNW : keySeedPtr.toNat + 32 < 2 ^ 64
  hOk : CPI.tokenTransferCheckedSigned (accPtr ACC_MEM_LO (txAccSpecs c metas signers) S.iTok)
        (accPtr ACC_MEM_LO (txAccSpecs c metas signers) S.iSrc)
        (accPtr ACC_MEM_LO (txAccSpecs c metas signers) S.iMint)
        (accPtr ACC_MEM_LO (txAccSpecs c metas signers) S.iDst)
        (accPtr ACC_MEM_LO (txAccSpecs c metas signers) S.iAuth)
        amount dec TAG_DEX_VAULT keySeedPtr bump sMid = .ok () sPost
  hSrcAuth : (metas[S.iSrc]'S.hiSrc).key = (metas[S.iAuth]'S.hiAuth).key

namespace VaultXfer

variable {w : TypedWorld} {c : Chain} {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray}
  {hCpi : VerifyCpiHandler} {sMid sPost : SvmState} (X : VaultXfer w c metas signers ix hCpi sMid sPost)

theorem spl_signed_transfer_debit_or_credit (hInv : w.Inv c)
    (hMid : ∀ (k : Pubkey) (a : ChainAcct), (k = w.vaultKey ∨ k = w.dexKey) → c.accts k = some a →
      MidAgrees c metas signers ix w.progId sMid k a) :
    ((metas[X.S.iAuth]'X.S.hiAuth).key = w.vaultKey →
      ∃ vA vA', c.accts w.vaultKey = some vA ∧ (commitTx c metas signers sPost).accts w.vaultKey = some vA' ∧
        vA'.isInitSplTokenV1 ∧ vA'.splMint = vA.splMint ∧ vA'.splOwner = vA.splOwner ∧
        vA'.splDelegateOpt = 0 ∧ X.amount.toNat ≤ vA.splAmount.toNat ∧
        vA'.splAmount.toNat = vA.splAmount.toNat - X.amount.toNat ∧
        w.splBal (commitTx c metas signers sPost) + X.amount.toNat = w.splBal c ∧
        readPubkey sMid X.keySeedPtr = w.dexKey ∧ X.bump = w.vaultBump) ∧
    (readPubkey sMid X.keySeedPtr ≠ w.dexKey →
      (metas[X.S.iAuth]'X.S.hiAuth).key ≠ w.vaultKey ∧ (metas[X.S.iSrc]'X.S.hiSrc).key ≠ w.vaultKey ∧
      ∃ vA vA', c.accts w.vaultKey = some vA ∧ (commitTx c metas signers sPost).accts w.vaultKey = some vA' ∧
        vA'.isInitSplTokenV1 ∧ vA'.splMint = vA.splMint ∧ vA'.splOwner = vA.splOwner ∧
        vA'.splDelegateOpt = 0 ∧ vA.splAmount.toNat ≤ vA'.splAmount.toNat ∧
        w.splBal c ≤ w.splBal (commitTx c metas signers sPost) ∧
        (commitTx c metas signers sPost).accts w.dexKey = c.accts w.dexKey) := by
  obtain ⟨dA, vA, hdA, hDexA, -, -, hvA, hvInit, -, -, hvDel, -, -, -⟩ := hInv
  obtain ⟨hPda, src, dst, other⟩ := commitTx_tokenTransferCheckedSigned_ok X.hB X.hPol X.S X.hHand
    X.hCaller X.hSpLo X.hSpHi X.hSeedLo X.hSeedNW X.hOk
  have seedEq (hAuth : (metas[X.S.iAuth]'X.S.hiAuth).key = w.vaultKey) :
      readPubkey sMid X.keySeedPtr = w.dexKey ∧ X.bump = w.vaultBump := by
    have hDer := hPda (fun hIn => X.hOnCurve w.vaultKey (hAuth ▸ hIn) w.hVaultOff)
    exact w.vaultPdaTargetSeedUnique _ _ X.hSeedDomain (hAuth ▸ hDer)
  constructor
  · intro hAuth
    obtain ⟨src', hSrcC, hI, -, -, hM, hO, -, hD, -, hLe, hAmt⟩ := src
    have hSrcKey : (metas[X.S.iSrc]'X.S.hiSrc).key = w.vaultKey := X.hSrcAuth.trans hAuth
    have hSA : X.S.srcAcct = vA := Option.some.inj (by simpa only [hSrcKey, hvA] using X.S.hSrcGet.symm)
    rw [hSrcKey] at hSrcC
    rw [hSA] at hM hO hLe hAmt
    have hNat : src'.splAmount.toNat = vA.splAmount.toNat - X.amount.toNat := by
      rw [hAmt, UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr hLe)]
    refine ⟨vA, src', hvA, hSrcC, hI, hM, hO, hD, hLe, hNat, ?_, seedEq hAuth⟩
    simp only [TypedWorld.splBal, Chain.acctOrEmpty, hSrcC, hvA, hNat]
    omega
  · intro hSeed
    have hAuthNe : (metas[X.S.iAuth]'X.S.hiAuth).key ≠ w.vaultKey := fun h => hSeed (seedEq h).1
    have hSrcNe : (metas[X.S.iSrc]'X.S.hiSrc).key ≠ w.vaultKey := X.hSrcAuth ▸ hAuthNe
    obtain ⟨dst', hDstC, hI, -, -, hM, hO, -, hD, -, hOv, hAmt⟩ := dst
    have hDexNe {idx : Nat} (hi : idx < metas.length) {acct : ChainAcct}
        (hGet : c.accts (metas[idx]'hi).key = some acct) (hOwn : acct.owner = splTokenProgId) :
        (metas[idx]'hi).key ≠ w.dexKey := fun hk => X.hProgNeSpl
      (hDexA.1.symm.trans ((Option.some.inj (by simpa only [hk, hdA] using hGet.symm) : acct = dA) ▸ hOwn))
    have hDexEq := (other w.dexKey dA
      (Ne.symm (hDexNe X.S.hiSrc X.S.hSrcGet X.S.hSrcInit.1))
      (Ne.symm (hDexNe X.S.hiDst X.S.hDstGet X.S.hDstInit.1))
      hdA (hMid _ _ (Or.inr rfl) hdA)).trans hdA.symm
    refine ⟨hAuthNe, hSrcNe, ?_⟩
    by_cases hd : (metas[X.S.iDst]'X.S.hiDst).key = w.vaultKey
    · have hDA : X.S.dstAcct = vA := Option.some.inj (by simpa only [hd, hvA] using X.S.hDstGet.symm)
      rw [hd] at hDstC
      rw [hDA] at hM hO hAmt hOv
      have hAdd : vA.splAmount.toNat ≤ dst'.splAmount.toNat := by
        rw [hAmt, UInt64.toNat_add, Nat.mod_eq_of_lt hOv]
        omega
      refine ⟨vA, dst', hvA, hDstC, hI, hM, hO, hD.trans (hDA ▸ hvDel), hAdd, ?_, hDexEq⟩
      simpa only [TypedWorld.splBal, Chain.acctOrEmpty, hDstC, hvA] using hAdd
    · have hKept := other w.vaultKey vA (Ne.symm hSrcNe) (Ne.symm hd) hvA (hMid _ _ (Or.inl rfl) hvA)
      refine ⟨vA, vA, hvA, hKept, hvInit, rfl, rfl, hvDel, Nat.le_refl _, ?_, hDexEq⟩
      simp only [TypedWorld.splBal, Chain.acctOrEmpty, hKept, hvA, Nat.le_refl]

end VaultXfer

end Percolator.Verify.TypedCommitAndSplBridge
