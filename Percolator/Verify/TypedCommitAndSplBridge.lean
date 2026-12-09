import LeanSVM
import LeanSVM.Verify.SymExec
import Percolator.Layout
import Percolator.Core.Kernels
import Percolator.Verify.TypedKernelSpecs
import Percolator.Verify.TypedKernelInvMkt
import Percolator.Verify.TypedChainComposition

namespace Percolator.Verify.TypedCommitAndSplBridge

open LeanSVM LeanSVM.Verify LeanSVM.Math LeanSVM.Verify.MathSpecs Percolator Percolator.Core.Kernels

theorem serializeTxWithCpi_stackSp (c : Chain) (metas : List TxAccMeta) (signers : List Pubkey)
    (ix : ByteArray) (pid : Pubkey) (hCpi : VerifyCpiHandler) :
    (serializeTxWithCpi c metas signers ix pid hCpi).stackSp = STACK_MEM_HI := rfl

theorem serializeTxWithCpi_stackRoom (c : Chain) (metas : List TxAccMeta) (signers : List Pubkey)
    (ix : ByteArray) (pid : Pubkey) (hCpi : VerifyCpiHandler) {k : Nat} (hk : k ≤ 2048) :
    StackRoom (serializeTxWithCpi c metas signers ix pid hCpi) k := by
  refine ⟨?_, Nat.le_refl _⟩
  show k ≤ STACK_MEM_HI.toNat
  have : STACK_MEM_HI.toNat = 0x300000000 := rfl
  omega

@[irreducible] private def KeepsSp (m : SolanaM α) : Prop :=
  ∀ s a t, m s = .ok a t → t.stackSp = s.stackSp

private theorem keepsSp_bind {m : SolanaM α} {f : α → SolanaM β} (hm : KeepsSp m)
    (hf : ∀ a, KeepsSp (f a)) : KeepsSp (m >>= f) := by
  unfold KeepsSp at *
  intro s b t run
  obtain ⟨a, u, h₁, h₂⟩ := (bind_ok_iff ..).mp run
  exact (hf a u b t h₂).trans (hm s a u h₁)

private theorem keepsSp_ite (c : Prop) [Decidable c] {a b : SolanaM α}
    (ha : KeepsSp a) (hb : KeepsSp b) : KeepsSp (if c then a else b) := by
  split <;> assumption

private theorem keepsSp_pureM {m : SolanaM α} (h : PureM m) : KeepsSp m := by
  unfold KeepsSp
  exact fun s a t run => congrArg SvmState.stackSp (h s a t run)

private theorem keepsSp_add (b o d e : UInt64) : KeepsSp (addU64AtErr b o d e) := by
  unfold KeepsSp
  intro s a t run
  obtain ⟨_, _, _, rfl⟩ := (addU64AtErr_ok_iff ..).mp run
  rfl

private theorem keepsSp_sub (b o d e : UInt64) : KeepsSp (subU64At b o d e) := by
  unfold KeepsSp
  intro s a t run
  obtain ⟨_, _, _, rfl⟩ := (subU64At_ok_iff ..).mp run
  rfl

private theorem keepsSp_store (b o v : UInt64) : KeepsSp (storeU64 b o v) := by
  unfold KeepsSp
  rintro s ⟨⟩ t run
  exact Percolator.Core.Kernels.Specs.storeU64_sp run

theorem settleFirewallLoss_sp (d m p lp : Ptr) (pp ls : UInt64) (ab : Bool) {sa sb : SvmState}
    {x : UInt64 × UInt64}
    (h : settleFirewallLoss d m p lp pp ls ab sa = .ok x sb) : sb.stackSp = sa.stackSp := by
  have kept : KeepsSp (settleFirewallLoss d m p lp pp ls ab) := by
    unfold settleFirewallLoss writeOffShortfall creditMarketFromLoser
    simp only [Market.get_insFronted, Market.sub_insFronted, Market.add_insurance, Dex.add_totalInsurance,
      Market.get_cumRepaid, Market.set_cumRepaid, Market.add_realizedPool, Dex.add_totalResidual,
      Market.sub_totalPosPnl, PortfolioHeader.get_capital, PortfolioHeader.set_capital, Leg.get_lockedMm,
      Leg.set_lockedMm, PortfolioHeader.sub_totalLockedMm, Market.get_buffer, Market.sub_buffer,
      Dex.sub_totalBuffer, Market.get_cumBadDebtPaid, Market.set_cumBadDebtPaid, Dex.sub_totalCapital]
    repeat' first
      | intro _
      | apply keepsSp_bind
      | apply keepsSp_ite
      | exact keepsSp_add ..
      | exact keepsSp_sub ..
      | exact keepsSp_store ..
      | exact keepsSp_pureM (PureM.loadU64 _ _)
      | exact keepsSp_pureM (PureM.pure _)
      | exact keepsSp_pureM (PureM.fail _)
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
  all_goals
    simp_all only [stackSp_writeU64, StackStep, Nat.sub_le, Nat.le_refl, and_true]

theorem settleAndRefreshLeg_hSF_hRW_discharge (d m p : Ptr) (slotIdx : UInt64) (ab : Bool) :
    (∀ pp ls sa sb x, settleFirewallLoss d m p (legPtrAt p slotIdx) pp ls ab sa = .ok x sb →
      sb.stackSp = sa.stackSp) ∧
    (∀ pp' sa sb x, StackRoom sa 8 → realizeWinnerPnl d m p pp' sa = .ok x sb → StackStep sa sb 8) :=
  ⟨fun _ _ _ _ _ h => settleFirewallLoss_sp _ _ _ _ _ _ _ h,
   fun pp' _ _ _ hr h => realizeWinnerPnl_stackStep d m p pp' hr h⟩

theorem settleAndRefreshLeg_stackRoom_entry (c : Chain) (metas : List TxAccMeta) (signers : List Pubkey)
    (ix : ByteArray) (pid : Pubkey) (hCpi : VerifyCpiHandler) :
    StackRoom (serializeTxWithCpi c metas signers ix pid hCpi) (40 + 8 + 8) :=
  serializeTxWithCpi_stackRoom c metas signers ix pid hCpi (by omega)

private theorem accountAt {c : Chain} {k : Pubkey} {a : ChainAcct} (h : c.accts k = some a) :
    c.acctOrEmpty k = a := by simp [Chain.acctOrEmpty, h]

section Readback

open Percolator.Verify.TypedChainComposition (dexOf mktOf pflOf legOf PflMmExact)

variable {c : Chain} {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray} {progId : Pubkey}
  {k : Nat} (b : TxSlotBundle c metas signers ix progId k) {s0 sPost : SvmState}
  (hs0 : s0.mem = b.sPre.mem) {dirty : List Nat}
  (hFrame : MemStackOr s0 sPost (b.inDirtyDataSlots dirty))
  {i : Fin k} (hnd : b.nonDup i = true) {old : ChainAcct} (hOld : c.accts (b.key i) = some old)
  (hWrt : metaIsWritable metas (b.key i) = true)

include hs0 hFrame hnd hOld hWrt

theorem dexOf_commitTx_writable (hSz : Dex.size.toNat ≤ old.data.size) :
    ∃ a', (commitTx c metas signers sPost).accts (b.key i) = some a' ∧
      (commitTx c metas signers sPost).acctOrEmpty (b.key i) = a' ∧
      a'.owner = old.owner ∧ a'.data.size = old.data.size ∧
      dexOf ((commitTx c metas signers sPost).acctOrEmpty (b.key i)) = Dex.read sPost (b.dataPtr i.val) := by
  obtain ⟨a', hC, hO, hS, -, hR⟩ := Dex.readBytes_commitTx b hs0 hFrame hnd hOld hSz hWrt
  exact ⟨a', hC, accountAt hC, hO, hS, accountAt hC ▸ hR⟩

theorem mktOf_commitTx_writable (hSz : Market.size.toNat ≤ old.data.size) :
    ∃ a', (commitTx c metas signers sPost).accts (b.key i) = some a' ∧
      (commitTx c metas signers sPost).acctOrEmpty (b.key i) = a' ∧
      a'.owner = old.owner ∧ a'.data.size = old.data.size ∧
      mktOf ((commitTx c metas signers sPost).acctOrEmpty (b.key i)) = Market.read sPost (b.dataPtr i.val) := by
  obtain ⟨a', hC, hO, hS, -, hR⟩ := Market.readBytes_commitTx b hs0 hFrame hnd hOld hSz hWrt
  exact ⟨a', hC, accountAt hC, hO, hS, accountAt hC ▸ hR⟩

theorem pflLegs_commitTx_writable (hSz : portfolioLayout.totalSize.toNat ≤ old.data.size) :
    ∃ a', (commitTx c metas signers sPost).accts (b.key i) = some a' ∧
      (commitTx c metas signers sPost).acctOrEmpty (b.key i) = a' ∧
      a'.owner = old.owner ∧ a'.data.size = old.data.size ∧
      pflOf a' = PortfolioHeader.read sPost (b.dataPtr i.val) ∧
      ∀ j : Nat, j < 8 → legOf a' j = Leg.read sPost (legPtrAt (b.dataPtr i.val) (UInt64.ofNat j)) := by
  obtain ⟨a', hC, hO, hS, -, hH, hL, -⟩ := portfolioLayout.readBytes_commitTx b hs0 hFrame hnd hOld hSz hWrt
  exact ⟨a', hC, accountAt hC, hO, hS, hH, hL⟩

omit hs0 hFrame hnd hOld hWrt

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

theorem svmActiveLegSum_eq_sumLockedMm (s : SvmState) (p : Ptr)
    (hZ : ∀ j : Nat, j < 8 → (Leg.read s (legPtrAt p (UInt64.ofNat j))).active = 0 →
      (Leg.read s (legPtrAt p (UInt64.ofNat j))).lockedMm = 0) :
    svmActiveLegSum s p = Percolator.Core.Kernels.Specs.sumLockedMm s p := by
  unfold svmActiveLegSum Percolator.Core.Kernels.Specs.sumLockedMm Percolator.Core.Kernels.Specs.legSum
  refine congrArg List.sum (List.map_congr_left fun j hj => ?_)
  by_cases ha : (Leg.read s (legPtrAt p (UInt64.ofNat j))).active = 0
  · simp [ha, hZ j (List.mem_range.mp hj) ha]
  · simp only [ha, ↓reduceIte]

theorem pflMmExact_of_commitTx_svmActiveLegSum
    (hs0 : s0.mem = b.sPre.mem) (hFrame : MemStackOr s0 sPost (b.inDirtyDataSlots dirty))
    (hnd : b.nonDup i = true) (hOld : c.accts (b.key i) = some old)
    (hWrt : metaIsWritable metas (b.key i) = true) (hSz : portfolioLayout.totalSize.toNat ≤ old.data.size)
    (hSum : (PortfolioHeader.read sPost (b.dataPtr i.val)).totalLockedMm.toNat =
      svmActiveLegSum sPost (b.dataPtr i.val)) :
    PflMmExact ((commitTx c metas signers sPost).acctOrEmpty (b.key i)) := by
  obtain ⟨a', _, eq, _, _, header, legs⟩ := pflLegs_commitTx_writable b hs0 hFrame hnd hOld hWrt hSz
  exact eq ▸ pflMmExact_of_svmActiveLegSum header legs hSum

end Readback

section Spl

open LeanSVM.Verify.SplTokenSpecs
open Percolator.Verify.TypedChainComposition (TypedWorld)

def MidAgrees (c : Chain) (metas : List TxAccMeta) (signers : List Pubkey) (ix : ByteArray) (progId : Pubkey)
    (sMid : SvmState) (k : Pubkey) (a : ChainAcct) : Prop :=
  ∀ (j : Nat) (hj : j < metas.length), (metas[j]'hj).key = k →
    ((txAccSpecs c metas signers)[j]'(by simpa only [txAccSpecs_length] using hj)).isDup = false →
    ∀ x, inSpanNat (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j + 40) (48 + a.data.size) x →
      sMid.mem x = (serializeTx c metas signers ix progId).mem x

variable (w : TypedWorld)

theorem vault_signed_transfer_seed_eq
    {c : Chain} {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray} {hCpi : VerifyCpiHandler}
    (hB : AgaveTxBounds c metas signers ix) (hPol : CpiPolicyAgave w.progId hCpi)
    (hOnCurve : UserSignersOnCurve w.isOffCurve signers)
    {sMid sPost : SvmState} (S : SplTransferSlots c metas signers ix w.progId sMid)
    (hHand : sMid.cpiHandler = hCpi) (hCaller : sMid.callerProgramId = pubkeyToBytes w.progId)
    (hSpLo : 449 ≤ sMid.stackSp.toNat) (hSpHi : sMid.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    {amount : UInt64} {dec : UInt8} {keySeedPtr : Ptr} {bump : UInt8}
    (hSeedLo : ACC_MEM_LO.toNat ≤ keySeedPtr.toNat) (hSeedNW : keySeedPtr.toNat + 32 < 2 ^ 64)
    (hOk : CPI.tokenTransferCheckedSigned (accPtr ACC_MEM_LO (txAccSpecs c metas signers) S.iTok)
        (accPtr ACC_MEM_LO (txAccSpecs c metas signers) S.iSrc)
        (accPtr ACC_MEM_LO (txAccSpecs c metas signers) S.iMint)
        (accPtr ACC_MEM_LO (txAccSpecs c metas signers) S.iDst)
        (accPtr ACC_MEM_LO (txAccSpecs c metas signers) S.iAuth)
        amount dec TAG_DEX_VAULT keySeedPtr bump sMid = .ok () sPost)
    (hAuth : (metas[S.iAuth]'S.hiAuth).key = w.vaultKey) :
    readPubkey sMid keySeedPtr = w.dexKey ∧ bump = w.vaultBump := by
  have hOff : w.isOffCurve (metas[S.iAuth]'S.hiAuth).key := hAuth ▸ w.hVaultOff
  have hUniq : PdaTargetSeedUnique (metas[S.iAuth]'S.hiAuth).key
      (pda3SeedsBytes TAG_DEX_VAULT w.dexKey w.vaultBump) (pubkeyToBytes w.progId) :=
    hAuth ▸ w.hVaultUnique
  obtain ⟨-, h2, h3⟩ := commitTx_tokenTransferCheckedSigned_pda_unique hB hPol w.isOffCurve hOnCurve S hHand
    hCaller hSpLo hSpHi hSeedLo hSeedNW hOff hUniq hOk
  exact ⟨h2, h3⟩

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

theorem seed_eq (hAuth : (metas[X.S.iAuth]'X.S.hiAuth).key = w.vaultKey) :
    readPubkey sMid X.keySeedPtr = w.dexKey ∧ X.bump = w.vaultBump :=
  vault_signed_transfer_seed_eq w X.hB X.hPol X.hOnCurve X.S X.hHand X.hCaller X.hSpLo X.hSpHi
    X.hSeedLo X.hSeedNW X.hOk hAuth

theorem auth_ne_vault_of_seed_ne (hSeed : readPubkey sMid X.keySeedPtr ≠ w.dexKey) :
    (metas[X.S.iAuth]'X.S.hiAuth).key ≠ w.vaultKey :=
  fun h => hSeed (X.seed_eq h).1

theorem src_eq_of_get {k : Pubkey} {a : ChainAcct} (hk : (metas[X.S.iSrc]'X.S.hiSrc).key = k)
    (h : c.accts k = some a) : X.S.srcAcct = a := by
  exact Option.some.inj (by simpa only [hk, h] using X.S.hSrcGet.symm)

theorem dst_eq_of_get {k : Pubkey} {a : ChainAcct} (hk : (metas[X.S.iDst]'X.S.hiDst).key = k)
    (h : c.accts k = some a) : X.S.dstAcct = a := by
  exact Option.some.inj (by simpa only [hk, h] using X.S.hDstGet.symm)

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
  obtain ⟨-, src, dst, other⟩ :=
    commitTx_tokenTransferCheckedSigned_ok X.hB X.hPol X.S X.hHand X.hCaller X.hSpLo X.hSpHi X.hSeedLo
      X.hSeedNW X.hOk
  constructor
  · intro hAuth
    obtain ⟨src', hSrcC, hI, -, -, hM, hO, -, hD, -, hLe, hAmt⟩ := src
    have hSrcKey : (metas[X.S.iSrc]'X.S.hiSrc).key = w.vaultKey := X.hSrcAuth.trans hAuth
    have hSA := X.src_eq_of_get hSrcKey hvA
    rw [hSrcKey] at hSrcC
    rw [hSA] at hM hO hLe hAmt
    have hNat : src'.splAmount.toNat = vA.splAmount.toNat - X.amount.toNat := by
      rw [hAmt, UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr hLe)]
    refine ⟨vA, src', hvA, hSrcC, hI, hM, hO, hD, hLe, hNat, ?_, X.seed_eq hAuth⟩
    simp only [TypedWorld.splBal, accountAt hSrcC, accountAt hvA, hNat]
    omega
  · intro hSeed
    have hAuthNe := X.auth_ne_vault_of_seed_ne hSeed
    have hSrcNe : (metas[X.S.iSrc]'X.S.hiSrc).key ≠ w.vaultKey := X.hSrcAuth ▸ hAuthNe
    obtain ⟨dst', hDstC, hI, -, -, hM, hO, -, hD, -, hOv, hAmt⟩ := dst
    have hDexNeSrc : (metas[X.S.iSrc]'X.S.hiSrc).key ≠ w.dexKey := fun hk => by
      have := X.src_eq_of_get hk hdA
      exact X.hProgNeSpl (hDexA.1.symm.trans (this ▸ X.S.hSrcInit.1))
    have hDexNeDst : (metas[X.S.iDst]'X.S.hiDst).key ≠ w.dexKey := fun hk => by
      have := X.dst_eq_of_get hk hdA
      exact X.hProgNeSpl (hDexA.1.symm.trans (this ▸ X.S.hDstInit.1))
    have hDexKept : (commitTx c metas signers sPost).accts w.dexKey = some dA :=
      other w.dexKey dA (Ne.symm hDexNeSrc) (Ne.symm hDexNeDst) hdA (hMid _ _ (Or.inr rfl) hdA)
    have hDexEq := hDexKept.trans hdA.symm
    refine ⟨hAuthNe, hSrcNe, ?_⟩
    by_cases hd : (metas[X.S.iDst]'X.S.hiDst).key = w.vaultKey
    · have hDA := X.dst_eq_of_get hd hvA
      rw [hd] at hDstC
      rw [hDA] at hM hO hAmt
      have hD' : dst'.splDelegateOpt = 0 := hD.trans (hDA ▸ hvDel)
      rw [hDA] at hOv
      have hAdd : vA.splAmount.toNat ≤ dst'.splAmount.toNat := by
        rw [hAmt, UInt64.toNat_add, Nat.mod_eq_of_lt hOv]
        omega
      refine ⟨vA, dst', hvA, hDstC, hI, hM, hO, hD', hAdd, ?_, hDexEq⟩
      simpa only [TypedWorld.splBal, accountAt hDstC, accountAt hvA] using hAdd
    · have hKept := other w.vaultKey vA (Ne.symm hSrcNe) (Ne.symm hd) hvA (hMid _ _ (Or.inl rfl) hvA)
      refine ⟨vA, vA, hvA, hKept, hvInit, rfl, rfl, hvDel, Nat.le_refl _, ?_, hDexEq⟩
      simp only [TypedWorld.splBal, accountAt hKept, accountAt hvA, Nat.le_refl]

end VaultXfer

end Spl
