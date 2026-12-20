import Percolator.Core.Audit.Cash
import Percolator.Core.Abi.Fixtures
import Percolator.Verify.AbstractVaultSpecsCollateral
import Percolator.Verify.PromiseCoreFlatWithdrawFwd
import Percolator.Verify.PromiseCoreDebitFwd

/-!
# Percolator.Core.Proofs.Cash

Kernel-pure proofs for REAL compiled `Percolator.Core.dispatch` cash-deposit handlers:
- Op 6 (`IxOp.depositCollateral`, `VaultOps.handleDepositCollateral`)
- Op 8 (`IxOp.depositInsurance`, `VaultOps.handleDepositInsurance`)

1. `VerifiedCpiHandler2` exact `eval` characterizations (`depositCollateral_eval_ok_iff`,
   `depositInsurance_eval_ok_iff`).
2. Direct refinements (`depositCollateral_handler_refines_dispatch`,
   `depositInsurance_handler_refines_dispatch`) connecting `depositCollateralHandler` and
   `depositInsuranceHandler` to REAL `Percolator.Core.dispatch` with ZERO bare `∃ sMid`
   (exact `after` on `serializeTx` + exact `post = midState S.slots idx sCpi fs₁ fs₂`).
3. Proofs of Promises 8, 9, 10 (`DepositCollateralBooksAndOwner`,
   `DepositCollateralRejectsUnsigned`, `DepositInsuranceBooksAndSolvency`).
4. Concrete outer-existential non-vacuity witnesses for all 3 promises.
-/
namespace Percolator.Core.Proofs

open LeanSVM LeanSVM.Verify LeanSVM.Verify.Query LeanSVM.Verify.VerifiedHandler
open LeanSVM.Verify.VerifiedCpiHandler LeanSVM.Verify.ConstructiveChainAuto
open LeanSVM.Verify.TxForward LeanSVM.Verify.TxCommitFrame LeanSVM.Verify.HandlerContract
open LeanSVM.Verify.MathSpecs LeanSVM.Verify.CpiReadback
open LeanSVM.Verify.ConstructivePdaTransferAuto LeanSVM.Verify.SplExitAuto LeanSVM.Verify.WireAuto.CpiBufAuto
open LeanSVM.Verify.ConstructiveAuto
open LeanSVM.Verify.CheckedDispatch (bind_ok)
open Percolator Percolator.Core Percolator.Core.Impl Percolator.Core.Audit
open Percolator.Core.Kernels Percolator.Core.VaultOps Percolator.Core.Abi
open Percolator.Verify.AbstractVaultSpecs Percolator.Verify.AbstractToken2022VaultCpi
open Percolator.Verify.TypedChainComposition

/-! ### 1. `VerifiedCpiHandler2` Exact `eval` Characterizations -/

private theorem checkDexVaultAndMintQuery_eval_ok_iff {l : Nat} (x : Query.Inputs (Fin 7)) :
    (checkDexVaultAndMintQuery (l := l)).eval x = .ok () ↔
      (x.key 6 = splTokenProgId ∨ x.key 6 = splToken2022ProgId) ∧
      byteArrayReadPubkey (x.acct 0).data Dex.quoteMintOff.toNat = x.key 4 ∧
      byteArrayReadPubkey (x.acct 0).data Dex.vaultPdaOff.toNat = x.key 5 ∧
      (x.acct 4).owner = x.key 6 ∧ (x.acct 5).owner = x.key 6 := by
  unfold checkDexVaultAndMintQuery
  svm_query_ok [readKey]
  constructor
  · rintro ⟨hTok, hMint, hVault, hMO, hVO⟩
    refine ⟨?_, of_decide_eq_true hMint, of_decide_eq_true hVault,
      of_decide_eq_true hMO, of_decide_eq_true hVO⟩
    rcases Bool.or_eq_true _ _ |>.mp hTok with h1 | h2
    · exact Or.inl (beq_iff_eq.mp h1)
    · exact Or.inr (beq_iff_eq.mp h2)
  · rintro ⟨hTok, hMint, hVault, hMO, hVO⟩
    refine ⟨?_, decide_eq_true hMint, decide_eq_true hVault,
      decide_eq_true hMO, decide_eq_true hVO⟩
    rcases hTok with h1 | h2
    · simp [h1]
    · simp [h2]

private theorem depositCollateral_eval_ok_iff (x : Query.Inputs (Fin 7)) (slot : UInt64)
    (r : DepositCollateralRead) (res : UInt64 × UInt64 × UInt64) (fs₁ fs₂ : Contract.Words) :
    depositCollateralHandler.eval x slot = .ok (r, res, fs₁, fs₂) ↔
      9 ≤ x.ix.size ∧
      x.writable 0 = true ∧ (x.acct 0).owner = x.pid ∧
      UInt64.ofNat (x.acct 0).data.size = Dex.size ∧
      byteArrayReadU32 (x.acct 0).data 0 = MAGIC_DEX ∧
      x.writable 1 = true ∧ (x.acct 1).owner = x.pid ∧
      UInt64.ofNat (x.acct 1).data.size = PflOff.size ∧
      byteArrayReadU32 (x.acct 1).data 0 = MAGIC_PORTFOLIO ∧
      x.signer 2 = true ∧
      x.key 0 ≠ x.key 1 ∧ x.key 3 ≠ x.key 5 ∧
      byteArrayReadPubkey (x.acct 1).data PortfolioHeader.dexOff.toNat = x.key 0 ∧
      (x.key 6 = splTokenProgId ∨ x.key 6 = splToken2022ProgId) ∧
      byteArrayReadPubkey (x.acct 0).data Dex.quoteMintOff.toNat = x.key 4 ∧
      byteArrayReadPubkey (x.acct 0).data Dex.vaultPdaOff.toNat = x.key 5 ∧
      (x.acct 4).owner = x.key 6 ∧ (x.acct 5).owner = x.key 6 ∧
      r = ⟨ byteArrayReadU64 x.ix 1
          , byteArrayReadU64 (x.acct 0).data Dex.vaultBalanceOff.toNat
          , byteArrayReadU64 (x.acct 0).data Dex.totalCapitalOff.toNat
          , byteArrayReadU64 (x.acct 1).data PortfolioHeader.capitalOff.toNat
          , byteArrayRead (x.acct 0).data Dex.decimalsOff.toNat ⟩ ∧
      0 < r.amount ∧
      r.vaultBal.toNat + r.amount.toNat < 2 ^ 64 ∧
      r.totCap.toNat + r.amount.toNat < 2 ^ 64 ∧
      r.freeCap.toNat + r.amount.toNat < 2 ^ 64 ∧
      res = (r.vaultBal + r.amount, r.totCap + r.amount, r.freeCap + r.amount) ∧
      fs₁ = [(Dex.vaultBalanceOff, res.1), (Dex.totalCapitalOff, res.2.1)] ∧
      fs₂ = [(PortfolioHeader.capitalOff, res.2.2)] := by
  unfold VerifiedCpiHandler2.eval
  rw [Query.CpiUpdate2.eval_ok]
  simp only [VerifiedCpiHandler2.toCpiUpdate2, guardedRead_eval_ok_iff, depositCollateralHandler,
    List.forall_mem_cons, List.not_mem_nil, false_implies, forall_const, and_true]
  constructor
  · rintro ⟨hIx, ⟨⟨hS0, hS1, hS2⟩, ⟨hD01, hD35⟩, hRead⟩, hComp, rfl, rfl⟩
    svm_query_ok [Scalar.eval_ok_require, checkDexVaultAndMintQuery_eval_ok_iff] at hRead hComp
    obtain ⟨hSz0, hSz1, hDex, ⟨hTok, hMint, hVault, hMO, hVO⟩, hr⟩ := hRead
    obtain ⟨hPos, newVb, hAddVb, newTc, hAddTc, newCap, hAddCap, hRes⟩ := hComp
    simp only [Scalar.add] at hAddVb hAddTc hAddCap
    split at hAddVb
    · rename_i hFitV
      cases hAddVb
      split at hAddTc
      · rename_i hFitC
        cases hAddTc
        split at hAddCap
        · rename_i hFitP
          cases hAddCap
          refine ⟨hIx, hS0.writable rfl, hS0.owner, hSz0, hS0.tag 0 MAGIC_DEX rfl,
            hS1.writable rfl, hS1.owner, hSz1, hS1.tag 0 MAGIC_PORTFOLIO rfl,
            hS2.1.signer rfl, hD01, hD35, of_decide_eq_true hDex,
            hTok, hMint, hVault, hMO, hVO, hr.symm,
            hPos, hFitV, hFitC, hFitP, hRes.symm, rfl, rfl⟩
        · cases hAddCap
      · cases hAddTc
    · cases hAddVb
  · rintro ⟨hIx, hW0, hO0, hSz0, hM0, hW1, hO1, hSz1, hM1, hSg2, hD01, hD35,
      hDex, hTok, hMint, hVault, hMO, hVO, rfl, hPos, hFitV, hFitC, hFitP, rfl, rfl, rfl⟩
    refine ⟨hIx, ⟨⟨?_, ?_, ?_⟩, ⟨hD01, hD35⟩, ?_⟩, ?_, rfl, rfl⟩
    · exact
        { writable := fun _ => hW0
          signer   := fun h => by cases h
          owner    := hO0
          minSize  := fun _ => by
            rw [hSz0]
            exact UInt64.le_refl _
          magic    := fun _ _ h => by cases h
          tag      := fun off exp h => by
            simp only [dexSpec, Option.some.injEq, Prod.mk.injEq] at h
            rcases h with ⟨rfl, rfl⟩
            exact hM0 }
    · exact
        { writable := fun _ => hW1
          signer   := fun h => by cases h
          owner    := hO1
          minSize  := fun _ => by
            rw [hSz1]
            exact UInt64.le_refl _
          magic    := fun _ _ h => by cases h
          tag      := fun off exp h => by
            simp only [portfolioSpec, Option.some.injEq, Prod.mk.injEq] at h
            rcases h with ⟨rfl, rfl⟩
            exact hM1 }
    · exact ⟨
        { writable := fun h => by cases h
          signer   := fun _ => hSg2
          owner    := trivial
          minSize  := fun h => by simp [signerSpec] at h
          magic    := fun _ _ h => by cases h
          tag      := fun _ _ h => by cases h }, fun _ => trivial⟩
    · svm_query_ok [Dex.magicOff, PortfolioHeader.magicOff, checkDexVaultAndMintQuery_eval_ok_iff]
      exact ⟨hSz0, hSz1, decide_eq_true hDex, ⟨hTok, hMint, hVault, hMO, hVO⟩, rfl⟩
    · svm_query_ok [Scalar.eval_ok_require]
      refine ⟨hPos, _, ?_, _, ?_, _, ?_, rfl⟩
      · simp [Scalar.add, hFitV]
      · simp [Scalar.add, hFitC]
      · simp [Scalar.add, hFitP]

private theorem depositInsurance_eval_ok_iff (x : Query.Inputs (Fin 7)) (slot : UInt64)
    (r : DepositInsuranceRead) (res : UInt64 × UInt64 × UInt64) (fs₁ fs₂ : Contract.Words) :
    depositInsuranceHandler.eval x slot = .ok (r, res, fs₁, fs₂) ↔
      9 ≤ x.ix.size ∧
      x.writable 0 = true ∧ (x.acct 0).owner = x.pid ∧
      UInt64.ofNat (x.acct 0).data.size = Dex.size ∧
      byteArrayReadU32 (x.acct 0).data 0 = MAGIC_DEX ∧
      x.writable 1 = true ∧ (x.acct 1).owner = x.pid ∧
      UInt64.ofNat (x.acct 1).data.size = Market.size ∧
      byteArrayReadU32 (x.acct 1).data 0 = MAGIC_MARKET ∧
      x.signer 2 = true ∧ x.writable 3 = true ∧ x.writable 5 = true ∧
      x.key 0 ≠ x.key 1 ∧ x.key 3 ≠ x.key 5 ∧
      byteArrayReadPubkey (x.acct 1).data Market.dexOff.toNat = x.key 0 ∧
      (x.key 6 = splTokenProgId ∨ x.key 6 = splToken2022ProgId) ∧
      byteArrayReadPubkey (x.acct 0).data Dex.quoteMintOff.toNat = x.key 4 ∧
      byteArrayReadPubkey (x.acct 0).data Dex.vaultPdaOff.toNat = x.key 5 ∧
      (x.acct 4).owner = x.key 6 ∧ (x.acct 5).owner = x.key 6 ∧
      (byteArrayRead (x.acct 1).data Market.statusOff.toNat = STATUS_ACTIVE ∨
        byteArrayRead (x.acct 1).data Market.statusOff.toNat = STATUS_WINDDOWN) ∧
      r = ⟨ byteArrayReadU64 x.ix 1
          , byteArrayReadU64 (x.acct 1).data Market.insuranceOff.toNat
          , byteArrayReadU64 (x.acct 0).data Dex.totalInsuranceOff.toNat
          , byteArrayReadU64 (x.acct 0).data Dex.vaultBalanceOff.toNat
          , byteArrayRead (x.acct 0).data Dex.decimalsOff.toNat ⟩ ∧
      0 < r.amount ∧
      r.mktIns.toNat + r.amount.toNat < 2 ^ 64 ∧
      r.totIns.toNat + r.amount.toNat < 2 ^ 64 ∧
      r.vaultBal.toNat + r.amount.toNat < 2 ^ 64 ∧
      res = (r.mktIns + r.amount, r.totIns + r.amount, r.vaultBal + r.amount) ∧
      fs₁ = [(Market.insuranceOff, res.1)] ∧
      fs₂ = [(Dex.totalInsuranceOff, res.2.1), (Dex.vaultBalanceOff, res.2.2)] := by
  unfold VerifiedCpiHandler2.eval
  rw [Query.CpiUpdate2.eval_ok]
  simp only [VerifiedCpiHandler2.toCpiUpdate2, guardedRead_eval_ok_iff, depositInsuranceHandler,
    List.forall_mem_cons, List.not_mem_nil, false_implies, forall_const, and_true]
  constructor
  · rintro ⟨hIx, ⟨⟨hS0, hS1, hS2, hS3, hS5⟩, ⟨hD01, hD35⟩, hRead⟩, hComp, rfl, rfl⟩
    svm_query_ok [Scalar.eval_ok_require, checkDexVaultAndMintQuery_eval_ok_iff] at hRead hComp
    obtain ⟨hSz0, hSz1, hDex, ⟨hTok, hMint, hVault, hMO, hVO⟩, hSt, hr⟩ := hRead
    obtain ⟨hPos, newMi, hAddM, newTi, hAddT, newVb, hAddV, hRes⟩ := hComp
    have hSt' : byteArrayRead (x.acct 1).data Market.statusOff.toNat = STATUS_ACTIVE ∨
        byteArrayRead (x.acct 1).data Market.statusOff.toNat = STATUS_WINDDOWN := by
      rcases Bool.or_eq_true _ _ |>.mp hSt with hA | hW
      · exact Or.inl (beq_iff_eq.mp hA)
      · exact Or.inr (beq_iff_eq.mp hW)
    simp only [Scalar.add] at hAddM hAddT hAddV
    split at hAddM
    · rename_i hFitM
      cases hAddM
      split at hAddT
      · rename_i hFitT
        cases hAddT
        split at hAddV
        · rename_i hFitV
          cases hAddV
          refine ⟨hIx, hS0.writable rfl, hS0.owner, hSz0, hS0.tag 0 MAGIC_DEX rfl,
            hS1.writable rfl, hS1.owner, hSz1, hS1.tag 0 MAGIC_MARKET rfl,
            hS2.signer rfl, hS3.writable rfl, hS5.1.writable rfl,
            hD01, hD35, of_decide_eq_true hDex,
            hTok, hMint, hVault, hMO, hVO, hSt', hr.symm,
            hPos, hFitM, hFitT, hFitV, hRes.symm, rfl, rfl⟩
        · cases hAddV
      · cases hAddT
    · cases hAddM
  · rintro ⟨hIx, hW0, hO0, hSz0, hM0, hW1, hO1, hSz1, hM1, hSg2, hW3, hW5, hD01, hD35,
      hDex, hTok, hMint, hVault, hMO, hVO, hSt, rfl, hPos, hFitM, hFitT, hFitV, rfl, rfl, rfl⟩
    refine ⟨hIx, ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ⟨hD01, hD35⟩, ?_⟩, ?_, rfl, rfl⟩
    · exact
        { writable := fun _ => hW0
          signer   := fun h => by cases h
          owner    := hO0
          minSize  := fun _ => by
            rw [hSz0]
            exact UInt64.le_refl _
          magic    := fun _ _ h => by cases h
          tag      := fun off exp h => by
            simp only [dexSpec, Option.some.injEq, Prod.mk.injEq] at h
            rcases h with ⟨rfl, rfl⟩
            exact hM0 }
    · exact
        { writable := fun _ => hW1
          signer   := fun h => by cases h
          owner    := hO1
          minSize  := fun _ => by
            rw [hSz1]
            exact UInt64.le_refl _
          magic    := fun _ _ h => by cases h
          tag      := fun off exp h => by
            simp only [marketSpec, Option.some.injEq, Prod.mk.injEq] at h
            rcases h with ⟨rfl, rfl⟩
            exact hM1 }
    · exact
        { writable := fun h => by cases h
          signer   := fun _ => hSg2
          owner    := trivial
          minSize  := fun h => by simp [signerSpec] at h
          magic    := fun _ _ h => by cases h
          tag      := fun _ _ h => by cases h }
    · exact
        { writable := fun _ => hW3
          signer   := fun h => by cases h
          owner    := trivial
          minSize  := fun h => by simp [writableSpec] at h
          magic    := fun _ _ h => by cases h
          tag      := fun _ _ h => by cases h }
    · exact ⟨
        { writable := fun _ => hW5
          signer   := fun h => by cases h
          owner    := trivial
          minSize  := fun h => by simp [writableSpec] at h
          magic    := fun _ _ h => by cases h
          tag      := fun _ _ h => by cases h }, fun _ => trivial⟩
    · svm_query_ok [Dex.magicOff, Market.magicOff, checkDexVaultAndMintQuery_eval_ok_iff]
      have hStB : (byteArrayRead (x.acct 1).data Market.statusOff.toNat == STATUS_ACTIVE ||
          byteArrayRead (x.acct 1).data Market.statusOff.toNat == STATUS_WINDDOWN) = true := by
        rcases hSt with hA | hW
        · simp [hA]
        · simp [hW]
      exact ⟨hSz0, hSz1, decide_eq_true hDex, ⟨hTok, hMint, hVault, hMO, hVO⟩, hStB, rfl⟩
    · svm_query_ok [Scalar.eval_ok_require]
      refine ⟨hPos, _, ?_, _, ?_, _, ?_, rfl⟩
      · simp [Scalar.add, hFitM]
      · simp [Scalar.add, hFitT]
      · simp [Scalar.add, hFitV]

/-! ### 2. Direct Dispatch Routing & Exact Refinements (Ops 6 & 8) -/

private theorem dispatch_op6_eq {c : Chain} {ms : List TxAccMeta} {sg : List Pubkey}
    {ix : ByteArray} {pid : Pubkey} (S : LocalTxSetup c ms sg ix pid)
    (hPos : 0 < ix.size) (hOp : byteArrayRead ix 0 = IxOp.depositCollateral) :
    Percolator.Core.dispatch ACC_MEM_LO (serializeTx c ms sg ix pid) =
      handleDepositCollateral ACC_MEM_LO (serializeTx c ms sg ix pid) := by
  have hR := Percolator.Verify.PromiseCoreWindDownCranksFwd.dispatch_route S hPos
  change Percolator.Core.dispatch ACC_MEM_LO (serializeTx c ms sg ix pid) =
    Percolator.Verify.TypedChainComposition.route (byteArrayRead ix 0) ACC_MEM_LO (serializeTx c ms sg ix pid) at hR
  rw [hR, hOp]
  rfl

private theorem dispatch_op8_eq {c : Chain} {ms : List TxAccMeta} {sg : List Pubkey}
    {ix : ByteArray} {pid : Pubkey} (S : LocalTxSetup c ms sg ix pid)
    (hPos : 0 < ix.size) (hOp : byteArrayRead ix 0 = IxOp.depositInsurance) :
    Percolator.Core.dispatch ACC_MEM_LO (serializeTx c ms sg ix pid) =
      handleDepositInsurance ACC_MEM_LO (serializeTx c ms sg ix pid) := by
  have hR := Percolator.Verify.PromiseCoreWindDownCranksFwd.dispatch_route S hPos
  change Percolator.Core.dispatch ACC_MEM_LO (serializeTx c ms sg ix pid) =
    Percolator.Verify.TypedChainComposition.route (byteArrayRead ix 0) ACC_MEM_LO (serializeTx c ms sg ix pid) at hR
  rw [hR, hOp]
  rfl

private theorem cash_withFrame_empty (c : Chain) (ms : List TxAccMeta) (sg : List Pubkey)
    (ix : ByteArray) (pid : Pubkey) :
    withFrame .empty (serializeTxWithCpi c ms sg ix pid defaultCpiHandler) = serializeTx c ms sg ix pid :=
  rfl

private theorem cash_vaultLive_to_transferFunds {c : Chain} {ms : List TxAccMeta}
    (hL : VaultLive c ms) : ExitViewAuto.TransferFunds c ms :=
  ⟨hL.1, hL.2⟩

private theorem cash_dirty_join {c : Chain} {ms : List TxAccMeta} {sg : List Pubkey}
    {ix : ByteArray} {pid : Pubkey} {b : TxSlotBundle c ms sg ix pid 7} {i j : Fin 7}
    {s₀ s₁ s₂ : SvmState}
    (h₁ : MemStackOr s₀ s₁ (TxCommitFrame.dirtyData b [i]))
    (h₂ : MemStackOr s₁ s₂ (TxCommitFrame.dirtyData b [j])) :
    MemStackOr s₀ s₂ (TxCommitFrame.dirtyData b [i, j]) :=
  (h₁.weaken fun _ ⟨k, hk, hx⟩ =>
    ⟨k, List.mem_singleton.mp hk ▸ List.mem_cons_self, hx⟩).trans_same
    (h₂.weaken fun _ ⟨k, hk, hx⟩ =>
      ⟨k, List.mem_singleton.mp hk ▸ List.mem_cons_of_mem _ List.mem_cons_self, hx⟩)

private theorem defaultCpi_spl_auth {mem mem' : UInt64 → UInt8} {inv : CpiInvocation}
    {src mint dst auth : CpiAccountInfo} {rest : List CpiAccountInfo}
    (hProg : isSplTokenV1Inv mem inv) (hLen : inv.dataLen ≥ 10) (hOp : mem inv.dataPtr = 12)
    (hRes : resolveDefaultCpiInfos mem inv = some (src :: mint :: dst :: auth :: rest))
    (hOk : defaultCpiHandler mem inv = (0, mem')) :
    (memEq32 mem (src.dataPtr + 32) auth.keyPtr = true ∧
      (memReadU32 mem (src.dataPtr + 72) ≠ 1 ∨ memEq32 mem (src.dataPtr + 76) auth.keyPtr ≠ true)) ∨
      (memReadU32 mem (src.dataPtr + 72) = 1 ∧ memEq32 mem (src.dataPtr + 76) auth.keyPtr = true ∧
       memReadU64 mem (inv.dataPtr + 1) ≤ memReadU64 mem (src.dataPtr + 121)) := by
  rcases hProg with ⟨hw0, hw1, hw2, hw3⟩
  have hNotSys : ((memReadU64 mem inv.progKeyPtr ||| memReadU64 mem (inv.progKeyPtr + 8) |||
      memReadU64 mem (inv.progKeyPtr + 16) ||| memReadU64 mem (inv.progKeyPtr + 24)) == 0) = false := by
    rw [hw0, hw1, hw2, hw3]
    decide
  have hIsTok :
      (memReadU64 mem inv.progKeyPtr == 0x93a165d7e1f6dd06 &&
       memReadU64 mem (inv.progKeyPtr + 8) == 0xac79ebce46e1cbd9 &&
       memReadU64 mem (inv.progKeyPtr + 16) == 0x91375b5fed85b41c &&
       memReadU64 mem (inv.progKeyPtr + 24) == 0xa900ff7e85f58c3a) = true := by
    rw [hw0, hw1, hw2, hw3]
    decide
  have hL1 : ¬ inv.dataLen < 1 := by
    have h10 := UInt64.le_iff_toNat_le.mp hLen
    have h1t : (1 : UInt64).toNat = 1 := rfl
    have h10t : (10 : UInt64).toNat = 10 := rfl
    intro hlt
    have := UInt64.lt_iff_toNat_lt.mp hlt
    omega
  have hL10 : ¬ inv.dataLen < 10 := UInt64.not_lt.mpr hLen
  unfold defaultCpiHandler at hOk
  simp only [hNotSys, hIsTok, hL1, hL10, hOp, hRes, Bool.false_eq_true, ↓reduceIte,
    show ((12 : UInt8) == 3) = false by decide, show ((12 : UInt8) == 12) = true by decide] at hOk
  by_cases hM : (!memEq32 mem mint.ownerPtr inv.progKeyPtr || !(mint.dataLen == 82) ||
      mem (mint.dataPtr + 45) != 1 || mem (mint.dataPtr + 44) != mem (inv.dataPtr + 9) ||
      !memEq32 mem src.dataPtr mint.keyPtr) = true
  · rw [ite_eq_left hM] at hOk
    cases hOk
  · rw [ite_eq_right hM] at hOk
    by_cases hV : (!(cpiCalleeIsWritable mem inv 0 src && cpiCalleeIsWritable mem inv 2 dst &&
        cpiCalleeIsSigner mem inv 3 auth && memEq32 mem src.ownerPtr inv.progKeyPtr &&
        memEq32 mem dst.ownerPtr inv.progKeyPtr && (src.dataLen == 165) && (dst.dataLen == 165) &&
        (mem (src.dataPtr + 108) == 1) && (mem (dst.dataPtr + 108) == 1) &&
        memEq32 mem src.dataPtr dst.dataPtr)) = true
    · rw [ite_eq_left hV] at hOk
      cases hOk
    · rw [ite_eq_right hV] at hOk
      by_cases hNat : ((memReadU32 mem (src.dataPtr + 109) != 0) !=
          (memReadU32 mem (dst.dataPtr + 109) != 0)) = true
      · rw [ite_eq_left hNat] at hOk
        cases hOk
      · rw [ite_eq_right hNat] at hOk
        by_cases hChk : (if (memReadU32 mem (src.dataPtr + 72) == 1 &&
            memEq32 mem (src.dataPtr + 76) auth.keyPtr) = true
          then decide (memReadU64 mem (src.dataPtr + 121) ≥ memReadU64 mem (inv.dataPtr + 1))
          else memEq32 mem (src.dataPtr + 32) auth.keyPtr) = true
        · by_cases hD : (memReadU32 mem (src.dataPtr + 72) == 1 &&
              memEq32 mem (src.dataPtr + 76) auth.keyPtr) = true
          · rw [ite_eq_left hD] at hChk
            simp only [Bool.and_eq_true, beq_iff_eq] at hD
            exact Or.inr ⟨hD.1, hD.2, of_decide_eq_true hChk⟩
          · rw [ite_eq_right hD] at hChk
            have hNotD : memReadU32 mem (src.dataPtr + 72) ≠ 1 ∨
                memEq32 mem (src.dataPtr + 76) auth.keyPtr ≠ true := by
              by_cases h1 : memReadU32 mem (src.dataPtr + 72) = 1
              · right
                intro h2
                exact hD (by simp [h1, h2])
              · exact Or.inl h1
            exact Or.inl ⟨hChk, hNotD⟩
        · have hF : (if (memReadU32 mem (src.dataPtr + 72) == 1 &&
              memEq32 mem (src.dataPtr + 76) auth.keyPtr) = true
            then decide (memReadU64 mem (src.dataPtr + 121) ≥ memReadU64 mem (inv.dataPtr + 1))
            else memEq32 mem (src.dataPtr + 32) auth.keyPtr) = false := Bool.eq_false_iff.mpr hChk
          rw [hF] at hOk
          simp only [Bool.not_false, ↓reduceIte] at hOk
          cases hOk

private theorem cash_spl_auth_of_xfer {c : Chain} {ms : List TxAccMeta} {sg : List Pubkey}
    {ix : ByteArray} {pid : Pubkey} {b : TxSlotBundle c ms sg ix pid 7}
    (nd : ∀ i, b.nonDup i = true) (hTok : b.key 6 = splTokenProgId)
    {amt : UInt64} {dec : UInt8} {sCpi : SvmState}
    (hXfer : CPI.tokenTransferChecked (b.slotPtr 6) (b.slotPtr 3) (b.slotPtr 4) (b.slotPtr 5) (b.slotPtr 2)
      amt dec (serializeTx c ms sg ix pid) = .ok () sCpi) :
    ((b.acct 3).splOwner = b.key 2 ∧
      ((b.acct 3).splDelegateOpt ≠ 1 ∨ (b.acct 3).splDelegate ≠ b.key 2)) ∨
      ((b.acct 3).splDelegateOpt = 1 ∧ (b.acct 3).splDelegate = b.key 2 ∧
       amt ≤ (b.acct 3).splDelegatedAmount) := by
  let s0 := serializeTx c ms sg ix pid
  have hCtx := AgaveAuto.TransferContext.of_bundle
    (b := b) (dirty := []) ⟨6, 3, 4, 5, 2, nd 6, nd 3, nd 4, nd 5, nd 2, by decide, hTok⟩ (s := s0) (fun _ _ => rfl)
  have geo := (SplTransferAuto.TransferGeometry.of_context hCtx).1
  have hDef : CPI.tokenTransferChecked (b.slotPtr 6) (b.slotPtr 3) (b.slotPtr 4) (b.slotPtr 5) (b.slotPtr 2)
      amt dec s0 =
      (do
        let accs4 ← stackAlloc 32
        storeU64 accs4 0 (b.slotPtr 3)
        storeU64 accs4 8 (b.slotPtr 4)
        storeU64 accs4 16 (b.slotPtr 5)
        storeU64 accs4 24 (b.slotPtr 2)
        SplTokenSpecs.mirrorExecTransferChecked (b.slotPtr 6) accs4 amt dec 0) s0 := rfl
  rw [hDef] at hXfer
  rcases (bind_ok_iff ..).mp hXfer with ⟨a, s1, hAlloc, hXfer⟩
  have hStackLt64 : STACK_MEM_HI.toNat < 2 ^ 64 := by decide
  have hSpEq : s0.stackSp = STACK_MEM_HI := rfl
  have hSpLo : 376 ≤ s0.stackSp.toNat := hSpEq ▸ (by decide)
  have hSpHi : s0.stackSp.toNat ≤ STACK_MEM_HI.toNat := hSpEq ▸ Nat.le_refl _
  have h32 : (32 : UInt64).toNat = 32 := rfl
  have ⟨hA4, hA4Hi, hs1⟩ := SplTokenSpecs.stackAlloc_ok (n := 32) (by decide) (by omega) hAlloc
  rcases (bind_ok_iff ..).mp hXfer with ⟨_, s2, hW0, hXfer⟩
  have hs2 := SplTokenSpecs.storeU64_ok_elim hW0
  rcases (bind_ok_iff ..).mp hXfer with ⟨_, s3, hW1, hXfer⟩
  have hs3 := SplTokenSpecs.storeU64_ok_elim hW1
  rcases (bind_ok_iff ..).mp hXfer with ⟨_, s4, hW2, hXfer⟩
  have hs4 := SplTokenSpecs.storeU64_ok_elim hW2
  rcases (bind_ok_iff ..).mp hXfer with ⟨_, sA, hW3, hExec⟩
  have hsA := SplTokenSpecs.storeU64_ok_elim hW3
  have hsAEq : sA = writePubkey s1 a ⟨b.slotPtr 3, b.slotPtr 4, b.slotPtr 5, b.slotPtr 2⟩ := by
    rw [hsA, hs4, hs3, hs2, u64_add_0]
    rfl
  have hS4 := SplTokenSpecs.store4_u64_spec (a := a) (v0 := b.slotPtr 3) (v1 := b.slotPtr 4)
    (v2 := b.slotPtr 5) (v3 := b.slotPtr 2) (s := s1) (by omega)
  have hAbvA : ∀ x : UInt64, ACC_MEM_LO.toNat ≤ x.toNat → sA.mem x = s0.mem x := fun x hx => by
    rw [hsAEq, SplTokenSpecs.stack_preserves_above_accLo (by omega) hS4.2.2.2.2 x hx, hs1]
  have hSpA : sA.stackSp = a := by
    rw [hsAEq, hs1]
    rfl
  have hHandA : sA.cpiHandler = defaultCpiHandler := by
    rw [hsAEq, hs1]
    rfl
  have hTokLo : ACC_MEM_LO.toNat ≤ (b.slotPtr 6).toNat := geo.tokenLo
  have hTokE : (b.slotPtr 6).toNat + 88 < 2 ^ 64 := geo.tokenEnd
  have hSrcLo : ACC_MEM_LO.toNat ≤ (b.slotPtr 3).toNat := geo.srcLo
  have hSrcE : (b.slotPtr 3).toNat + 88 + (s0.readU64 (b.slotPtr 3 + ABI.accDataLenOffset)).toNat + 10240 < 2 ^ 64 :=
    geo.srcEnd
  have hDstLo : ACC_MEM_LO.toNat ≤ (b.slotPtr 5).toNat := geo.dstLo
  have hDstE : (b.slotPtr 5).toNat + 88 + (s0.readU64 (b.slotPtr 5 + ABI.accDataLenOffset)).toNat + 10240 < 2 ^ 64 :=
    geo.dstEnd
  have hAuthLo : ACC_MEM_LO.toNat ≤ (b.slotPtr 2).toNat := geo.authorityLo
  have hAuthE : (b.slotPtr 2).toNat + 88 < 2 ^ 64 := geo.authorityEnd
  have hTokIdA : accKey sA (b.slotPtr 6) = splTokenProgId :=
    (SplTokenSpecs.key_eq_abv _ hTokLo hTokE hAbvA).trans geo.tokenId
  obtain ⟨sPrep, _, _, proposedMem, _, _, _, hAboveEq, _, _, _, _, _, _, _, _, _, hInvDP, hInvDL, hOp12, hAmt,
    hInvInfos, ⟨hInvMPtr, hInvMLen, hMPtrNe0, hMR0, hMR1, hMR2, hMR3⟩, hProgSpl, _, hDefOk, _⟩ :=
    SplTokenSpecs.mirrorExecTransferChecked_base (defaultCpiHandler_satisfies_cpiPolicyAgave pid)
      (source := b.slotPtr 3) (mint := b.slotPtr 4) (dest := b.slotPtr 5) (authority := b.slotPtr 2)
      hHandA (by
        rw [hSpA]
        omega)
      (by
        rw [hSpA]
        omega)
      (hsAEq ▸ hS4.1) (hsAEq ▸ hS4.2.1) (hsAEq ▸ hS4.2.2.1) (hsAEq ▸ hS4.2.2.2.1)
      hTokLo (by omega) hTokIdA hSrcLo (by omega) hDstLo (by omega) hExec
  obtain ⟨dst', auth', _, _, _, _, hAuthKey, hInvRes⟩ :=
    SplTokenSpecs.resolveDefaultCpiInfos_splTransferChecked_of_metas4 sPrep.mem proposedMem _ _ _ _ _
      hProgSpl
      (by
        rw [hInvDL]
        decide)
      (by
        rw [hInvDP]
        exact hOp12)
      hInvInfos hInvMLen hMPtrNe0
      (by
        rw [hInvMPtr]
        exact hMR0)
      (by
        rw [hInvMPtr]
        exact hMR1)
      (by
        rw [hInvMPtr]
        exact hMR2)
      (by
        rw [hInvMPtr]
        exact hMR3)
      hDefOk
  have hTC := defaultCpiHandler_splTransferChecked_ok sPrep.mem proposedMem _ _ _ dst' auth' []
    hProgSpl
    (by
      rw [hInvDL]
      decide)
    (by
      rw [hInvDP]
      exact hOp12)
    hInvRes hDefOk
  have hSrcLenS0 : s0.readU64 (b.slotPtr 3 + ABI.accDataLenOffset) = 165 := by
    have hL : sA.readU64 (b.slotPtr 3 + ABI.accDataLenOffset) = 165 := hTC.2.2.2.2.2.2.1
    have h80 : (b.slotPtr 3 + ABI.accDataLenOffset).toNat = (b.slotPtr 3).toNat + 80 := by
      have : ABI.accDataLenOffset.toNat = 80 := rfl
      rw [u64_add_toNat_noWrap (by omega), this]
    rw [← SplTokenSpecs.u64_eq_abv _ (by omega) (by omega) hAbvA]
    exact hL
  have hSrcSz : (b.acct 3).data.size = 165 :=
    (AgaveAuto.readAccDataLen_of_dataFrame (b := b) (dirty := []) (s := s0) (fun _ _ => rfl) (nd 3)).symm.trans
      (congrArg UInt64.toNat hSrcLenS0)
  have hRaw := defaultCpi_spl_auth hProgSpl
    (by
      rw [hInvDL]
      decide)
    (by
      rw [hInvDP]
      exact hOp12)
    hInvRes hDefOk
  rw [hInvDP, hAmt] at hRaw
  have hAbv0 : ∀ x : UInt64, ACC_MEM_LO.toNat ≤ x.toNat → sPrep.mem x = s0.mem x :=
    fun x hx => (hAboveEq x hx).trans (hAbvA x hx)
  have hSrcD : (AccountView.dataPtr (b.slotPtr 3)).toNat = (b.slotPtr 3).toNat + 88 :=
    dataPtr_toNat_of_lt (by omega)
  have hSrc165 : (b.slotPtr 3).toNat + 253 < 2 ^ 64 := by
    rw [hSrcLenS0] at hSrcE
    have : (165 : UInt64).toNat = 165 := rfl
    omega
  have hAuthKey0 : readPubkey sPrep auth'.keyPtr = b.key 2 := by
    have hEq := (memEq32_iff_readPubkey sPrep auth'.keyPtr (AccountView.keyPtr (b.slotPtr 2))).mp hAuthKey
    have hK2 := SplTokenSpecs.key_eq_abv (b.slotPtr 2) hAuthLo hAuthE hAbv0
    exact hEq.trans (hK2.trans (b.slot_info (nd 2)).2.2.2.1)
  have hFacts3 := ConstructiveChainAuto.slotFacts b (k := 3) (by decide) (nd 3)
  have hSrcSz3 : (b.acct ⟨3, by decide⟩).data.size = 165 := hSrcSz
  have h72N : (72 : UInt64).toNat = 72 := rfl
  have h76N : (76 : UInt64).toNat = 76 := rfl
  have h121N : (121 : UInt64).toNat = 121 := rfl
  have h72 : (b.dataPtr 3 + 72).toNat = (b.slotPtr 3).toNat + 160 := by
    change (AccountView.dataPtr (b.slotPtr 3) + 72).toNat = _
    rw [u64_add_toNat_noWrap (by omega), hSrcD, h72N]
  have h76 : (b.dataPtr 3 + 76).toNat = (b.slotPtr 3).toNat + 164 := by
    change (AccountView.dataPtr (b.slotPtr 3) + 76).toNat = _
    rw [u64_add_toNat_noWrap (by omega), hSrcD, h76N]
  have h121 : (b.dataPtr 3 + 121).toNat = (b.slotPtr 3).toNat + 209 := by
    change (AccountView.dataPtr (b.slotPtr 3) + 121).toNat = _
    rw [u64_add_toNat_noWrap (by omega), hSrcD, h121N]
  have hOptEq : sPrep.readU32 (b.dataPtr 3 + 72) = (b.acct 3).splDelegateOpt :=
    (SplTokenSpecs.u32_eq_abv _ (by omega) (by omega) hAbv0).trans
      (hFacts3.readU32 72 (by
        rw [hSrcSz3]
        decide))
  have hDelPkEq : readPubkey sPrep (b.dataPtr 3 + 76) = (b.acct 3).splDelegate :=
    (SplTokenSpecs.pk_eq_abv _ (by omega) (by omega) hAbv0).trans
      (hFacts3.readPubkey 76 (by
        rw [hSrcSz3]
        decide))
  rcases hRaw with ⟨hOwn, hNotDel⟩ | ⟨hOpt, hDel, hDelAmt⟩
  · left
    have h1 := (memEq32_iff_readPubkey sPrep _ _).mp hOwn
    have h32 : (AccountView.dataPtr (b.slotPtr 3) + 32).toNat = (b.slotPtr 3).toNat + 120 := by
      rw [u64_add_toNat_noWrap (by omega), hSrcD]
      rfl
    have h2 : readPubkey sPrep (AccountView.dataPtr (b.slotPtr 3) + 32) =
        readPubkey s0 (AccountView.dataPtr (b.slotPtr 3) + 32) :=
      SplTokenSpecs.pk_eq_abv _ (by omega) (by omega) hAbv0
    have h3 : readPubkey s0 (b.dataPtr 3 + 32) = (b.acct 3).splOwner :=
      hFacts3.readPubkey 32 (by
        rw [hSrcSz3]
        decide)
    refine ⟨h3.symm.trans (h2.symm.trans (h1.trans hAuthKey0)), ?_⟩
    rcases hNotDel with hOptNe | hDelNe
    · exact Or.inl (fun h => hOptNe (hOptEq.trans h))
    · exact Or.inr (fun h => hDelNe ((memEq32_iff_readPubkey sPrep _ _).mpr
        (hDelPkEq.trans (h.trans hAuthKey0.symm))))
  · right
    have hAmt0 : amt ≤ (b.acct 3).splDelegatedAmount := by
      have h1 : sPrep.readU64 (b.dataPtr 3 + 121) = s0.readU64 (b.dataPtr 3 + 121) :=
        SplTokenSpecs.u64_eq_abv _ (by omega) (by omega) hAbv0
      have h2 : s0.readU64 (b.dataPtr 3 + 121) = (b.acct 3).splDelegatedAmount :=
        hFacts3.readU64 121 (by
          rw [hSrcSz3]
          decide)
      rw [← h2, ← h1]
      exact hDelAmt
    exact ⟨hOptEq.symm.trans hOpt,
      hDelPkEq.symm.trans (((memEq32_iff_readPubkey sPrep _ _).mp hDel).trans hAuthKey0), hAmt0⟩

private theorem depositCollateral_prefix_extract {c : Chain} {ms : List TxAccMeta} {sg : List Pubkey}
    {ix : ByteArray} {pid : Pubkey} {post : SvmState}
    (S : LocalTxSetup c ms sg ix pid) (hLive : VaultLive c ms) (hNe22 : pid ≠ splToken2022ProgId)
    (hPos : 0 < ix.size) (hOp : byteArrayRead ix 0 = IxOp.depositCollateral)
    (hRun : Percolator.Core.dispatch ACC_MEM_LO (serializeTx c ms sg ix pid) = .ok () post) :
    ∃ (b : TxSlotBundle c ms sg ix pid 7) (sCpi : SvmState),
      9 ≤ ix.size ∧ b.key 2 ∈ sg ∧
      metaIsWritable ms (b.key 0) = true ∧ metaIsWritable ms (b.key 1) = true ∧
      (b.acct 0).data.size = Dex.size.toNat ∧ (b.acct 0).owner = pid ∧
      byteArrayReadU32 (b.acct 0).data 0 = MAGIC_DEX ∧
      (b.acct 1).data.size = PflOff.size.toNat ∧ (b.acct 1).owner = pid ∧
      byteArrayReadU32 (b.acct 1).data 0 = MAGIC_PORTFOLIO ∧
      b.key 0 ≠ b.key 1 ∧ b.key 3 ≠ b.key 5 ∧
      let amt := byteArrayReadU64 ix 1
      let d0 := Dex.readBytes (b.acct 0).data
      let p0 := PortfolioHeader.readBytes (b.acct 1).data
      p0.dex = b.key 0 ∧
      (b.key 6 = splTokenProgId ∨ b.key 6 = splToken2022ProgId) ∧
      d0.quoteMint = b.key 4 ∧ d0.vaultPda = b.key 5 ∧
      (b.acct 4).owner = b.key 6 ∧ (b.acct 5).owner = b.key 6 ∧
      0 < amt ∧
      d0.vaultBalance.toNat + amt.toNat < 2 ^ 64 ∧
      d0.totalCapital.toNat + amt.toNat < 2 ^ 64 ∧
      p0.capital.toNat + amt.toNat < 2 ^ 64 ∧
      CPI.tokenTransferChecked (b.slotPtr 6) (b.slotPtr 3) (b.slotPtr 4) (b.slotPtr 5) (b.slotPtr 2)
        amt d0.decimals (serializeTx c ms sg ix pid) = .ok () sCpi ∧
      (b.key 6 = splTokenProgId →
        ((b.acct 3).splOwner = b.key 2 ∧
          ((b.acct 3).splDelegateOpt ≠ 1 ∨ (b.acct 3).splDelegate ≠ b.key 2)) ∨
          ((b.acct 3).splDelegateOpt = 1 ∧ (b.acct 3).splDelegate = b.key 2 ∧
           amt ≤ (b.acct 3).splDelegatedAmount)) ∧
      post = depositCollateralHandler.toCpiUpdate2.midState S.slots (prefixIndex 7 b.hLen) sCpi
        [(Dex.vaultBalanceOff, d0.vaultBalance + amt), (Dex.totalCapitalOff, d0.totalCapital + amt)]
        [(PortfolioHeader.capitalOff, p0.capital + amt)] := by
  have hH : handleDepositCollateral ACC_MEM_LO
      (withFrame .empty (serializeTxWithCpi c ms sg ix pid defaultCpiHandler)) = .ok () post := by
    rw [cash_withFrame_empty, ← dispatch_op6_eq S hPos hOp]
    exact hRun
  unfold handleDepositCollateral at hH
  simp only [VaultTransferAccs.unpack, unpack7, bind_assoc, pure_bind] at hH
  obtain ⟨b, nd, hH⟩ := peel_vault_prefix (ctx := .empty) (pid := pid) (hCpi := defaultCpiHandler) S.bounds hH
  obtain ⟨len, hH⟩ := SvmPeel.bind_require_ok hH
  have hLenNat : 9 ≤ ix.size := by
    have h9 := UInt64.le_iff_toNat_le.mp (of_decide_eq_true len)
    dsimp only at h9
    have hIxFit : ix.size < UInt64.size := by
      have := S.bounds.2.2
      change ix.size < 2 ^ 64
      omega
    rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt hIxFit] at h9
    exact h9
  obtain ⟨sig, wd, wa, hH⟩ := vaultFlags (ctx := .empty) (hCpi := defaultCpiHandler) b nd hH
  obtain ⟨d, fd, hH⟩ := checkedStateSlot (nd 0) wd (by decide) hH
  obtain ⟨aFull, fa, hH⟩ := checkedStateSlot (nd 1) wa (by decide) hH
  let a := portfolioHeaderSlot aFull
  obtain ⟨hLink, hH⟩ := PeelFrameAuto.bind_requireKeyEq_ok hH
  obtain ⟨auth, hH⟩ := checkedTransfer nd vaultSlots sig (by decide) hH
  obtain ⟨hpos, hH⟩ := checkedAmount b (of_decide_eq_true len) hH
  svm_step_one hH
  obtain ⟨⟨⟩, sCpi, hXfer, hH⟩ := (bind_ok_iff ..).mp hH
  obtain ⟨_, sv, vd, ovV, fv, _, hAddV, hH⟩ := fieldStep (nd 0) d hH
    (fun v t => Dex.read_after_add_vaultBalance (b.dataPtr 0) _ v _ t d.span)
  obtain ⟨_, sc, cd, ovC, fc, _, hAddC, hH⟩ := fieldStep (nd 0) d hH
    (fun v t => Dex.read_after_add_totalCapital (b.dataPtr 0) _ v _ t d.span)
  obtain ⟨_, sp, pd, ovP, fp, _, hAddP, hH⟩ := fieldStep (nd 1) a hH
    (fun v t => PortfolioHeader.read_after_add_capital _ _ v _ t a.span)
  obtain ⟨_, rfl⟩ := (pure_ok_iff ..).mp hH
  have fdc := fv.trans_same fc
  have postD := d.keep (svm_codec Dex) (nd 0) fp (by decide)
  have midP := a.keep (svm_codec PortfolioHeader) (nd 1) fdc (by decide)
  dsimp only [Fin.val_zero, Fin.val_one] at postD midP vd cd pd ovV ovC ovP
  have hPre := pre_gen (svm_codec PortfolioHeader) nd d a fd fa
  obtain ⟨_, _, preD, preP, _, _⟩ := deposit_unified (fr := .empty)
    (svm_codec PortfolioHeader) b nd d a
    (du := fun d => { d with vaultBalance := d.vaultBalance + byteArrayReadU64 ix 1,
                             totalCapital := d.totalCapital + byteArrayReadU64 ix 1 })
    (au := fun p => { p with capital := p.capital + byteArrayReadU64 ix 1 })
    (cash_vaultLive_to_transferFunds hLive) auth (defaultCpiHandler_satisfies_cpiPolicyAgave pid)
    hNe22 hXfer (cash_dirty_join fdc fp) (by decide) (by rw [postD, cd, vd])
    (pd.trans (by rw [midP])) (fun _ _ => by grind [Conserves])
  have hRdD : Dex.read b.sPre (b.dataPtr 0) = Dex.readBytes (b.acct 0).data := hPre.dexRead.symm
  have hRdP : PortfolioHeader.read b.sPre (b.dataPtr 1) = PortfolioHeader.readBytes (b.acct 1).data :=
    hPre.stRead.symm
  have hD01 : b.key 0 ≠ b.key 1 := b.key_ne (by decide) (nd 0) (nd 1)
  have hD35 : b.key 3 ≠ b.key 5 := auth.distinctTokenAccounts
  have hLinkEq : (PortfolioHeader.readBytes (b.acct 1).data).dex = b.key 0 := by
    rw [← hRdP]
    have hk0 : readPubkey (b.sPreCpi defaultCpiHandler) (AccountView.keyPtr (b.slotPtr 0)) = b.key 0 :=
      (b.sPreCpi_readPubkey defaultCpiHandler _).trans (b.slot_info (nd 0)).2.2.2.1
    have hDexR : readPubkey (b.sPreCpi defaultCpiHandler) (PortfolioHeader.ptr_dex (b.dataPtr 1)) =
        (PortfolioHeader.read b.sPre (b.dataPtr 1)).dex :=
      b.sPreCpi_readPubkey defaultCpiHandler _
    exact (hDexR.symm.trans hLink.symm).trans hk0
  have hMintEq : (Dex.readBytes (b.acct 0).data).quoteMint = b.key 4 := hRdD ▸ auth.quoteMint.symm
  have hVaultEq : (Dex.readBytes (b.acct 0).data).vaultPda = b.key 5 := hRdD ▸ auth.vault.symm
  have hDecPre : (Dex.read b.sPre (b.dataPtr 0)).decimals = (Dex.readBytes (b.acct 0).data).decimals :=
    congrArg Dex.decimals hRdD
  have hXfer' : CPI.tokenTransferChecked (b.slotPtr 6) (b.slotPtr 3) (b.slotPtr 4) (b.slotPtr 5)
      (b.slotPtr 2) (byteArrayReadU64 ix 1) (Dex.readBytes (b.acct 0).data).decimals
      (serializeTx c ms sg ix pid) = .ok () sCpi := by
    rw [← hDecPre]
    exact hXfer
  have hVbFit : (Dex.readBytes (b.acct 0).data).vaultBalance.toNat + (byteArrayReadU64 ix 1).toNat < 2 ^ 64 := by
    rw [← hRdD, ← preD]
    exact ovV
  have hTcFit : (Dex.readBytes (b.acct 0).data).totalCapital.toNat + (byteArrayReadU64 ix 1).toNat < 2 ^ 64 := by
    have hTcEq : (Dex.read sv (b.dataPtr 0)).totalCapital = (Dex.readBytes (b.acct 0).data).totalCapital := by
      rw [vd, preD, hRdD]
    rwa [← hTcEq]
  have hCapFit :
      (PortfolioHeader.readBytes (b.acct 1).data).capital.toNat + (byteArrayReadU64 ix 1).toNat < 2 ^ 64 := by
    have preP' : PortfolioHeader.read sCpi (b.dataPtr 1) = PortfolioHeader.read b.sPre (b.dataPtr 1) := preP
    rw [← hRdP, ← preP', ← midP]
    exact ovP
  obtain ⟨_, hValV, _, hSvEq⟩ := (addU64AtErr_ok_iff ..).mp hAddV
  obtain ⟨_, hValC, _, hScEq⟩ := (addU64AtErr_ok_iff ..).mp hAddC
  obtain ⟨_, hValP, _, hSpEq⟩ := (addU64AtErr_ok_iff ..).mp hAddP
  have hReadV : sCpi.readU64 (b.dataPtr 0 + Dex.vaultBalanceOff) = (Dex.readBytes (b.acct 0).data).vaultBalance :=
    congrArg Dex.vaultBalance (preD.trans hRdD)
  have hReadC : sv.readU64 (b.dataPtr 0 + Dex.totalCapitalOff) = (Dex.readBytes (b.acct 0).data).totalCapital := by
    rw [← hRdD, ← preD]
    exact congrArg Dex.totalCapital vd
  have hReadP : sc.readU64 (b.dataPtr 1 + PortfolioHeader.capitalOff) =
      (PortfolioHeader.readBytes (b.acct 1).data).capital := by
    have preP' : PortfolioHeader.read sCpi (b.dataPtr 1) = PortfolioHeader.read b.sPre (b.dataPtr 1) := preP
    exact congrArg PortfolioHeader.capital (midP.trans (preP'.trans hRdP))
  have hPostEq : post = depositCollateralHandler.toCpiUpdate2.midState S.slots (prefixIndex 7 b.hLen) sCpi
      [(Dex.vaultBalanceOff, (Dex.readBytes (b.acct 0).data).vaultBalance + byteArrayReadU64 ix 1),
       (Dex.totalCapitalOff, (Dex.readBytes (b.acct 0).data).totalCapital + byteArrayReadU64 ix 1)]
      [(PortfolioHeader.capitalOff, (PortfolioHeader.readBytes (b.acct 1).data).capital + byteArrayReadU64 ix 1)] := by
    have hD0Eq : S.slots.dataPtr (prefixIndex 7 b.hLen 0) = b.dataPtr 0 := rfl
    have hD1Eq : S.slots.dataPtr (prefixIndex 7 b.hLen 1) = b.dataPtr 1 := rfl
    simp only [Query.CpiUpdate2.midState, VerifiedCpiHandler2.toCpiUpdate2, depositCollateralHandler,
      Contract.writeWords, hD0Eq, hD1Eq]
    rw [hSpEq, hValP]
    dsimp only
    change sc.writeU64 (b.dataPtr 1 + PortfolioHeader.capitalOff)
      (sc.readU64 (b.dataPtr 1 + PortfolioHeader.capitalOff) + byteArrayReadU64 ix 1) = _
    rw [hReadP, hScEq, hValC]
    change (sv.writeU64 (b.dataPtr 0 + Dex.totalCapitalOff)
      (sv.readU64 (b.dataPtr 0 + Dex.totalCapitalOff) + byteArrayReadU64 ix 1)).writeU64 _ _ = _
    rw [hReadC, hSvEq, hValV]
    change ((sCpi.writeU64 (b.dataPtr 0 + Dex.vaultBalanceOff)
      (sCpi.readU64 (b.dataPtr 0 + Dex.vaultBalanceOff) + byteArrayReadU64 ix 1)).writeU64 _ _).writeU64 _ _ = _
    rw [hReadV]
  exact ⟨b, sCpi, hLenNat, sig, wd, wa, fd.1, fd.2.1, fd.2.2, fa.1, fa.2.1, fa.2.2,
    hD01, hD35, hLinkEq, auth.tokenProgram, hMintEq, hVaultEq, auth.mintOwner, auth.vaultOwner,
    hpos, hVbFit, hTcFit, hCapFit, hXfer', fun hTok => cash_spl_auth_of_xfer nd hTok hXfer', hPostEq⟩

/-- **True `VerifiedCpiHandler2` Refinement to REAL `Percolator.Core.dispatch` (Op 6):**
    Every passing execution of REAL `Percolator.Core.dispatch` on Op 6 (`IxOp.depositCollateral`)
    satisfies `depositCollateralHandler.eval x c.slot = .ok (r, res, fs₁, fs₂)`, executes the exact
    user-signed SPL `TransferChecked` continuation `depositCollateralHandler.after` on
    `serializeTx c ms sg ix pid` yielding `sCpi`, equals
    `post = depositCollateralHandler.toCpiUpdate2.midState S.slots idx sCpi fs₁ fs₂`, and commits
    the exact `Dex`, `Portfolio` (8 legs untouched), and SPL Token v1 post-states. -/
theorem depositCollateral_handler_refines_dispatch {c : Chain} {ms : List TxAccMeta}
    {sg : List Pubkey} {ix : ByteArray} {pid : Pubkey} {post : SvmState}
    (S : LocalTxSetup c ms sg ix pid) (hLive : VaultLive c ms) (hNe22 : pid ≠ splToken2022ProgId)
    (hPos : 0 < ix.size) (hOp : byteArrayRead ix 0 = IxOp.depositCollateral)
    (hRun : Percolator.Core.dispatch ACC_MEM_LO (serializeTx c ms sg ix pid) = .ok () post) :
    ∃ (hLen : 7 ≤ ms.length) (r : DepositCollateralRead) (res : UInt64 × UInt64 × UInt64)
      (fs₁ fs₂ : Contract.Words) (d' p' : ChainAcct) (sCpi : SvmState),
      let idx := prefixIndex 7 hLen
      let x := Query.inputs c ms sg ix pid idx
      let cur : Query.Cursor (Fin 7) := ⟨fun i => S.slots.slotPtr i.val, S.slots.ixSlice, S.slots.progIdPtr⟩
      depositCollateralHandler.eval x c.slot = .ok (r, res, fs₁, fs₂) ∧
      fs₁ = [(Dex.vaultBalanceOff, res.1), (Dex.totalCapitalOff, res.2.1)] ∧
      fs₂ = [(PortfolioHeader.capitalOff, res.2.2)] ∧
      depositCollateralHandler.after r c.slot res cur (serializeTx c ms sg ix pid) = .ok () sCpi ∧
      post = depositCollateralHandler.toCpiUpdate2.midState S.slots idx sCpi fs₁ fs₂ ∧
      (commitTx c ms sg post).accts (x.key 0) = some d' ∧
      Dex.readBytes d'.data =
        { Dex.readBytes (x.acct 0).data with vaultBalance := res.1, totalCapital := res.2.1 } ∧
      (commitTx c ms sg post).accts (x.key 1) = some p' ∧
      PortfolioHeader.readBytes p'.data =
        { PortfolioHeader.readBytes (x.acct 1).data with capital := res.2.2 } ∧
      (∀ j : Nat, j < MAX_LEGS.toNat → legAt p'.data j = legAt (x.acct 1).data j) ∧
      (x.key 6 = splTokenProgId →
        (((x.acct 3).splOwner = x.key 2 ∧
          ((x.acct 3).splDelegateOpt ≠ 1 ∨ (x.acct 3).splDelegate ≠ x.key 2)) ∨
          ((x.acct 3).splDelegateOpt = 1 ∧ (x.acct 3).splDelegate = x.key 2 ∧
           r.amount ≤ (x.acct 3).splDelegatedAmount)) ∧
        (∃ src', (commitTx c ms sg post).accts (x.key 3) = some src' ∧
          r.amount.toNat ≤ (x.acct 3).splAmount.toNat ∧
          src'.splAmount = (x.acct 3).splAmount - r.amount) ∧
        (∃ v', (commitTx c ms sg post).accts (x.key 5) = some v' ∧
          (x.acct 5).splAmount.toNat + r.amount.toNat < 2 ^ 64 ∧
          v'.splAmount = (x.acct 5).splAmount + r.amount) ∧
        (∀ k a, k ≠ x.key 0 → k ≠ x.key 1 → k ≠ x.key 3 → k ≠ x.key 5 →
          c.accts k = some a → (commitTx c ms sg post).accts k = some a)) := by
  obtain ⟨b, sCpi, hLenIx, hSig, hW0, hW1, hSz0, hO0, hM0, hSz1, hO1, hM1,
    hD01, hD35, hLink, hTokP, hMint, hVault, hMO, hVO, hPosAmt, hVbFit, hTcFit, hCapFit,
    hAfter, hAuthSpl, hPostEq⟩ :=
    depositCollateral_prefix_extract S hLive hNe22 hPos hOp hRun
  have hH : handleDepositCollateral ACC_MEM_LO
      (serializeTxWithCpi c ms sg ix pid defaultCpiHandler) = .ok () post := by
    change handleDepositCollateral ACC_MEM_LO (serializeTx c ms sg ix pid) = .ok () post
    rw [← dispatch_op6_eq S hPos hOp]
    exact hRun
  obtain ⟨b', _, _, _, _, _, hRes, hLegs, _, _⟩ :=
    handleDepositCollateral_complete_noWrap S.bounds (defaultCpiHandler_satisfies_cpiPolicyAgave pid)
      hNe22 (cash_vaultLive_to_transferFunds hLive) hH
  have hLen : 7 ≤ ms.length := b.hLen
  let idx := prefixIndex 7 hLen
  let x := Query.inputs c ms sg ix pid idx
  have hKeyEq' (i : Fin 7) : x.key i = b'.key i := rfl
  have hAcctEq (i : Fin 7) : x.acct i = b.acct i := rfl
  have hAcctEq' (i : Fin 7) : x.acct i = b'.acct i := rfl
  have hSz0U : UInt64.ofNat (x.acct 0).data.size = Dex.size := by
    rw [hAcctEq 0, hSz0]
    rfl
  have hSz1U : UInt64.ofNat (x.acct 1).data.size = PflOff.size := by
    rw [hAcctEq 1, hSz1]
    rfl
  let r : DepositCollateralRead :=
    ⟨ byteArrayReadU64 x.ix 1
    , byteArrayReadU64 (x.acct 0).data Dex.vaultBalanceOff.toNat
    , byteArrayReadU64 (x.acct 0).data Dex.totalCapitalOff.toNat
    , byteArrayReadU64 (x.acct 1).data PortfolioHeader.capitalOff.toNat
    , byteArrayRead (x.acct 0).data Dex.decimalsOff.toNat ⟩
  let res : UInt64 × UInt64 × UInt64 := (r.vaultBal + r.amount, r.totCap + r.amount, r.freeCap + r.amount)
  let fs₁ : Contract.Words := [(Dex.vaultBalanceOff, res.1), (Dex.totalCapitalOff, res.2.1)]
  let fs₂ : Contract.Words := [(PortfolioHeader.capitalOff, res.2.2)]
  have hEval : depositCollateralHandler.eval x c.slot = .ok (r, res, fs₁, fs₂) := by
    rw [depositCollateral_eval_ok_iff]
    exact ⟨hLenIx, hW0, hO0, hSz0U, hM0, hW1, hO1, hSz1U, hM1, decide_eq_true hSig,
      hD01, hD35, hLink, hTokP, hMint, hVault, hMO, hVO, rfl, hPosAmt, hVbFit, hTcFit, hCapFit, rfl, rfl, rfl⟩
  obtain ⟨d', hdFound, _, _, hdRead⟩ := hRes.1.dexCommit
  obtain ⟨p', hpFound, _, _, hpRead⟩ := hRes.1.stateCommit
  obtain ⟨p'', hpFound'', hLegsEq⟩ := hLegs
  rw [← hKeyEq' 1] at hpFound hpFound''
  rw [hpFound] at hpFound''
  cases hpFound''
  refine ⟨hLen, r, res, fs₁, fs₂, d', p', sCpi, hEval, rfl, rfl,
    by exact hAfter,
    by exact hPostEq,
    by simpa only [← hKeyEq' 0] using hdFound,
    by
      rw [← hAcctEq' 0] at hdRead
      exact hdRead,
    hpFound,
    by
      rw [← hAcctEq' 1] at hpRead
      exact hpRead,
    fun j hj => by simpa only [legAt, ← hAcctEq' 1] using hLegsEq j hj,
    fun hTok =>
      let hVp := hRes.2 hTok
      ⟨hAuthSpl hTok, hVp.debit, hVp.credit, hVp.untouched⟩⟩

private theorem depositInsurance_prefix_extract {c : Chain} {ms : List TxAccMeta} {sg : List Pubkey}
    {ix : ByteArray} {pid : Pubkey} {post : SvmState}
    (S : LocalTxSetup c ms sg ix pid) (hLive : VaultLive c ms) (hNe22 : pid ≠ splToken2022ProgId)
    (hPos : 0 < ix.size) (hOp : byteArrayRead ix 0 = IxOp.depositInsurance)
    (hRun : Percolator.Core.dispatch ACC_MEM_LO (serializeTx c ms sg ix pid) = .ok () post) :
    ∃ (b : TxSlotBundle c ms sg ix pid 7) (sCpi : SvmState),
      9 ≤ ix.size ∧ b.key 2 ∈ sg ∧
      metaIsWritable ms (b.key 0) = true ∧ metaIsWritable ms (b.key 1) = true ∧
      metaIsWritable ms (b.key 3) = true ∧ metaIsWritable ms (b.key 5) = true ∧
      (b.acct 0).data.size = Dex.size.toNat ∧ (b.acct 0).owner = pid ∧
      byteArrayReadU32 (b.acct 0).data 0 = MAGIC_DEX ∧
      (b.acct 1).data.size = Market.size.toNat ∧ (b.acct 1).owner = pid ∧
      byteArrayReadU32 (b.acct 1).data 0 = MAGIC_MARKET ∧
      b.key 0 ≠ b.key 1 ∧ b.key 3 ≠ b.key 5 ∧
      let amt := byteArrayReadU64 ix 1
      let d0 := Dex.readBytes (b.acct 0).data
      let m0 := Market.readBytes (b.acct 1).data
      m0.dex = b.key 0 ∧
      (b.key 6 = splTokenProgId ∨ b.key 6 = splToken2022ProgId) ∧
      d0.quoteMint = b.key 4 ∧ d0.vaultPda = b.key 5 ∧
      (b.acct 4).owner = b.key 6 ∧ (b.acct 5).owner = b.key 6 ∧
      (m0.status = STATUS_ACTIVE ∨ m0.status = STATUS_WINDDOWN) ∧
      0 < amt ∧
      m0.insurance.toNat + amt.toNat < 2 ^ 64 ∧
      d0.totalInsurance.toNat + amt.toNat < 2 ^ 64 ∧
      d0.vaultBalance.toNat + amt.toNat < 2 ^ 64 ∧
      CPI.tokenTransferChecked (b.slotPtr 6) (b.slotPtr 3) (b.slotPtr 4) (b.slotPtr 5) (b.slotPtr 2)
        amt d0.decimals (serializeTx c ms sg ix pid) = .ok () sCpi ∧
      post = depositInsuranceHandler.toCpiUpdate2.midState S.slots (prefixIndex 7 b.hLen) sCpi
        [(Market.insuranceOff, m0.insurance + amt)]
        [(Dex.totalInsuranceOff, d0.totalInsurance + amt), (Dex.vaultBalanceOff, d0.vaultBalance + amt)] ∧
      (b.key 6 = splTokenProgId →
        ((b.acct 3).splOwner = b.key 2 ∧
          ((b.acct 3).splDelegateOpt ≠ 1 ∨ (b.acct 3).splDelegate ≠ b.key 2)) ∨
          ((b.acct 3).splDelegateOpt = 1 ∧ (b.acct 3).splDelegate = b.key 2 ∧
           amt ≤ (b.acct 3).splDelegatedAmount)) ∧
      VaultResult (svm_codec Market) b 3 5 4 amt
        (fun d => { d with vaultBalance := d.vaultBalance + amt, totalInsurance := d.totalInsurance + amt })
        (fun m => { m with insurance := m.insurance + amt }) defaultCpiHandler post := by
  have hH : handleDepositInsurance ACC_MEM_LO
      (withFrame .empty (serializeTxWithCpi c ms sg ix pid defaultCpiHandler)) = .ok () post := by
    rw [cash_withFrame_empty, ← dispatch_op8_eq S hPos hOp]
    exact hRun
  unfold handleDepositInsurance at hH
  simp only [VaultTransferAccs.unpack, unpack7, bind_assoc, pure_bind] at hH
  obtain ⟨b, nd, hH⟩ := peel_vault_prefix (ctx := .empty) (pid := pid) (hCpi := defaultCpiHandler) S.bounds hH
  obtain ⟨len, hH⟩ := SvmPeel.bind_require_ok hH
  have hLenNat : 9 ≤ ix.size := by
    have h9 := UInt64.le_iff_toNat_le.mp (of_decide_eq_true len)
    dsimp only at h9
    have hIxFit : ix.size < UInt64.size := by
      have := S.bounds.2.2
      change ix.size < 2 ^ 64
      omega
    rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt hIxFit] at h9
    exact h9
  obtain ⟨sig, wd, wa, hH⟩ := vaultFlags (ctx := .empty) (hCpi := defaultCpiHandler) b nd hH
  obtain ⟨⟨⟩, _, hW3s, hH⟩ := (bind_ok_iff ..).mp hH
  obtain ⟨hw3, hW3eq⟩ := (requireWritable_ok_iff ..).mp hW3s
  subst hW3eq
  obtain ⟨⟨⟩, _, hW5s, hH⟩ := (bind_ok_iff ..).mp hH
  obtain ⟨hw5, hW5eq⟩ := (requireWritable_ok_iff ..).mp hW5s
  subst hW5eq
  have w3 : metaIsWritable ms (b.key 3) = true := (ConstructiveChainAuto.slotFacts b (by decide) (nd 3)).writable.mp hw3
  have w5 : metaIsWritable ms (b.key 5) = true := (ConstructiveChainAuto.slotFacts b (by decide) (nd 5)).writable.mp hw5
  obtain ⟨d, fd, hH⟩ := checkedStateSlot (nd 0) wd (sz := Dex.size) (by decide) hH
  obtain ⟨a, fa, hH⟩ := checkedStateSlot (nd 1) wa (sz := Market.size) (by decide) hH
  obtain ⟨hLink, hH⟩ := PeelFrameAuto.bind_requireKeyEq_ok hH
  obtain ⟨auth, hH⟩ := checkedTransfer nd vaultSlots sig (by decide) hH
  replace hH := HandlerStepAuto.step_get (Market.get_status_ok_iff (b.dataPtr 1)) hH
  obtain ⟨hStReq, hH⟩ := SvmPeel.bind_require_ok hH
  obtain ⟨hpos, hH⟩ := checkedAmount b (of_decide_eq_true len) hH
  svm_step_one hH
  obtain ⟨⟨⟩, sCpi, hXfer, hH⟩ := (bind_ok_iff ..).mp hH
  obtain ⟨_, sm, md, ovM, fm, _, hAddM, hH⟩ := fieldStep (nd 1) a hH
    (fun v t => Market.read_after_add_insurance (b.dataPtr 1) _ v _ t a.span)
  obtain ⟨_, st, td, ovT, ft, _, hAddT, hH⟩ := fieldStep (nd 0) d hH
    (fun v t => Dex.read_after_add_totalInsurance (b.dataPtr 0) _ v _ t d.span)
  obtain ⟨_, sv, vd, ovV, fv, _, hAddV, hH⟩ := fieldStep (nd 0) d hH
    (fun v t => Dex.read_after_add_vaultBalance (b.dataPtr 0) _ v _ t d.span)
  obtain ⟨_, rfl⟩ := (pure_ok_iff ..).mp hH
  have fdt := ft.trans_same fv
  have postM := a.keep (svm_codec Market) (nd 1) fdt (by decide)
  have midD := d.keep (svm_codec Dex) (nd 0) fm (by decide)
  dsimp only [Fin.val_zero, Fin.val_one] at postM midD md td vd ovM ovT ovV
  have hPre := pre_gen (svm_codec Market) nd d a fd fa
  have hDirty01 : MemStackOr sCpi post (TxCommitFrame.dirtyData b [0, 1]) :=
    (fm.weaken fun _ ⟨k, hk, hx⟩ =>
      ⟨k, List.mem_singleton.mp hk ▸ List.mem_cons_of_mem _ List.mem_cons_self, hx⟩).trans_same
      (fdt.weaken fun _ ⟨k, hk, hx⟩ =>
        ⟨k, List.mem_singleton.mp hk ▸ List.mem_cons_self, hx⟩)
  obtain ⟨_, hAuthSpl, preD, preM, hRes, _⟩ := deposit_unified (fr := .empty)
    (svm_codec Market) b nd d a
    (du := fun d => { d with vaultBalance := d.vaultBalance + byteArrayReadU64 ix 1,
                             totalInsurance := d.totalInsurance + byteArrayReadU64 ix 1 })
    (au := fun m => { m with insurance := m.insurance + byteArrayReadU64 ix 1 })
    (cash_vaultLive_to_transferFunds hLive) auth (defaultCpiHandler_satisfies_cpiPolicyAgave pid)
    hNe22 hXfer hDirty01 (by decide) (by rw [vd, td, midD])
    (postM.trans md) (fun _ _ => by grind [Conserves])
  have hRdD : Dex.read b.sPre (b.dataPtr 0) = Dex.readBytes (b.acct 0).data := hPre.dexRead.symm
  have hRdM : Market.read b.sPre (b.dataPtr 1) = Market.readBytes (b.acct 1).data := hPre.stRead.symm
  have hD01 : b.key 0 ≠ b.key 1 := b.key_ne (by decide) (nd 0) (nd 1)
  have hD35 : b.key 3 ≠ b.key 5 := auth.distinctTokenAccounts
  have hLinkEq : (Market.readBytes (b.acct 1).data).dex = b.key 0 := by
    rw [← hRdM]
    have hk0 : readPubkey (b.sPreCpi defaultCpiHandler) (AccountView.keyPtr (b.slotPtr 0)) = b.key 0 :=
      (b.sPreCpi_readPubkey defaultCpiHandler _).trans (b.slot_info (nd 0)).2.2.2.1
    have hDexR : readPubkey (b.sPreCpi defaultCpiHandler) (Market.ptr_dex (b.dataPtr 1)) =
        (Market.read b.sPre (b.dataPtr 1)).dex :=
      b.sPreCpi_readPubkey defaultCpiHandler _
    exact (hDexR.symm.trans hLink.symm).trans hk0
  have hMintEq : (Dex.readBytes (b.acct 0).data).quoteMint = b.key 4 := hRdD ▸ auth.quoteMint.symm
  have hVaultEq : (Dex.readBytes (b.acct 0).data).vaultPda = b.key 5 := hRdD ▸ auth.vault.symm
  have hStEq : (Market.readBytes (b.acct 1).data).status = STATUS_ACTIVE ∨
      (Market.readBytes (b.acct 1).data).status = STATUS_WINDDOWN := by
    rw [← hRdM]
    rcases Bool.or_eq_true _ _ |>.mp hStReq with hA | hW
    · exact Or.inl (beq_iff_eq.mp hA)
    · exact Or.inr (beq_iff_eq.mp hW)
  have hDecPre : (Dex.read b.sPre (b.dataPtr 0)).decimals = (Dex.readBytes (b.acct 0).data).decimals :=
    congrArg Dex.decimals hRdD
  have hXfer' : CPI.tokenTransferChecked (b.slotPtr 6) (b.slotPtr 3) (b.slotPtr 4) (b.slotPtr 5)
      (b.slotPtr 2) (byteArrayReadU64 ix 1) (Dex.readBytes (b.acct 0).data).decimals
      (serializeTx c ms sg ix pid) = .ok () sCpi := by
    rw [← hDecPre]
    exact hXfer
  have hInsFit : (Market.readBytes (b.acct 1).data).insurance.toNat + (byteArrayReadU64 ix 1).toNat < 2 ^ 64 := by
    have preM' : Market.read sCpi (b.dataPtr 1) = Market.read b.sPre (b.dataPtr 1) := preM
    rw [← hRdM, ← preM']
    exact ovM
  have hTiFit : (Dex.readBytes (b.acct 0).data).totalInsurance.toNat + (byteArrayReadU64 ix 1).toNat < 2 ^ 64 := by
    rw [← hRdD, ← preD, ← midD]
    exact ovT
  have hVbFit : (Dex.readBytes (b.acct 0).data).vaultBalance.toNat + (byteArrayReadU64 ix 1).toNat < 2 ^ 64 := by
    have hVbEq : (Dex.read st (b.dataPtr 0)).vaultBalance = (Dex.readBytes (b.acct 0).data).vaultBalance := by
      rw [td, midD, preD, hRdD]
    rwa [← hVbEq]
  obtain ⟨_, hValM, _, hSmEq⟩ := (addU64AtErr_ok_iff ..).mp hAddM
  obtain ⟨_, hValT, _, hStEq'⟩ := (addU64AtErr_ok_iff ..).mp hAddT
  obtain ⟨_, hValV, _, hSvEq⟩ := (addU64AtErr_ok_iff ..).mp hAddV
  have hReadM : sCpi.readU64 (b.dataPtr 1 + Market.insuranceOff) = (Market.readBytes (b.acct 1).data).insurance := by
    have preM' : Market.read sCpi (b.dataPtr 1) = Market.read b.sPre (b.dataPtr 1) := preM
    exact congrArg Market.insurance (preM'.trans hRdM)
  have hReadT : sm.readU64 (b.dataPtr 0 + Dex.totalInsuranceOff) =
      (Dex.readBytes (b.acct 0).data).totalInsurance :=
    congrArg Dex.totalInsurance (midD.trans (preD.trans hRdD))
  have hReadV : st.readU64 (b.dataPtr 0 + Dex.vaultBalanceOff) =
      (Dex.readBytes (b.acct 0).data).vaultBalance := by
    rw [← hRdD, ← preD, ← midD]
    exact congrArg Dex.vaultBalance td
  have hPostEq : post = depositInsuranceHandler.toCpiUpdate2.midState S.slots (prefixIndex 7 b.hLen) sCpi
      [(Market.insuranceOff, (Market.readBytes (b.acct 1).data).insurance + byteArrayReadU64 ix 1)]
      [(Dex.totalInsuranceOff, (Dex.readBytes (b.acct 0).data).totalInsurance + byteArrayReadU64 ix 1),
       (Dex.vaultBalanceOff, (Dex.readBytes (b.acct 0).data).vaultBalance + byteArrayReadU64 ix 1)] := by
    have hD0Eq : S.slots.dataPtr (prefixIndex 7 b.hLen 0) = b.dataPtr 0 := rfl
    have hD1Eq : S.slots.dataPtr (prefixIndex 7 b.hLen 1) = b.dataPtr 1 := rfl
    simp only [Query.CpiUpdate2.midState, VerifiedCpiHandler2.toCpiUpdate2, depositInsuranceHandler,
      Contract.writeWords, hD0Eq, hD1Eq]
    rw [hSvEq, hValV]
    dsimp only
    change st.writeU64 (b.dataPtr 0 + Dex.vaultBalanceOff)
      (st.readU64 (b.dataPtr 0 + Dex.vaultBalanceOff) + byteArrayReadU64 ix 1) = _
    rw [hReadV, hStEq', hValT]
    change (sm.writeU64 (b.dataPtr 0 + Dex.totalInsuranceOff)
      (sm.readU64 (b.dataPtr 0 + Dex.totalInsuranceOff) + byteArrayReadU64 ix 1)).writeU64 _ _ = _
    rw [hReadT, hSmEq, hValM]
    change ((sCpi.writeU64 (b.dataPtr 1 + Market.insuranceOff)
      (sCpi.readU64 (b.dataPtr 1 + Market.insuranceOff) + byteArrayReadU64 ix 1)).writeU64 _ _).writeU64 _ _ = _
    rw [hReadM]
  exact ⟨b, sCpi, hLenNat, sig, wd, wa, w3, w5, fd.1, fd.2.1, fd.2.2, fa.1, fa.2.1, fa.2.2,
    hD01, hD35, hLinkEq, auth.tokenProgram, hMintEq, hVaultEq, auth.mintOwner, auth.vaultOwner,
    hStEq, hpos, hInsFit, hTiFit, hVbFit,
    hXfer', hPostEq, fun hTok => cash_spl_auth_of_xfer nd hTok hXfer', hRes⟩

/-- **True `VerifiedCpiHandler2` Refinement to REAL `Percolator.Core.dispatch` (Op 8):**
    Every passing execution of REAL `Percolator.Core.dispatch` on Op 8 (`IxOp.depositInsurance`)
    satisfies `depositInsuranceHandler.eval x c.slot = .ok (r, res, fs₁, fs₂)`, executes the exact
    user-signed SPL `TransferChecked` continuation `depositInsuranceHandler.after` on
    `serializeTx c ms sg ix pid` yielding `sCpi`, equals
    `post = depositInsuranceHandler.toCpiUpdate2.midState S.slots idx sCpi fs₁ fs₂`, and commits
    the exact `Dex`, `Market`, and SPL Token v1 post-states. -/
theorem depositInsurance_handler_refines_dispatch {c : Chain} {ms : List TxAccMeta}
    {sg : List Pubkey} {ix : ByteArray} {pid : Pubkey} {post : SvmState}
    (S : LocalTxSetup c ms sg ix pid) (hLive : VaultLive c ms) (hNe22 : pid ≠ splToken2022ProgId)
    (hPos : 0 < ix.size) (hOp : byteArrayRead ix 0 = IxOp.depositInsurance)
    (hRun : Percolator.Core.dispatch ACC_MEM_LO (serializeTx c ms sg ix pid) = .ok () post) :
    ∃ (hLen : 7 ≤ ms.length) (r : DepositInsuranceRead) (res : UInt64 × UInt64 × UInt64)
      (fs₁ fs₂ : Contract.Words) (d' m' : ChainAcct) (sCpi : SvmState),
      let idx := prefixIndex 7 hLen
      let x := Query.inputs c ms sg ix pid idx
      let cur : Query.Cursor (Fin 7) := ⟨fun i => S.slots.slotPtr i.val, S.slots.ixSlice, S.slots.progIdPtr⟩
      depositInsuranceHandler.eval x c.slot = .ok (r, res, fs₁, fs₂) ∧
      fs₁ = [(Market.insuranceOff, res.1)] ∧
      fs₂ = [(Dex.totalInsuranceOff, res.2.1), (Dex.vaultBalanceOff, res.2.2)] ∧
      depositInsuranceHandler.after r c.slot res cur (serializeTx c ms sg ix pid) = .ok () sCpi ∧
      post = depositInsuranceHandler.toCpiUpdate2.midState S.slots idx sCpi fs₁ fs₂ ∧
      (commitTx c ms sg post).accts (x.key 0) = some d' ∧
      Dex.readBytes d'.data =
        { Dex.readBytes (x.acct 0).data with vaultBalance := res.2.2, totalInsurance := res.2.1 } ∧
      (commitTx c ms sg post).accts (x.key 1) = some m' ∧
      Market.readBytes m'.data =
        { Market.readBytes (x.acct 1).data with insurance := res.1 } ∧
      (x.key 6 = splTokenProgId →
        (((x.acct 3).splOwner = x.key 2 ∧
          ((x.acct 3).splDelegateOpt ≠ 1 ∨ (x.acct 3).splDelegate ≠ x.key 2)) ∨
          ((x.acct 3).splDelegateOpt = 1 ∧ (x.acct 3).splDelegate = x.key 2 ∧
           r.amount ≤ (x.acct 3).splDelegatedAmount)) ∧
        (∃ src', (commitTx c ms sg post).accts (x.key 3) = some src' ∧
          r.amount.toNat ≤ (x.acct 3).splAmount.toNat ∧
          src'.splAmount = (x.acct 3).splAmount - r.amount) ∧
        (∃ v', (commitTx c ms sg post).accts (x.key 5) = some v' ∧
          (x.acct 5).splAmount.toNat + r.amount.toNat < 2 ^ 64 ∧
          v'.splAmount = (x.acct 5).splAmount + r.amount) ∧
        (∀ k a, k ≠ x.key 0 → k ≠ x.key 1 → k ≠ x.key 3 → k ≠ x.key 5 →
          c.accts k = some a → (commitTx c ms sg post).accts k = some a)) := by
  obtain ⟨b, sCpi, hLenIx, hSig, hW0, hW1, hW3, hW5, hSz0, hO0, hM0, hSz1, hO1, hM1,
    hD01, hD35, hLink, hTokP, hMint, hVault, hMO, hVO, hSt, hPosAmt, hInsFit, hTiFit, hVbFit,
    hAfter, hPostEq, hAuthSpl, hRes⟩ :=
    depositInsurance_prefix_extract S hLive hNe22 hPos hOp hRun
  have hLen : 7 ≤ ms.length := b.hLen
  let idx := prefixIndex 7 hLen
  let x := Query.inputs c ms sg ix pid idx
  have hKeyEq (i : Fin 7) : x.key i = b.key i := rfl
  have hAcctEq (i : Fin 7) : x.acct i = b.acct i := rfl
  have hSz0U : UInt64.ofNat (x.acct 0).data.size = Dex.size := by
    rw [hAcctEq 0, hSz0]
    rfl
  have hSz1U : UInt64.ofNat (x.acct 1).data.size = Market.size := by
    rw [hAcctEq 1, hSz1]
    rfl
  let r : DepositInsuranceRead :=
    ⟨ byteArrayReadU64 x.ix 1
    , byteArrayReadU64 (x.acct 1).data Market.insuranceOff.toNat
    , byteArrayReadU64 (x.acct 0).data Dex.totalInsuranceOff.toNat
    , byteArrayReadU64 (x.acct 0).data Dex.vaultBalanceOff.toNat
    , byteArrayRead (x.acct 0).data Dex.decimalsOff.toNat ⟩
  let res : UInt64 × UInt64 × UInt64 := (r.mktIns + r.amount, r.totIns + r.amount, r.vaultBal + r.amount)
  let fs₁ : Contract.Words := [(Market.insuranceOff, res.1)]
  let fs₂ : Contract.Words := [(Dex.totalInsuranceOff, res.2.1), (Dex.vaultBalanceOff, res.2.2)]
  have hEval : depositInsuranceHandler.eval x c.slot = .ok (r, res, fs₁, fs₂) := by
    rw [depositInsurance_eval_ok_iff]
    exact ⟨hLenIx, hW0, hO0, hSz0U, hM0, hW1, hO1, hSz1U, hM1, decide_eq_true hSig, hW3, hW5,
      hD01, hD35, hLink, hTokP, hMint, hVault, hMO, hVO, hSt, rfl, hPosAmt, hInsFit, hTiFit, hVbFit, rfl, rfl, rfl⟩
  obtain ⟨d', hdFound, _, _, hdRead⟩ := hRes.1.dexCommit
  obtain ⟨m', hmFound, _, _, hmRead⟩ := hRes.1.stateCommit
  refine ⟨hLen, r, res, fs₁, fs₂, d', m', sCpi, hEval, rfl, rfl,
    by exact hAfter,
    by exact hPostEq,
    by simpa only [← hKeyEq 0] using hdFound,
    by
      rw [← hAcctEq 0] at hdRead
      exact hdRead,
    by simpa only [← hKeyEq 1] using hmFound,
    by
      rw [← hAcctEq 1] at hmRead
      exact hmRead,
    fun hTok =>
      let hVp := hRes.2 hTok
      ⟨hAuthSpl hTok, hVp.debit, hVp.credit, hVp.untouched⟩⟩

/-! ### 3. Promises 8, 9, 10 -/

private theorem dexSolvent_add_capital {d : Dex} {amt : UInt64}
    (hTc : d.totalCapital.toNat + amt.toNat < 2 ^ 64)
    (hVb : d.vaultBalance.toNat + amt.toNat < 2 ^ 64) (hSol : dexSolvent d) :
    dexSolvent { d with vaultBalance := d.vaultBalance + amt, totalCapital := d.totalCapital + amt } := by
  unfold dexSolvent at *
  dsimp only
  rw [u64_add_toNat_noWrap hTc, u64_add_toNat_noWrap hVb]
  omega

private theorem dexSolvent_add_insurance {d : Dex} {amt : UInt64}
    (hTi : d.totalInsurance.toNat + amt.toNat < 2 ^ 64)
    (hVb : d.vaultBalance.toNat + amt.toNat < 2 ^ 64) (hSol : dexSolvent d) :
    dexSolvent { d with vaultBalance := d.vaultBalance + amt, totalInsurance := d.totalInsurance + amt } := by
  unfold dexSolvent at *
  dsimp only
  rw [u64_add_toNat_noWrap hTi, u64_add_toNat_noWrap hVb]
  omega

theorem depositCollateralBooksAndOwner_proved : DepositCollateralBooksAndOwner := by
  intro c pid ms sg ix S hLive hNe22 hPos hOp hOk
  have hSuc : ∃ post, Percolator.Core.dispatch ACC_MEM_LO (serializeTx c ms sg ix pid) = .ok () post := by
    unfold coreOk Contract.succeeded at hOk
    cases hR : Percolator.Core.dispatch ACC_MEM_LO (serializeTx c ms sg ix pid) with
    | err _ _ =>
      rw [hR] at hOk
      cases hOk
    | ok u post =>
      cases u
      exact ⟨post, rfl⟩
  obtain ⟨post, hRun⟩ := hSuc
  obtain ⟨hLen, r, res, fs₁, fs₂, d', p', _, hEval, _, _, _, _, hdFound, hdRead, hpFound, hpRead, hLegs, hSpl⟩ :=
    depositCollateral_handler_refines_dispatch S hLive hNe22 hPos hOp hRun
  have hEv := (depositCollateral_eval_ok_iff _ _ _ _ _ _).mp hEval
  obtain ⟨_, _, _, _, _, _, _, _, _, hSg2, _, _, hDexLink, _, hMint, hVault, _, _, hrEq,
    hPosAmt, hVbFit, hTcFit, hCapFit, hResEq, _, _⟩ := hEv
  rcases ms with _ | ⟨dex, _ | ⟨pfl, _ | ⟨owner, _ | ⟨srcTok, _ | ⟨mint, _ | ⟨vault, _ | ⟨tok, rest⟩⟩⟩⟩⟩⟩⟩
  all_goals first
    | (simp at hLen)
    | skip
  have hExec : runCore c pid (dex :: pfl :: owner :: srcTok :: mint :: vault :: tok :: rest) sg ix =
      commitTx c (dex :: pfl :: owner :: srcTok :: mint :: vault :: tok :: rest) sg post := by
    simp [runCore, executeChainTxn, hRun]
  rw [hrEq] at hPosAmt hVbFit hTcFit hCapFit hResEq
  refine ⟨dex, pfl, owner, srcTok, mint, vault, tok, rest, d', p', rfl,
    hPosAmt, hDexLink, of_decide_eq_true hSg2, hVault.symm, hMint.symm, hCapFit, hTcFit, hVbFit,
    by
      rw [hExec]
      exact hdFound,
    by
      rw [hResEq] at hdRead
      exact hdRead,
    fun hSol => by
      rw [hResEq] at hdRead
      change Dex.readBytes d'.data =
        { Dex.readBytes (c.acctOrEmpty dex.key).data with
          vaultBalance := (Dex.readBytes (c.acctOrEmpty dex.key).data).vaultBalance + byteArrayReadU64 ix 1,
          totalCapital := (Dex.readBytes (c.acctOrEmpty dex.key).data).totalCapital + byteArrayReadU64 ix 1 } at hdRead
      rw [hdRead]
      exact dexSolvent_add_capital hTcFit hVbFit hSol,
    by
      rw [hExec]
      exact hpFound,
    by
      rw [hResEq] at hpRead
      exact hpRead,
    hLegs,
    fun hTok => by
      have hS := hSpl hTok
      rw [hrEq] at hS
      rw [hExec]
      exact hS⟩

theorem depositCollateralRejectsUnsigned_proved : DepositCollateralRejectsUnsigned := by
  intro c pid dex pfl owner srcTok mint vault tok rest sg ix ms S hPos hOp hBad
  have hNoOk : ∀ post, Percolator.Core.dispatch ACC_MEM_LO (serializeTx c ms sg ix pid) ≠ .ok () post := by
    intro post hRun
    have hH : handleDepositCollateral ACC_MEM_LO
        (withFrame .empty (serializeTxWithCpi c ms sg ix pid defaultCpiHandler)) = .ok () post := by
      rw [cash_withFrame_empty, ← dispatch_op6_eq S hPos hOp]
      exact hRun
    unfold handleDepositCollateral at hH
    simp only [VaultTransferAccs.unpack, unpack7, bind_assoc, pure_bind] at hH
    obtain ⟨b, nd, hH⟩ := peel_vault_prefix (ctx := .empty) (pid := pid) (hCpi := defaultCpiHandler) S.bounds hH
    obtain ⟨len, hH⟩ := SvmPeel.bind_require_ok hH
    obtain ⟨sig, wd, wa, hH⟩ := vaultFlags (ctx := .empty) (hCpi := defaultCpiHandler) b nd hH
    rcases hBad with hNoSig | ⟨_, hZero⟩
    · exact hNoSig sig
    · obtain ⟨_, _, hH⟩ := checkedStateSlot (nd 0) wd (by decide) hH
      obtain ⟨_, _, hH⟩ := checkedStateSlot (nd 1) wa (by decide) hH
      obtain ⟨_, hH⟩ := PeelFrameAuto.bind_requireKeyEq_ok hH
      obtain ⟨_, hH⟩ := checkedTransfer nd vaultSlots sig (by decide) hH
      obtain ⟨hpos, _⟩ := checkedAmount b (of_decide_eq_true len) hH
      rw [hZero] at hpos
      exact (by decide : ¬ (0 : UInt64) < 0) hpos
  cases hR : Percolator.Core.dispatch ACC_MEM_LO (serializeTx c ms sg ix pid) with
  | ok u post =>
    cases u
    exact absurd hR (hNoOk post)
  | err _ _ =>
    exact ⟨by simp [coreOk, Contract.succeeded, hR], by simp [runCore, executeChainTxn, hR]⟩

theorem depositInsuranceBooksAndSolvency_proved : DepositInsuranceBooksAndSolvency := by
  intro c pid ms sg ix S hLive hNe22 hPos hOp hOk
  have hSuc : ∃ post, Percolator.Core.dispatch ACC_MEM_LO (serializeTx c ms sg ix pid) = .ok () post := by
    unfold coreOk Contract.succeeded at hOk
    cases hR : Percolator.Core.dispatch ACC_MEM_LO (serializeTx c ms sg ix pid) with
    | err _ _ =>
      rw [hR] at hOk
      cases hOk
    | ok u post =>
      cases u
      exact ⟨post, rfl⟩
  obtain ⟨post, hRun⟩ := hSuc
  obtain ⟨hLen, r, res, fs₁, fs₂, d', m', _, hEval, _, _, _, _, hdFound, hdRead, hmFound, hmRead, hSpl⟩ :=
    depositInsurance_handler_refines_dispatch S hLive hNe22 hPos hOp hRun
  have hEv := (depositInsurance_eval_ok_iff _ _ _ _ _ _).mp hEval
  obtain ⟨_, _, _, _, _, _, _, _, _, hSg2, _, _, _, _, hDexLink, _, hMint, hVault, _, _, hSt, hrEq,
    hPosAmt, hInsFit, hTiFit, hVbFit, hResEq, _, _⟩ := hEv
  rcases ms with _ | ⟨dex, _ | ⟨mkt, _ | ⟨depositor, _ | ⟨srcTok, _ | ⟨mint, _ | ⟨vault, _ | ⟨tok, rest⟩⟩⟩⟩⟩⟩⟩
  all_goals first
    | (simp at hLen)
    | skip
  have hExec : runCore c pid (dex :: mkt :: depositor :: srcTok :: mint :: vault :: tok :: rest) sg ix =
      commitTx c (dex :: mkt :: depositor :: srcTok :: mint :: vault :: tok :: rest) sg post := by
    simp [runCore, executeChainTxn, hRun]
  rw [hrEq] at hPosAmt hInsFit hTiFit hVbFit hResEq
  refine ⟨dex, mkt, depositor, srcTok, mint, vault, tok, rest, d', m', rfl,
    hPosAmt, hDexLink, hSt, of_decide_eq_true hSg2, hVault.symm, hMint.symm, hInsFit, hTiFit, hVbFit,
    by
      rw [hExec]
      exact hdFound,
    by
      rw [hResEq] at hdRead
      exact hdRead,
    fun hSol => by
      rw [hResEq] at hdRead
      change Dex.readBytes d'.data =
        { Dex.readBytes (c.acctOrEmpty dex.key).data with
          vaultBalance := (Dex.readBytes (c.acctOrEmpty dex.key).data).vaultBalance + byteArrayReadU64 ix 1,
          totalInsurance :=
            (Dex.readBytes (c.acctOrEmpty dex.key).data).totalInsurance + byteArrayReadU64 ix 1 } at hdRead
      rw [hdRead]
      exact dexSolvent_add_insurance hTiFit hVbFit hSol,
    by
      rw [hExec]
      exact hmFound,
    by
      rw [hResEq] at hmRead
      exact hmRead,
    fun hTok => by
      have hS := hSpl hTok
      rw [hrEq] at hS
      rw [hExec]
      exact hS⟩

theorem depositInsuranceRejectsUnsigned_proved : DepositInsuranceRejectsUnsigned := by
  intro c pid dex mkt depositor srcTok mint vault tok rest sg ix ms S hPos hOp hBad
  have hNoOk : ∀ post, Percolator.Core.dispatch ACC_MEM_LO (serializeTx c ms sg ix pid) ≠ .ok () post := by
    intro post hRun
    have hH : handleDepositInsurance ACC_MEM_LO
        (withFrame .empty (serializeTxWithCpi c ms sg ix pid defaultCpiHandler)) = .ok () post := by
      rw [cash_withFrame_empty, ← dispatch_op8_eq S hPos hOp]
      exact hRun
    unfold handleDepositInsurance at hH
    simp only [VaultTransferAccs.unpack, unpack7, bind_assoc, pure_bind] at hH
    obtain ⟨b, nd, hH⟩ := peel_vault_prefix (ctx := .empty) (pid := pid) (hCpi := defaultCpiHandler) S.bounds hH
    obtain ⟨len, hH⟩ := SvmPeel.bind_require_ok hH
    obtain ⟨sig, wd, wa, hH⟩ := vaultFlags (ctx := .empty) (hCpi := defaultCpiHandler) b nd hH
    rcases hBad with hNoSig | ⟨_, hZero⟩
    · exact hNoSig sig
    · obtain ⟨_, hH⟩ := PeelFrameAuto.bind_checkWritable_ok hH
      obtain ⟨_, hH⟩ := PeelFrameAuto.bind_checkWritable_ok hH
      obtain ⟨_, _, hH⟩ := checkedStateSlot (nd 0) wd (by decide) hH
      obtain ⟨_, _, hH⟩ := checkedStateSlot (nd 1) wa (by decide) hH
      obtain ⟨_, hH⟩ := PeelFrameAuto.bind_requireKeyEq_ok hH
      obtain ⟨_, hH⟩ := checkedTransfer nd vaultSlots sig (by decide) hH
      replace hH := HandlerStepAuto.step_get (Market.get_status_ok_iff (b.dataPtr 1)) hH
      obtain ⟨_, hH⟩ := SvmPeel.bind_require_ok hH
      obtain ⟨hpos, _⟩ := checkedAmount b (of_decide_eq_true len) hH
      rw [hZero] at hpos
      exact (by decide : ¬ (0 : UInt64) < 0) hpos
  cases hR : Percolator.Core.dispatch ACC_MEM_LO (serializeTx c ms sg ix pid) with
  | ok u post =>
    cases u
    exact absurd hR (hNoOk post)
  | err _ _ =>
    exact ⟨by simp [coreOk, Contract.succeeded, hR], by simp [runCore, executeChainTxn, hR]⟩

/-! ### 4. Concrete Outer-Existential Non-Vacuity Witnesses (Ops 6 & 8) -/

private def depDexAcct : ChainAcct := mkDexAcct 1_000_000 1_000_000
private def depPflAcct : ChainAcct := mkFlatPflAcct 300_000 0 0
private def depMktAcct : ChainAcct := mkDexMktAcct STATUS_ACTIVE 0
private def depVaultAcct : ChainAcct := mkTokAcct abiVaultKey abiVaultKey 1_000_000
private def depSrcAcct : ChainAcct := mkTokAcct abiWDestKey abiWOwnerKey 200_000
private def depColChain : Chain := WitnessAuto.mkChain 1 depColAccts
private def depInsChain : Chain := WitnessAuto.mkChain 1 depInsAccts
private abbrev depColMetas : List TxAccMeta :=
  depositCollateralMetas abiDexKey abiWPflKey abiWOwnerKey abiWDestKey abiWMintKey abiVaultKey
private abbrev depInsMetas : List TxAccMeta :=
  depositInsuranceMetas abiDexKey abiWMktKey abiWOwnerKey abiWDestKey abiWMintKey abiVaultKey

private theorem depCol_localSetup (sg : List Pubkey) :
    LocalTxSetup depColChain depColMetas sg (depositCollateralIx 40_000) abiVaultPid :=
  ⟨by decide +kernel, by decide, by decide, by decide +kernel⟩

private theorem depIns_localSetup (sg : List Pubkey) :
    LocalTxSetup depInsChain depInsMetas sg (depositInsuranceIx 40_000) abiVaultPid :=
  ⟨by decide +kernel, by decide, by decide, by decide +kernel⟩

private theorem dep_vaultLive {accts : List ChainAcct} {ms : List TxAccMeta}
    {stAcct : ChainAcct}
    (hEq : accts = [depDexAcct, stAcct, depVaultAcct, depSrcAcct, abiMintAcct])
    (hStLam : stAcct.lamports ≠ 0) (hStOwn : stAcct.owner ≠ splTokenProgId) :
    VaultLive (WitnessAuto.mkChain 1 accts) ms := by
  refine ⟨?_, ?_⟩
  · intro k _ a ha
    have hMem := List.mem_of_find?_eq_some ha
    rw [hEq] at hMem
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hMem
    rcases hMem with rfl | rfl | rfl | rfl | rfl
    · decide +kernel
    · exact hStLam
    · decide +kernel
    · decide +kernel
    · decide +kernel
  · intro k _ a ha hOwn hSz hNat
    have hMem := List.mem_of_find?_eq_some ha
    rw [hEq] at hMem
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hMem
    rcases hMem with rfl | rfl | rfl | rfl | rfl
    · exact absurd hOwn (by decide +kernel)
    · exact absurd hOwn hStOwn
    · exact absurd (by decide +kernel : depVaultAcct.splIsNative = 0) hNat
    · exact absurd (by decide +kernel : depSrcAcct.splIsNative = 0) hNat
    · exact absurd hSz (by decide +kernel)

private theorem depCol_vaultLive : VaultLive depColChain depColMetas :=
  dep_vaultLive (stAcct := depPflAcct) rfl (by decide +kernel) (by decide +kernel)

private theorem depIns_vaultLive : VaultLive depInsChain depInsMetas :=
  dep_vaultLive (stAcct := depMktAcct) rfl (by decide +kernel) (by decide +kernel)

private theorem depCol_lookups :
    depColChain.accts abiDexKey = some depDexAcct ∧
    depColChain.accts abiWPflKey = some depPflAcct ∧
    depColChain.accts abiVaultKey = some depVaultAcct ∧
    depColChain.accts abiWDestKey = some depSrcAcct ∧
    depColChain.accts abiWMintKey = some abiMintAcct :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩

private theorem depIns_lookups :
    depInsChain.accts abiDexKey = some depDexAcct ∧
    depInsChain.accts abiWMktKey = some depMktAcct ∧
    depInsChain.accts abiVaultKey = some depVaultAcct ∧
    depInsChain.accts abiWDestKey = some depSrcAcct ∧
    depInsChain.accts abiWMintKey = some abiMintAcct :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩

private theorem dep_data_props :
    depDexAcct.data.size = Dex.size.toNat ∧
    depPflAcct.data.size = PflOff.size.toNat ∧
    depMktAcct.data.size = Market.size.toNat ∧
    depSrcAcct.data.size = 165 ∧
    depVaultAcct.data.size = 165 ∧
    (Dex.readBytes depDexAcct.data).magic = MAGIC_DEX ∧
    (Dex.readBytes depDexAcct.data).quoteMint = abiWMintKey ∧
    (Dex.readBytes depDexAcct.data).vaultPda = abiVaultKey ∧
    (Dex.readBytes depDexAcct.data).decimals = 6 ∧
    (Dex.readBytes depDexAcct.data).vaultBalance = 1_000_000 ∧
    (Dex.readBytes depDexAcct.data).totalCapital = 1_000_000 ∧
    (Dex.readBytes depDexAcct.data).totalInsurance = 0 ∧
    (PortfolioHeader.readBytes depPflAcct.data).magic = MAGIC_PORTFOLIO ∧
    (PortfolioHeader.readBytes depPflAcct.data).dex = abiDexKey ∧
    (PortfolioHeader.readBytes depPflAcct.data).capital = 300_000 ∧
    (Market.readBytes depMktAcct.data).magic = MAGIC_MARKET ∧
    (Market.readBytes depMktAcct.data).dex = abiDexKey ∧
    (Market.readBytes depMktAcct.data).status = STATUS_ACTIVE ∧
    (Market.readBytes depMktAcct.data).insurance = 0 := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩

private theorem dep_tok_splFacts :
    SplTransferFacts depSrcAcct abiMintAcct depVaultAcct abiWMintKey abiWOwnerKey 40_000 6 := by
  constructor
  all_goals decide +kernel

private theorem cash_add_ok {p off amt err : UInt64} {s : SvmState}
    (hFit : (s.readU64 (p + off)).toNat + amt.toNat < 2 ^ 64) :
    addU64AtErr p off amt err s = .ok (s.readU64 (p + off) + amt)
      (s.writeU64 (p + off) (s.readU64 (p + off) + amt)) :=
  (addU64AtErr_ok_iff p off amt err (s.readU64 (p + off) + amt) s _).mpr
    ⟨hFit, rfl, u64_add_toNat_noWrap hFit, rfl⟩

private theorem cash_xfer_keep_u64 {c : Chain} {ms : List TxAccMeta} {sg : List Pubkey}
    {ix : ByteArray} {pid : Pubkey} (S : LocalTxSetup c ms sg ix pid)
    {t : SvmState} (hMem : MemStackOr S.slots.sPre t (transferBalanceWrites (S.slots.slotPtr 3) (S.slots.slotPtr 5)))
    {k : Fin ms.length} (hNe3 : k.val ≠ 3) (hNe5 : k.val ≠ 5)
    (hLen : 7 ≤ ms.length)
    (hFs3 : 72 ≤ (S.slots.acct ⟨3, by omega⟩).data.size)
    (hFs5 : 72 ≤ (S.slots.acct ⟨5, by omega⟩).data.size)
    {off : UInt64} (hFit : off.toNat + 8 ≤ (S.slots.acct k).data.size) :
    t.readU64 (AccountView.dataPtr (S.slots.slotPtr k.val) + off) =
      S.slots.sPre.readU64 (AccountView.dataPtr (S.slots.slotPtr k.val) + off) := by
  let s3 : Fin ms.length := ⟨3, by omega⟩
  let s5 : Fin ms.length := ⟨5, by omega⟩
  have hWithin := FrameAuto.slot_data_subspan (w := 8) (S.nonDup k) (Nat.le_trans hFit (Nat.le_add_right _ _))
  have hDirty : MemStackOr S.slots.sPre t (dirtyData S.slots [s3, s5]) :=
    hMem.weaken (S.transferWrites_dirty (src := s3) (dst := s5) (dirty := [s3, s5])
      List.mem_cons_self (List.mem_cons_of_mem _ List.mem_cons_self) hFs3 hFs5)
  exact FrameAuto.MemStackOr.readU64_disjoint hDirty (FrameAuto.slot_spanValid hWithin (S.nonDup k))
    (Avoids.clean_slot (dirty := [s3, s5]) hWithin (S.nonDup k)
      (by simp [s3, s5, Fin.ext_iff, hNe3, hNe5]))

private theorem cash_custody_ok {s : SvmState} {dData mint vault tok : Ptr}
    (hM4 : s.mem mint = ABI.nonDupMarker) (hM5 : s.mem vault = ABI.nonDupMarker)
    (hM6 : s.mem tok = ABI.nonDupMarker) (hTok : accKey s tok = splTokenProgId)
    (hMint : accKey s mint = readPubkey s (Dex.ptr_quoteMint dData))
    (hVault : accKey s vault = readPubkey s (Dex.ptr_vaultPda dData))
    (hMintOwn : accOwner s mint = splTokenProgId)
    (hVaultOwn : accOwner s vault = splTokenProgId) :
    checkDexVaultAndMint dData mint vault tok s = .ok () s := by
  unfold checkDexVaultAndMint
  refine (bind_ok ((AccountView.requireNonDup_ok_iff ..).mpr ⟨hM6, rfl⟩)).trans ?_
  refine (bind_ok ((AccountView.requireNonDup_ok_iff ..).mpr ⟨hM4, rfl⟩)).trans ?_
  refine (bind_ok ((AccountView.requireNonDup_ok_iff ..).mpr ⟨hM5, rfl⟩)).trans ?_
  have hTk : checkTokenProg tok s = .ok () s :=
    (Token2022Specs.checkTokenOr2022ProgWithErr_ok_iff ..).mpr ⟨rfl, .inl hTok⟩
  refine (bind_ok hTk).trans ?_
  refine (bind_ok (fwd_requireKeyEq _ _ _ _ hMint).run).trans ?_
  refine (bind_ok (fwd_requireKeyEq _ _ _ _ hVault).run).trans ?_
  refine (bind_ok (fwd_requireKeyEq _ _ _ _ (hMintOwn.trans hTok.symm)).run).trans ?_
  exact (fwd_requireKeyEq _ _ _ _ (hVaultOwn.trans hTok.symm)).run

/-- Shared deposit-witness helper: runs the common 7-account unpack, `ix.len ≥ 9`, signer/writable
    flags, Dex `checkOwnedMagic`, custody & anti-aliasing checks, amount/decimals load, and SPL
    `TransferChecked` CPI, delivering the post-CPI state `u` and Dex word-preservation facts. -/
private theorem dep_witness_common {c : Chain} {ms : List TxAccMeta} {ix : ByteArray}
    {stKey : Pubkey} {op : UInt8}
    (S : LocalTxSetup c ms [abiWOwnerKey] ix abiVaultPid)
    (hMs : ms = depositCollateralMetas abiDexKey stKey abiWOwnerKey abiWDestKey abiWMintKey abiVaultKey)
    (hIx : ix = cashAmountIx op 40_000)
    (hL0 : c.accts abiDexKey = some depDexAcct)
    (hLv : c.accts abiVaultKey = some depVaultAcct)
    (hLs : c.accts abiWDestKey = some depSrcAcct)
    (hLm : c.accts abiWMintKey = some abiMintAcct)
    (hIxRd : byteArrayReadU64 ix 1 = 40_000) :
    have hLen : ms.length = 7 := hMs ▸ rfl
    ∃ u : SvmState,
      MemStackOr S.slots.sPre u (transferBalanceWrites (S.slots.slotPtr 3) (S.slots.slotPtr 5)) ∧
      72 ≤ (S.slots.acct ⟨3, by omega⟩).data.size ∧
      72 ≤ (S.slots.acct ⟨5, by omega⟩).data.size ∧
      SpanValid (S.slots.dataPtr 0) Dex.size ∧
      FrameAuto.WithinSlot S.slots ⟨0, by omega⟩ (S.slots.dataPtr 0 + Dex.vaultBalanceOff) 8 ∧
      FrameAuto.WithinSlot S.slots ⟨0, by omega⟩ (S.slots.dataPtr 0 + Dex.totalCapitalOff) 8 ∧
      FrameAuto.WithinSlot S.slots ⟨0, by omega⟩ (S.slots.dataPtr 0 + Dex.totalInsuranceOff) 8 ∧
      u.readU64 (S.slots.dataPtr 0 + Dex.vaultBalanceOff) = 1_000_000 ∧
      u.readU64 (S.slots.dataPtr 0 + Dex.totalCapitalOff) = 1_000_000 ∧
      u.readU64 (S.slots.dataPtr 0 + Dex.totalInsuranceOff) = 0 ∧
      LeanSVM.Input.parseStrict7 ACC_MEM_LO PErr.aliasedAccounts S.slots.sPre =
        .ok (S.slots.slotPtr 0, S.slots.slotPtr 1, S.slots.slotPtr 2, S.slots.slotPtr 3,
          S.slots.slotPtr 4, S.slots.slotPtr 5, S.slots.slotPtr 6,
          TxBuilderAuto.ixSlice S.slots, S.slots.progIdPtr) S.slots.sPre ∧
      SolanaM.require ((TxBuilderAuto.ixSlice S.slots).len >= 9) Err.invalidInstructionData S.slots.sPre =
        .ok () S.slots.sPre ∧
      (AccountView.requireSigner (S.slots.slotPtr 2)) S.slots.sPre = .ok () S.slots.sPre ∧
      (AccountView.requireWritable (S.slots.slotPtr 0)) S.slots.sPre = .ok () S.slots.sPre ∧
      (AccountView.requireWritable (S.slots.slotPtr 1)) S.slots.sPre = .ok () S.slots.sPre ∧
      checkOwnedMagic (S.slots.slotPtr 0) S.slots.progIdPtr Dex.size MAGIC_DEX PErr.invalidMagic S.slots.sPre =
        .ok () S.slots.sPre ∧
      checkDexVaultAndMint (S.slots.dataPtr 0) (S.slots.slotPtr 4) (S.slots.slotPtr 5) (S.slots.slotPtr 6)
        S.slots.sPre = .ok () S.slots.sPre ∧
      requireKeyNe (AccountView.keyPtr (S.slots.slotPtr 3)) (AccountView.keyPtr (S.slots.slotPtr 5))
        PErr.aliasedAccounts S.slots.sPre = .ok () S.slots.sPre ∧
      S.slots.sPre.readU64 ((TxBuilderAuto.ixSlice S.slots).ptr + 1) = 40_000 ∧
      S.slots.sPre.readU8 (AccountView.dataPtr (S.slots.slotPtr 0) + Dex.decimalsOff) = 6 ∧
      CPI.tokenTransferChecked (S.slots.slotPtr 6) (S.slots.slotPtr 3) (S.slots.slotPtr 4)
        (S.slots.slotPtr 5) (S.slots.slotPtr 2) 40_000 6 S.slots.sPre = .ok () u := by
  subst hMs
  subst hIx
  intro hLen
  have hP := dep_data_props
  have hA0 : S.slots.acct ⟨0, by omega⟩ = depDexAcct := AgaveAuto.acctOrEmpty_eq_of_lookup hL0
  have hA3 : S.slots.acct ⟨3, by omega⟩ = depSrcAcct := AgaveAuto.acctOrEmpty_eq_of_lookup hLs
  have hA4 : S.slots.acct ⟨4, by omega⟩ = abiMintAcct := AgaveAuto.acctOrEmpty_eq_of_lookup hLm
  have hA5 : S.slots.acct ⟨5, by omega⟩ = depVaultAcct := AgaveAuto.acctOrEmpty_eq_of_lookup hLv
  have f0 := S.facts 0 (by omega)
  have f1 := S.facts 1 (by omega)
  have f2 := S.facts 2 (by omega)
  have f3 := S.facts 3 (by omega)
  have f4 := S.facts 4 (by omega)
  have f5 := S.facts 5 (by omega)
  have f6 := S.facts 6 (by omega)
  have hSz0 : (S.slots.acct ⟨0, by omega⟩).data.size = Dex.size.toNat := hA0 ▸ hP.1
  have hRdD : Dex.read S.slots.sPre (S.slots.dataPtr 0) = Dex.readBytes depDexAcct.data := by
    rw [← hA0]
    exact f0.readStruct (svm_codec Dex) (Nat.le_of_eq hSz0.symm)
  have hTI := S.transferInputs (tok := ⟨6, by omega⟩) (src := ⟨3, by omega⟩)
    (mint := ⟨4, by omega⟩) (dst := ⟨5, by omega⟩) (auth := ⟨2, by omega⟩)
    (by simp [Fin.ext_iff]) (S.metaWritable ⟨3, by omega⟩ rfl) (S.metaWritable ⟨5, by omega⟩ rfl)
    hA3 hA4 hA5 dep_tok_splFacts
  have hAuthSig : SplTokenSpecs.accCallerSigner S.slots.sPre (S.slots.slotPtr 2) = true :=
    S.accCallerSigner (i := ⟨2, by omega⟩) (List.mem_singleton_self _)
  obtain ⟨⟨⟩, u, eXfer, _, _⟩ := tokenTransferChecked_succeeds hTI (S.room (by decide)) hAuthSig
  have hFs3 : 72 ≤ (S.slots.acct ⟨3, by omega⟩).data.size := by
    rw [hA3, hP.2.2.2.1]
    decide
  have hFs5 : 72 ≤ (S.slots.acct ⟨5, by omega⟩).data.size := by
    rw [hA5, hP.2.2.2.2.1]
    decide
  have hVbU : u.readU64 (S.slots.dataPtr 0 + Dex.vaultBalanceOff) = 1_000_000 :=
    (cash_xfer_keep_u64 S eXfer.mem (k := ⟨0, by omega⟩) (by simp) (by simp) (by omega)
      hFs3 hFs5 (Nat.le_trans (by decide) (Nat.le_of_eq hSz0.symm))).trans
      ((congrArg Dex.vaultBalance hRdD).trans hP.2.2.2.2.2.2.2.2.2.1)
  have hTcU : u.readU64 (S.slots.dataPtr 0 + Dex.totalCapitalOff) = 1_000_000 :=
    (cash_xfer_keep_u64 S eXfer.mem (k := ⟨0, by omega⟩) (by simp) (by simp) (by omega)
      hFs3 hFs5 (Nat.le_trans (by decide) (Nat.le_of_eq hSz0.symm))).trans
      ((congrArg Dex.totalCapital hRdD).trans hP.2.2.2.2.2.2.2.2.2.2.1)
  have hTiU : u.readU64 (S.slots.dataPtr 0 + Dex.totalInsuranceOff) = 0 :=
    (cash_xfer_keep_u64 S eXfer.mem (k := ⟨0, by omega⟩) (by simp) (by simp) (by omega)
      hFs3 hFs5 (Nat.le_trans (by decide) (Nat.le_of_eq hSz0.symm))).trans
      ((congrArg Dex.totalInsurance hRdD).trans hP.2.2.2.2.2.2.2.2.2.2.2.1)
  have hWD := FrameAuto.slot_data_subspan (off := 0) (w := Dex.size)
    (S.nonDup ⟨0, by omega⟩) (by
      rw [hSz0]
      exact Nat.le_add_right _ _)
  have hSpanD : SpanValid (S.slots.dataPtr 0) Dex.size := by
    simpa only [u64_add_0] using FrameAuto.slot_spanValid hWD (S.nonDup _)
  have hWDvb := FrameAuto.slot_data_subspan (off := Dex.vaultBalanceOff) (w := 8)
    (S.nonDup ⟨0, by omega⟩) (by
      rw [hSz0]
      exact Nat.le_trans (by decide) (Nat.le_add_right _ _))
  have hWDtc := FrameAuto.slot_data_subspan (off := Dex.totalCapitalOff) (w := 8)
    (S.nonDup ⟨0, by omega⟩) (by
      rw [hSz0]
      exact Nat.le_trans (by decide) (Nat.le_add_right _ _))
  have hWDti := FrameAuto.slot_data_subspan (off := Dex.totalInsuranceOff) (w := 8)
    (S.nonDup ⟨0, by omega⟩) (by
      rw [hSz0]
      exact Nat.le_trans (by decide) (Nat.le_add_right _ _))
  have hIxSz : (cashAmountIx op 40_000).size = 9 := rfl
  have hLen9 : decide ((TxBuilderAuto.ixSlice S.slots).len ≥ 9) = true :=
    decide_eq_true (UInt64.le_iff_toNat_le.mpr (S.ixLen ▸ (by omega : 9 ≤ (cashAmountIx op 40_000).size)))
  have hIxWord : S.slots.sPre.readU64 ((TxBuilderAuto.ixSlice S.slots).ptr + 1) = 40_000 :=
    (S.ixWord 1 (by
      rw [hIxSz]
      decide)).trans hIxRd
  have hDecPre : S.slots.sPre.readU8 (AccountView.dataPtr (S.slots.slotPtr 0) + Dex.decimalsOff) = 6 := by
    have h1 := f0.readU8 Dex.decimalsOff (by
      rw [hA0, hP.1]
      decide)
    rw [hA0] at h1
    exact h1.trans (by decide +kernel)
  have hDexMagic : checkOwnedMagic (S.slots.slotPtr 0) S.slots.progIdPtr Dex.size MAGIC_DEX PErr.invalidMagic
      S.slots.sPre = .ok () S.slots.sPre := by
    unfold checkOwnedMagic
    refine (bind_ok (fwd_checkOwned _ _ _ _ (f0.owned (by
      rw [hA0]
      rfl))
      (f0.dataLen.trans (by
        rw [hSz0]
        rfl))).run).trans ?_
    exact (fwd_checkMagic _ _ _ _ ((congrArg _ (u64_add_0 _)).symm.trans
      ((congrArg Dex.magic hRdD).trans hP.2.2.2.2.2.1))).run
  have hCustody1 : checkDexVaultAndMint (S.slots.dataPtr 0) (S.slots.slotPtr 4) (S.slots.slotPtr 5)
      (S.slots.slotPtr 6) S.slots.sPre = .ok () S.slots.sPre :=
    cash_custody_ok f4.marker f5.marker f6.marker f6.key
      (f4.key.trans ((congrArg Dex.quoteMint hRdD).trans hP.2.2.2.2.2.2.1).symm)
      (f5.key.trans ((congrArg Dex.vaultPda hRdD).trans hP.2.2.2.2.2.2.2.1).symm)
      (f4.owner.trans (by
        rw [hA4]
        rfl))
      (f5.owner.trans (by
        rw [hA5]
        rfl))
  have hCustody2 : requireKeyNe (AccountView.keyPtr (S.slots.slotPtr 3)) (AccountView.keyPtr (S.slots.slotPtr 5))
      PErr.aliasedAccounts S.slots.sPre = .ok () S.slots.sPre :=
    (fwd_requireKeyNe _ _ _ _ (fun h =>
      S.key_ne (i := ⟨3, by omega⟩) (j := ⟨5, by omega⟩) (by simp [Fin.ext_iff])
        ((f3.key.symm.trans h).trans f5.key))).run
  exact ⟨u, eXfer.mem, hFs3, hFs5, hSpanD, hWDvb, hWDtc, hWDti, hVbU, hTcU, hTiU,
    (fwd_parseStrict7 S.slots PErr.aliasedAccounts (by omega) fun j _ => S.nonDup j).run,
    require_succeeds _ _ _ hLen9,
    (fwd_checkSigner _ _ _ (f2.signer_ne (List.mem_singleton_self _))).run,
    (fwd_checkWritable _ _ _ (f0.writable_ne (S.metaWritable ⟨0, by omega⟩ rfl))).run,
    (fwd_checkWritable _ _ _ (f1.writable_ne (S.metaWritable ⟨1, by omega⟩ rfl))).run,
    hDexMagic, hCustody1, hCustody2, hIxWord, hDecPre, eXfer.run⟩

private theorem depCol_dispatch_ok_of
    (S : LocalTxSetup depColChain depColMetas [abiWOwnerKey] (depositCollateralIx 40_000) abiVaultPid) :
    ∃ t, Percolator.Core.dispatch ACC_MEM_LO
      (serializeTx depColChain depColMetas [abiWOwnerKey] (depositCollateralIx 40_000) abiVaultPid) = .ok () t := by
  have hDisp := dispatch_op6_eq S (by decide) (by decide)
  have hL := depCol_lookups
  have hP := dep_data_props
  obtain ⟨u, hMemU, hFs3, hFs5, hSpanD, hWDvb, hWDtc, _, hVbU, hTcU, _,
    hParse, hReqLen, hSig, hW0, hW1, hDexMagic, hCustody1, hCustody2, hIxWord, hDecPre, hXferRun⟩ :=
    dep_witness_common S (stKey := abiWPflKey) (op := IxOp.depositCollateral) rfl rfl
      hL.1 hL.2.2.1 hL.2.2.2.1 hL.2.2.2.2 (by decide +kernel)
  have hA1 : S.slots.acct ⟨1, by decide⟩ = depPflAcct := AgaveAuto.acctOrEmpty_eq_of_lookup hL.2.1
  have f0 := S.facts 0 (by decide)
  have f1 := S.facts 1 (by decide)
  have hSz1 : (S.slots.acct ⟨1, by decide⟩).data.size = PflOff.size.toNat := hA1 ▸ hP.2.1
  have hRdP : PortfolioHeader.read S.slots.sPre (S.slots.dataPtr 1) = PortfolioHeader.readBytes depPflAcct.data := by
    rw [← hA1]
    exact f1.readStruct (svm_codec PortfolioHeader) (Nat.le_trans (by decide) (Nat.le_of_eq hSz1.symm))
  have hCapU : u.readU64 (S.slots.dataPtr 1 + PortfolioHeader.capitalOff) = 300_000 :=
    (cash_xfer_keep_u64 S hMemU (k := ⟨1, by decide⟩) (by decide) (by decide) (by decide)
      hFs3 hFs5 (Nat.le_trans (by decide) (Nat.le_of_eq hSz1.symm))).trans
      ((congrArg PortfolioHeader.capital hRdP).trans hP.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1)
  have hWPcap := FrameAuto.slot_data_subspan (off := PortfolioHeader.capitalOff) (w := 8)
    (S.nonDup ⟨1, by decide⟩) (by
      rw [hSz1]
      exact Nat.le_trans (by decide) (Nat.le_add_right _ _))
  let u1 := u.writeU64 (S.slots.dataPtr 0 + Dex.vaultBalanceOff)
    (u.readU64 (S.slots.dataPtr 0 + Dex.vaultBalanceOff) + 40_000)
  have hF1 : MemStackOr u u1 (inSpan (S.slots.dataPtr 0 + Dex.vaultBalanceOff) 8) :=
    memStackOr_writeU64 _ (Nat.le_of_lt (inAccMem_sub hSpanD (off := Dex.vaultBalanceOff) (by decide)).2)
  have hTcU1 : u1.readU64 (S.slots.dataPtr 0 + Dex.totalCapitalOff) = 1_000_000 :=
    (readU64_outside_writes hF1 (inAccMem_sub hSpanD (off := Dex.totalCapitalOff) (by decide))
      (Avoids.span (FrameAuto.fields_disjoint hSpanD (by decide) (by decide) (.inr (by decide))))).trans hTcU
  let u2 := u1.writeU64 (S.slots.dataPtr 0 + Dex.totalCapitalOff)
    (u1.readU64 (S.slots.dataPtr 0 + Dex.totalCapitalOff) + 40_000)
  have hF2 : MemStackOr u1 u2 (inSpan (S.slots.dataPtr 0 + Dex.totalCapitalOff) 8) :=
    memStackOr_writeU64 _ (Nat.le_of_lt (inAccMem_sub hSpanD (off := Dex.totalCapitalOff) (by decide)).2)
  have hCapU2 : u2.readU64 (S.slots.dataPtr 1 + PortfolioHeader.capitalOff) = 300_000 :=
    (readU64_outside_writes (hF1.trans hF2) (FrameAuto.slot_spanValid hWPcap (S.nonDup _))
      (Avoids.spans₂ (FrameAuto.slots_disjoint hWPcap hWDvb (by decide) (S.nonDup _) (S.nonDup _))
        (FrameAuto.slots_disjoint hWPcap hWDtc (by decide) (S.nonDup _) (S.nonDup _)))).trans hCapU
  refine ⟨u2.writeU64 (S.slots.dataPtr 1 + PortfolioHeader.capitalOff)
    (u2.readU64 (S.slots.dataPtr 1 + PortfolioHeader.capitalOff) + 40_000), ?_⟩
  rw [hDisp]
  unfold handleDepositCollateral
  simp only [VaultTransferAccs.unpack, unpack7, bind_assoc, pure_bind]
  refine (bind_ok hParse).trans ?_
  refine (bind_ok hReqLen).trans ?_
  refine (bind_ok hSig).trans ?_
  refine (bind_ok hW0).trans ?_
  refine (bind_ok hW1).trans ?_
  refine (bind_ok hDexMagic).trans ?_
  unfold checkOwnedMagic
  simp only [bind_assoc]
  refine (bind_ok (fwd_checkOwned _ _ _ _ (f1.owned (by
    rw [hA1]
    rfl))
    (f1.dataLen.trans (by
      rw [hSz1]
      decide))).run).trans ?_
  refine (bind_ok (fwd_checkMagic _ _ _ _ ((congrArg _ (u64_add_0 _)).symm.trans
    ((congrArg PortfolioHeader.magic hRdP).trans hP.2.2.2.2.2.2.2.2.2.2.2.2.1))).run).trans ?_
  refine (bind_ok (fwd_requireKeyEq _ _ _ _ (f0.key.trans
    ((congrArg PortfolioHeader.dex hRdP).trans hP.2.2.2.2.2.2.2.2.2.2.2.2.2.1).symm)).run).trans ?_
  refine (bind_ok hCustody1).trans ?_
  refine (bind_ok hCustody2).trans ?_
  refine (bind_ok (fwd_loadU64 _ _ _).run).trans ?_
  refine (bind_ok (require_succeeds _ _ _ (by
    rw [hIxWord]
    decide))).trans ?_
  refine (bind_ok (fwd_loadU8 _ _ _).run).trans ?_
  rw [hIxWord, hDecPre]
  refine (bind_ok hXferRun).trans ?_
  unfold Dex.add_vaultBalance Dex.add_totalCapital PortfolioHeader.add_capital
  refine (bind_ok (cash_add_ok (by
    change (u.readU64 (S.slots.dataPtr 0 + Dex.vaultBalanceOff)).toNat + (40_000 : UInt64).toNat < 2 ^ 64
    rw [hVbU]
    decide))).trans ?_
  refine (bind_ok (cash_add_ok (by
    change (u1.readU64 (S.slots.dataPtr 0 + Dex.totalCapitalOff)).toNat + (40_000 : UInt64).toNat < 2 ^ 64
    rw [hTcU1]
    decide))).trans ?_
  refine (bind_ok (cash_add_ok (by
    change (u2.readU64 (S.slots.dataPtr 1 + PortfolioHeader.capitalOff)).toNat + (40_000 : UInt64).toNat < 2 ^ 64
    rw [hCapU2]
    decide))).trans ?_
  rfl

private theorem depCol_dispatch_ok :
    ∃ t, Percolator.Core.dispatch ACC_MEM_LO
      (serializeTx depColChain depColMetas [abiWOwnerKey] (depositCollateralIx 40_000) abiVaultPid) = .ok () t :=
  depCol_dispatch_ok_of (depCol_localSetup [abiWOwnerKey])

private theorem depIns_dispatch_ok_of
    (S : LocalTxSetup depInsChain depInsMetas [abiWOwnerKey] (depositInsuranceIx 40_000) abiVaultPid) :
    ∃ t, Percolator.Core.dispatch ACC_MEM_LO
      (serializeTx depInsChain depInsMetas [abiWOwnerKey] (depositInsuranceIx 40_000) abiVaultPid) = .ok () t := by
  have hDisp := dispatch_op8_eq S (by decide) (by decide)
  have hL := depIns_lookups
  have hP := dep_data_props
  obtain ⟨u, hMemU, hFs3, hFs5, hSpanD, hWDvb, _, hWDti, hVbU, _, hTiU,
    hParse, hReqLen, hSig, hW0, hW1, hDexMagic, hCustody1, hCustody2, hIxWord, hDecPre, hXferRun⟩ :=
    dep_witness_common S (stKey := abiWMktKey) (op := IxOp.depositInsurance) rfl rfl
      hL.1 hL.2.2.1 hL.2.2.2.1 hL.2.2.2.2 (by decide +kernel)
  have hA1 : S.slots.acct ⟨1, by decide⟩ = depMktAcct := AgaveAuto.acctOrEmpty_eq_of_lookup hL.2.1
  have f0 := S.facts 0 (by decide)
  have f1 := S.facts 1 (by decide)
  have f3 := S.facts 3 (by decide)
  have f5 := S.facts 5 (by decide)
  have hSz1 : (S.slots.acct ⟨1, by decide⟩).data.size = Market.size.toNat := hA1 ▸ hP.2.2.1
  have hRdM : Market.read S.slots.sPre (S.slots.dataPtr 1) = Market.readBytes depMktAcct.data := by
    rw [← hA1]
    exact f1.readStruct (svm_codec Market) (Nat.le_of_eq hSz1.symm)
  have hStPre : S.slots.sPre.readU8 (AccountView.dataPtr (S.slots.slotPtr 1) + Market.statusOff) = STATUS_ACTIVE := by
    have h1 := f1.readU8 Market.statusOff (by
      rw [hA1, hP.2.2.1]
      decide)
    rw [hA1] at h1
    exact h1.trans (by decide +kernel)
  have hInsU : u.readU64 (S.slots.dataPtr 1 + Market.insuranceOff) = 0 :=
    (cash_xfer_keep_u64 S hMemU (k := ⟨1, by decide⟩) (by decide) (by decide) (by decide)
      hFs3 hFs5 (Nat.le_trans (by decide) (Nat.le_of_eq hSz1.symm))).trans
      ((congrArg Market.insurance hRdM).trans hP.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2)
  have hWM := FrameAuto.slot_data_subspan (off := 0) (w := Market.size)
    (S.nonDup ⟨1, by decide⟩) (by
      rw [hSz1]
      exact Nat.le_add_right _ _)
  have hSpanM : SpanValid (S.slots.dataPtr 1) Market.size := by
    simpa only [u64_add_0] using FrameAuto.slot_spanValid hWM (S.nonDup _)
  have hWMins := FrameAuto.slot_data_subspan (off := Market.insuranceOff) (w := 8)
    (S.nonDup ⟨1, by decide⟩) (by
      rw [hSz1]
      exact Nat.le_trans (by decide) (Nat.le_add_right _ _))
  let u1 := u.writeU64 (S.slots.dataPtr 1 + Market.insuranceOff)
    (u.readU64 (S.slots.dataPtr 1 + Market.insuranceOff) + 40_000)
  have hF1 : MemStackOr u u1 (inSpan (S.slots.dataPtr 1 + Market.insuranceOff) 8) :=
    memStackOr_writeU64 _ (Nat.le_of_lt (inAccMem_sub hSpanM (off := Market.insuranceOff) (by decide)).2)
  have hTiU1 : u1.readU64 (S.slots.dataPtr 0 + Dex.totalInsuranceOff) = 0 :=
    (readU64_outside_writes hF1 (FrameAuto.slot_spanValid hWDti (S.nonDup _))
      (Avoids.span (FrameAuto.slots_disjoint hWDti hWMins (Fin.ne_of_val_ne (by decide))
        (S.nonDup _) (S.nonDup _)))).trans hTiU
  let u2 := u1.writeU64 (S.slots.dataPtr 0 + Dex.totalInsuranceOff)
    (u1.readU64 (S.slots.dataPtr 0 + Dex.totalInsuranceOff) + 40_000)
  have hF2 : MemStackOr u1 u2 (inSpan (S.slots.dataPtr 0 + Dex.totalInsuranceOff) 8) :=
    memStackOr_writeU64 _ (Nat.le_of_lt (inAccMem_sub hSpanD (off := Dex.totalInsuranceOff) (by decide)).2)
  have hVbU2 : u2.readU64 (S.slots.dataPtr 0 + Dex.vaultBalanceOff) = 1_000_000 :=
    (readU64_outside_writes (hF1.trans hF2) (FrameAuto.slot_spanValid hWDvb (S.nonDup _))
      (Avoids.spans₂ (FrameAuto.slots_disjoint hWDvb hWMins (Fin.ne_of_val_ne (by decide))
          (S.nonDup _) (S.nonDup _))
        (FrameAuto.fields_disjoint hSpanD (by decide) (by decide) (.inl (by decide))))).trans hVbU
  refine ⟨u2.writeU64 (S.slots.dataPtr 0 + Dex.vaultBalanceOff)
    (u2.readU64 (S.slots.dataPtr 0 + Dex.vaultBalanceOff) + 40_000), ?_⟩
  rw [hDisp]
  unfold handleDepositInsurance
  simp only [VaultTransferAccs.unpack, unpack7, bind_assoc, pure_bind]
  refine (bind_ok hParse).trans ?_
  refine (bind_ok hReqLen).trans ?_
  refine (bind_ok hSig).trans ?_
  refine (bind_ok hW0).trans ?_
  refine (bind_ok hW1).trans ?_
  refine (bind_ok (fwd_checkWritable _ _ _ (f3.writable_ne (S.metaWritable ⟨3, by decide⟩ rfl))).run).trans ?_
  refine (bind_ok (fwd_checkWritable _ _ _ (f5.writable_ne (S.metaWritable ⟨5, by decide⟩ rfl))).run).trans ?_
  refine (bind_ok hDexMagic).trans ?_
  unfold checkOwnedMagic
  simp only [bind_assoc]
  refine (bind_ok (fwd_checkOwned _ _ _ _ (f1.owned (by
    rw [hA1]
    rfl))
    (f1.dataLen.trans (by
      rw [hSz1]
      rfl))).run).trans ?_
  refine (bind_ok (fwd_checkMagic _ _ _ _ ((congrArg _ (u64_add_0 _)).symm.trans
    ((congrArg Market.magic hRdM).trans hP.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1))).run).trans ?_
  refine (bind_ok (fwd_requireKeyEq _ _ _ _ (f0.key.trans
    ((congrArg Market.dex hRdM).trans hP.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1).symm)).run).trans ?_
  refine (bind_ok hCustody1).trans ?_
  refine (bind_ok hCustody2).trans ?_
  refine (bind_ok (fwd_loadU8 _ _ _).run).trans ?_
  refine (bind_ok (require_succeeds _ _ _ (by
    rw [hStPre]
    decide))).trans ?_
  refine (bind_ok (fwd_loadU64 _ _ _).run).trans ?_
  refine (bind_ok (require_succeeds _ _ _ (by
    rw [hIxWord]
    decide))).trans ?_
  refine (bind_ok (fwd_loadU8 _ _ _).run).trans ?_
  rw [hIxWord, hDecPre]
  refine (bind_ok hXferRun).trans ?_
  unfold Market.add_insurance Dex.add_totalInsurance Dex.add_vaultBalance
  refine (bind_ok (cash_add_ok (by
    change (u.readU64 (S.slots.dataPtr 1 + Market.insuranceOff)).toNat + (40_000 : UInt64).toNat < 2 ^ 64
    rw [hInsU]
    decide))).trans ?_
  refine (bind_ok (cash_add_ok (by
    change (u1.readU64 (S.slots.dataPtr 0 + Dex.totalInsuranceOff)).toNat + (40_000 : UInt64).toNat < 2 ^ 64
    rw [hTiU1]
    decide))).trans ?_
  refine (bind_ok (cash_add_ok (by
    change (u2.readU64 (S.slots.dataPtr 0 + Dex.vaultBalanceOff)).toNat + (40_000 : UInt64).toNat < 2 ^ 64
    rw [hVbU2]
    decide))).trans ?_
  rfl

private theorem depIns_dispatch_ok :
    ∃ t, Percolator.Core.dispatch ACC_MEM_LO
      (serializeTx depInsChain depInsMetas [abiWOwnerKey] (depositInsuranceIx 40_000) abiVaultPid) = .ok () t :=
  depIns_dispatch_ok_of (depIns_localSetup [abiWOwnerKey])

theorem depositCollateralBooksAndOwnerNV_proved : DepositCollateralBooksAndOwnerNV := by
  let S := depCol_localSetup [abiWOwnerKey]
  obtain ⟨t, hEq⟩ := depCol_dispatch_ok
  have hOk : coreOk depColChain abiVaultPid depColMetas [abiWOwnerKey] (depositCollateralIx 40_000) = true := by
    unfold coreOk Contract.succeeded
    rw [hEq]
  have hNe22 : abiVaultPid ≠ splToken2022ProgId := by decide +kernel
  have hPos : 0 < (depositCollateralIx 40_000).size := by decide
  have hOp : byteArrayRead (depositCollateralIx 40_000) 0 = IxOp.depositCollateral := by decide
  have hAmtRead : byteArrayReadU64 (depositCollateralIx 40_000) 1 = 40_000 := by decide +kernel
  obtain ⟨dex', pfl', owner', srcTok', mint', vault', tok', rest', d', p', hMs,
    _, _, _, _, _, _, _, _, hdFound, hdRead, hSolImp, hpFound, hpRead, _, hSpl⟩ :=
    depositCollateralBooksAndOwner_proved depColChain abiVaultPid depColMetas [abiWOwnerKey]
      (depositCollateralIx 40_000) S depCol_vaultLive hNe22 hPos hOp hOk
  have hMsEq : depColMetas = ⟨abiDexKey, true⟩ :: ⟨abiWPflKey, true⟩ :: ⟨abiWOwnerKey, false⟩ ::
      ⟨abiWDestKey, true⟩ :: ⟨abiWMintKey, false⟩ :: ⟨abiVaultKey, true⟩ :: ⟨splTokenProgId, false⟩ :: [] := rfl
  rw [hMsEq] at hMs
  simp only [List.cons.injEq] at hMs
  obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := hMs
  obtain ⟨_, ⟨src', hSrcFound, _, hSrcAmt⟩, ⟨v', hVFound, _, hVAmt⟩, _⟩ := hSpl rfl
  have hDexEq : depColChain.acctOrEmpty abiDexKey = depDexAcct :=
    AgaveAuto.acctOrEmpty_eq_of_lookup depCol_lookups.1
  have hPflEq : depColChain.acctOrEmpty abiWPflKey = depPflAcct :=
    AgaveAuto.acctOrEmpty_eq_of_lookup depCol_lookups.2.1
  have hVaultEq : depColChain.acctOrEmpty abiVaultKey = depVaultAcct :=
    AgaveAuto.acctOrEmpty_eq_of_lookup depCol_lookups.2.2.1
  have hSrcEq : depColChain.acctOrEmpty abiWDestKey = depSrcAcct :=
    AgaveAuto.acctOrEmpty_eq_of_lookup depCol_lookups.2.2.2.1
  have hSol0 : dexSolvent (Dex.readBytes depDexAcct.data) := by
    unfold dexSolvent
    decide +kernel
  refine ⟨depColChain, abiVaultPid, abiDexKey, abiWPflKey, abiWOwnerKey, abiWDestKey, abiWMintKey,
    abiVaultKey, depDexAcct, depPflAcct, depSrcAcct, depVaultAcct, d', p', src', v', 40_000,
    S, depCol_vaultLive, hNe22, hPos, hOp, by decide,
    depCol_lookups.1, depCol_lookups.2.1, depCol_lookups.2.2.2.1, depCol_lookups.2.2.1, hSol0,
    hOk, hdFound, hpFound, hSrcFound, hVFound, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hdRead, hDexEq, hAmtRead]
  · rw [hdRead, hDexEq, hAmtRead]
  · rw [hpRead, hPflEq, hAmtRead]
  · rw [hSrcAmt, hSrcEq, hAmtRead]
  · rw [hVAmt, hVaultEq, hAmtRead]
  · exact hSolImp (hDexEq.symm ▸ hSol0)

theorem depositCollateralRejectsUnsignedNV_proved : DepositCollateralRejectsUnsignedNV := by
  have hS := depCol_localSetup []
  have hPos : 0 < (depositCollateralIx 40_000).size := by decide
  have hOp : byteArrayRead (depositCollateralIx 40_000) 0 = IxOp.depositCollateral := by decide
  obtain ⟨hFail, hKeep⟩ := depositCollateralRejectsUnsigned_proved depColChain abiVaultPid
    ⟨abiDexKey, true⟩ ⟨abiWPflKey, true⟩ ⟨abiWOwnerKey, false⟩ ⟨abiWDestKey, true⟩
    ⟨abiWMintKey, false⟩ ⟨abiVaultKey, true⟩ ⟨splTokenProgId, false⟩ [] [] (depositCollateralIx 40_000)
    hS hPos hOp (Or.inl (by simp))
  have hSignedOk : coreOk depColChain abiVaultPid depColMetas [abiWOwnerKey] (depositCollateralIx 40_000) = true := by
    obtain ⟨t, hEq⟩ := depCol_dispatch_ok
    unfold coreOk Contract.succeeded
    rw [hEq]
  exact ⟨depColChain, abiVaultPid, abiDexKey, abiWPflKey, abiWOwnerKey, abiWDestKey, abiWMintKey,
    abiVaultKey, depPflAcct, 40_000, hS, hPos, hOp, depCol_lookups.2.1,
    dep_data_props.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hFail, hKeep, hSignedOk⟩

theorem depositInsuranceBooksAndSolvencyNV_proved : DepositInsuranceBooksAndSolvencyNV := by
  let S := depIns_localSetup [abiWOwnerKey]
  obtain ⟨t, hEq⟩ := depIns_dispatch_ok
  have hOk : coreOk depInsChain abiVaultPid depInsMetas [abiWOwnerKey] (depositInsuranceIx 40_000) = true := by
    unfold coreOk Contract.succeeded
    rw [hEq]
  have hNe22 : abiVaultPid ≠ splToken2022ProgId := by decide +kernel
  have hPos : 0 < (depositInsuranceIx 40_000).size := by decide
  have hOp : byteArrayRead (depositInsuranceIx 40_000) 0 = IxOp.depositInsurance := by decide
  have hAmtRead : byteArrayReadU64 (depositInsuranceIx 40_000) 1 = 40_000 := by decide +kernel
  obtain ⟨dex', mkt', dep', srcTok', mint', vault', tok', rest', d', m', hMs,
    _, _, _, _, _, _, _, _, _, hdFound, hdRead, hSolImp, hmFound, hmRead, hSpl⟩ :=
    depositInsuranceBooksAndSolvency_proved depInsChain abiVaultPid depInsMetas [abiWOwnerKey]
      (depositInsuranceIx 40_000) S depIns_vaultLive hNe22 hPos hOp hOk
  have hMsEq : depInsMetas = ⟨abiDexKey, true⟩ :: ⟨abiWMktKey, true⟩ :: ⟨abiWOwnerKey, false⟩ ::
      ⟨abiWDestKey, true⟩ :: ⟨abiWMintKey, false⟩ :: ⟨abiVaultKey, true⟩ :: ⟨splTokenProgId, false⟩ :: [] := rfl
  rw [hMsEq] at hMs
  simp only [List.cons.injEq] at hMs
  obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := hMs
  obtain ⟨_, ⟨src', hSrcFound, _, hSrcAmt⟩, ⟨v', hVFound, _, hVAmt⟩, _⟩ := hSpl rfl
  have hDexEq : depInsChain.acctOrEmpty abiDexKey = depDexAcct :=
    AgaveAuto.acctOrEmpty_eq_of_lookup depIns_lookups.1
  have hMktEq : depInsChain.acctOrEmpty abiWMktKey = depMktAcct :=
    AgaveAuto.acctOrEmpty_eq_of_lookup depIns_lookups.2.1
  have hVaultEq : depInsChain.acctOrEmpty abiVaultKey = depVaultAcct :=
    AgaveAuto.acctOrEmpty_eq_of_lookup depIns_lookups.2.2.1
  have hSrcEq : depInsChain.acctOrEmpty abiWDestKey = depSrcAcct :=
    AgaveAuto.acctOrEmpty_eq_of_lookup depIns_lookups.2.2.2.1
  have hSol0 : dexSolvent (Dex.readBytes depDexAcct.data) := by
    unfold dexSolvent
    decide +kernel
  refine ⟨depInsChain, abiVaultPid, abiDexKey, abiWMktKey, abiWOwnerKey, abiWDestKey, abiWMintKey,
    abiVaultKey, depDexAcct, depMktAcct, depSrcAcct, depVaultAcct, d', m', src', v', 40_000,
    S, depIns_vaultLive, hNe22, hPos, hOp, by decide,
    depIns_lookups.1, depIns_lookups.2.1, depIns_lookups.2.2.2.1, depIns_lookups.2.2.1, hSol0,
    hOk, hdFound, hmFound, hSrcFound, hVFound, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hdRead, hDexEq, hAmtRead]
  · rw [hdRead, hDexEq, hAmtRead]
  · rw [hmRead, hMktEq, hAmtRead]
  · rw [hSrcAmt, hSrcEq, hAmtRead]
  · rw [hVAmt, hVaultEq, hAmtRead]
  · exact hSolImp (hDexEq.symm ▸ hSol0)

theorem depositInsuranceRejectsUnsignedNV_proved : DepositInsuranceRejectsUnsignedNV := by
  have hS := depIns_localSetup []
  have hPos : 0 < (depositInsuranceIx 40_000).size := by decide
  have hOp : byteArrayRead (depositInsuranceIx 40_000) 0 = IxOp.depositInsurance := by decide
  obtain ⟨hFail, hKeep⟩ := depositInsuranceRejectsUnsigned_proved depInsChain abiVaultPid
    ⟨abiDexKey, true⟩ ⟨abiWMktKey, true⟩ ⟨abiWOwnerKey, false⟩ ⟨abiWDestKey, true⟩
    ⟨abiWMintKey, false⟩ ⟨abiVaultKey, true⟩ ⟨splTokenProgId, false⟩ [] [] (depositInsuranceIx 40_000)
    hS hPos hOp (Or.inl (by simp))
  have hSignedOk : coreOk depInsChain abiVaultPid depInsMetas [abiWOwnerKey] (depositInsuranceIx 40_000) = true := by
    obtain ⟨t, hEq⟩ := depIns_dispatch_ok
    unfold coreOk Contract.succeeded
    rw [hEq]
  exact ⟨depInsChain, abiVaultPid, abiDexKey, abiWMktKey, abiWOwnerKey, abiWDestKey, abiWMintKey,
    abiVaultKey, depMktAcct, 40_000, hS, hPos, hOp, depIns_lookups.2.1,
    dep_data_props.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hFail, hKeep, hSignedOk⟩

end Percolator.Core.Proofs
