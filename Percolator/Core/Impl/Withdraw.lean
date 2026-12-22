import Percolator.Core.Impl.Core
import Percolator.Core.Kernels

/-!
# Percolator.Core.Impl.Withdraw

Declarative `LeanSVM.Verify.VerifiedCpiHandler2` specification for REAL compiled
`Percolator.Core.dispatch` Op 7 (`IxOp.withdrawCollateral`, `VaultOps.handleWithdrawCollateral`).
-/
namespace Percolator.Core.Impl

open LeanSVM LeanSVM.CPI LeanSVM.Verify LeanSVM.Verify.Query LeanSVM.Verify.VerifiedHandler
open LeanSVM.Verify.VerifiedCpiHandler
open Percolator

/-- Zero-copy `Query` matching `Kernels.checkTokenProg` (canonical SPL Token or Token-2022). -/
@[inline] def checkTokenProgQuery {ι : Type} {l : Nat} (i : ι) : Query ι l Unit :=
  ⟨fun p => Kernels.checkTokenProg (p.slot i),
   fun x =>
     if x.key i == splTokenProgId || x.key i == splToken2022ProgId then .ok ()
     else .error PErr.invalidTokenProg,
   fun _ => True,
   fun {x p s} h _ => by
     have hk : readPubkey s (AccountView.keyPtr (p.slot i)) = x.key i := by
       simpa [Key.ptr, Key.get] using h.key (.account i) trivial
     have hEq : ∀ (w0 w1 w2 w3 : UInt64),
         (s.readU64 (AccountView.keyPtr (p.slot i) + 0) == w0 &&
          s.readU64 (AccountView.keyPtr (p.slot i) + 8) == w1 &&
          s.readU64 (AccountView.keyPtr (p.slot i) + 16) == w2 &&
          s.readU64 (AccountView.keyPtr (p.slot i) + 24) == w3) =
         (x.key i == ⟨w0, w1, w2, w3⟩) := by
       intro w0 w1 w2 w3
       rw [← hk]
       simp only [readPubkey, u64_add_0]
       apply Bool.eq_iff_iff.mpr
       simp [and_assoc]
     unfold Kernels.checkTokenProg LeanSVM.Token2022.checkTokenOr2022ProgWithErr
       LeanSVM.Token2022.keyIsSplToken LeanSVM.Token2022.keyIsToken2022
     simp only [Bind.bind, SolanaM.bind, Pure.pure, SolanaM.pure, loadU64, rawLoadU64,
       hEq, splTokenProgId, splToken2022ProgId, SolanaM.require, Query.result]
     split
     · rename_i ht
       simp [ht, SolanaM.pure]
     · rename_i hf
       simp [hf, SolanaM.fail]⟩

/-- Decoded inputs read by Op 7 (`IxOp.withdrawCollateral`) before debits and CPI. -/
structure WithdrawRead where
  amount   : UInt64
  freeCap  : UInt64
  lockedMm : UInt64
  totalIm  : UInt64
  totCap   : UInt64
  vaultBal : UInt64
  decimals : UInt8
  bump     : UInt8

/-- Named wire-order account slots for Op 7 (`IxOp.withdrawCollateral`). -/
inductive WithdrawSlot where
  | dex | pfl | owner | dest | mint | vault | tok

/-- Declarative PDA-signed SPL `TransferChecked` CPI for Op 7 (`IxOp.withdrawCollateral`). -/
@[inline] def withdrawTransferCall : SplTransferCall WithdrawSlot WithdrawRead (UInt64 × UInt64 × UInt64) where
  tokProg  := .tok
  src      := .vault
  mint     := .mint
  dst      := .dest
  auth     := .pda .vault TAG_DEX_VAULT .dex WithdrawRead.bump
  amount   := fun r _ => r.amount
  decimals := WithdrawRead.decimals

/-- Clock + open-leg freshness gate for Op 7 (`IxOp.withdrawCollateral`): reads the cluster slot
    and verifies every active open leg in `pfl` against `curSlot` and trailing `Market` accounts. -/
@[inline] def withdrawClock (pfl : AccountView) (trailStart trailCnt progId : Ptr) : SolanaM UInt64 := do
  let curSlot ← Kernels.getClockSlot
  let freshCtx ← stackAlloc Kernels.FreshCtx.size
  Kernels.FreshCtx.set_progId freshCtx progId
  Kernels.FreshCtx.set_mktArr freshCtx 0
  Kernels.FreshCtx.set_nArr freshCtx 0
  Kernels.FreshCtx.set_trailStart freshCtx (if trailCnt > 0 then trailStart else 0)
  Kernels.FreshCtx.set_trailCnt freshCtx trailCnt
  Kernels.checkAllLegsFreshLoop (AccountView.dataPtr pfl) freshCtx curSlot 0 true
  return curSlot

/-- Pure `Scalar` specification for Op 7 withdrawal arithmetic and margin checks. -/
@[inline] def withdrawComputeSpec (r : WithdrawRead) : Scalar (UInt64 × UInt64 × UInt64) := do
  Scalar.require (r.amount <= r.freeCap) PErr.insufficientFunds
  let remFree ← Scalar.sub r.freeCap r.amount
  let effCap ← Scalar.add remFree r.lockedMm
  Scalar.require (effCap >= r.totalIm) PErr.insufficientMargin
  let newTotCap ← Scalar.sub r.totCap r.amount
  let newVBal ← Scalar.sub r.vaultBal r.amount
  return (remFree, newTotCap, newVBal)

/-- Straight-line `SolanaM` lowering of `withdrawComputeSpec` (no nested `Scalar.bind` join points). -/
@[inline] def withdrawComputeRun (r : WithdrawRead) : SolanaM (UInt64 × UInt64 × UInt64) := do
  SolanaM.require (r.amount <= r.freeCap) PErr.insufficientFunds
  let remFree ← checkedSub64 r.freeCap r.amount
  let effCap ← checkedAdd64 remFree r.lockedMm
  SolanaM.require (effCap >= r.totalIm) PErr.insufficientMargin
  let newTotCap ← checkedSub64 r.totCap r.amount
  let newVBal ← checkedSub64 r.vaultBal r.amount
  return (remFree, newTotCap, newVBal)

@[inline] def withdrawCompute (r : WithdrawRead) : Scalar (UInt64 × UInt64 × UInt64) :=
  ⟨withdrawComputeRun r, (withdrawComputeSpec r).eval,
    fun s => (withdrawComputeSpec r).valid s⟩

/-- Op 7 (`IxOp.withdrawCollateral`): owner-signed collateral withdrawal validating custody and
    open-leg freshness (via `withdrawClock`), updating `PortfolioHeader.capital`, `Dex.totalCapital`,
    and `Dex.vaultBalance`, and invoking the declarative PDA-signed SPL `TransferChecked` CPI
    (`withdrawTransferCall`) from `vaultPda` to `destTok`.
    Accounts: `0: dex (W), 1: pfl (W), 2: owner (S), 3: destTok (W), 4: mint, 5: vaultPda (W),
    6: tokProg` (plus optional trailing market accounts for open legs). -/
@[inline] def withdrawCollateralHandler :
    VerifiedCpiHandler2 WithdrawSlot 9 WithdrawRead (UInt64 × UInt64 × UInt64) where
  first    := .pfl
  second   := .dex
  specs    := []
  distinct := []
  errAlias := PErr.aliasedAccounts
  read     := do
    Query.check (← Query.signer .owner) Err.missingRequiredSignature
    Query.check (← Query.writable .dex) Err.invalidAccountData
    Query.check (← Query.writable .pfl) Err.invalidAccountData
    Query.check (← Query.same (.owner .dex) .program) Err.illegalOwner
    Query.check ((← Query.size .dex) == Dex.size) Err.invalidAccountData
    Query.check ((← Query.tag .dex Dex.magicOff) == MAGIC_DEX) PErr.invalidMagic
    Query.check (← Query.same (.owner .pfl) .program) Err.illegalOwner
    Query.check ((← Query.size .pfl) == PflOff.size) Err.invalidAccountData
    Query.check ((← Query.tag .pfl PortfolioHeader.magicOff) == MAGIC_PORTFOLIO) PErr.invalidMagic
    Query.check (← Query.same (.field .pfl PortfolioHeader.dexOff) (.account .dex)) PErr.dexMismatch
    Query.check (← Query.same (.field .pfl PortfolioHeader.ownerOff) (.account .owner)) PErr.ownerMismatch
    checkTokenProgQuery .tok
    Query.check (← Query.same (.field .dex Dex.quoteMintOff) (.account .mint)) PErr.mintMismatch
    Query.check (← Query.same (.field .dex Dex.vaultPdaOff) (.account .vault)) PErr.vaultMismatch
    Query.check (← Query.same (.owner .mint) (.account .tok)) PErr.invalidTokenProg
    Query.check (← Query.same (.owner .vault) (.account .tok)) PErr.invalidTokenProg
    Query.check (!(← Query.same (.account .dest) (.account .vault))) PErr.aliasedAccounts
    let amount ← Query.arg 1
    Query.check (amount > 0) PErr.invalidParams
    let freeCap ← Query.word .pfl PortfolioHeader.capitalOff
    let lockedMm ← Query.word .pfl PortfolioHeader.totalLockedMmOff
    let totalIm ← Query.word .pfl PortfolioHeader.totalImOff
    let totCap ← Query.word .dex Dex.totalCapitalOff
    let vaultBal ← Query.word .dex Dex.vaultBalanceOff
    let decimals ← Query.byte .dex Dex.decimalsOff
    let bump ← Query.byte .dex Dex.vaultBumpOff
    return ⟨amount, freeCap, lockedMm, totalIm, totCap, vaultBal, decimals, bump⟩
  compute  := fun r _ => withdrawCompute r
  fields₁  := fun _ _ res =>
    LeanSVM.Writes.nil.put PortfolioHeader.capitalOff res.1
  fields₂  := fun _ _ res =>
    LeanSVM.Writes.nil
      |>.put Dex.vaultBalanceOff res.2.2
      |>.put Dex.totalCapitalOff res.2.1
  after    := splAfter withdrawTransferCall

/-- Direct `Query.CpiUpdate2` projection of `withdrawCollateralHandler` (zero-closure inlining for sBPF,
    definitionally identical to `withdrawCollateralHandler.toCpiUpdate2` since `specs = []`, `distinct = []`). -/
@[inline] def withdrawAction :
    Query.CpiUpdate2 WithdrawSlot 9 WithdrawRead (UInt64 × UInt64 × UInt64) where
  first    := .pfl
  second   := .dex
  read     := withdrawCollateralHandler.read
  compute  := withdrawCollateralHandler.compute
  fields₁  := withdrawCollateralHandler.fields₁
  fields₂  := withdrawCollateralHandler.fields₂
  after    := withdrawCollateralHandler.after

end Percolator.Core.Impl
