import Percolator.Vault.Proofs.VaultSpotSettle

/-!
# `SetVaultMatcher` binds only a context that holds lamports

An account without lamports is removed at the end of the transaction, and its address could then hold another
context. The vault reads the parameters of the context only here, so it asks for lamports here.
-/
namespace Percolator.Vault.Proofs.SetVaultMatcher

open LeanSVM LeanSVM.Input LeanSVM.CPI LeanSVM.Verify LeanSVM.Verify.ConstructiveChainAuto
open LeanSVM.Verify.TxForward LeanSVM.Verify.CheckedDispatch LeanSVM.Verify.SvmPeel
open LeanSVM.Verify.TxCpiFrameAuto LeanSVM.Verify.CpiCallerFrame
open Percolator Percolator.PercolatorVault Percolator.Vault.Proofs.SpotSettle

theorem pureM_marketAllowed (vData : Ptr) (mid i count : UInt64) :
    PureM (checkPvMarketAllowedLoop vData mid i count) := by
  fun_induction checkPvMarketAllowedLoop vData mid i count with
  | case1 i hi ih =>
    refine PureM.bind PureOp.pureM fun w => ?_
    split
    · exact PureOp.pureM
    · exact ih
  | case2 => exact PureOp.pureM

theorem pureM_subsetMarkets (vData markets : Ptr) (vCount i count : UInt64) :
    PureM (checkSubsetMarketsLoop vData markets vCount i count) := by
  fun_induction checkSubsetMarketsLoop vData markets vCount i count with
  | case1 i hi ih =>
    exact PureM.bind PureOp.pureM fun _ => PureM.bind (pureM_marketAllowed _ _ _ _) fun _ => ih
  | case2 => exact PureOp.pureM

theorem pureM_noCustomFeed (mcData : Ptr) (i count : UInt64) :
    PureM (checkAmmNoCustomFeedLoop mcData i count) := by
  fun_induction checkAmmNoCustomFeedLoop mcData i count with
  | case1 i hi _ ih =>
    exact PureM.bind PureOp.pureM fun _ => PureM.bind PureOp.pureM fun _ => PureM.bind PureOp.pureM fun _ =>
      PureM.bind PureOp.pureM fun _ => ih
  | case2 => exact PureOp.pureM

theorem pureM_requireNonDup (acc : AccountView) : PureM (PercolatorVault.requireNonDup acc) :=
  PureM.bind PureOp.pureM fun _ => PureOp.pureM

theorem pureM_isZero (p : Ptr) : PureM (pvPubkeyIsZero p) := by
  unfold pvPubkeyIsZero
  repeat' with_reducible first | exact PureOp.pureM | apply PureM.bind | intro _

/-- A successful `SetVaultMatcher` binds a context that holds lamports. -/
theorem context_live {input : Ptr} {s s' : SvmState} (h : handleSetVaultMatcher input s = .ok () s') :
    ∃ n vault ix progId payer vaultPfl vaultAuth percProg mc,
      parseIxOnly input s = .ok (n, vault, ix, progId) s ∧
      AccountView.nextCursor vault s = .ok payer s ∧ AccountView.nextCursor payer s = .ok vaultPfl s ∧
      AccountView.nextCursor vaultPfl s = .ok vaultAuth s ∧ AccountView.nextCursor vaultAuth s = .ok percProg s ∧
      AccountView.nextCursor percProg s = .ok mc s ∧ s.readU64 (mc + ABI.accLamportsOffset) ≠ 0 := by
  rw [handleSetVaultMatcher_eq] at h
  svm_symexec h
  refine ⟨_, _, _, _, _, _, _, _, mc, hparse, hcursor, hcursor_1, hcursor_2, hcursor_3, hcursor_4, ?_⟩
  obtain ⟨_, h⟩ := pure_bind_peel (pureM_isZero _) h
  iterate 16 obtain ⟨_, h⟩ := pure_bind_peel PureOp.pureM h
  obtain ⟨_, h⟩ := pure_bind_peel (pureM_subsetMarkets _ _ _ _ _) h
  obtain ⟨_, h⟩ := pure_bind_peel (pureM_noCustomFeed _ _ _) h
  rw [CheckedDispatch.bind_ok (show AccountView.lamports mc s = .ok _ s from rfl)] at h
  exact bne_iff_ne.mp (SvmPeel.bind_require_ok h).1

end Percolator.Vault.Proofs.SetVaultMatcher

open Lean Elab Command in
#eval show CommandElabM Unit from
  liftTermElabM (LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Vault.Proofs.SetVaultMatcher.")
