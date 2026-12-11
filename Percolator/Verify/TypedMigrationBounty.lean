/-
  Percolator.Verify.TypedMigrationBounty

  Compositional formal proof of:
    "Frozen upgrade keys + unconditional withdrawal-to-migrate regardless of arbitrary user
     transaction sequences (assuming no LVR, oracle, or keeper attacks)"
-/
import Percolator.Verify.TypedComposition
import Percolator.Verify.TypedFrozenAndGenesis
import Percolator.Verify.TypedOutageExit
import Percolator.Verify.TypedGeneralLiveness
import Percolator.Verify.TypedVaultAuditSpecs
import Percolator.Verify.TypedIncentivesSpecs

namespace Percolator.Verify.TypedMigrationBounty

open LeanSVM LeanSVM.Verify
open Percolator
open Percolator.Verify.TypedChainComposition
open Percolator.Verify.TypedComposition
open Percolator.Verify.TypedFrozenAndGenesis
open Percolator.Verify.TypedOutageExit
open Percolator.Verify.TypedGeneralLiveness
open Percolator.Verify.TypedVaultAmmRewards
open Percolator.Verify.TypedVaultAuditSpecs
open Percolator.Verify.TypedInsuranceSpecs
open Percolator.Verify.TypedModuleMathAndIns
open Percolator.Verify.TypedGovernanceSpecs
open Percolator.Verify.TypedIncentivesSpecs

private theorem cpi_eq_default (c : AccountDb) (metas : List TxAccMeta) (sg : List Pubkey)
    (ix : ByteArray) (pid : Pubkey) :
    serializeTxWithCpi c metas sg ix pid defaultCpiHandler = serializeTx c metas sg ix pid := rfl

private theorem vaultScopedTrace_cast {w : TypedWorld} {c0 c1 c2 : AccountDb}
    (h : c1 = c2) {tr : w.AgaveTrace c0 c1} (sc : VaultScopedTrace w tr) :
    VaultScopedTrace w (h ▸ tr) := by
  subst h
  exact sc

/-- **Theorem 1 (`bounty_core_frozen_and_withdraw_to_migrate`)**:
    Over ANY arbitrary `w.AgaveTrace c0 cN` with `VaultScopedTrace w tr` and `h0 : w.Inv c0`,
    Core authorities and all 10 market-rule fields stay frozen (`w.Frozen c0 cN` and `RulesFrozen`),
    counter solvency holds (`liabilities = vaultBal ≤ splBal`), and any backing `TypedChainTrace`
    has `unauthorisedOut = 0` and only authorized opcodes `{7, 9, 12, 21, 25}` ever debit the vault.
    Given a user's flat-leg `Op 7 WithdrawCollateral` preconditions at `cN`, appending a signed
    `Op 7` step produces a concrete post-state `cOut` reachable by `w.AgaveTrace c0 cOut`, preserving
    `w.Inv cOut`, `w.Frozen c0 cOut`, and `RulesFrozen w.progId w.dexKey c0 cOut`, while transferring
    exact `amount` from the SPL vault to the user's destination token account. -/
theorem bounty_core_frozen_and_withdraw_to_migrate
    (w : TypedWorld) {c0 cN : AccountDb} {tr : w.AgaveTrace c0 cN}
    (scope : VaultScopedTrace w tr) (h0 : w.Inv c0)
    (pflKey ownerKey destKey mintKey tokKey : Pubkey)
    (d f dst mnt vlt : ChainAcct) (ix : ByteArray) (amount : UInt64)
    (hOwnerSign : w.allowedSigners ownerKey ∧ ¬ w.isOffCurve ownerKey)
    (hSeedDom : ∀ bump : UInt8, w.vaultSeedDomain (pda3SeedsBytes TAG_DEX_VAULT w.dexKey bump))
    (bounds : AgaveTxBounds cN (withdrawMetas w.dexKey pflKey ownerKey destKey mintKey w.vaultKey tokKey)
      [ownerKey] ix)
    (distinct : [w.dexKey, pflKey, ownerKey, destKey, mintKey, w.vaultKey, tokKey].Nodup)
    (hd : cN.accts w.dexKey = some d) (hf : cN.accts pflKey = some f)
    (hdst : cN.accts destKey = some dst) (hmnt : cN.accts mintKey = some mnt)
    (hvlt : cN.accts w.vaultKey = some vlt)
    (ixOp : byteArrayRead ix 0 = IxOp.withdrawCollateral) (ixLen : 9 ≤ ix.size)
    (ixAmt : byteArrayReadU64 ix 1 = amount) (amtPos : 0 < amount.toNat)
    (pflOwn : f.owner = w.progId) (pflSz : f.data.size = portfolioLayout.totalSize.toNat)
    (pflMagic : (PortfolioHeader.readBytes f.data).magic = MAGIC_PORTFOLIO)
    (linked : (PortfolioHeader.readBytes f.data).dex = w.dexKey ∧
      (PortfolioHeader.readBytes f.data).owner = ownerKey)
    (tokId : tokKey = splTokenProgId) (dexMint : (Dex.readBytes d.data).quoteMint = mintKey)
    (flat : ∀ j : UInt64, j.toNat < 8 →
      (portfolioLayout.readSlotBytes f.data j.toNat).active = 0 ∨
      (portfolioLayout.readSlotBytes f.data j.toNat).side = SIDE_FLAT)
    (capGe : amount.toNat ≤ (PortfolioHeader.readBytes f.data).capital.toNat)
    (noOv : ((PortfolioHeader.readBytes f.data).capital.toNat - amount.toNat) +
      (PortfolioHeader.readBytes f.data).totalLockedMm.toNat < 2 ^ 64)
    (imOk : (PortfolioHeader.readBytes f.data).totalIm.toNat ≤
      ((PortfolioHeader.readBytes f.data).capital.toNat - amount.toNat) +
      (PortfolioHeader.readBytes f.data).totalLockedMm.toNat)
    (totCapGe : amount.toNat ≤ (Dex.readBytes d.data).totalCapital.toNat)
    (splOwn : mnt.owner = splTokenProgId ∧ dst.owner = splTokenProgId)
    (splSz : mnt.data.size = 82 ∧ dst.data.size = 165)
    (mintInit : byteArrayRead mnt.data 45 = 1)
    (mintDec : byteArrayRead mnt.data 44 = (Dex.readBytes d.data).decimals)
    (destSt : byteArrayRead dst.data 108 = 1)
    (destMint : byteArrayReadPubkey dst.data 0 = mintKey)
    (vaultNN : byteArrayReadU32 vlt.data 109 = 0) (destNN : byteArrayReadU32 dst.data 109 = 0)
    (splNoOv : dst.splAmount.toNat + amount.toNat < 2 ^ 64)
    (pda : pdaDerive (pda3SeedsBytes TAG_DEX_VAULT w.dexKey (Dex.readBytes d.data).vaultBump)
      (pubkeyToBytes w.progId) = pubkeyToBytes w.vaultKey) :
    w.Inv cN ∧ w.Frozen c0 cN ∧ RulesFrozen w.progId w.dexKey c0 cN ∧
    w.liabilities cN = w.vaultBal cN ∧ w.vaultBal cN ≤ w.splBal cN ∧
    (∀ {log : List StepRec}, TypedChainTrace w log c0 cN →
      (log.map w.recUnauth).sum = 0 ∧
      (log.map w.recAuth).sum + w.vaultBal cN ≤ (log.map w.recIn).sum + w.vaultBal c0 ∧
      (∀ r ∈ log, w.splBal r.post < w.splBal r.pre → ∃ o : LiveOp, r.kind = .live o ∧
        (o.code = 7 ∨ o.code = 9 ∨ o.code = 12 ∨ o.code = 21 ∨ o.code = 25))) ∧
    ∃ t cOut,
      Core.dispatch ACC_MEM_LO
        (serializeTx cN (withdrawMetas w.dexKey pflKey ownerKey destKey mintKey w.vaultKey tokKey)
          [ownerKey] ix w.progId) = .ok () t ∧
      cOut = commitTx cN (withdrawMetas w.dexKey pflKey ownerKey destKey mintKey w.vaultKey tokKey)
        [ownerKey] t ∧
      w.AgaveTrace c0 cOut ∧ w.Inv cOut ∧ w.Frozen c0 cOut ∧
      RulesFrozen w.progId w.dexKey c0 cOut ∧
      w.liabilities cOut = w.vaultBal cOut ∧ w.vaultBal cOut ≤ w.splBal cOut ∧
      ∃ d' f' vlt' dst',
        cOut.accts w.dexKey = some d' ∧ cOut.accts pflKey = some f' ∧
        cOut.accts w.vaultKey = some vlt' ∧ cOut.accts destKey = some dst' ∧
        (Dex.readBytes d'.data).totalCapital = (Dex.readBytes d.data).totalCapital - amount ∧
        (Dex.readBytes d'.data).vaultBalance = (Dex.readBytes d.data).vaultBalance - amount ∧
        (PortfolioHeader.readBytes f'.data).capital =
          (PortfolioHeader.readBytes f.data).capital - amount ∧
        vlt'.splAmount = vlt.splAmount - amount ∧ dst'.splAmount = dst.splAmount + amount := by
  obtain ⟨hInvN, hFrzN, hLiabN, hBalN, _⟩ := programAgaveTrace_vault_never_insolvent w scope h0
  have hInvN' := hInvN
  obtain ⟨dA, vA, hdA, hdIs, hdVlt, hdCons, hvA, hvIs, hvMint, hvAuth, _, hvBal, _, _⟩ := hInvN'
  cases hd.symm.trans hdA
  cases hvlt.symm.trans hvA
  have hVaultBalGe : amount.toNat ≤ (Dex.readBytes d.data).vaultBalance.toNat := by
    unfold DexBucketsConserved dexOf at hdCons
    omega
  have hSplBal : amount.toNat ≤ vlt.splAmount.toNat := Nat.le_trans hVaultBalGe hvBal
  obtain ⟨t, disp, _, _, d', f', vlt', dst', hd', hf', hv', hdst', _, _, _, _, _, _, _, _,
      tc, vb, cap, va, da⟩ :=
    op7_withdraw_constructive cN w.progId w.dexKey pflKey ownerKey destKey mintKey w.vaultKey tokKey
      d f dst mnt vlt ix amount bounds distinct hd hf hdst hmnt hvlt ixOp ixLen ixAmt amtPos
      ⟨hdIs.1, pflOwn⟩ ⟨hdIs.2.1, pflSz⟩ ⟨hdIs.2.2, pflMagic⟩ linked tokId dexMint hdVlt
      flat capGe noOv imOk totCapGe hVaultBalGe ⟨hvIs.1, splOwn.1, splOwn.2⟩
      ⟨hvIs.2.1, splSz.1, splSz.2⟩ mintInit mintDec hvIs.2.2 destSt
      (hvMint.trans dexMint) destMint vaultNN destNN hvAuth hSplBal splNoOv pda w.hVaultOff
  let metas := withdrawMetas w.dexKey pflKey ownerKey destKey mintKey w.vaultKey tokKey
  let hSignList : ∀ k ∈ ([ownerKey] : List Pubkey), w.allowedSigners k ∧ ¬ w.isOffCurve k :=
    fun k hk => (List.mem_singleton.mp hk) ▸ hOwnerSign
  let step0 : w.Step cN (executeChainTxnWithCpi cN w.progId Core.dispatch metas [ownerKey] ix
      defaultCpiHandler) [ownerKey] :=
    ProgramAgaveStep.targetTx cN metas [ownerKey] ix bounds hSignList
  have hExec : executeChainTxnWithCpi cN w.progId Core.dispatch metas [ownerKey] ix
      defaultCpiHandler = commitTx cN metas [ownerKey] t := by
    unfold executeChainTxnWithCpi
    dsimp only
    rw [cpi_eq_default, disp]
  let trOut0 : w.AgaveTrace c0 (executeChainTxnWithCpi cN w.progId Core.dispatch metas [ownerKey] ix
      defaultCpiHandler) :=
    ProgramAgaveTrace.step tr step0
  let scopeOut0 : VaultScopedTrace w trOut0 :=
    VaultScopedTrace.step scope (VaultScopedStep.targetTx bounds hSignList
      (fun _ _ _ _ _ _ bump => hSeedDom bump))
  have scopeOut : VaultScopedTrace w (hExec ▸ trOut0) := vaultScopedTrace_cast hExec scopeOut0
  obtain ⟨hInvOut, hFrzOut, hLiabOut, hBalOut, _⟩ :=
    programAgaveTrace_vault_never_insolvent w scopeOut h0
  refine ⟨hInvN, hFrzN, rulesFrozen_of_authFrozen hFrzN, hLiabN, hBalN, ?_,
    t, commitTx cN metas [ownerKey] t, disp, rfl, hExec ▸ trOut0, hInvOut, hFrzOut,
    rulesFrozen_of_authFrozen hFrzOut, hLiabOut, hBalOut, d', f', vlt', dst',
    hd', hf', hv', hdst', tc, vb, cap, va, da⟩
  intro log ctr
  have hb := bounty_not_claimable w ctr h0
  exact ⟨hb.2.2.2.2.1, hb.2.2.2.2.2.1, no_unauthorized_outflow w ctr h0⟩

/-- **Theorem 2 (`bounty_lp_and_insurance_withdraw_to_migrate`)**:
    Assuming no LVR, oracle, or keeper attacks, both isolated LP modules support unconditional
    withdrawal-to-migrate:
    - `PercolatorVault`: 50% equity immediate withdrawal headroom from any 10%-IM-admitted state,
      100% sum-of-withdrawals solvency once unwound, un-griefable AMM exit vs cancel, and
      `vault_bounty_not_claimable`.
    - `InsuranceModule`: when no fronting deficit (`F = 0`), pro-rata cash withdrawals preserve
      share-price NAV, positive payouts when `S ≤ burn * I`, exact compiled payout arithmetic,
      and share-burn accounting. -/
theorem bounty_lp_and_insurance_withdraw_to_migrate :
    (type_of% @PercolatorVault.pv_hysteresis_half_equity_withdrawal_headroom) ∧
    (type_of% @PercolatorVault.pv_hysteresis_exit_gate_passes) ∧
    (type_of% @PercolatorVault.pv_sum_withdrawals_solvent) ∧
    (type_of% @op7_full_preconditions_and_ungriefability) ∧
    (type_of% @op8_full_preconditions_and_symmetric_ungriefability) ∧
    (type_of% @op7_op8_handlers_mutually_exclusive) ∧
    (type_of% @vault_bounty_not_claimable) ∧
    (∀ I S b : Nat, 0 < S → b ≤ S →
      let payout := (b * I) / S
      payout ≤ I ∧ I * (S - b) ≤ (I - payout) * S) ∧
    (type_of% @withdraw_exact_payout_nonzero) ∧
    (type_of% @compiled_withdraw_exact_payout) ∧
    (type_of% @insModule_withdraw_share_burn) :=
  ⟨@PercolatorVault.pv_hysteresis_half_equity_withdrawal_headroom,
   @PercolatorVault.pv_hysteresis_exit_gate_passes,
   @PercolatorVault.pv_sum_withdrawals_solvent,
   @op7_full_preconditions_and_ungriefability,
   @op8_full_preconditions_and_symmetric_ungriefability,
   @op7_op8_handlers_mutually_exclusive,
   @vault_bounty_not_claimable,
   fun I S b hS hLe =>
     let h := withdraw_cash_only_preserves_both I 0 S b hS hLe
     ⟨h.1, h.2.1⟩,
   @withdraw_exact_payout_nonzero,
   @compiled_withdraw_exact_payout,
   @insModule_withdraw_share_burn⟩

/-- **Theorem 3 (`bounty_gov_frozen_and_non_destructive_migration`)**:
    Over ANY `EscrowTrace` and ANY `SchedTrace`, governance escrow stays full-reserve so voters
    can unlock and migrate after `votingEndSlot`; governance holds zero mint authority, treasury,
    or Core/Vault custody; `AddTarget` migrates future incentives to a new frozen program without
    mutating any existing account; schedule writes obey `activationDelayEpochs ≥ 1` timelock;
    and a strict `50%+1+ε` counter-vote can veto any pending change instantly. -/
theorem bounty_gov_frozen_and_non_destructive_migration :
    (type_of% @gov_51pct_bounded_to_future_emissions_and_locked_stake) ∧
    (type_of% @incentives_addTarget_migrates_without_mutating_existing) ∧
    (type_of% @schedTrace_timelocked) :=
  ⟨@gov_51pct_bounded_to_future_emissions_and_locked_stake,
   @incentives_addTarget_migrates_without_mutating_existing,
   @schedTrace_timelocked⟩

/-- **Theorem 4 (`bounty_freeze_keys_and_withdraw_to_migrate`)**:
    Master compositional headline combining Core frozen authorities/rules + constructive `Op 7`
    withdrawal-to-migrate over arbitrary traces (plus stale-oracle open-leg withdrawal and live
    opcode exhaustion), LP & insurance vault withdrawal-to-migrate (`PercolatorVault` 50% headroom
    + unwound 100% solvency + un-griefable exit; `InsuranceModule` `F = 0` NAV-preserving
    withdrawal + share burn), and governance non-custodial escrow + non-destructive incentive
    migration + timelock/veto guarantees. -/
theorem bounty_freeze_keys_and_withdraw_to_migrate
    (totalIm equity payoutLp totalShares capital : Nat) (sharesList : List Nat)
    (hIm : totalIm ≤ equity / 10) (hPay : payoutLp ≤ equity / 2)
    (hShares : sharesList.sum ≤ totalShares)
    (I S b burn dly xCap pend payoutIns : Nat) (hS : 0 < S) (hb : b ≤ S)
    (hEq : payoutIns = if dly = 0 then mulDivNat burn I S
      else min (mulDivNat burn I S) (mulDivNat burn xCap pend))
    (hLive : S ≤ burn * I) (hPend : 0 < dly → 0 < pend) (hCap : 0 < dly → pend ≤ burn * xCap)
    {vault : Nat} {ledger : Nat → Nat} (escTr : EscrowTrace vault ledger)
    {delay : UInt64} {lo hi : Nat} {x y : Sched} {v : UInt64}
    (schTr : SchedTrace delay lo hi x y) (hShort : hi ≤ lo + delay.toNat)
    (hHeld : ∀ e : UInt64, e.toNat < lo + delay.toNat → x.inForce e = v) :
    (type_of% @bounty_core_frozen_and_withdraw_to_migrate) ∧
    (type_of% @market_rules_frozen_trace_unconditional) ∧
    (type_of% @live_code_iff_not_dead) ∧
    (type_of% @op7_withdraw_open_leg_stale_oracle) ∧
    (totalIm ≤ (equity - payoutLp) / 5 ∧
      (sharesList.map (fun sh => PercolatorVault.pvWithdrawPayoutNat sh totalShares capital)).sum ≤
        capital ∧
      (type_of% @op7_full_preconditions_and_ungriefability) ∧
      (type_of% @op8_full_preconditions_and_symmetric_ungriefability) ∧
      (type_of% @op7_op8_handlers_mutually_exclusive)) ∧
    ((b * I) / S ≤ I ∧ I * (S - b) ≤ (I - (b * I) / S) * S ∧ 0 < payoutIns ∧
      (type_of% @insModule_withdraw_share_burn)) ∧
    (((∀ n, sumTo ledger n ≤ vault) ∧ ∀ i, ledger i ≤ vault) ∧
      (∀ e : UInt64, e.toNat < lo + delay.toNat → y.inForce e = v) ∧
      (type_of% @gov_no_mint_authority_or_treasury) ∧
      (type_of% @gov_at_best_future_tail_emissions_only) ∧
      (type_of% @incentives_addTarget_migrates_without_mutating_existing) ∧
      (type_of% @incentives_vetoPendingActivation_spec)) :=
  let ⟨hPvIm, _, hPvSum, hOp7, hOp8, hMut, _, hInsCash, hInsPos, _, hInsBurn⟩ :=
    bounty_lp_and_insurance_withdraw_to_migrate
  let ⟨⟨hGovTail, hGovNoMint, _, _, hEscrow, _, hVeto, _⟩, hAdd, hSch⟩ :=
    bounty_gov_frozen_and_non_destructive_migration
  ⟨@bounty_core_frozen_and_withdraw_to_migrate,
   @market_rules_frozen_trace_unconditional,
   @live_code_iff_not_dead,
   @op7_withdraw_open_leg_stale_oracle,
   ⟨hPvIm totalIm equity payoutLp hIm hPay, hPvSum totalShares capital sharesList hShares,
    hOp7, hOp8, hMut⟩,
   ⟨(hInsCash I S b hS hb).1, (hInsCash I S b hS hb).2,
    hInsPos hEq hS hLive hPend hCap, hInsBurn⟩,
   ⟨hEscrow escTr, hSch schTr hShort hHeld, hGovNoMint, hGovTail, hAdd, hVeto⟩⟩

#print axioms bounty_core_frozen_and_withdraw_to_migrate
#print axioms bounty_lp_and_insurance_withdraw_to_migrate
#print axioms bounty_gov_frozen_and_non_destructive_migration
#print axioms bounty_freeze_keys_and_withdraw_to_migrate

end Percolator.Verify.TypedMigrationBounty

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedMigrationBounty."
