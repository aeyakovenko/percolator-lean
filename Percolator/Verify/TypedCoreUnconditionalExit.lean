import Percolator.Verify.TypedCoreNiSimpleVault
import Percolator.Verify.TypedCoreNiRefreshClaim
import Percolator.Verify.TypedCoreNiTrade

namespace Percolator.Verify.TypedCoreUnconditionalExit
open LeanSVM LeanSVM.Verify Percolator TypedChainComposition TypedCoreNoninterference
open TypedOutageExit TypedChainSums TypedSimpleWire
open TypedCoreNiSimpleVault TypedCoreNiRefreshClaim TypedCoreNiTrade TypedFrozenAndGenesis

/-- Permissionless credit handlers commute with replacement of the CPI handler. -/
private theorem credit_default_run {o : LiveOp} {c metas sg ix p hCpi post}
    (scope : o = .refreshLeg ∨ o = .claimResolved)
    (run : o.handler ACC_MEM_LO (serializeTxWithCpi c metas sg ix p hCpi) = .ok () post) :
    ∃ t, o.handler ACC_MEM_LO (serializeTx c metas sg ix p) = .ok () t ∧
      commitTx c metas sg t = commitTx c metas sg post := by
  exact cpiFree_default_run (cpiFree_credit scope) run

/-- All live opcodes preserve the portfolio. Retired, unknown and failed instructions revert. -/
theorem core_dispatch_preserves_flat_nondelegated {w : TypedWorld} {c metas signers ix hCpi}
    {ownerKey pflKey : Pubkey} {minCap : Nat}
    (flat : FlatNonDelegatedPortfolioAt w.progId w.dexKey ownerKey c pflKey minCap)
    (absent : ownerKey ∉ signers) (bounds : AgaveTxBounds c metas signers ix)
    (policy : CpiPolicyAgave w.progId hCpi) :
    FlatNonDelegatedPortfolioAt w.progId w.dexKey ownerKey
      (executeChainTxnWithCpi c w.progId Core.dispatch metas signers ix hCpi) pflKey minCap := by
  unfold executeChainTxnWithCpi
  dsimp only
  cases run : Core.dispatch ACC_MEM_LO (serializeTxWithCpi c metas signers ix w.progId hCpi) with
  | err _ _ => exact flat
  | ok value post =>
    cases value
    change FlatNonDelegatedPortfolioAt w.progId w.dexKey ownerKey (commitTx c metas signers post)
      pflKey minCap
    obtain ⟨o, _, _, _, _, _, _, _, _, handler⟩ := dispatch_ok_is_live run
    by_cases simple : o ∈ [.initDex, .createMarket, .updateOracle, .initPortfolio,
        .startWindDown, .resolveMarket, .closeAccount, .setPortfolioMatcher]
    · exact simple_preserves_flat_nondelegated simple flat absent bounds policy handler
    by_cases vault : o ∈ [.depositCollateral, .withdrawCollateral, .depositInsurance,
        .withdrawInsurance, .claimReward, .depositBuffer, .withdrawBuffer]
    · exact vault_preserves_flat_nondelegated vault flat absent bounds policy handler
    by_cases credit : o = .refreshLeg ∨ o = .claimResolved
    · obtain ⟨t, ht, commit⟩ := credit_default_run credit handler
      rw [← commit]
      rcases credit with rfl | rfl
      · exact refreshLeg_preserves_flat_nondelegated flat bounds ht
      · exact claimResolved_preserves_flat_nondelegated flat bounds ht
    cases o
    all_goals simp_all
    all_goals first
      | exact trade_preserves_flat_nondelegated flat absent bounds handler
      | exact liquidate_preserves_flat_nondelegated flat absent bounds policy handler
      | exact clearDeadLeg_preserves_flat_nondelegated flat bounds handler
      | exact tradeWithMatcher_preserves_flat_nondelegated flat absent bounds policy handler

/-- Every Agave step without the owner's signature preserves the protected portfolio. -/
theorem agaveStep_preserves_flat_nondelegated {w : TypedWorld} {c c' : AccountDb} {sg : List Pubkey}
    {ownerKey pflKey : Pubkey} {minCap : Nat} (step : w.Step c c' sg)
    (absent : ownerKey ∉ sg)
    (flat : FlatNonDelegatedPortfolioAt w.progId w.dexKey ownerKey c pflKey minCap) :
    FlatNonDelegatedPortfolioAt w.progId w.dexKey ownerKey c' pflKey minCap := by
  cases step with
  | tick _ eq => exact flat.of_accts_eq eq
  | externalTx _ ne ext => exact flat.of_external ne ext
  | targetTx _ _ _ bounds _ =>
    exact core_dispatch_preserves_flat_nondelegated flat absent bounds
      (defaultCpiHandler_satisfies_cpiPolicyAgave _)
  | inboundCpi _ _ _ bounds _ =>
    exact core_dispatch_preserves_flat_nondelegated flat absent bounds
      (defaultCpiHandler_satisfies_cpiPolicyAgave _)
  | matcherTx _ _ _ _ policy _ bounds _ =>
    exact core_dispatch_preserves_flat_nondelegated flat absent bounds policy

/-- Arbitrary other-user history preserves flatness, identity, nondelegation and the capital floor. -/
theorem flat_nondelegated_survives_other_users {w : TypedWorld} {c0 cN : AccountDb}
    {tr : w.AgaveTrace c0 cN} {ownerKey pflKey : Pubkey} {minCap : Nat}
    (history : NoOwnerSignTrace w ownerKey tr)
    (flat : FlatNonDelegatedPortfolioAt w.progId w.dexKey ownerKey c0 pflKey minCap) :
    FlatNonDelegatedPortfolioAt w.progId w.dexKey ownerKey cN pflKey minCap := by
  induction history with
  | refl => exact flat
  | step _ absent ih => exact agaveStep_preserves_flat_nondelegated ‹_› absent ih

/-- Withdraw all current capital after arbitrary other-user history, with exact SPL credit,
zero remaining capital, extended scoped history, preserved invariants and frozen rules.
The remaining arguments are exactly the endpoint theorem's positive-capital, backing and ABI checks. -/
theorem core_unconditional_flat_withdraw_after_other_users
    (w : TypedWorld) {c0 cN : AccountDb} {tr : w.AgaveTrace c0 cN}
    (scope : VaultScopedTrace w tr) (h0 : w.Inv c0)
    (pflKey ownerKey destKey mintKey tokKey : Pubkey) (cap0 : Nat)
    (history : NoOwnerSignTrace w ownerKey tr)
    (flat : FlatNonDelegatedPortfolioAt w.progId w.dexKey ownerKey c0 pflKey cap0)
    (positive : 0 < cap0) (sums : TypedChainBucketSumsConserved w.progId cN w.dexKey)
    (d dst mnt vlt : ChainAcct) (ix : ByteArray)
    (hOwnerSign : w.allowedSigners ownerKey ∧ ¬ w.isOffCurve ownerKey)
    (hSeedDom : ∀ bump : UInt8, w.vaultSeedDomain (pda3SeedsBytes TAG_DEX_VAULT w.dexKey bump))
    (bounds : AgaveTxBounds cN (withdrawMetas w.dexKey pflKey ownerKey destKey mintKey w.vaultKey tokKey)
      [ownerKey] ix)
    (distinct : [w.dexKey, pflKey, ownerKey, destKey, mintKey, w.vaultKey, tokKey].Nodup)
    (hd : cN.accts w.dexKey = some d) (hdst : cN.accts destKey = some dst)
    (hmnt : cN.accts mintKey = some mnt) (hvlt : cN.accts w.vaultKey = some vlt)
    (ixOp : byteArrayRead ix 0 = IxOp.withdrawCollateral) (ixLen : 9 ≤ ix.size)
    (ixAmt : byteArrayReadU64 ix 1 = (pflOf (cN.acctOrEmpty pflKey)).capital)
    (tokId : tokKey = splTokenProgId) (dexMint : (dexOf d).quoteMint = mintKey)
    (splOwn : mnt.owner = splTokenProgId ∧ dst.owner = splTokenProgId)
    (splSz : mnt.data.size = 82 ∧ dst.data.size = 165)
    (mintInit : byteArrayRead mnt.data 45 = 1)
    (mintDec : byteArrayRead mnt.data 44 = (dexOf d).decimals)
    (destSt : byteArrayRead dst.data 108 = 1) (destMint : byteArrayReadPubkey dst.data 0 = mintKey)
    (vaultNN : byteArrayReadU32 vlt.data 109 = 0) (destNN : byteArrayReadU32 dst.data 109 = 0)
    (splNoOv : dst.splAmount.toNat + (pflOf (cN.acctOrEmpty pflKey)).capital.toNat < 2 ^ 64)
    (pda : pdaDerive (pda3SeedsBytes TAG_DEX_VAULT w.dexKey (dexOf d).vaultBump)
      (pubkeyToBytes w.progId) = pubkeyToBytes w.vaultKey) :
    let amount := (pflOf (cN.acctOrEmpty pflKey)).capital
    cap0 ≤ amount.toNat ∧ ∃ (t : SvmState) (cOut : AccountDb),
      Core.dispatch ACC_MEM_LO
        (serializeTx cN (withdrawMetas w.dexKey pflKey ownerKey destKey mintKey w.vaultKey tokKey)
          [ownerKey] ix w.progId) = .ok () t ∧
      cOut = commitTx cN (withdrawMetas w.dexKey pflKey ownerKey destKey mintKey w.vaultKey tokKey)
        [ownerKey] t ∧
      (∃ trOut : w.AgaveTrace c0 cOut, VaultScopedTrace w trOut) ∧
      w.Inv cOut ∧ w.Frozen c0 cOut ∧ RulesFrozen w.progId w.dexKey c0 cOut ∧
      ∃ (f' vlt' dst' : ChainAcct),
        cOut.accts pflKey = some f' ∧ cOut.accts w.vaultKey = some vlt' ∧
        cOut.accts destKey = some dst' ∧ (pflOf f').capital = 0 ∧
        vlt'.splAmount = vlt.splAmount - amount ∧ dst'.splAmount = dst.splAmount + amount :=
  core_full_flat_withdraw_of_endpoint w scope h0 pflKey ownerKey destKey mintKey tokKey cap0
    (flat_nondelegated_survives_other_users history flat) positive sums d dst mnt vlt ix
    hOwnerSign hSeedDom bounds distinct hd hdst hmnt hvlt ixOp ixLen ixAmt tokId dexMint splOwn splSz
    mintInit mintDec destSt destMint vaultNN destNN splNoOv pda

end Percolator.Verify.TypedCoreUnconditionalExit
#audit_namespace "Percolator.Verify.TypedCoreUnconditionalExit."
