import Percolator.Verify.TypedPortfolioSumsTrace
import Percolator.Verify.TypedCoreOwnerScopedNi

namespace Percolator.Verify.TypedGenesisFlatExit
open LeanSVM LeanSVM.Verify Percolator TypedChainComposition TypedCoreNoninterference
open TypedOutageExit TypedChainSums TypedSimpleWire TypedCoreOwnerScopedNi TypedFrozenAndGenesis

/-- Endpoint backing from `PortfolioSums` alone. -/
theorem portfolio_le_totalCapital_of_sums {p d o k : Pubkey} {db : AccountDb} {n : Nat}
    (h : FlatNonDelegatedPortfolioAt p d o db k n) (sums : PortfolioSums p db d) :
    n ≤ (pflOf (db.acctOrEmpty k)).capital.toNat ∧
    (pflOf (db.acctOrEmpty k)).capital.toNat ≤ (dexOf (db.acctOrEmpty d)).totalCapital.toNat := by
  obtain ⟨a, ha, live, dex, _, _, _, lock, _, cap⟩ := h
  have bound := sums.portfolio_le_totalCapital ⟨ha, live, dex⟩
  simpa only [Chain.acctOrEmpty, ha, portfolioCredit, lock, UInt64.toNat_zero, Nat.add_zero] using
    And.intro cap bound

open TypedMigrationBounty in
/-- `core_full_flat_withdraw_of_endpoint`, needing only `PortfolioSums` at the endpoint. -/
theorem core_full_flat_withdraw_of_portfolioSums
    (w : TypedWorld) {c0 cN : AccountDb} {tr : w.AgaveTrace c0 cN}
    (scope : VaultScopedTrace w tr) (h0 : w.Inv c0)
    (pflKey ownerKey destKey mintKey tokKey : Pubkey) (cap0 : Nat)
    (hFlat : FlatNonDelegatedPortfolioAt w.progId w.dexKey ownerKey cN pflKey cap0)
    (positive : 0 < cap0) (sums : PortfolioSums w.progId cN w.dexKey)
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
        vlt'.splAmount = vlt.splAmount - amount ∧ dst'.splAmount = dst.splAmount + amount := by
  have backing := portfolio_le_totalCapital_of_sums hFlat sums
  have localChecks := full_withdraw_local_checks hFlat positive
  obtain ⟨f, hf, live, dex, owner, flat, _, _, _, _⟩ := hFlat
  have readF : cN.acctOrEmpty pflKey = f := by simp only [Chain.acctOrEmpty, hf]
  rw [readF] at backing localChecks ixAmt splNoOv ⊢
  have total : (pflOf f).capital.toNat ≤ (dexOf d).totalCapital.toNat := by
    simpa only [Chain.acctOrEmpty, hd] using backing.2
  have flat8 : ∀ j : UInt64, j.toNat < 8 →
      (portfolioLayout.readSlotBytes f.data j.toNat).active = 0 ∨
      (portfolioLayout.readSlotBytes f.data j.toNat).side = SIDE_FLAT :=
    fun j hj => flat ⟨j.toNat, hj⟩
  obtain ⟨_, _, _, _, _, _, t, cOut, disp, commit, hScoped, _, inv, frozen, rules, _, _,
      _, f', vlt', dst', _, hf', hv', hdst', _, _, capital, vault, dest⟩ :=
    bounty_core_frozen_and_withdraw_to_migrate w scope h0 pflKey ownerKey destKey mintKey tokKey
      d f dst mnt vlt ix (pflOf f).capital hOwnerSign hSeedDom bounds distinct hd hf hdst hmnt hvlt
      ixOp ixLen ixAmt localChecks.1 live.1 live.2.1 live.2.2 ⟨dex, owner⟩ tokId dexMint
      flat8 (Nat.le_refl _) localChecks.2.2.1 localChecks.2.2.2 total splOwn splSz mintInit mintDec
      destSt destMint vaultNN destNN splNoOv pda
  refine ⟨backing.1, t, cOut, disp, commit, hScoped, inv, frozen, rules,
    f', vlt', dst', hf', hv', hdst', ?_, vault, dest⟩
  exact capital.trans (UInt64.sub_self _)

/-- Concatenate Agave traces. -/
theorem traceAppend {w : TypedWorld} {a b c : AccountDb} (t1 : w.AgaveTrace a b) :
    w.AgaveTrace b c → w.AgaveTrace a c
  | .refl _ => t1
  | .step t h => .step (traceAppend t1 t) h

theorem vaultScoped_traceAppend {w : TypedWorld} {a b c : AccountDb} {t1 : w.AgaveTrace a b}
    {t2 : w.AgaveTrace b c} (s1 : VaultScopedTrace w t1) (s2 : VaultScopedTrace w t2) :
    VaultScopedTrace w (traceAppend t1 t2) := by
  induction s2 with
  | refl => exact s1
  | step _ sc ih => exact .step ih sc

/-- Unconditional exit from clean genesis: no endpoint bucket-sum hypothesis. -/
theorem core_unconditional_flat_withdraw_from_genesis
    (w : TypedWorld) {c0 c1 cMid cN : AccountDb} {signers : List Pubkey} {mintKey payer : Pubkey}
    (genesis : TypedGenesisReachable.CleanGenesis w c0 mintKey payer)
    (step : TypedGenesisReachable.InitDexStep w c0 signers mintKey payer c1)
    {tr1 : w.AgaveTrace c1 cMid} (scope1 : VaultScopedTrace w tr1)
    (pflKey ownerKey destKey mintKey' tokKey : Pubkey) (cap0 : Nat)
    (history : OwnerScopedHistory w ownerKey pflKey cMid cN)
    (scope : VaultScopedTrace w history.toAgaveTrace)
    (flat : FlatNonDelegatedPortfolioAt w.progId w.dexKey ownerKey cMid pflKey cap0)
    (positive : 0 < cap0) (d dst mnt vlt : ChainAcct)
    (hOwnerSign : w.allowedSigners ownerKey ∧ ¬ w.isOffCurve ownerKey)
    (hSeedDom : ∀ bump : UInt8, w.vaultSeedDomain (pda3SeedsBytes TAG_DEX_VAULT w.dexKey bump))
    (bounds : AgaveTxBounds cN (withdrawMetas w.dexKey pflKey ownerKey destKey mintKey' w.vaultKey tokKey)
      [ownerKey] (withdrawIx (pflOf (cN.acctOrEmpty pflKey)).capital))
    (distinct : [w.dexKey, pflKey, ownerKey, destKey, mintKey', w.vaultKey, tokKey].Nodup)
    (hd : cN.accts w.dexKey = some d) (hdst : cN.accts destKey = some dst)
    (hmnt : cN.accts mintKey' = some mnt) (hvlt : cN.accts w.vaultKey = some vlt)
    (tokId : tokKey = splTokenProgId) (dexMint : (dexOf d).quoteMint = mintKey')
    (splOwn : mnt.owner = splTokenProgId ∧ dst.owner = splTokenProgId)
    (splSz : mnt.data.size = 82 ∧ dst.data.size = 165)
    (mintInit : byteArrayRead mnt.data 45 = 1)
    (mintDec : byteArrayRead mnt.data 44 = (dexOf d).decimals)
    (destSt : byteArrayRead dst.data 108 = 1) (destMint : byteArrayReadPubkey dst.data 0 = mintKey')
    (vaultNN : byteArrayReadU32 vlt.data 109 = 0) (destNN : byteArrayReadU32 dst.data 109 = 0)
    (splNoOv : dst.splAmount.toNat + (pflOf (cN.acctOrEmpty pflKey)).capital.toNat < 2 ^ 64)
    (pda : pdaDerive (pda3SeedsBytes TAG_DEX_VAULT w.dexKey (dexOf d).vaultBump)
      (pubkeyToBytes w.progId) = pubkeyToBytes w.vaultKey) :
    let amount := (pflOf (cN.acctOrEmpty pflKey)).capital
    cap0 ≤ amount.toNat ∧ ∃ (t : SvmState) (cOut : AccountDb),
      Core.dispatch ACC_MEM_LO
        (serializeTx cN (withdrawMetas w.dexKey pflKey ownerKey destKey mintKey' w.vaultKey tokKey)
          [ownerKey] (withdrawIx amount) w.progId) = .ok () t ∧
      cOut = commitTx cN (withdrawMetas w.dexKey pflKey ownerKey destKey mintKey' w.vaultKey tokKey)
        [ownerKey] t ∧
      w.Inv cOut ∧ w.Frozen c1 cOut ∧ RulesFrozen w.progId w.dexKey c1 cOut ∧
      ∃ (f' vlt' dst' : ChainAcct),
        cOut.accts pflKey = some f' ∧ cOut.accts w.vaultKey = some vlt' ∧
        cOut.accts destKey = some dst' ∧ (pflOf f').capital = 0 ∧
        vlt'.splAmount = vlt.splAmount - amount ∧ dst'.splAmount = dst.splAmount + amount := by
  have scopeAll := vaultScoped_traceAppend scope1 scope
  have start := TypedGenesisReachable.genesis_initDex_establishes_fullInv w genesis step
  have sums := (TypedPortfolioSumsTrace.programAgaveTrace_portfolioSums_from_genesis w genesis
    step scopeAll).2
  obtain ⟨hcap, t, cOut, disp, commit, _, inv, frozen, rules, rest⟩ :=
    core_full_flat_withdraw_of_portfolioSums w scopeAll start.1 pflKey ownerKey destKey mintKey'
      tokKey cap0 (flat_nondelegated_survives_owner_scoped_history history flat) positive sums
      d dst mnt vlt (withdrawIx (pflOf (cN.acctOrEmpty pflKey)).capital) hOwnerSign hSeedDom
      bounds distinct hd hdst hmnt hvlt (withdrawIx_op _) (by simp) (withdrawIx_amount _) tokId
      dexMint splOwn splSz mintInit mintDec destSt destMint vaultNN destNN splNoOv pda
  exact ⟨hcap, t, cOut, disp, commit, inv, frozen, rules, rest⟩

end Percolator.Verify.TypedGenesisFlatExit

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedGenesisFlatExit."
