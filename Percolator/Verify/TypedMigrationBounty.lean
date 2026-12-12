/-
  Percolator.Verify.TypedMigrationBounty

  Scoped Core histories, loader-linked immutability, constructive migration exits,
  sequential LP redemption arithmetic, insurance NAV, and governance escrow/schedule compositions.
-/
import Percolator.Verify.TypedComposition
import Percolator.Verify.TypedFrozenAndGenesis
import Percolator.Verify.TypedOutageExit
import Percolator.Verify.TypedGeneralLiveness
import Percolator.Verify.TypedVaultAuditSpecs
import Percolator.Verify.TypedChainSums
import Percolator.Verify.TypedPnlSolvent
import Percolator.Verify.TypedInsExitLiveness
import Percolator.Verify.TypedMultiMarketOutageExit
import Percolator.Verify.TypedIncentivesSpecs

namespace Percolator.Verify.TypedMigrationBounty

open LeanSVM LeanSVM.Verify
open Percolator
open Percolator.Verify.TypedChainComposition
open Percolator.Verify.TypedComposition
open Percolator.Verify.TypedFrozenAndGenesis
open Percolator.Verify.TypedMultiMarketOutageExit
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

def CoreWithdrawPost (c post : Chain) (pid dexKey pflKey destKey vaultKey : Pubkey) (d f dst vlt : ChainAcct)
    (amount : UInt64) : Prop :=
  (∀ key, key ≠ dexKey → key ≠ pflKey → key ≠ destKey → key ≠ vaultKey → post.accts key = c.accts key) ∧
  ∃ d' f' vlt' dst', post.accts dexKey = some d' ∧ post.accts pflKey = some f' ∧ post.accts vaultKey = some vlt' ∧
    post.accts destKey = some dst' ∧ d'.owner = pid ∧ f'.owner = pid ∧ vlt'.owner = vlt.owner ∧ dst'.owner = dst.owner ∧
    d'.data.size = d.data.size ∧ f'.data.size = f.data.size ∧ vlt'.data.size = vlt.data.size ∧ dst'.data.size =
    dst.data.size ∧ (dexOf d').totalCapital = (dexOf d).totalCapital - amount ∧ (dexOf d').vaultBalance =
    (dexOf d).vaultBalance - amount ∧ (PortfolioHeader.readBytes f'.data).capital = (PortfolioHeader.readBytes
      f.data).capital - amount ∧ vlt'.splAmount =
    vlt.splAmount - amount ∧ dst'.splAmount = dst.splAmount + amount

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
       (∃ trOut : w.AgaveTrace c0 cOut, VaultScopedTrace w trOut) ∧
      CoreWithdrawPost cN cOut w.progId w.dexKey pflKey destKey w.vaultKey d f dst vlt amount ∧
      w.Inv cOut ∧ w.Frozen c0 cOut ∧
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
  obtain ⟨dA, vA, hdA, hdIs, hdVlt, hdCons, hvA, hvIs, hvMint, hvAuth, hvDelegate, hvBal, _, _⟩ := hInvN'
  cases hd.symm.trans hdA
  cases hvlt.symm.trans hvA
  have hVaultBalGe : amount.toNat ≤ (Dex.readBytes d.data).vaultBalance.toNat := by
    unfold DexBucketsConserved dexOf at hdCons
    omega
  have hSplBal : amount.toNat ≤ vlt.splAmount.toNat := Nat.le_trans hVaultBalGe hvBal
  obtain ⟨t, disp, _, post⟩ :=
    op7_withdraw_constructive (vaultDelegate := by
      intro tag
      have noDelegate : byteArrayReadU32 vlt.data 72 = 0 := hvDelegate
      rw [noDelegate] at tag
      contradiction) cN w.progId w.dexKey pflKey ownerKey destKey mintKey w.vaultKey tokKey
      d f dst mnt vlt ix amount bounds distinct hd hf hdst hmnt hvlt ixOp ixLen ixAmt amtPos
      ⟨hdIs.1, pflOwn⟩ ⟨hdIs.2.1, pflSz⟩ ⟨hdIs.2.2, pflMagic⟩ linked tokId dexMint hdVlt
      flat capGe noOv imOk totCapGe hVaultBalGe ⟨hvIs.1, splOwn.1, splOwn.2⟩
      ⟨hvIs.2.1, splSz.1, splSz.2⟩ mintInit mintDec hvIs.2.2 destSt
      (hvMint.trans dexMint) destMint vaultNN destNN hvAuth hSplBal splNoOv pda w.hVaultOff
  have fullPost : CoreWithdrawPost cN _ w.progId w.dexKey pflKey destKey w.vaultKey d f dst vlt amount := post
  obtain ⟨_, d', f', vlt', dst', hd', hf', hv', hdst', _, _, _, _, _, _, _, _,
      tc, vb, cap, va, da⟩ := post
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
    t, commitTx cN metas [ownerKey] t, disp, rfl, ⟨hExec ▸ trOut0, scopeOut⟩, fullPost, hInvOut, hFrzOut,
    rulesFrozen_of_authFrozen hFrzOut, hLiabOut, hBalOut, d', f', vlt', dst',
    hd', hf', hv', hdst', tc, vb, cap, va, da⟩
  intro log ctr
  have hb := bounty_not_claimable w ctr h0
  exact ⟨hb.2.2.2.2.1, hb.2.2.2.2.2.1, no_unauthorized_outflow w ctr h0⟩

/-- Core invocations keep this key read-only. External steps use the runtime ownership rule. -/
inductive CoreReadOnly (w : TypedWorld) (key : Pubkey) :
    {c c' : AccountDb} → {sg : List Pubkey} → w.Step c c' sg → Prop
  | tick {c c'} (slot accts) : CoreReadOnly w key (.tick (c := c) (c' := c') slot accts)
  | external {c c'} (ext ne law) : CoreReadOnly w key (.externalTx (c := c) (c' := c') ext ne law)
  | target {c metas sg ix} (bounds sign) (ro : metaIsWritable metas key = false) :
      CoreReadOnly w key (.targetTx c metas sg ix bounds sign)
  | inbound {c metas sg ix} (bounds sign) (ro : metaIsWritable metas key = false) :
      CoreReadOnly w key (.inboundCpi c metas sg ix bounds sign)
  | matcher {c metas sg ix handler} (policy guard bounds sign) (ro : metaIsWritable metas key = false) :
      CoreReadOnly w key (.matcherTx c metas sg ix handler policy guard bounds sign)

inductive ReadOnlyHistory (w : TypedWorld) (key : Pubkey) :
    {c c' : AccountDb} → w.AgaveTrace c c' → Prop
  | refl (c) : ReadOnlyHistory w key (.refl c)
  | step {c0 c1 c2 sg} {tr : w.AgaveTrace c0 c1} {st : w.Step c1 c2 sg}
      (pre : ReadOnlyHistory w key tr) (ro : CoreReadOnly w key st) : ReadOnlyHistory w key (.step tr st)

/-- Lamports may grow, but the funded portfolio's owner and data survive the whole history. -/
theorem readOnly_history_portfolio {w : TypedWorld} {key : Pubkey} {c0 cN : AccountDb}
    {tr : w.AgaveTrace c0 cN} (history : ReadOnlyHistory w key tr) {f0 : ChainAcct}
    (get : c0.accts key = some f0) (own : f0.owner = w.progId) :
    ∃ fN, cN.accts key = some fN ∧ fN.owner = w.progId ∧ fN.data = f0.data := by
  induction history with
  | refl => exact ⟨f0, get, own, rfl⟩
  | @step c1 c2 sg tr st pre ro ih =>
    obtain ⟨f, hf, ho, data⟩ := ih
    cases ro with
    | tick _ accts => exact ⟨f, by rw [accts, hf], ho, data⟩
    | external _ ne ext =>
      obtain ⟨lam, _, post⟩ := ProgramAgaveStep.externalTx_preserves_progOwned ne ext hf ho
      exact ⟨{ f with lamports := lam }, post, ho, data⟩
    | target _ _ ro =>
      exact ⟨f, (executeChainTxnWithCpi_readOnly_eq _ _ _ _ _ _ _ ro).trans hf, ho, data⟩
    | inbound _ _ ro =>
      exact ⟨f, (executeChainTxnWithCpi_readOnly_eq _ _ _ _ _ _ _ ro).trans hf, ho, data⟩
    | matcher _ _ _ _ ro =>
      exact ⟨f, (executeChainTxnWithCpi_readOnly_eq _ _ _ _ _ _ _ ro).trans hf, ho, data⟩

/-- A portfolio funded and flat at the start survives read-only Core history and exits in full. -/
theorem bounty_core_readOnly_history_full_capital
    (w : TypedWorld) {c0 cN : AccountDb} {tr : w.AgaveTrace c0 cN}
    (scope : VaultScopedTrace w tr) (h0 : w.Inv c0)
    (pflKey ownerKey destKey mintKey tokKey : Pubkey)
    (history : ReadOnlyHistory w pflKey tr)
    (sums : TypedChainSums.TypedChainBucketSumsConserved w.progId cN w.dexKey)
    (d f0 dst mnt vlt : ChainAcct) (ix : ByteArray)
    (hOwnerSign : w.allowedSigners ownerKey ∧ ¬ w.isOffCurve ownerKey)
    (hSeedDom : ∀ bump : UInt8, w.vaultSeedDomain (pda3SeedsBytes TAG_DEX_VAULT w.dexKey bump))
    (bounds : AgaveTxBounds cN (withdrawMetas w.dexKey pflKey ownerKey destKey mintKey w.vaultKey tokKey)
      [ownerKey] ix)
    (distinct : [w.dexKey, pflKey, ownerKey, destKey, mintKey, w.vaultKey, tokKey].Nodup)
    (hd : cN.accts w.dexKey = some d) (hf0 : c0.accts pflKey = some f0)
    (hdst : cN.accts destKey = some dst) (hmnt : cN.accts mintKey = some mnt)
    (hvlt : cN.accts w.vaultKey = some vlt)
    (ixOp : byteArrayRead ix 0 = IxOp.withdrawCollateral) (ixLen : 9 ≤ ix.size)
    (ixAmt : byteArrayReadU64 ix 1 = (PortfolioHeader.readBytes f0.data).capital) (amtPos : 0 <
      (PortfolioHeader.readBytes f0.data).capital.toNat)
    (pflOwn : f0.owner = w.progId) (pflSz : f0.data.size = portfolioLayout.totalSize.toNat)
    (pflMagic : (PortfolioHeader.readBytes f0.data).magic = MAGIC_PORTFOLIO)
    (linked : (PortfolioHeader.readBytes f0.data).dex = w.dexKey ∧
      (PortfolioHeader.readBytes f0.data).owner = ownerKey)
    (tokId : tokKey = splTokenProgId) (dexMint : (Dex.readBytes d.data).quoteMint = mintKey)
    (flat : ∀ j : UInt64, j.toNat < 8 →
      (portfolioLayout.readSlotBytes f0.data j.toNat).active = 0 ∨
      (portfolioLayout.readSlotBytes f0.data j.toNat).side = SIDE_FLAT)
    (imZero : (PortfolioHeader.readBytes f0.data).totalIm = 0)
    (splOwn : mnt.owner = splTokenProgId ∧ dst.owner = splTokenProgId)
    (splSz : mnt.data.size = 82 ∧ dst.data.size = 165)
    (mintInit : byteArrayRead mnt.data 45 = 1)
    (mintDec : byteArrayRead mnt.data 44 = (Dex.readBytes d.data).decimals)
    (destSt : byteArrayRead dst.data 108 = 1)
    (destMint : byteArrayReadPubkey dst.data 0 = mintKey)
    (vaultNN : byteArrayReadU32 vlt.data 109 = 0) (destNN : byteArrayReadU32 dst.data 109 = 0)
    (splNoOv : dst.splAmount.toNat + (PortfolioHeader.readBytes f0.data).capital.toNat < 2 ^ 64)
    (pda : pdaDerive (pda3SeedsBytes TAG_DEX_VAULT w.dexKey (Dex.readBytes d.data).vaultBump)
      (pubkeyToBytes w.progId) = pubkeyToBytes w.vaultKey) :
    ∃ t cOut, Core.dispatch ACC_MEM_LO
      (serializeTx cN (withdrawMetas w.dexKey pflKey ownerKey destKey mintKey w.vaultKey tokKey)
        [ownerKey] ix w.progId) = .ok () t ∧
      cOut = commitTx cN (withdrawMetas w.dexKey pflKey ownerKey destKey mintKey w.vaultKey tokKey)
        [ownerKey] t ∧
      (∃ trOut : w.AgaveTrace c0 cOut, VaultScopedTrace w trOut) ∧
      w.Inv cOut ∧ w.Frozen c0 cOut ∧
      ∃ f' dst', cOut.accts pflKey = some f' ∧ cOut.accts destKey = some dst' ∧
        (PortfolioHeader.readBytes f'.data).capital = 0 ∧
        dst'.splAmount = dst.splAmount + (PortfolioHeader.readBytes f0.data).capital := by
  obtain ⟨f, hf, own, data⟩ := readOnly_history_portfolio history hf0 pflOwn
  have sumsBound := sums.portfolio_le_totalCapital
    (key := pflKey) ⟨hf, ⟨own, by simpa [data] using pflSz,
      by simpa [pflOf, data] using pflMagic⟩, by simpa [pflOf, data] using linked.1⟩
  have total : (PortfolioHeader.readBytes f0.data).capital.toNat ≤
      (Dex.readBytes d.data).totalCapital.toNat := by
    simp only [TypedChainSums.portfolioCredit, pflOf, dexOf, Chain.acctOrEmpty, hd, data] at sumsBound
    omega
  have noOv : ((PortfolioHeader.readBytes f.data).capital.toNat -
      (PortfolioHeader.readBytes f0.data).capital.toNat) +
      (PortfolioHeader.readBytes f.data).totalLockedMm.toNat < 2 ^ 64 := by
    simp only [data, Nat.sub_self, Nat.zero_add]
    exact UInt64.toNat_lt _
  have imOk : (PortfolioHeader.readBytes f.data).totalIm.toNat ≤
      ((PortfolioHeader.readBytes f.data).capital.toNat -
        (PortfolioHeader.readBytes f0.data).capital.toNat) +
        (PortfolioHeader.readBytes f.data).totalLockedMm.toNat := by
    simp [data, imZero]
  obtain ⟨_, _, _, _, _, _, t, cOut, run, commit, scopeOut, _, inv, frozen,
    _, _, _, d', f', v', dst', hd', hf', hv', hdst', _, _, capital, _, credit⟩ :=
    bounty_core_frozen_and_withdraw_to_migrate w scope h0 pflKey ownerKey destKey mintKey tokKey
      d f dst mnt vlt ix (PortfolioHeader.readBytes f0.data).capital hOwnerSign hSeedDom bounds
      distinct hd hf hdst hmnt hvlt ixOp ixLen ixAmt amtPos own (data ▸ pflSz) (data ▸ pflMagic)
      (data ▸ linked) tokId dexMint (data ▸ flat) (by simp [data]) noOv imOk total
      splOwn splSz mintInit mintDec destSt destMint vaultNN destNN splNoOv pda
  exact ⟨t, cOut, run, commit, scopeOut, inv, frozen, f', dst', hf', hdst',
    by simpa [data] using capital, credit⟩

private theorem vaultScopedTrace_trans {w : TypedWorld} {c0 c1 c2 : AccountDb}
    {t1 : w.AgaveTrace c0 c1} {t2 : w.AgaveTrace c1 c2}
    (s1 : VaultScopedTrace w t1) (s2 : VaultScopedTrace w t2) :
    VaultScopedTrace w (t1.trans t2) := by
  induction s2 with
  | refl => exact s1
  | step _ sc ih => exact .step ih sc

private abbrev firstMatchingLeg (f : ChainAcct) (idx marketId : UInt64) : Prop :=
  ∀ j < idx.toNat, let leg := legOf f j
    leg.active = 0 ∨ leg.marketId ≠ marketId
private abbrev settledLeg (leg : Leg) (m : Market) : Prop :=
  leg.entryK = (if leg.side = SIDE_LONG then m.kLong else m.kShort) ∧ leg.posPnl = 0
private abbrev marginFits (total cached minimum : UInt64) : Prop :=
  (if total ≥ cached then total - cached else 0).toNat + minimum.toNat < 2 ^ 64
private theorem vaultNoDelegate_of_inv {w : TypedWorld} {c : AccountDb} {vlt : ChainAcct}
    (inv : w.Inv c) (hvlt : c.accts w.vaultKey = some vlt) :
    byteArrayReadU32 vlt.data 72 = 1 → byteArrayReadPubkey vlt.data 76 ≠ w.vaultKey := by
  obtain ⟨_, vA, _, _, _, _, hvA, _, _, _, hvDelegate, _, _, _⟩ := inv
  cases hvlt.symm.trans hvA
  intro tag
  have noDelegate : byteArrayReadU32 vlt.data 72 = 0 := hvDelegate
  rw [noDelegate] at tag
  exact False.elim ((by decide : (0 : UInt32) ≠ 1) tag)
/-- Append the constructive stale open-leg exit to a scoped history. The exit's vault seed
    coverage is explicit, and all compiled exit preconditions and exact payouts are retained. -/
theorem bounty_core_outage_exit_scoped
    (w : TypedWorld) {c0 cN : AccountDb} {tr : w.AgaveTrace c0 cN}
    (scope : VaultScopedTrace w tr) (h0 : w.Inv c0)
    (exitScope : ∀ {cOut} (t : w.AgaveTrace cN cOut), VaultScopedTrace w t)
    (mktKey pflKey ownerKey destKey mintKey tokKey : Pubkey)
    (d m f dst mnt vlt : ChainAcct) (ix : ByteArray) (amount : UInt64) (hc : ChainDataBounded cN)
    (distinct : [w.dexKey, mktKey, pflKey, ownerKey, destKey, mintKey, w.vaultKey, tokKey].Nodup)
    (hd : cN.accts w.dexKey = some d) (hm : cN.accts mktKey = some m) (hf : cN.accts pflKey = some f)
    (hdst : cN.accts destKey = some dst) (hmnt : cN.accts mintKey = some mnt) (hvlt : cN.accts w.vaultKey = some vlt)
    (owner : d.owner = w.progId ∧ m.owner = w.progId ∧ f.owner = w.progId) (size : d.data.size = Dex.size.toNat ∧
      m.data.size =
    Market.size.toNat ∧ f.data.size = portfolioLayout.totalSize.toNat)
    (magic : (dexOf d).magic = MAGIC_DEX ∧ (mktOf m).magic = MAGIC_MARKET ∧ (pflOf f).magic = MAGIC_PORTFOLIO)
    (linked : (mktOf m).dex = w.dexKey ∧ (pflOf f).dex = w.dexKey) (pflOwner : (pflOf f).owner = ownerKey)
    (active : (mktOf m).status = STATUS_ACTIVE)
    (stale : (mktOf m).lastOracleSlot.toNat + (mktOf m).maxStaleness.toNat < cN.slot.toNat) (idx : UInt64) (idxLt :
      idx.toNat < 8)
    (first : firstMatchingLeg f idx (mktOf m).marketId) (target : let l := legOf f idx.toNat
    l.active ≠ 0 ∧ l.marketId = (mktOf m).marketId ∧ l.market = mktKey ∧ l.side ≠ SIDE_FLAT ∧ 0 < l.rawBasis.toNat)
    (settled : settledLeg (legOf f idx.toNat) (mktOf m)) (ol : (mktOf m).oiLong = 0)
    (os : (mktOf m).oiShort = 0) (rbEq : (legOf f idx.toNat).rawBasis =
    (if (legOf f idx.toNat).side = SIDE_LONG then (mktOf m).rawBasisLong else (mktOf m).rawBasisShort)) (rbOther :
    (if (legOf f idx.toNat).side = SIDE_LONG then (mktOf m).rawBasisShort else (mktOf m).rawBasisLong) = 0)
    (legsOne : (mktOf m).activeLegs = 1) (pnl : (mktOf m).totalPosPnl ≠ 0)
    (mmFits : marginFits (pflOf f).totalMm (legOf f idx.toNat).cachedMm (mktOf m).minMm)
    (imFits : marginFits (pflOf f).totalIm (legOf f idx.toNat).cachedIm (mktOf m).minMm)
    (lockFits : (legOf f idx.toNat).lockedMm.toNat ≤ (pflOf f).totalLockedMm.toNat)
    (capFits : (pflOf f).capital.toNat + (pflOf f).totalLockedMm.toNat < 2 ^ 64) (otherFlat : ∀ j : UInt64,
    j.toNat < 8 → j ≠ idx → (legOf f j.toNat).active = 0 ∨ (legOf f j.toNat).side = SIDE_FLAT)
    (spl : WithdrawSplFactsCore w.progId w.dexKey mintKey w.vaultKey tokKey d dst mnt vlt ix amount)
    (hSign : w.allowedSigners ownerKey ∧ ¬ w.isOffCurve ownerKey) (totCapGe : amount.toNat ≤ (dexOf
      d).totalCapital.toNat)
    (capGe : amount.toNat ≤ (clearedH (pflOf f) (legOf f idx.toNat)).capital.toNat)
    (noOv : ((clearedH (pflOf f) (legOf f idx.toNat)).capital.toNat - amount.toNat) + (clearedH (pflOf f) (legOf f
      idx.toNat)).totalLockedMm.toNat < 2 ^ 64)
    (imOk : (clearedH (pflOf f) (legOf f idx.toNat)).totalIm.toNat ≤ ((clearedH (pflOf f) (legOf f
      idx.toNat)).capital.toNat - amount.toNat) + (clearedH (pflOf f) (legOf f idx.toNat)).totalLockedMm.toNat) :
    ∃ cPre t, w.AgaveTrace cN cPre ∧
    Core.dispatch ACC_MEM_LO (serializeTx cPre (withdrawMetas w.dexKey pflKey ownerKey destKey mintKey w.vaultKey
      tokKey) [ownerKey] ix w.progId) = .ok () t ∧ w.AgaveTrace cN (commitTx cPre (withdrawMetas w.dexKey pflKey
      ownerKey destKey mintKey w.vaultKey tokKey) [ownerKey] t) ∧
    let post := commitTx cPre (withdrawMetas w.dexKey pflKey ownerKey destKey mintKey w.vaultKey tokKey) [ownerKey] t
    (∃ out : w.AgaveTrace c0 post, VaultScopedTrace w out) ∧ w.Inv post ∧ w.Frozen c0 post ∧
    ∃ m' d' f' vlt' dst', post.accts mktKey = some m' ∧ post.accts w.dexKey = some d' ∧ post.accts pflKey = some f' ∧
    post.accts w.vaultKey = some vlt' ∧ post.accts destKey = some dst' ∧ mktOf m' =
    resolvedAfterClear (mktOf m) (legOf f idx.toNat) ∧ (dexOf d').totalCapital = (dexOf d).totalCapital - amount ∧
    (pflOf f').capital = (clearedH (pflOf f) (legOf f idx.toNat)).capital - amount ∧ vlt'.splAmount = vlt.splAmount
      - amount ∧ dst'.splAmount =
    dst.splAmount + amount := by
  have splFull : WithdrawSplFacts w.progId w.dexKey mintKey w.vaultKey tokKey d dst mnt vlt ix amount :=
    ⟨spl, vaultNoDelegate_of_inv (TypedComposition.programAgaveTrace_preserves_globalInv w scope h0).1 hvlt⟩
  obtain ⟨cPre, t, preTrace, run, tail, facts⟩ := constructive_outage_exit_clear_to_withdraw
    (isOffCurve := w.isOffCurve) (isProgPda := fun k => k = w.vaultKey)
    (allowedSigners := w.allowedSigners) (allowedInboundPdas := w.allowedInboundPdas)
    (matcherIxGuard := fun _ => True)
    cN w.progId w.dexKey mktKey pflKey ownerKey destKey mintKey w.vaultKey tokKey
    d m f dst mnt vlt ix amount hc distinct hd hm hf hdst hmnt hvlt owner size magic linked
    pflOwner active stale idx idxLt first target settled ol os rbEq rbOther legsOne pnl mmFits
    imFits lockFits capFits otherFlat splFull hSign totCapGe capGe noOv imOk
  have joined := vaultScopedTrace_trans scope (exitScope tail)
  obtain ⟨inv, frozen⟩ := TypedComposition.programAgaveTrace_preserves_globalInv w joined h0
  exact ⟨cPre, t, preTrace, run, tail, ⟨tr.trans tail, joined⟩, inv, frozen, facts⟩

/-- The sibling-refresh outage exit also extends scoped history with exact SPL payouts. -/
theorem bounty_core_multiMarket_outage_exit_scoped
    (w : TypedWorld) {c0 cN : AccountDb} {tr : w.AgaveTrace c0 cN}
    (scope : VaultScopedTrace w tr) (h0 : w.Inv c0)
    (exitScope : ∀ {cOut} (t : w.AgaveTrace cN cOut), VaultScopedTrace w t)
    (mktKey sibKey pflKey ownerKey destKey mintKey tokKey : Pubkey) (d m sb f dst mnt vlt : ChainAcct) (ix :
      ByteArray) (amount : UInt64)
    (hc : ChainDataBounded cN) (distinct : [w.dexKey, mktKey, pflKey, ownerKey, destKey, mintKey, w.vaultKey, tokKey,
    sibKey].Nodup) (hd : cN.accts w.dexKey = some d) (hm : cN.accts mktKey = some m) (hsb : cN.accts sibKey = some sb)
    (hf : cN.accts pflKey = some f) (hdst : cN.accts destKey = some dst) (hmnt : cN.accts mintKey = some mnt)
    (hvlt : cN.accts w.vaultKey = some vlt) (owner : d.owner = w.progId ∧ m.owner = w.progId ∧ f.owner = w.progId)
      (sbown : sb.owner =
    w.progId) (size : d.data.size = Dex.size.toNat ∧ m.data.size = Market.size.toNat ∧ f.data.size =
    portfolioLayout.totalSize.toNat) (sbsz : sb.data.size = Market.size.toNat) (magic : (Dex.readBytes d.data).magic =
    MAGIC_DEX ∧ (Market.readBytes m.data).magic = MAGIC_MARKET ∧ (PortfolioHeader.readBytes f.data).magic =
    MAGIC_PORTFOLIO) (sbmagic : (Market.readBytes sb.data).magic = MAGIC_MARKET) (linked : (Market.readBytes
    m.data).dex = w.dexKey ∧ (PortfolioHeader.readBytes f.data).dex = w.dexKey) (sblinked : (Market.readBytes
      sb.data).dex =
    w.dexKey) (pflOwner : (PortfolioHeader.readBytes f.data).owner = ownerKey) (idx0 idx1 : UInt64) (hyp : TwoMktHyps
    cN.slot mktKey sibKey m.data sb.data f.data idx0 idx1 amount) (spl : WithdrawSplFactsCore w.progId w.dexKey mintKey
      w.vaultKey
    tokKey d dst mnt vlt ix amount) (hSign : w.allowedSigners ownerKey ∧ ¬ w.isOffCurve ownerKey) (totCapGe :
    amount.toNat ≤ (Dex.readBytes d.data).totalCapital.toNat) : ∃ c3 c4 t, w.AgaveTrace cN c3 ∧ w.AgaveTrace c3 c4
      ∧ c4.slot = cN.slot ∧ (∃ f4, c4.accts pflKey = some f4 ∧ portfolioLayout.readSlotBytes f4.data
    idx1.toNat = refreshedL (portfolioLayout.readSlotBytes f.data idx1.toNat) (Market.readBytes sb.data) (clearedH
    (PortfolioHeader.readBytes f.data) (portfolioLayout.readSlotBytes f.data idx0.toNat)) cN.slot ∧
    (portfolioLayout.readSlotBytes f4.data idx1.toNat).lastRefreshSlot = cN.slot ∧ (portfolioLayout.readSlotBytes
    f4.data idx1.toNat).active ≠ 0 ∧ (portfolioLayout.readSlotBytes f4.data idx1.toNat).side ≠ SIDE_FLAT) ∧
    Core.dispatch ACC_MEM_LO (serializeTx c4 (withdrawOpenMetas w.dexKey pflKey ownerKey destKey mintKey w.vaultKey
      tokKey
    sibKey) [ownerKey] ix w.progId) = .ok () t ∧ w.AgaveTrace cN (commitTx c4 (withdrawOpenMetas w.dexKey pflKey
      ownerKey destKey mintKey w.vaultKey tokKey sibKey)
    [ownerKey] t) ∧
    let post := commitTx c4 (withdrawOpenMetas w.dexKey pflKey ownerKey destKey mintKey w.vaultKey tokKey sibKey)
      [ownerKey] t
    (∃ out : w.AgaveTrace c0 post, VaultScopedTrace w out) ∧ w.Inv post ∧ w.Frozen c0 post ∧
    ∃ m' d' f' vlt' dst', post.accts mktKey = some m' ∧ post.accts w.dexKey = some d' ∧ post.accts pflKey = some f' ∧
    post.accts w.vaultKey = some vlt' ∧ post.accts destKey = some dst' ∧ Market.readBytes m'.data = resolvedM (clearedM
    (windM (Market.readBytes m.data)) (portfolioLayout.readSlotBytes f.data idx0.toNat)) ∧ (Dex.readBytes
    d'.data).totalCapital = (Dex.readBytes d.data).totalCapital - amount ∧ (PortfolioHeader.readBytes f'.data).capital =
    (refreshedH (clearedH (PortfolioHeader.readBytes f.data) (portfolioLayout.readSlotBytes f.data idx0.toNat))
    (portfolioLayout.readSlotBytes f.data idx1.toNat) (Market.readBytes sb.data).minMm).capital - amount ∧
    vlt'.splAmount = vlt.splAmount - amount ∧ dst'.splAmount = dst.splAmount + amount := by
  have splFull : WithdrawSplFacts w.progId w.dexKey mintKey w.vaultKey tokKey d dst mnt vlt ix amount :=
    ⟨spl, vaultNoDelegate_of_inv (TypedComposition.programAgaveTrace_preserves_globalInv w scope h0).1 hvlt⟩
  obtain ⟨c3, c4, t, preTrace, refresh, slot, sibling, run, tail, facts⟩ :=
    TypedMultiMarketOutageExit.multiMarket_withdraw_stale_sibling_ok
      (isOffCurve := w.isOffCurve) (isProgPda := fun k => k = w.vaultKey)
      (allowedSigners := w.allowedSigners) (allowedInboundPdas := w.allowedInboundPdas)
      (matcherIxGuard := fun _ => True)
      cN w.progId w.dexKey mktKey sibKey pflKey ownerKey destKey mintKey w.vaultKey tokKey
      d m sb f dst mnt vlt ix amount hc distinct hd hm hsb hf hdst hmnt hvlt owner sbown size
      sbsz magic sbmagic linked sblinked pflOwner idx0 idx1 hyp splFull hSign totCapGe
  have joined := vaultScopedTrace_trans scope (exitScope tail)
  obtain ⟨inv, frozen⟩ := TypedComposition.programAgaveTrace_preserves_globalInv w joined h0
  exact ⟨c3, c4, t, preTrace, refresh, slot, sibling, run, tail,
    ⟨tr.trans tail, joined⟩, inv, frozen, facts⟩

/-- Loader-linked execution preserves the on-chain authority and certified ELF bytes together with
    Core invariants. Initial authority state, program-data identity, and ELF-to-Lean correspondence
    remain off-chain premises. Vault seed coverage is required for the lifted Core trace. -/
theorem bounty_loader_linked_frozen_upgrade_auth
    (w : TypedWorld) (pd : Pubkey) (exec : ByteArray → SvmProgram)
    (binding : CertifiedElfBinding w.progId) {c0 cN : AccountDb} {a0 : ChainAcct}
    (tr : ProgramLoaderLinkedTrace w.progId pd exec w.isOffCurve (fun k => k = w.vaultKey)
      w.allowedSigners w.allowedInboundPdas (fun _ => True) c0 cN)
    (get : c0.accts pd = some a0) (frozen : a0.isFrozenProgramData)
    (holds : programDataHoldsElf binding.elfBytes a0)
    (size : a0.data.size = PROGRAM_DATA_HEADER_SIZE + binding.elfBytes.size)
    (entry : binding.entrypoint = Core.dispatch) (execElf : exec binding.elfBytes = Core.dispatch)
    (scope : ∀ t : w.AgaveTrace c0 cN, VaultScopedTrace w t) (h0 : w.Inv c0) :
    ∃ aN, cN.accts pd = some aN ∧ aN.upgradeAuthority = none ∧
      liveElfBytes cN pd = binding.elfBytes ∧ w.Inv cN ∧ w.Frozen c0 cN := by
  obtain ⟨⟨aN, getN, frozenN, _, elf⟩, _, trace⟩ :=
    loaderLinkedTrace_to_programTrace tr get frozen holds size entry execElf
  exact ⟨aN, getN, ChainAcct.isFrozenProgramData_auth_none frozenN, elf,
    TypedComposition.programAgaveTrace_preserves_globalInv w (scope trace) h0⟩

/-- Sequential payouts recompute supply and capital after every burn, retaining 1,000 dead shares. -/
def pvSequential (s c : Nat) : List Nat → Nat × Nat × Nat
  | [] => (0, s, c)
  | b :: bs =>
    let p := PercolatorVault.pvWithdrawPayoutNat b s c
    let r := pvSequential (s - b) (c - p) bs
    (p + r.1, r.2.1, r.2.2)

theorem bounty_pv_sequential_redemptions (s c : Nat) (burns : List Nat)
    (reserve : burns.sum + PercolatorVault.DEAD_PV_SHARES.toNat ≤ s) :
    (pvSequential s c burns).1 ≤ c ∧
    (pvSequential s c burns).2.1 = s - burns.sum ∧
    PercolatorVault.DEAD_PV_SHARES.toNat = 1000 ∧
    1000 ≤ (pvSequential s c burns).2.1 ∧
    (pvSequential s c burns).1 + (pvSequential s c burns).2.2 = c := by
  induction burns generalizing s c with
  | nil =>
    simpa [pvSequential, PercolatorVault.DEAD_PV_SHARES] using reserve
  | cons b bs ih =>
    have hb : b ≤ s := by
      simp only [List.sum_cons] at reserve
      omega
    have hp := PercolatorVault.pv_withdraw_le_capital b s c hb
    have hr : bs.sum + PercolatorVault.DEAD_PV_SHARES.toNat ≤ s - b := by
      simp only [List.sum_cons] at reserve
      omega
    obtain ⟨bound, supply, dead, floor, exactCap⟩ := ih (s - b) _ hr
    dsimp only [pvSequential]
    simp only [List.sum_cons]
    refine ⟨by omega, by omega, dead, floor, by omega⟩

/-- Resolution of the compiled module/Core trace discharges the fronted-balance premise. -/
theorem bounty_ins_resolved_front_zero {pid pool : Pubkey} {bps I0 F0 S0 I F S : Nat}
    {r0 : Bool} (tr : CombinedInsTrace pid pool bps (I0, F0, S0, r0) (I, F, S, true))
    (initial : r0 = true → F0 = 0) (burn : Nat) (positive : 0 < S) (le : burn ≤ S) :
    F = 0 ∧ (burn * I) / S ≤ I ∧ (I + F) * (S - burn) ≤ (I - (burn * I) / S) * S := by
  have zero := insPoolTrace_res_implies_f_zero (combinedInsTrace_refines_insPoolTrace tr initial) initial rfl
  subst F
  have h := withdraw_cash_only_preserves_both I 0 S burn positive le
  exact ⟨rfl, h.1, by simpa using h.2.1⟩

/-- Settled solvent markets discharge the same premise using the market invariant. -/
theorem bounty_ins_settled_front_zero {m : Market} {legs : List Leg}
    (solvent : TypedPnlSolvent.MarketPnlSolvent m legs) (global : MktGlobalInv m)
    (long : ∀ l ∈ legs, l.side = SIDE_LONG → l.entryK = m.kLong)
    (short : ∀ l ∈ legs, l.side = SIDE_SHORT → l.entryK = m.kShort) : m.insFronted = 0 :=
  TypedInsExitLiveness.ins_settled_active_front_zero global solvent long short

/-- The same burn gives a positive exact capped payout and preserves remaining cash and combined NAV. -/
theorem bounty_ins_one_burn (I F S burn dly xCap pend payout : Nat)
    (positive : 0 < S) (le : burn ≤ S)
    (eq : payout = if dly = 0 then mulDivNat burn I S
      else min (mulDivNat burn I S) (mulDivNat burn xCap pend))
    (live : S ≤ burn * I) (pending : 0 < dly → 0 < pend)
    (cap : 0 < dly → pend ≤ burn * xCap) :
    0 < payout ∧ payout ≤ I ∧ I * (S - burn) ≤ (I - payout) * S ∧
      (I + F) * (S - burn) ≤ (I - payout + F) * S := by
  have bound : payout ≤ (burn * I) / S := by
    rw [eq]
    split
    · exact Nat.le_refl _
    · exact Nat.min_le_left _ _
  exact ⟨withdraw_exact_payout_nonzero eq positive live pending cap,
    withdraw_capped_preserves_both I F S burn payout positive le bound⟩

/-- Full abstract escrow redemption extends the trace and preserves every other voter's balance. -/
theorem bounty_escrow_redeem_all {vault : Nat} {ledger : Nat → Nat}
    (tr : EscrowTrace vault ledger) (i : Nat) :
    let after := fun j => if j = i then 0 else ledger j
    EscrowTrace (vault - ledger i) after ∧ after i = 0 ∧
    (∀ j, j ≠ i → after j = ledger j) ∧
    (∀ n, sumTo after n ≤ vault - ledger i) ∧ ledger i ≤ vault := by
  have out := EscrowTrace.unlock i (ledger i) tr (Nat.le_refl _)
  simp only [Nat.sub_self] at out
  exact ⟨out, by simp, fun j h => by simp [h], (gov_escrow_solvency_trace out).1,
    (gov_escrow_solvency_trace tr).2 i⟩

/-- Applied governance traces induce a schedule trace whose whole delay window retains its values. -/
theorem bounty_gov_sched_timelocked {lo hi : Nat} {c c' : IncentivesModule.IncentiveConfig} {v : UInt64}
    (tr : GovTrace lo hi c c') (short : hi ≤ lo + c.activationDelayEpochs.toNat)
    (held : ∀ e : UInt64, e.toNat < lo + c.activationDelayEpochs.toNat → (rateOf c).inForce e = v) :
    TypedIncentivesSpecs.Frozen c c' ∧
    (c.targetCount.toNat ≤ c.maxTargets.toNat → c'.targetCount.toNat ≤ c'.maxTargets.toNat) ∧
    SchedTrace c.activationDelayEpochs lo hi (rateOf c) (rateOf c') ∧
    (∀ e : UInt64, e.toNat < lo + c.activationDelayEpochs.toNat → (rateOf c').inForce e = v) := by
  obtain ⟨frozen, count, sched⟩ := govTrace_safe tr
  exact ⟨frozen, count, sched, schedTrace_timelocked sched short held⟩

export _root_.Percolator.PercolatorVault (pv_hysteresis_half_equity_withdrawal_headroom pv_hysteresis_exit_gate_passes
  pv_sum_withdrawals_solvent)
export TypedVaultAuditSpecs (op7_full_preconditions_and_ungriefability
  op8_full_preconditions_and_symmetric_ungriefability op7_op8_handlers_mutually_exclusive)
export TypedVaultAmmRewards (vault_bounty_not_claimable)
export TypedInsuranceSpecs (compiled_withdraw_exact_payout withdraw_exact_payout_nonzero)
export TypedModuleMathAndIns (insModule_withdraw_share_burn)
export TypedFrozenAndGenesis (market_rules_frozen_trace_unconditional)
export TypedGeneralLiveness (op7_withdraw_open_leg_stale_oracle)

export TypedGovernanceSpecs (strictVetoMajority_iff strictVetoMajority_edge_cases
  gov_veto_requires_strict_veto_majority_and_window gov_no_mint_authority_or_treasury)
export TypedIncentivesSpecs (incentives_no_open_epoch_rewrite effValue_veto_pending
  incentives_applyGov_rejects_vetoed incentives_vetoPendingActivation_spec
  incentives_addTarget_migrates_without_mutating_existing gov_51pct_bounded_to_future_emissions_and_locked_stake)

end Percolator.Verify.TypedMigrationBounty

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedMigrationBounty."
