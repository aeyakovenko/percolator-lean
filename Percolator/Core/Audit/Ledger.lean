import Percolator.Core.Audit.AdminAndOracle
import Percolator.Core.Audit.TradeAndLiq

/-!
# Percolator.Core.Audit.Ledger

Canonical chain-level Core audit ledgers directly over REAL compiled `Percolator.Core.dispatch`:
- **C13 (`CoreBucketVaultLedger` + `CoreBucketVaultLedgerNV`):** DEX 5-bucket conservation
  (`totalCapital + totalInsurance + totalResidual + totalRewards + totalBuffer = vaultBalance`)
  backed by the real SPL Token v1 vault (`SPL(dex.vault) ≥ C + I + R + F + B`, exact `Nat`, no wrap),
  proved at Genesis (`InitDex`, Op 0) and preserved across ALL 21 live Core opcodes (plus dead/failing
  opcodes) under `runCore`.
- **C14 (`PflMarginHeaderLedger` + `PflMarginHeaderLedgerNV`):** Portfolio header margin-sum
  synchronization (`pflTotalsExact`: `totalLockedMm`, `totalMm`, `totalIm` equal exact sums over active
  leg slots `0..7`, and inactive/flat legs carry zero margins), proved at Genesis (`InitPortfolio`, Op 5)
  with `activeLegCount = 0` and `legCount = 0`, and preserved across ALL 21 live Core opcodes (plus
  Op 23 `TradeWithMatcher` under arbitrary external matcher CPI handler `hCpi`).

Note on `PortfolioHeader.legCount`: `InitPortfolio` zeroes `legCount` (`0`) alongside `activeLegCount = 0`.
Live leg operations scan the 8 fixed slots directly via `leg.active` without mutating `legCount`.

## Named Trust Assumptions
- **`VaultPdaScoped`:** The DEX vault key is an off-curve PDA derived from `(TAG_DEX_VAULT, dexKey,
  vaultBump)` with no SHA-256 collision on the transaction's slot-0 DEX seed, and cannot sign top-level txs.
- **`VaultLive` / `defaultCpiHandler`:** Classic SPL Token v1 transfer semantics and live writable accounts.
-/
namespace Percolator.Core.Audit

open LeanSVM LeanSVM.Verify LeanSVM.Verify.ConstructiveChainAuto
open Percolator Percolator.Core Percolator.Core.Impl

/-! ### Pure `Layout`-Level Ledger Predicates -/

/-- Canonical PDA seed bytes for a DEX's SPL vault (`"dvlt" || dexKey || bump`). -/
def dexVaultSeeds (dexKey : Pubkey) (bump : UInt8) : List UInt8 :=
  pda3SeedsBytes TAG_DEX_VAULT dexKey bump

/-- Scoped off-curve PDA derivation and single-tx slot-0 non-collision for a DEX vault. -/
def vaultPdaScoped (pid dexKey vaultKey : Pubkey) (vaultBump : UInt8) (ms : List TxAccMeta) : Prop :=
  LeanSVM.Ed25519.isOffCurveBytes (pubkeyToBytes vaultKey) = true ∧
  pdaDerive (dexVaultSeeds dexKey vaultBump) (pubkeyToBytes pid) = pubkeyToBytes vaultKey ∧
  (∀ b : UInt8, pdaDerive (dexVaultSeeds dexKey b) (pubkeyToBytes pid) = pubkeyToBytes vaultKey →
    b = vaultBump) ∧
  (∀ m b, ms[0]? = some m →
    pdaDerive (dexVaultSeeds m.key b) (pubkeyToBytes pid) = pubkeyToBytes vaultKey →
    m.key = dexKey ∧ b = vaultBump)

/-- Number of active leg slots (`0..7`) in raw portfolio account bytes `d`. -/
def activeLegCount (d : ByteArray) : Nat :=
  (List.range MAX_LEGS.toNat).foldl
    (fun acc j => if (legAt d j).active = 0 then acc else acc + 1) 0

/-- Per-market global invariant maintained by all 21 live Core opcodes. -/
def mktLedgerInv (m : Market) : Prop :=
  m.adlLong ≤ ADL_ONE ∧ m.adlShort ≤ ADL_ONE ∧ m.maxFrontBps.toNat ≤ BPS_DEN.toNat ∧
  (m.realizedPool = 0 ∨ m.insFronted = 0) ∧ (m.maxFrontBps = 0 → m.insFronted = 0) ∧
  (m.status = STATUS_RESOLVED → m.resolvedNum.toNat ≤ m.resolvedDen.toNat)

/-- **C13 Core DEX 5-Bucket ↔ Real SPL Vault Solvency Invariant:**
    `dexKey` holds an initialized `pid`-owned `Dex` whose 5 accounting buckets
    (`totalCapital + totalInsurance + totalResidual + totalRewards + totalBuffer`) equal
    `vaultBalance`, and whose pinned SPL Token v1 vault account at `vaultKey` holds at least
    `vaultBalance` (hence `SPL(vault) ≥ C + I + R + F + B` in exact `Nat`, no wrap) with
    no delegate or close authority. -/
def dexBucketVaultSolvent (c : Chain) (pid dexKey vaultKey : Pubkey) : Prop :=
  ∃ dA vA,
    c.accts dexKey = some dA ∧ dA.owner = pid ∧ dA.data.size = Dex.size.toNat ∧
    (Dex.readBytes dA.data).magic = MAGIC_DEX ∧ (Dex.readBytes dA.data).vaultPda = vaultKey ∧
    dexBucketSum (Dex.readBytes dA.data) = (Dex.readBytes dA.data).vaultBalance.toNat ∧
    c.accts vaultKey = some vA ∧ vA.owner = splTokenProgId ∧ vA.data.size = 165 ∧
    vA.splState = 1 ∧ vA.splMint = (Dex.readBytes dA.data).quoteMint ∧
    vA.splOwner = vaultKey ∧ vA.splDelegateOpt = 0 ∧ vA.splCloseAuthOpt = 0 ∧
    (Dex.readBytes dA.data).vaultBalance.toNat ≤ vA.splAmount.toNat ∧
    dexBucketSum (Dex.readBytes dA.data) ≤ vA.splAmount.toNat

/-- Full inductive chain-level Core ledger invariant for DEX `(pid, dexKey, vaultKey)`:
    C13 bucket↔vault solvency + market risk invariant on all DEX markets + C14 `pflTotalsExact`
    on all DEX portfolios. -/
def coreChainLedgerInv (c : Chain) (pid dexKey vaultKey : Pubkey) : Prop :=
  dexBucketVaultSolvent c pid dexKey vaultKey ∧
  (∀ k a, c.accts k = some a → a.owner = pid → a.data.size = Market.size.toNat →
    (Market.readBytes a.data).magic = MAGIC_MARKET → (Market.readBytes a.data).dex = dexKey →
    mktLedgerInv (Market.readBytes a.data)) ∧
  (∀ k a, c.accts k = some a → a.owner = pid → a.data.size = PflOff.size.toNat →
    (PortfolioHeader.readBytes a.data).magic = MAGIC_PORTFOLIO →
    (PortfolioHeader.readBytes a.data).dex = dexKey →
    pflTotalsExact a.data)

/-- Opcode is one of the 5 vault-outflow opcodes (`7, 9, 12, 21, 25`). -/
def isCoreOutflowOp (op : UInt8) : Prop :=
  op = IxOp.withdrawCollateral ∨ op = IxOp.withdrawInsurance ∨ op = IxOp.liquidate ∨
  op = IxOp.claimReward ∨ op = IxOp.withdrawBuffer

/-! ### C13 — Core Bucket↔Vault Solvency Ledger & Non-Vacuity Witness -/

/-- **C13 Core Bucket↔Vault Solvency Ledger:**
    1. **Genesis (`InitDex`, Op 0):** Every passing `InitDex` initializes all 5 buckets and
       `vaultBalance` to `0` and establishes `dexBucketVaultSolvent` (and full `coreChainLedgerInv`
       under the three Genesis isolation premises: no pre-existing initialized markets/portfolios
       pointing to `dex.key`, no newly created writable absent accounts outside `{dex, admin, vault}`,
       and `admin` absent or not `pid`-owned post-init).
    2. **All-Op Step Preservation (`defaultCpiHandler`, covering all 20 native/SPL live ops + Op 23
       rollback + dead/failing ops):** Starting from any `coreChainLedgerInv` state, EVERY `runCore`
       transaction on REAL `Percolator.Core.dispatch` preserves `coreChainLedgerInv` (hence
       `dexBucketVaultSolvent` and `SPL(vault) ≥ C + I + R + F + B`), obeys
       `spl_pre + vaultBal_post ≤ spl_post + vaultBal_pre`, and never decreases `SPL(vault)` outside
       the 5 outflow opcodes `{7, 9, 12, 21, 25}`.
    3. **External Matcher CPI Preservation (Op 23 `TradeWithMatcher` under ANY `hCpi`):** Every
       passing Op 23 transaction preserves `dexIdentFrozen`, exact `dexBucketSum` conservation,
       `dexSolvent`, and leaves any non-target `vaultKey` (and hence `dexBucketSum ≤ SPL(vault)`)
       unchanged. -/
def CoreBucketVaultLedger : Prop :=
  (∀ c pid ms sg ix,
    LocalTxSetup c ms sg ix pid → Live c ms →
    0 < ix.size → byteArrayRead ix 0 = IxOp.initDex → coreOk c pid ms sg ix = true →
    ∃ dex admin mint vault tokProg sysProg rest d' v',
      ms = dex :: admin :: mint :: vault :: tokProg :: sysProg :: rest ∧
      let c' := runCore c pid ms sg ix
      c'.accts dex.key = some d' ∧ c'.accts vault.key = some v' ∧
      let b1 := Dex.readBytes d'.data
      b1.vaultBalance = 0 ∧ b1.totalCapital = 0 ∧ b1.totalInsurance = 0 ∧
      b1.totalResidual = 0 ∧ b1.totalRewards = 0 ∧ b1.totalBuffer = 0 ∧
      dexBucketSum b1 = 0 ∧ 0 ≤ v'.splAmount.toNat ∧
      dexBucketVaultSolvent c' pid dex.key vault.key ∧
      ((∀ k a, k ≠ dex.key → k ≠ admin.key → k ≠ vault.key → c.accts k = some a →
          a.owner = pid →
          ((a.data.size = Market.size.toNat ∧ (Market.readBytes a.data).magic = MAGIC_MARKET →
              (Market.readBytes a.data).dex ≠ dex.key) ∧
           (a.data.size = PflOff.size.toNat ∧ (PortfolioHeader.readBytes a.data).magic = MAGIC_PORTFOLIO →
              (PortfolioHeader.readBytes a.data).dex ≠ dex.key))) →
        (∀ k, k ≠ dex.key → k ≠ admin.key → k ≠ vault.key →
          c.accts k = none → metaIsWritable ms k = false) →
        (c'.accts admin.key = none ∨ ∀ aA, c'.accts admin.key = some aA → aA.owner ≠ pid) →
        coreChainLedgerInv c' pid dex.key vault.key)) ∧
  (∀ c pid dexKey vaultKey vaultBump ms sg ix,
    coreChainLedgerInv c pid dexKey vaultKey →
    LocalTxSetup c ms sg ix pid → VaultLive c ms →
    pid ≠ splToken2022ProgId → vaultKey ∉ sg →
    vaultPdaScoped pid dexKey vaultKey vaultBump ms →
    let c' := runCore c pid ms sg ix
    coreChainLedgerInv c' pid dexKey vaultKey ∧
    dexBucketVaultSolvent c' pid dexKey vaultKey ∧
    (c.acctOrEmpty vaultKey).splAmount.toNat +
      (Dex.readBytes (c'.acctOrEmpty dexKey).data).vaultBalance.toNat ≤
    (c'.acctOrEmpty vaultKey).splAmount.toNat +
      (Dex.readBytes (c.acctOrEmpty dexKey).data).vaultBalance.toNat ∧
    ((ix.size = 0 ∨ ¬ isCoreOutflowOp (byteArrayRead ix 0)) →
      (c.acctOrEmpty vaultKey).splAmount.toNat ≤ (c'.acctOrEmpty vaultKey).splAmount.toNat)) ∧
  (∀ c pid vaultKey ms sg ix hCpi,
    AgaveTxBounds c ms sg ix → Live c ms →
    0 < ix.size → byteArrayRead ix 0 = IxOp.tradeWithMatcher →
    coreOkWithCpi c pid ms sg ix hCpi = true →
    ∃ dex takerPfl takerOwner lpPfl matcherProg matcherCtx rest d',
      ms = dex :: takerPfl :: takerOwner :: lpPfl :: matcherProg :: matcherCtx :: rest ∧
      let c' := runCoreWithCpi c pid ms sg ix hCpi
      let d0 := Dex.readBytes (c.acctOrEmpty dex.key).data
      let k := (byteArrayRead ix 1).toNat
      c'.accts dex.key = some d' ∧
      dexIdentFrozen d0 (Dex.readBytes d'.data) ∧
      dexBucketSum (Dex.readBytes d'.data) = dexBucketSum d0 ∧
      (dexSolvent d0 → dexSolvent (Dex.readBytes d'.data)) ∧
      (vaultKey ≠ dex.key → vaultKey ≠ takerPfl.key → vaultKey ≠ lpPfl.key →
        vaultKey ≠ matcherCtx.key →
        (∀ j, j < k → ∀ mkt, rest[j]? = some mkt → vaultKey ≠ mkt.key) →
        c'.accts vaultKey = c.accts vaultKey ∧
        (dexBucketSum d0 ≤ (c.acctOrEmpty vaultKey).splAmount.toNat →
          dexBucketSum (Dex.readBytes d'.data) ≤ (c'.acctOrEmpty vaultKey).splAmount.toNat)))

/-- Concrete 4-step live chain witness (`InitDex` → `InitPortfolio` → `DepositCollateral` →
    `WithdrawCollateral`) on REAL `Percolator.Core.dispatch` establishing Genesis `0`-bucket
    solvency and preserving `coreChainLedgerInv` + `dexBucketVaultSolvent` with strictly positive
    post-trade/withdraw vault and bucket balances. -/
def CoreBucketVaultLedgerNV : Prop :=
  ∃ c0 pid dex admin mint vault vaultBump pfl owner userTok sysProg
      ix0 ix1 ix2 ix3 d1 v1 d3 v3 d4 v4,
    let ms0 := initDexMetas dex admin mint vault splTokenProgId sysProg
    let ms1 := initPortfolioMetas dex pfl owner
    let ms2 := vault7Metas dex pfl owner userTok mint vault
    let ms3 := vault7Metas dex pfl owner userTok mint vault
    let c1 := runCore c0 pid ms0 [admin] ix0
    let c2 := runCore c1 pid ms1 [owner] ix1
    let c3 := runCore c2 pid ms2 [owner] ix2
    let c4 := runCore c3 pid ms3 [owner] ix3
    pid ≠ splToken2022ProgId ∧
    LocalTxSetup c0 ms0 [admin] ix0 pid ∧ Live c0 ms0 ∧
    0 < ix0.size ∧ byteArrayRead ix0 0 = IxOp.initDex ∧ coreOk c0 pid ms0 [admin] ix0 = true ∧
    c1.accts dex = some d1 ∧ c1.accts vault = some v1 ∧
    dexBucketSum (Dex.readBytes d1.data) = 0 ∧ v1.splAmount = 0 ∧
    coreChainLedgerInv c1 pid dex vault ∧
    LocalTxSetup c1 ms1 [owner] ix1 pid ∧ VaultLive c1 ms1 ∧ vault ∉ [owner] ∧
    vaultPdaScoped pid dex vault vaultBump ms1 ∧
    0 < ix1.size ∧ byteArrayRead ix1 0 = IxOp.initPortfolio ∧ coreOk c1 pid ms1 [owner] ix1 = true ∧
    coreChainLedgerInv c2 pid dex vault ∧
    LocalTxSetup c2 ms2 [owner] ix2 pid ∧ VaultLive c2 ms2 ∧ vault ∉ [owner] ∧
    vaultPdaScoped pid dex vault vaultBump ms2 ∧
    0 < ix2.size ∧ byteArrayRead ix2 0 = IxOp.depositCollateral ∧ coreOk c2 pid ms2 [owner] ix2 = true ∧
    c3.accts dex = some d3 ∧ c3.accts vault = some v3 ∧
    0 < dexBucketSum (Dex.readBytes d3.data) ∧ coreChainLedgerInv c3 pid dex vault ∧
    LocalTxSetup c3 ms3 [owner] ix3 pid ∧ VaultLive c3 ms3 ∧ vault ∉ [owner] ∧
    vaultPdaScoped pid dex vault vaultBump ms3 ∧
    0 < ix3.size ∧ byteArrayRead ix3 0 = IxOp.withdrawCollateral ∧ coreOk c3 pid ms3 [owner] ix3 = true ∧
    c4.accts dex = some d4 ∧ c4.accts vault = some v4 ∧
    0 < dexBucketSum (Dex.readBytes d4.data) ∧
    dexBucketSum (Dex.readBytes d4.data) < dexBucketSum (Dex.readBytes d3.data) ∧
    dexBucketSum (Dex.readBytes d4.data) ≤ v4.splAmount.toNat ∧
    coreChainLedgerInv c4 pid dex vault

/-! ### C14 — Portfolio Header Margin Ledger & Non-Vacuity Witness -/

/-- **C14 Portfolio Header Margin Ledger (`pflTotalsExact`):**
    1. **Genesis (`InitPortfolio`, Op 5):** Every passing `InitPortfolio` produces an initialized
       portfolio with all 8 leg slots inactive, `activeLegCount = 0`, `legCount = 0`,
       `totalLockedMm = totalMm = totalIm = 0`, and `pflTotalsExact`.
    2. **All-Op Step Preservation (all 21 live Core ops + dead/failing ops):** Starting from any
       `coreChainLedgerInv` state, EVERY `runCore` transaction on REAL `Percolator.Core.dispatch`
       preserves `pflTotalsExact` on every initialized portfolio belonging to `dexKey`.
    3. **External Matcher CPI Preservation (Op 23 `TradeWithMatcher` under ANY `hCpi`):** Every
       passing Op 23 transaction preserves `pflTotalsExact` on both `takerPfl` and `lpPfl`. -/
def PflMarginHeaderLedger : Prop :=
  (∀ c pid ms sg ix,
    LocalTxSetup c ms sg ix pid → Live c ms →
    0 < ix.size → byteArrayRead ix 0 = IxOp.initPortfolio → coreOk c pid ms sg ix = true →
    ∃ dex pfl owner rest p',
      ms = dex :: pfl :: owner :: rest ∧
      (runCore c pid ms sg ix).accts pfl.key = some p' ∧
      let h := PortfolioHeader.readBytes p'.data
      h.magic = MAGIC_PORTFOLIO ∧ h.dex = dex.key ∧
      h.legCount = 0 ∧ activeLegCount p'.data = 0 ∧
      h.totalLockedMm = 0 ∧ h.totalMm = 0 ∧ h.totalIm = 0 ∧
      (∀ j, j < MAX_LEGS.toNat →
        (legAt p'.data j).active = 0 ∧ (legAt p'.data j).lockedMm = 0 ∧
        (legAt p'.data j).cachedMm = 0 ∧ (legAt p'.data j).cachedIm = 0) ∧
      pflTotalsExact p'.data) ∧
  (∀ c pid dexKey vaultKey vaultBump ms sg ix,
    coreChainLedgerInv c pid dexKey vaultKey →
    LocalTxSetup c ms sg ix pid → VaultLive c ms →
    pid ≠ splToken2022ProgId → vaultKey ∉ sg →
    vaultPdaScoped pid dexKey vaultKey vaultBump ms →
    ∀ k p', (runCore c pid ms sg ix).accts k = some p' →
      p'.owner = pid → p'.data.size = PflOff.size.toNat →
      (PortfolioHeader.readBytes p'.data).magic = MAGIC_PORTFOLIO →
      (PortfolioHeader.readBytes p'.data).dex = dexKey →
      pflTotalsExact p'.data) ∧
  (∀ c pid ms sg ix hCpi,
    AgaveTxBounds c ms sg ix → Live c ms →
    0 < ix.size → byteArrayRead ix 0 = IxOp.tradeWithMatcher →
    coreOkWithCpi c pid ms sg ix hCpi = true →
    ∃ dex takerPfl takerOwner lpPfl matcherProg matcherCtx rest pT' pL',
      ms = dex :: takerPfl :: takerOwner :: lpPfl :: matcherProg :: matcherCtx :: rest ∧
      (runCoreWithCpi c pid ms sg ix hCpi).accts takerPfl.key = some pT' ∧
      (runCoreWithCpi c pid ms sg ix hCpi).accts lpPfl.key = some pL' ∧
      (pflTotalsExact (c.acctOrEmpty takerPfl.key).data → pflTotalsExact pT'.data) ∧
      (pflTotalsExact (c.acctOrEmpty lpPfl.key).data → pflTotalsExact pL'.data))

/-- Concrete outer-existential witness for C14: instantiates both (a) `PflMarginHeaderLedger.1`
    on a live `InitPortfolio` Genesis tx (`activeLegCount = 0`, `legCount = 0`, `pflTotalsExact`)
    and (b) `PflMarginHeaderLedger.2.1` directly on a live active-1-leg `WithdrawCollateral` step
    over REAL `Percolator.Core.dispatch` preserving `pflTotalsExact` with an open leg and strictly
    positive `totalIm`, `totalMm`, and `totalLockedMm`. -/
def PflMarginHeaderLedgerNV : Prop :=
  ∃ cInit pid0 dex0 pfl0 owner0 p0'
      cAct pid dex vault vaultBump pfl owner destTok mint mkt amt pPre pPost,
    let msInit := initPortfolioMetas dex0 pfl0 owner0
    let msAct := withdrawMetas dex pfl owner destTok mint vault splTokenProgId [mkt]
    let ixAct := withdrawIx amt
    LocalTxSetup cInit msInit [owner0] initPortfolioIx pid0 ∧ Live cInit msInit ∧
    coreOk cInit pid0 msInit [owner0] initPortfolioIx = true ∧
    (runCore cInit pid0 msInit [owner0] initPortfolioIx).accts pfl0 = some p0' ∧
    activeLegCount p0'.data = 0 ∧ (PortfolioHeader.readBytes p0'.data).legCount = 0 ∧
    pflTotalsExact p0'.data ∧
    pid ≠ splToken2022ProgId ∧ coreChainLedgerInv cAct pid dex vault ∧
    LocalTxSetup cAct msAct [owner] ixAct pid ∧ VaultLive cAct msAct ∧
    vault ∉ [owner] ∧ vaultPdaScoped pid dex vault vaultBump msAct ∧
    0 < ixAct.size ∧ byteArrayRead ixAct 0 = IxOp.withdrawCollateral ∧
    coreOk cAct pid msAct [owner] ixAct = true ∧
    cAct.accts pfl = some pPre ∧
    (runCore cAct pid msAct [owner] ixAct).accts pfl = some pPost ∧
    0 < activeLegCount pPre.data ∧ 0 < activeLegCount pPost.data ∧
    0 < (PortfolioHeader.readBytes pPost.data).totalIm.toNat ∧
    0 < (PortfolioHeader.readBytes pPost.data).totalMm.toNat ∧
    0 < (PortfolioHeader.readBytes pPost.data).totalLockedMm.toNat ∧
    pflTotalsExact pPre.data ∧ pflTotalsExact pPost.data

end Percolator.Core.Audit
