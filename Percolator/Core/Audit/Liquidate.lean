import Percolator.Core.Audit.Withdraw
import Percolator.Core.Dispatch
import Percolator.Layout

/-!
# Percolator.Core.Audit.Liquidate

User-facing promises directly over REAL compiled `Percolator.Core.dispatch`
(`executeChainTxn c pid Percolator.Core.dispatch ms sg ix`) for Op 12
(`IxOp.liquidate`, `TradeAndLiqOps.handleLiquidate`) covering BOTH:
- **Mode 0 (`ix[1] = 0`)**: bankruptcy close (`shortfall > 0`, zero liquidation fee, zero vault outflow),
- **Mode 1 (`ix[1] = 1`)**: authorized counterparty takeover (`shortfall = 0`, signer-owned liquidator
  portfolio at slot 7/8, zero bad-debt/buffer draw, bounded SPL fee transfer when `liqFee > 0`),

plus one strong outer-existential (`∃`) non-vacuity witness per promise.
Note: `runCore` / `coreOk` run `defaultCpiHandler` (classic SPL Token custody clauses below, while
Token-2022 coverage tracks `#250`).
-/
namespace Percolator.Core.Audit

open LeanSVM LeanSVM.Verify LeanSVM.Verify.ConstructiveChainAuto
open LeanSVM.Verify.HandlerContract
open Percolator Percolator.Core Percolator.Core.Impl

/-- Canonical 7-account list for Mode-0 Op 12 (`IxOp.liquidate`), with optional trailing markets. -/
def liquidateMode0Metas (dex mkt pfl liqTok mint vault : Pubkey)
    (tokProg : Pubkey := splTokenProgId) (trail : List Pubkey := []) : List TxAccMeta :=
  [ ⟨dex, true⟩, ⟨mkt, true⟩, ⟨pfl, true⟩, ⟨liqTok, true⟩
  , ⟨mint, false⟩, ⟨vault, true⟩, ⟨tokProg, false⟩ ] ++
    trail.map fun k => ⟨k, false⟩

/-- Canonical 9-account list for Mode-1 Op 12 (`IxOp.liquidate`), with optional trailing markets. -/
def liquidateMode1Metas (dex mkt pfl liqTok mint vault liqPfl liqOwner : Pubkey)
    (tokProg : Pubkey := splTokenProgId) (trail : List Pubkey := []) : List TxAccMeta :=
  liquidateMode0Metas dex mkt pfl liqTok mint vault tokProg ++
    [ ⟨liqPfl, true⟩, ⟨liqOwner, false⟩ ] ++
    trail.map fun k => ⟨k, false⟩

/-- Canonical 10-byte instruction data for Op 12 (`IxOp.liquidate`): `[12, mode, reqQty (u64 LE)]`. -/
def liquidateIx (mode : UInt8) (reqQty : UInt64) : ByteArray :=
  ⟨#[ IxOp.liquidate, mode
    , (reqQty &&& 0xFF).toUInt8, ((reqQty >>> 8) &&& 0xFF).toUInt8
    , ((reqQty >>> 16) &&& 0xFF).toUInt8, ((reqQty >>> 24) &&& 0xFF).toUInt8
    , ((reqQty >>> 32) &&& 0xFF).toUInt8, ((reqQty >>> 40) &&& 0xFF).toUInt8
    , ((reqQty >>> 48) &&& 0xFF).toUInt8, ((reqQty >>> 56) &&& 0xFF).toUInt8 ]⟩

/-- Exact 5-bucket DEX conservation (`C + I + R + F + B = V`). -/
def dexBucketsConserved (d : Dex) : Prop :=
  d.totalCapital.toNat + d.totalInsurance.toNat + d.totalResidual.toNat +
    d.totalRewards.toNat + d.totalBuffer.toNat = d.vaultBalance.toNat

/-- Derived ADL index (`[0, ADL_ONE]`) for open interest `oi` and raw basis `raw`:
    equals `ADL_ONE` when `raw = 0` or `raw ≤ oi`, and `⌊ADL_ONE * oi / raw⌋` otherwise. -/
def adlIndexNat (oi raw : Nat) : Nat :=
  if raw = 0 ∨ raw ≤ oi then ADL_ONE.toNat else ADL_ONE.toNat * oi / raw

/-- Keys Op 12 (`Liquidate`) is permitted to mutate: `{dex, mkt, pfl}` in Mode 0, and
    `{dex, mkt, pfl, vault, liqTok, liqPfl}` in Mode 1. -/
def liqTouchedKey (dex mkt pfl liqTok vault : Pubkey) (rest : List TxAccMeta)
    (ix : ByteArray) (k : Pubkey) : Prop :=
  k = dex ∨ k = mkt ∨ k = pfl ∨
    (byteArrayRead ix 1 = 1 ∧ (k = vault ∨ k = liqTok ∨ rest.head?.map TxAccMeta.key = some k))

/-- Deterministic post-settle liquidation gate on victim leg `i` at `c.slot`:
    after unpacking accounts, sampling `c.slot`, and running `settleAndRefreshLeg` on leg `i`
    (with bankruptcy flag `ix[1] == 0`), the leg is genuinely liquidatable
    (`0 < shortfall ∨ capital + lockedMm + posPnl < cachedMm`), mode and bankruptcy are strictly
    separated (`ix[1] = 1 ↔ shortfall = 0`), and every open leg on the victim is refreshed at `c.slot`. -/
def LiqSettledUnderMargin (c : Chain) (pid : Pubkey) (ms : List TxAccMeta) (sg : List Pubkey)
    (ix : ByteArray) (i : Nat) : Prop :=
  ∃ dex mkt pfl liqTok mint vault tok slice pidPtr parsed clockPost settled shortfall,
    TradeAndLiqOps.LiquidateBaseAccs.unpack ACC_MEM_LO (serializeTx c ms sg ix pid) =
      .ok (dex, mkt, pfl, liqTok, mint, vault, tok, slice, pidPtr) parsed ∧
    Kernels.getClockSlot parsed = .ok c.slot clockPost ∧
    Kernels.settleAndRefreshLeg dex.dataPtr mkt.dataPtr pfl.dataPtr (UInt64.ofNat i) c.slot
      (byteArrayRead ix 1 == 0) clockPost = .ok shortfall settled ∧
    (0 < shortfall ∨
      (PortfolioHeader.read settled pfl.dataPtr).capital.toNat +
      (Leg.read settled (Kernels.legPtrAt pfl.dataPtr (UInt64.ofNat i))).lockedMm.toNat +
      (Leg.read settled (Kernels.legPtrAt pfl.dataPtr (UInt64.ofNat i))).posPnl.toNat <
      (Leg.read settled (Kernels.legPtrAt pfl.dataPtr (UInt64.ofNat i))).cachedMm.toNat) ∧
    (byteArrayRead ix 1 = 1 ↔ shortfall = 0) ∧
    (∀ j : Nat, j < MAX_LEGS.toNat →
      let lj := Leg.read settled (Kernels.legPtrAt pfl.dataPtr (UInt64.ofNat j))
      isOpenLeg lj = true → lj.lastRefreshSlot = c.slot)

/-! ### Promise 11: `Liquidate` Liquidatability, Freshness & Mode-Bankruptcy Gate (Op 12) -/

/-- Any passing Op 12 (`IxOp.liquidate`) on REAL `Percolator.Core.dispatch` enforces valid mode
    (`0` or `1`), canonical DEX/Market/Portfolio/Vault/Mint bindings, active market with fresh oracle,
    an open non-dead target leg `i`, anti-stale-mark ambush freshness (`lastRefreshSlot = c.slot`) on
    every other open leg of the victim in `c`, and the exact post-settle under-margin gate with
    strict Mode-1/Mode-0 bankruptcy separation (`ix[1] = 1 ↔ shortfall = 0`). -/
def LiquidateRequiresUnderMarginAndFresh : Prop :=
  ∀ c pid ms sg ix,
    LocalTxSetup c ms sg ix pid →
    0 < ix.size → byteArrayRead ix 0 = IxOp.liquidate →
    coreOk c pid ms sg ix = true →
    ∃ dex mkt pfl liqTok mint vault tok rest i,
      ms = dex :: mkt :: pfl :: liqTok :: mint :: vault :: tok :: rest ∧
      byteArrayRead ix 1 ≤ 1 ∧
      let d0 := Dex.readBytes (c.acctOrEmpty dex.key).data
      let m0 := Market.readBytes (c.acctOrEmpty mkt.key).data
      let p0Data := (c.acctOrEmpty pfl.key).data
      let p0 := PortfolioHeader.readBytes p0Data
      d0.magic = MAGIC_DEX ∧ m0.magic = MAGIC_MARKET ∧ p0.magic = MAGIC_PORTFOLIO ∧
      m0.dex = dex.key ∧ p0.dex = dex.key ∧
      d0.quoteMint = mint.key ∧ d0.vaultPda = vault.key ∧ liqTok.key ≠ vault.key ∧
      m0.status = STATUS_ACTIVE ∧
      c.slot.toNat ≤ m0.lastOracleSlot.toNat + m0.maxStaleness.toNat ∧
      i < MAX_LEGS.toNat ∧
      isOpenLeg (legAt p0Data i) = true ∧
      (legAt p0Data i).market = mkt.key ∧
      (legAt p0Data i).marketId = m0.marketId ∧
      0 < (legAt p0Data i).rawBasis ∧
      0 < legOi (legAt p0Data i) m0 ∧
      (∀ j : Nat, j < MAX_LEGS.toNat → j ≠ i →
        isOpenLeg (legAt p0Data j) = true → (legAt p0Data j).lastRefreshSlot = c.slot) ∧
      LiqSettledUnderMargin c pid ms sg ix i

/-! ### Promise 12: `Liquidate` Mode-1 Takeover Authorization & Bad-Debt Boundary (Op 12) -/

/-- Any passing Mode-1 Op 12 (`ix[1] = 1`) on REAL `Percolator.Core.dispatch` requires a writable,
    non-aliased, program-owned liquidator portfolio at slot 7 whose owner (slot 8) signed the
    transaction (zero unauthorized takeover!), keeps `Market.buffer`, `Market.cumBadDebtPaid`,
    `Market.status`, `Market.markPrice`/`lastOracleSlot`/`kLong`/`kShort`, and `Dex.totalBuffer`/
    `Dex.totalRewards` untouched, and preserves 5-bucket DEX conservation. -/
def LiquidateMode1AuthAndBoundary : Prop :=
  ∀ c pid ms sg ix,
    LocalTxSetup c ms sg ix pid → VaultLive c ms → pid ≠ splToken2022ProgId →
    0 < ix.size → byteArrayRead ix 0 = IxOp.liquidate → byteArrayRead ix 1 = 1 →
    coreOk c pid ms sg ix = true →
    ∃ dex mkt pfl liqTok mint vault tok liqPfl liqOwner rest lp0 d' m' p' lp',
      ms = dex :: mkt :: pfl :: liqTok :: mint :: vault :: tok :: liqPfl :: liqOwner :: rest ∧
      let d0 := Dex.readBytes (c.acctOrEmpty dex.key).data
      let m0 := Market.readBytes (c.acctOrEmpty mkt.key).data
      let d1 := Dex.readBytes d'.data
      let m1 := Market.readBytes m'.data
      metaIsWritable ms liqPfl.key = true ∧ liqPfl.key ≠ pfl.key ∧
      c.accts liqPfl.key = some lp0 ∧ lp0.owner = pid ∧ lp0.data.size = PflOff.size.toNat ∧
      (PortfolioHeader.readBytes lp0.data).magic = MAGIC_PORTFOLIO ∧
      (PortfolioHeader.readBytes lp0.data).dex = dex.key ∧
      (PortfolioHeader.readBytes lp0.data).owner = liqOwner.key ∧ liqOwner.key ∈ sg ∧
      (runCore c pid ms sg ix).accts dex.key = some d' ∧
      (runCore c pid ms sg ix).accts mkt.key = some m' ∧
      (runCore c pid ms sg ix).accts pfl.key = some p' ∧
      (runCore c pid ms sg ix).accts liqPfl.key = some lp' ∧
      m1.magic = MAGIC_MARKET ∧ m1.dex = dex.key ∧
      (m1.status = STATUS_ACTIVE ∨ m1.status = STATUS_WINDDOWN) ∧
      m1.buffer = m0.buffer ∧ m1.cumBadDebtPaid = m0.cumBadDebtPaid ∧
      m1.markPrice = m0.markPrice ∧ m1.lastOracleSlot = m0.lastOracleSlot ∧
      m1.kLong = m0.kLong ∧ m1.kShort = m0.kShort ∧
      d1.magic = MAGIC_DEX ∧ d1.quoteMint = mint.key ∧ d1.vaultPda = vault.key ∧
      d1.totalBuffer = d0.totalBuffer ∧ d1.totalRewards = d0.totalRewards ∧
      (dexBucketsConserved d0 → dexBucketsConserved d1)

/-! ### Promise 13: `Liquidate` Accounting, Custody & Frame Across Both Modes (Op 12) -/

/-- Any passing Op 12 (`IxOp.liquidate`, BOTH Mode 0 and Mode 1) on REAL `Percolator.Core.dispatch`
    pins `vault.key = d0.vaultPda ∧ mint.key = d0.quoteMint`, preserves 5-bucket DEX conservation with
    exact vault ledger outflow `d1.vaultBalance = d0.vaultBalance - fee` (`fee = 0` in Mode 0), keeps
    oracle fields untouched and market status in `{ACTIVE, WINDDOWN}`, enforces classic SPL Token
    vault-debit / `liqTok`-credit when `0 < fee` (Token-2022 tracks `#250`), and enforces an
    unconditional frame on every untouched account. -/
def LiquidateBooksAndCustody : Prop :=
  ∀ c pid ms sg ix,
    LocalTxSetup c ms sg ix pid → VaultLive c ms → pid ≠ splToken2022ProgId →
    0 < ix.size → byteArrayRead ix 0 = IxOp.liquidate →
    coreOk c pid ms sg ix = true →
    ∃ dex mkt pfl liqTok mint vault tok rest d' m' p' fee,
      ms = dex :: mkt :: pfl :: liqTok :: mint :: vault :: tok :: rest ∧
      let d0 := Dex.readBytes (c.acctOrEmpty dex.key).data
      let m0 := Market.readBytes (c.acctOrEmpty mkt.key).data
      let d1 := Dex.readBytes d'.data
      let m1 := Market.readBytes m'.data
      d0.vaultPda = vault.key ∧ d0.quoteMint = mint.key ∧ liqTok.key ≠ vault.key ∧
      (runCore c pid ms sg ix).accts dex.key = some d' ∧
      (runCore c pid ms sg ix).accts mkt.key = some m' ∧
      (runCore c pid ms sg ix).accts pfl.key = some p' ∧
      d1.magic = MAGIC_DEX ∧ d1.quoteMint = d0.quoteMint ∧ d1.vaultPda = d0.vaultPda ∧
      fee.toNat ≤ d0.vaultBalance.toNat ∧ d1.vaultBalance = d0.vaultBalance - fee ∧
      (byteArrayRead ix 1 = 0 → fee = 0) ∧
      (dexBucketsConserved d0 → dexBucketsConserved d1) ∧
      m1.magic = MAGIC_MARKET ∧ m1.dex = m0.dex ∧
      (m1.status = STATUS_ACTIVE ∨ m1.status = STATUS_WINDDOWN) ∧
      m1.markPrice = m0.markPrice ∧ m1.lastOracleSlot = m0.lastOracleSlot ∧
      m1.kLong = m0.kLong ∧ m1.kShort = m0.kShort ∧
      (PortfolioHeader.readBytes p'.data).magic = MAGIC_PORTFOLIO ∧
      (PortfolioHeader.readBytes p'.data).dex = dex.key ∧
      (∀ k a, ¬ liqTouchedKey dex.key mkt.key pfl.key liqTok.key vault.key rest ix k →
        c.accts k = some a →
        ∃ a', (runCore c pid ms sg ix).accts k = some a' ∧ a'.owner = a.owner ∧ a'.data = a.data) ∧
      (∀ k, ¬ liqTouchedKey dex.key mkt.key pfl.key liqTok.key vault.key rest ix k →
        c.accts k = none →
        ∀ a', (runCore c pid ms sg ix).accts k = some a' → a'.owner = Pubkey.zero ∧ a'.data.size = 0) ∧
      (tok.key = splTokenProgId →
        (0 < fee →
          (∃ v', (runCore c pid ms sg ix).accts vault.key = some v' ∧
            fee.toNat ≤ (c.acctOrEmpty vault.key).splAmount.toNat ∧
            v'.splAmount = (c.acctOrEmpty vault.key).splAmount - fee) ∧
          (∃ lt', (runCore c pid ms sg ix).accts liqTok.key = some lt' ∧
            (c.acctOrEmpty liqTok.key).splAmount.toNat + fee.toNat < 2 ^ 64 ∧
            lt'.splAmount = (c.acctOrEmpty liqTok.key).splAmount + fee)) ∧
        (∀ k a, ¬ liqTouchedKey dex.key mkt.key pfl.key liqTok.key vault.key rest ix k →
          c.accts k = some a → (runCore c pid ms sg ix).accts k = some a))

/-! ### Promise 14: `Liquidate` Rejects Invalid Mode / Healthy / Stale / Unsigned Mode-1 (Op 12) -/

/-- Op 12 (`IxOp.liquidate`) rejects with zero account mutation whenever:
    (a) mode byte `> 1`, (b) `liqTok` aliases `vault`, (c) market is not `STATUS_ACTIVE`,
    (d) oracle is stale, (e) victim is healthy / fails the post-settle under-margin & freshness gate,
    or (f) Mode-1 takeover lacks a signing liquidator owner (slot 8). -/
def LiquidateRejectsInvalid : Prop :=
  ∀ c pid dex mkt pfl liqTok mint vault tok rest sg ix,
    let ms := dex :: mkt :: pfl :: liqTok :: mint :: vault :: tok :: rest
    let m0 := Market.readBytes (c.acctOrEmpty mkt.key).data
    LocalTxSetup c ms sg ix pid → VaultLive c ms → pid ≠ splToken2022ProgId →
    0 < ix.size → byteArrayRead ix 0 = IxOp.liquidate →
    (1 < byteArrayRead ix 1 ∨
      liqTok.key = vault.key ∨
      m0.status ≠ STATUS_ACTIVE ∨
      m0.lastOracleSlot.toNat + m0.maxStaleness.toNat < c.slot.toNat ∨
      (∀ i : Nat, i < MAX_LEGS.toNat → ¬ LiqSettledUnderMargin c pid ms sg ix i) ∨
      (byteArrayRead ix 1 = 1 ∧
        ∀ liqPfl liqOwner rest', rest = liqPfl :: liqOwner :: rest' → liqOwner.key ∉ sg)) →
    coreOk c pid ms sg ix = false ∧ (runCore c pid ms sg ix).accts = c.accts

/-! ### Promise 15: `Liquidate` Bankrupt Buffer/Insurance Solvency & Winner ADL Haircut Bound (Op 12) -/

/-- Any passing Op 12 (`IxOp.liquidate`, BOTH Mode 0 and Mode 1) on REAL `Percolator.Core.dispatch`
    enforces:
    1. **Bankrupt-branch buffer & bad-debt solvency**: `m1.buffer ≤ m0.buffer`,
       `m1.cumBadDebtPaid = m0.cumBadDebtPaid + (m0.buffer - m1.buffer)` (1-for-1 buffer draw
       accounting, never inflated), and `m1.bufferAuth = m0.bufferAuth`.
    2. **Insurance & fronting solvency**: exact `m1.insurance + m1.insFronted = m0.insurance + m0.insFronted`
       conservation, either net repayment or `insFronted * BPS_DEN ≤ (insurance + insFronted) * maxFrontBps`,
       and unchanged `maxFrontBps` / `insuranceAuth`.
    3. **5-bucket DEX solvency & conservation** (`dexBucketsConserved` and `dexSolvent`).
    4. **User-facing ADL / winner haircut bounds**:
       - Global ADL cap `adlLong ≤ ADL_ONE ∧ adlShort ≤ ADL_ONE`.
       - Mode-1 takeover preserves `adlLong`, `adlShort`, `oiLong`, `oiShort`, `rawBasisLong`,
         `rawBasisShort` bit-for-bit (zero winner ADL haircut!).
       - Mode-0 bankruptcy remaining `STATUS_ACTIVE` satisfies exact derived ADL
         (`adl = adlIndexNat oi rawBasis ≤ ADL_ONE`), `oi ≤ rawBasis`, symmetric bilateral OI
         reduction (`m0.oiLong - m1.oiLong = m0.oiShort - m1.oiShort`), the `ADL_MIN` (`1000:1`)
         active-market haircut floor whenever positive OI remains (any deeper haircut forces
         `STATUS_WINDDOWN`), and zero healthy same-side wipeout if `minOi` hits `0`. -/
def LiquidateBankruptSolvencyAndAdlBound : Prop :=
  ∀ c pid ms sg ix,
    LocalTxSetup c ms sg ix pid → VaultLive c ms → pid ≠ splToken2022ProgId →
    0 < ix.size → byteArrayRead ix 0 = IxOp.liquidate →
    coreOk c pid ms sg ix = true →
    ∃ dex mkt pfl liqTok mint vault tok rest d' m',
      ms = dex :: mkt :: pfl :: liqTok :: mint :: vault :: tok :: rest ∧
      let d0 := Dex.readBytes (c.acctOrEmpty dex.key).data
      let m0 := Market.readBytes (c.acctOrEmpty mkt.key).data
      let d1 := Dex.readBytes d'.data
      let m1 := Market.readBytes m'.data
      (runCore c pid ms sg ix).accts dex.key = some d' ∧
      (runCore c pid ms sg ix).accts mkt.key = some m' ∧
      m1.buffer.toNat ≤ m0.buffer.toNat ∧
      m1.cumBadDebtPaid = m0.cumBadDebtPaid + (m0.buffer - m1.buffer) ∧
      m1.bufferAuth = m0.bufferAuth ∧
      m1.insurance.toNat + m1.insFronted.toNat = m0.insurance.toNat + m0.insFronted.toNat ∧
      ((m0.insurance.toNat ≤ m1.insurance.toNat ∧ m1.insFronted.toNat ≤ m0.insFronted.toNat) ∨
        m1.insFronted.toNat * BPS_DEN.toNat ≤
          (m1.insurance.toNat + m1.insFronted.toNat) * m0.maxFrontBps.toNat) ∧
      m1.maxFrontBps = m0.maxFrontBps ∧
      m1.insuranceAuth = m0.insuranceAuth ∧
      (dexBucketsConserved d0 → dexBucketsConserved d1) ∧
      (dexSolvent d0 → dexSolvent d1) ∧
      ((m0.adlLong ≤ ADL_ONE ∧ m0.adlShort ≤ ADL_ONE) →
        m1.adlLong ≤ ADL_ONE ∧ m1.adlShort ≤ ADL_ONE) ∧
      (byteArrayRead ix 1 = 1 →
        m1.adlLong = m0.adlLong ∧ m1.adlShort = m0.adlShort ∧
        m1.oiLong = m0.oiLong ∧ m1.oiShort = m0.oiShort ∧
        m1.rawBasisLong = m0.rawBasisLong ∧ m1.rawBasisShort = m0.rawBasisShort) ∧
      (byteArrayRead ix 1 = 0 → m1.status = STATUS_ACTIVE →
        m1.oiLong ≤ m1.rawBasisLong ∧ m1.oiShort ≤ m1.rawBasisShort ∧
        m1.adlLong.toNat = adlIndexNat m1.oiLong.toNat m1.rawBasisLong.toNat ∧
        m1.adlShort.toNat = adlIndexNat m1.oiShort.toNat m1.rawBasisShort.toNat ∧
        m1.adlLong ≤ ADL_ONE ∧ m1.adlShort ≤ ADL_ONE ∧
        (0 < m1.oiLong ∧ 0 < m1.oiShort →
          (0 < m1.rawBasisLong →
            ADL_MIN ≤ m1.adlLong ∧ m1.rawBasisLong.toNat ≤ 1000 * m1.oiLong.toNat) ∧
          (0 < m1.rawBasisShort →
            ADL_MIN ≤ m1.adlShort ∧ m1.rawBasisShort.toNat ≤ 1000 * m1.oiShort.toNat)) ∧
        (m1.oiLong = 0 ∨ m1.oiShort = 0 → m1.rawBasisLong = 0 ∨ m1.rawBasisShort = 0) ∧
        m1.oiLong ≤ m0.oiLong ∧ m1.oiShort ≤ m0.oiShort ∧
        m0.oiLong - m1.oiLong = m0.oiShort - m1.oiShort)

/-! ### Concrete Outer-Existential Non-Vacuity Witnesses (Op 12) -/

/-- Concrete Mode-0 bankruptcy liquidation witness: an insolvent long victim (`shortfall > 0`)
    succeeds on REAL `Percolator.Core.dispatch`, closes the victim leg, and reduces market OI/rawBasis
    with `fee = 0` and 5-bucket conservation preserved. -/
def LiquidateRequiresUnderMarginAndFreshNV : Prop :=
  ∃ c pid dex mkt pfl liqTok mint vault d0 m0 p0 d' m' p',
    let ms := liquidateMode0Metas dex mkt pfl liqTok mint vault
    let ix := liquidateIx 0 0
    LocalTxSetup c ms [] ix pid ∧ VaultLive c ms ∧ pid ≠ splToken2022ProgId ∧
    0 < ix.size ∧ byteArrayRead ix 0 = IxOp.liquidate ∧ byteArrayRead ix 1 = 0 ∧
    c.accts dex = some d0 ∧ c.accts mkt = some m0 ∧ c.accts pfl = some p0 ∧
    isOpenLeg (legAt p0.data 0) = true ∧
    coreOk c pid ms [] ix = true ∧
    (runCore c pid ms [] ix).accts dex = some d' ∧
    (runCore c pid ms [] ix).accts mkt = some m' ∧
    (runCore c pid ms [] ix).accts pfl = some p' ∧
    (legAt p'.data 0).active = 0 ∧
    (Market.readBytes m'.data).rawBasisLong < (Market.readBytes m0.data).rawBasisLong ∧
    (Dex.readBytes d'.data).vaultBalance = (Dex.readBytes d0.data).vaultBalance

/-- Concrete Mode-1 takeover witness with positive liquidation fee: an under-margin solvent victim
    is taken over by a signed liquidator portfolio (slot 7/8), crediting the liquidator's leg,
    flattening the victim's leg, transferring `fee > 0` SPL tokens from `vault` to `liqTok`, and
    leaving `Market.buffer` & `Market.cumBadDebtPaid` untouched. -/
def LiquidateMode1AuthAndBoundaryNV : Prop :=
  ∃ c pid dex mkt pfl liqTok mint vault liqPfl liqOwner d0 m0 p0 lp0 v0 lt0 d' m' p' lp' v' lt' fee,
    let ms := liquidateMode1Metas dex mkt pfl liqTok mint vault liqPfl liqOwner
    let ix := liquidateIx 1 0
    LocalTxSetup c ms [liqOwner] ix pid ∧ VaultLive c ms ∧ pid ≠ splToken2022ProgId ∧
    0 < ix.size ∧ byteArrayRead ix 0 = IxOp.liquidate ∧ byteArrayRead ix 1 = 1 ∧ 0 < fee ∧
    c.accts dex = some d0 ∧ c.accts mkt = some m0 ∧ c.accts pfl = some p0 ∧
    c.accts liqPfl = some lp0 ∧ c.accts vault = some v0 ∧ c.accts liqTok = some lt0 ∧
    dexBucketsConserved (Dex.readBytes d0.data) ∧
    coreOk c pid ms [liqOwner] ix = true ∧
    (runCore c pid ms [liqOwner] ix).accts dex = some d' ∧
    (runCore c pid ms [liqOwner] ix).accts mkt = some m' ∧
    (runCore c pid ms [liqOwner] ix).accts pfl = some p' ∧
    (runCore c pid ms [liqOwner] ix).accts liqPfl = some lp' ∧
    (runCore c pid ms [liqOwner] ix).accts vault = some v' ∧
    (runCore c pid ms [liqOwner] ix).accts liqTok = some lt' ∧
    (legAt p'.data 0).active = 0 ∧
    (legAt lp'.data 0).rawBasis = (legAt p0.data 0).rawBasis ∧
    (Dex.readBytes d'.data).vaultBalance = (Dex.readBytes d0.data).vaultBalance - fee ∧
    v'.splAmount = v0.splAmount - fee ∧
    lt'.splAmount = lt0.splAmount + fee ∧
    (Market.readBytes m'.data).buffer = (Market.readBytes m0.data).buffer ∧
    (Market.readBytes m'.data).cumBadDebtPaid = (Market.readBytes m0.data).cumBadDebtPaid ∧
    dexBucketsConserved (Dex.readBytes d'.data)

/-- Concrete custody witness covering BOTH Mode-0 bankruptcy (zero vault outflow) and Mode-1
    takeover (positive SPL fee debit/credit + 5-bucket conservation) on REAL `Core.dispatch`. -/
def LiquidateBooksAndCustodyNV : Prop :=
  ∃ c0 c1 pid dex mkt pfl liqTok mint vault liqPfl liqOwner
      d0 m0 p0 d0' m0' p0' d1 m1 p1 lp1 v1 lt1 d1' m1' p1' lp1' v1' lt1' fee,
    let ms0 := liquidateMode0Metas dex mkt pfl liqTok mint vault
    let ix0 := liquidateIx 0 0
    let ms1 := liquidateMode1Metas dex mkt pfl liqTok mint vault liqPfl liqOwner
    let ix1 := liquidateIx 1 0
    LocalTxSetup c0 ms0 [] ix0 pid ∧ VaultLive c0 ms0 ∧ pid ≠ splToken2022ProgId ∧
    0 < ix0.size ∧ byteArrayRead ix0 0 = IxOp.liquidate ∧ byteArrayRead ix0 1 = 0 ∧
    c0.accts dex = some d0 ∧ c0.accts mkt = some m0 ∧ c0.accts pfl = some p0 ∧
    dexBucketsConserved (Dex.readBytes d0.data) ∧
    coreOk c0 pid ms0 [] ix0 = true ∧
    (runCore c0 pid ms0 [] ix0).accts dex = some d0' ∧
    (runCore c0 pid ms0 [] ix0).accts mkt = some m0' ∧
    (runCore c0 pid ms0 [] ix0).accts pfl = some p0' ∧
    (Dex.readBytes d0'.data).vaultBalance = (Dex.readBytes d0.data).vaultBalance ∧
    dexBucketsConserved (Dex.readBytes d0'.data) ∧
    (legAt p0'.data 0).active = 0 ∧
    LocalTxSetup c1 ms1 [liqOwner] ix1 pid ∧ VaultLive c1 ms1 ∧
    0 < ix1.size ∧ byteArrayRead ix1 0 = IxOp.liquidate ∧ byteArrayRead ix1 1 = 1 ∧ 0 < fee ∧
    c1.accts dex = some d1 ∧ c1.accts mkt = some m1 ∧ c1.accts pfl = some p1 ∧
    c1.accts liqPfl = some lp1 ∧ c1.accts vault = some v1 ∧ c1.accts liqTok = some lt1 ∧
    dexBucketsConserved (Dex.readBytes d1.data) ∧
    coreOk c1 pid ms1 [liqOwner] ix1 = true ∧
    (runCore c1 pid ms1 [liqOwner] ix1).accts dex = some d1' ∧
    (runCore c1 pid ms1 [liqOwner] ix1).accts mkt = some m1' ∧
    (runCore c1 pid ms1 [liqOwner] ix1).accts pfl = some p1' ∧
    (runCore c1 pid ms1 [liqOwner] ix1).accts liqPfl = some lp1' ∧
    (runCore c1 pid ms1 [liqOwner] ix1).accts vault = some v1' ∧
    (runCore c1 pid ms1 [liqOwner] ix1).accts liqTok = some lt1' ∧
    (Dex.readBytes d1'.data).vaultBalance = (Dex.readBytes d1.data).vaultBalance - fee ∧
    v1'.splAmount = v1.splAmount - fee ∧
    lt1'.splAmount = lt1.splAmount + fee ∧
    dexBucketsConserved (Dex.readBytes d1'.data)

/-- Concrete rejection witness on the SAME valid Mode-1 takeover fixture: removing ONLY
    `liqOwner`'s signature flips REAL `Core.dispatch` from `true` to `false` with zero mutation,
    AND a healthy victim on the same market is rejected with zero mutation. -/
def LiquidateRejectsInvalidNV : Prop :=
  ∃ c cHealthy pid dex mkt pfl liqTok mint vault liqPfl liqOwner lp0,
    let ms := liquidateMode1Metas dex mkt pfl liqTok mint vault liqPfl liqOwner
    let ix := liquidateIx 1 0
    LocalTxSetup c ms [] ix pid ∧ VaultLive c ms ∧ pid ≠ splToken2022ProgId ∧
    0 < ix.size ∧ byteArrayRead ix 0 = IxOp.liquidate ∧ byteArrayRead ix 1 = 1 ∧
    c.accts liqPfl = some lp0 ∧ (PortfolioHeader.readBytes lp0.data).owner = liqOwner ∧
    coreOk c pid ms [] ix = false ∧ (runCore c pid ms [] ix).accts = c.accts ∧
    coreOk c pid ms [liqOwner] ix = true ∧
    LocalTxSetup cHealthy ms [liqOwner] ix pid ∧ VaultLive cHealthy ms ∧
    coreOk cHealthy pid ms [liqOwner] ix = false ∧
    (runCore cHealthy pid ms [liqOwner] ix).accts = cHealthy.accts

/-- Concrete Mode-0 bankrupt solvency & winner ADL haircut witness: an insolvent long victim
    draws `800_000` from the market buffer (`m'.buffer < m0.buffer` and
    `m'.cumBadDebtPaid = m0.cumBadDebtPaid + (m0.buffer - m'.buffer)`), triggers a real 50%
    winner-side ADL haircut (`ADL_MIN ≤ m'.adlShort < ADL_ONE`) while remaining `STATUS_ACTIVE`
    with exact derived ADL and 5-bucket DEX conservation/solvency preserved. -/
def LiquidateBankruptSolvencyAndAdlBoundNV : Prop :=
  ∃ c pid dex mkt pfl liqTok mint vault d0 m0 p0 d' m' p',
    let ms := liquidateMode0Metas dex mkt pfl liqTok mint vault
    let ix := liquidateIx 0 0
    LocalTxSetup c ms [] ix pid ∧ VaultLive c ms ∧ pid ≠ splToken2022ProgId ∧
    0 < ix.size ∧ byteArrayRead ix 0 = IxOp.liquidate ∧ byteArrayRead ix 1 = 0 ∧
    c.accts dex = some d0 ∧ c.accts mkt = some m0 ∧ c.accts pfl = some p0 ∧
    dexBucketsConserved (Dex.readBytes d0.data) ∧
    coreOk c pid ms [] ix = true ∧
    (runCore c pid ms [] ix).accts dex = some d' ∧
    (runCore c pid ms [] ix).accts mkt = some m' ∧
    (runCore c pid ms [] ix).accts pfl = some p' ∧
    let mv0 := Market.readBytes m0.data
    let mv1 := Market.readBytes m'.data
    mv1.status = STATUS_ACTIVE ∧
    mv1.buffer < mv0.buffer ∧
    mv1.cumBadDebtPaid = mv0.cumBadDebtPaid + (mv0.buffer - mv1.buffer) ∧
    ADL_MIN ≤ mv1.adlShort ∧ mv1.adlShort < ADL_ONE ∧
    mv1.adlShort.toNat = adlIndexNat mv1.oiShort.toNat mv1.rawBasisShort.toNat ∧
    mv1.adlLong ≤ ADL_ONE ∧
    dexBucketsConserved (Dex.readBytes d'.data) ∧
    dexSolvent (Dex.readBytes d'.data)

/-! ### Master Op 12 (`Liquidate`) Audit Bundle -/

/-- Complete user-facing Op 12 (`Liquidate`) audit bundle: all 5 universal promises over REAL
    compiled `Percolator.Core.dispatch` plus all 5 paired concrete non-vacuity witnesses. -/
def LiquidatePromises : Prop :=
  LiquidateRequiresUnderMarginAndFresh ∧
  LiquidateMode1AuthAndBoundary ∧
  LiquidateBooksAndCustody ∧
  LiquidateRejectsInvalid ∧
  LiquidateBankruptSolvencyAndAdlBound ∧
  LiquidateRequiresUnderMarginAndFreshNV ∧
  LiquidateMode1AuthAndBoundaryNV ∧
  LiquidateBooksAndCustodyNV ∧
  LiquidateRejectsInvalidNV ∧
  LiquidateBankruptSolvencyAndAdlBoundNV

end Percolator.Core.Audit
