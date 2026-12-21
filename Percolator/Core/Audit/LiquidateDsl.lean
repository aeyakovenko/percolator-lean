import Percolator.Core.Impl.LiquidateDsl
import Percolator.Core.Audit.TradeAndLiq
import Percolator.Core.Dispatch
import Percolator.Layout

/-!
# Percolator.Core.Audit.LiquidateDsl

User-facing promises directly over REAL compiled `Percolator.Core.dispatch`
(`executeChainTxn c pid Percolator.Core.dispatch ms sg ix`) for Op 12 (`IxOp.liquidate`,
`Impl.handleLiquidateDsl`), plus 1-to-1 concrete outer-existential (`∃`) non-vacuity
witnesses covering Mode 0 bankruptcy/ADL, Mode 1 full takeover, Mode 1 partial
(`reqQty = 500_000`), and guard rejection.
-/
namespace Percolator.Core.Audit

open LeanSVM LeanSVM.Svm.Decl LeanSVM.Verify LeanSVM.Verify.ConstructiveChainAuto
open LeanSVM.Verify.HandlerContract
open Percolator Percolator.Core Percolator.Core.Impl

/-- Shared base-prefix custody and linkage invariants for Op 12 (`IxOp.liquidate`). -/
def liqBaseLinked (c : Chain) (dex mkt pfl liqTok mint vault tok : TxAccMeta) : Prop :=
  let d0 := Dex.readBytes (c.acctOrEmpty dex.key).data
  let m0 := Market.readBytes (c.acctOrEmpty mkt.key).data
  let p0 := PortfolioHeader.readBytes (c.acctOrEmpty pfl.key).data
  m0.dex = dex.key ∧ p0.dex = dex.key ∧ m0.status = STATUS_ACTIVE ∧
  mint.key = d0.quoteMint ∧ vault.key = d0.vaultPda ∧ liqTok.key ≠ vault.key ∧
  (tok.key = splTokenProgId ∨ tok.key = splToken2022ProgId)

/-- Pure ceiling division (`0` when numerator or denominator is `0`), matching `mulDiv64Ceil`. -/
def liqCeilDivNat (num den : Nat) : Nat :=
  if num = 0 ∨ den = 0 then 0 else (num + den - 1) / den

/-- Closed-form ADL-adjusted effective quantity (`effQtyCeil`) for `rawB` on `side` of `m`. -/
def liqEffQtyCeilNat (m : Market) (side : UInt8) (rawB : UInt64) : Nat :=
  let oi := if side = SIDE_LONG then m.oiLong.toNat else m.oiShort.toNat
  let raw := if side = SIDE_LONG then m.rawBasisLong.toNat else m.rawBasisShort.toNat
  if raw = 0 then 0 else if oi ≥ raw then rawB.toNat else liqCeilDivNat (rawB.toNat * oi) raw

/-- Closed-form floor closeable quantity (`legCloseCap`) for `rawB` on `side` of `m`. -/
def liqLegCloseCapNat (m : Market) (side : UInt8) (rawB : UInt64) : Nat :=
  let oi := if side = SIDE_LONG then m.oiLong.toNat else m.oiShort.toNat
  let raw := if side = SIDE_LONG then m.rawBasisLong.toNat else m.rawBasisShort.toNat
  if raw = 0 then 0 else if oi ≥ raw then rawB.toNat else rawB.toNat * oi / raw

/-- Closed-form liquidation fee cap (`⌊ceil(closeEff · markPrice / POS_SCALE) · liqFeeBps / BPS_DEN⌋`). -/
def liqMaxFeeNat (m : Market) (side : UInt8) (closeQty : UInt64) : Nat :=
  let closeEff := liqEffQtyCeilNat m side closeQty
  let notional := liqCeilDivNat (closeEff * m.markPrice.toNat) POS_SCALE.toNat
  notional * m.liqFeeBps.toNat / BPS_DEN.toNat

/-! ### Op 12 Mode 0 (`Liquidate`): Bankruptcy ADL / Wind-Down, `DslLedger` Solvency & Frame -/

def LiquidateMode0BankruptcySafety : Prop :=
  ∀ c pid ms sg ix,
    LocalTxSetup c ms sg ix pid → VaultLive c ms → pid ≠ splToken2022ProgId →
    0 < ix.size → byteArrayRead ix 0 = IxOp.liquidate →
    (ix.size < 2 ∨ byteArrayRead ix 1 = 0) →
    coreOk c pid ms sg ix = true →
    ∃ dex mkt pfl liqTok mint vault tok rest d' m',
      ms = dex :: mkt :: pfl :: liqTok :: mint :: vault :: tok :: rest ∧
      liqBaseLinked c dex mkt pfl liqTok mint vault tok ∧
      let c' := runCore c pid ms sg ix
      let d0 := Dex.readBytes (c.acctOrEmpty dex.key).data
      let m0 := Market.readBytes (c.acctOrEmpty mkt.key).data
      c'.accts dex.key = some d' ∧
      let d1 := Dex.readBytes d'.data
      d1.vaultBalance ≤ d0.vaultBalance ∧
      (dexSolvent d0 → (dexLiabilityLedger dex.key).total c'.accts ≤ d1.vaultBalance.toNat) ∧
      c'.accts mkt.key = some m' ∧
      let m1 := Market.readBytes m'.data
      (m1.status = STATUS_ACTIVE ∨ m1.status = STATUS_WINDDOWN) ∧
      (m0.oiLong ≤ m0.rawBasisLong ∧ m0.oiShort ≤ m0.rawBasisShort →
        m1.oiLong ≤ m1.rawBasisLong ∧ m1.oiShort ≤ m1.rawBasisShort) ∧
      mktRulesFrozen m0 m1 ∧
      (∀ k a, k ≠ dex.key → k ≠ mkt.key → k ≠ pfl.key → k ≠ liqTok.key → k ≠ vault.key →
        c.accts k = some a →
        ∃ a', c'.accts k = some a' ∧ a'.owner = a.owner ∧ a'.data = a.data)

/-! ### Op 12 Mode 1 (`Liquidate`): Taker Auth, IM, Fee Cap, Partial Remainder (#107), Solvency & Frame -/

def LiquidateMode1TakeoverAndPartial : Prop :=
  ∀ c pid ms sg ix,
    LocalTxSetup c ms sg ix pid → VaultLive c ms → pid ≠ splToken2022ProgId →
    2 ≤ ix.size → byteArrayRead ix 0 = IxOp.liquidate → byteArrayRead ix 1 = 1 →
    coreOk c pid ms sg ix = true →
    ∃ dex mkt pfl liqTok mint vault tok liqPfl liqOwner tail d' m' p' lp',
      ms = dex :: mkt :: pfl :: liqTok :: mint :: vault :: tok :: liqPfl :: liqOwner :: tail ∧
      liqBaseLinked c dex mkt pfl liqTok mint vault tok ∧
      liqPfl.key ≠ pfl.key ∧ metaIsWritable ms liqPfl.key = true ∧ liqOwner.key ∈ sg ∧
      (PortfolioHeader.readBytes (c.acctOrEmpty liqPfl.key).data).dex = dex.key ∧
      (PortfolioHeader.readBytes (c.acctOrEmpty liqPfl.key).data).owner = liqOwner.key ∧
      let c' := runCore c pid ms sg ix
      let d0 := Dex.readBytes (c.acctOrEmpty dex.key).data
      let m0 := Market.readBytes (c.acctOrEmpty mkt.key).data
      c'.accts dex.key = some d' ∧
      let d1 := Dex.readBytes d'.data
      d1.vaultBalance ≤ d0.vaultBalance ∧
      (dexSolvent d0 → (dexLiabilityLedger dex.key).total c'.accts ≤ d1.vaultBalance.toNat) ∧
      c'.accts mkt.key = some m' ∧
      let m1 := Market.readBytes m'.data
      m1.oiLong = m0.oiLong ∧ m1.oiShort = m0.oiShort ∧
      m1.rawBasisLong = m0.rawBasisLong ∧ m1.rawBasisShort = m0.rawBasisShort ∧
      m1.adlLong = m0.adlLong ∧ m1.adlShort = m0.adlShort ∧ mktRulesFrozen m0 m1 ∧
      c'.accts pfl.key = some p' ∧
      c'.accts liqPfl.key = some lp' ∧
      let p1 := PortfolioHeader.readBytes p'.data
      let lp1 := PortfolioHeader.readBytes lp'.data
      lp1.totalIm.toNat ≤ lp1.capital.toNat + lp1.totalLockedMm.toNat ∧
      (∃ j < MAX_LEGS.toNat, ∃ tSlot < MAX_LEGS.toNat, ∃ closeQty,
        let l0 := legAt (c.acctOrEmpty pfl.key).data j
        let l1 := legAt p'.data j
        let tl0 := legAt (c.acctOrEmpty liqPfl.key).data tSlot
        let tl1 := legAt lp'.data tSlot
        let fee := d0.vaultBalance - d1.vaultBalance
        let postAvail := p1.capital.toNat + l1.lockedMm.toNat
        l0.active ≠ 0 ∧ l0.marketId = m0.marketId ∧
        0 < closeQty ∧ closeQty ≤ l0.rawBasis ∧
        l1.rawBasis = l0.rawBasis - closeQty ∧
        tl1.active ≠ 0 ∧ tl1.side = l0.side ∧
        tl1.rawBasis.toNat = (if tl0.active = 0 then 0 else tl0.rawBasis.toNat) + closeQty.toNat ∧
        fee.toNat = Nat.min (liqMaxFeeNat m0 l0.side closeQty) (postAvail + fee.toNat) ∧
        (10 ≤ ix.size → 0 < byteArrayReadU64 ix 2 → 0 < l1.rawBasis →
          closeQty = byteArrayReadU64 ix 2) ∧
        (0 < l1.rawBasis →
          0 < liqLegCloseCapNat m0 l0.side l1.rawBasis ∧
          0 < liqEffQtyCeilNat m0 l0.side l1.rawBasis ∧
          0 < postAvail ∧
          l1.cachedMm.toNat ≤ postAvail + l1.posPnl.toNat ∧
          m0.minMm ≤ l1.cachedMm)) ∧
      (∀ k a, k ≠ dex.key → k ≠ mkt.key → k ≠ pfl.key →
        k ≠ liqTok.key → k ≠ vault.key → k ≠ liqPfl.key →
        c.accts k = some a →
        ∃ a', c'.accts k = some a' ∧ a'.owner = a.owner ∧ a'.data = a.data)

/-! ### Op 12 (`Liquidate`): Guard Coverage (Bad Mode / Non-Active / Alias / Unsigned Mode 1) -/

def LiquidateRejectsInvalid : Prop :=
  ∀ c pid dex mkt pfl liqTok mint vault tok rest sg ix,
    let ms := dex :: mkt :: pfl :: liqTok :: mint :: vault :: tok :: rest
    AgaveTxBounds c ms sg ix →
    0 < ix.size → byteArrayRead ix 0 = IxOp.liquidate →
    ((2 ≤ ix.size ∧ 1 < byteArrayRead ix 1) ∨
      (Market.readBytes (c.acctOrEmpty mkt.key).data).status ≠ STATUS_ACTIVE ∨
      liqTok.key = vault.key ∨
      (2 ≤ ix.size ∧ byteArrayRead ix 1 = 1 ∧
        (rest.length < 2 ∨
          ∀ liqPfl liqOwner tail, rest = liqPfl :: liqOwner :: tail → liqOwner.key ∉ sg))) →
    coreOk c pid ms sg ix = false ∧ (runCore c pid ms sg ix).accts = c.accts

/-! ### Concrete Outer-Existential Non-Vacuity Witnesses (Mode 0, Mode 1 Full & Partial, Reject) -/

def LiquidateMode0BankruptcySafetyNV : Prop :=
  ∃ c pid dex mkt pfl liqTok mint vault d0 m0 d' m' p',
    let ms := liquidateMetas dex mkt pfl liqTok mint vault
    let ix := liquidateIx 0 0
    LocalTxSetup c ms [] ix pid ∧ VaultLive c ms ∧ pid ≠ splToken2022ProgId ∧
    c.accts dex = some d0 ∧ c.accts mkt = some m0 ∧
    dexSolvent (Dex.readBytes d0.data) ∧
    coreOk c pid ms [] ix = true ∧
    (runCore c pid ms [] ix).accts dex = some d' ∧
    (runCore c pid ms [] ix).accts mkt = some m' ∧
    (runCore c pid ms [] ix).accts pfl = some p' ∧
    (Market.readBytes m'.data).oiLong < (Market.readBytes m0.data).oiLong ∧
    (legAt p'.data 0).rawBasis = 0

def LiquidateMode1TakeoverAndPartialNV : Prop :=
  ∃ cF cP pid dex mkt pfl liqTok mint vault liqPfl liqOwner d0 m0 d' pF' lpF' p0 dP' pP' lpP',
    let ms := liquidateMetas dex mkt pfl liqTok mint vault splTokenProgId (some (liqPfl, liqOwner))
    let ixF := liquidateIx 1 0
    let ixP := liquidateIx 1 500_000
    LocalTxSetup cF ms [liqOwner] ixF pid ∧ VaultLive cF ms ∧ pid ≠ splToken2022ProgId ∧
    cF.accts dex = some d0 ∧ cF.accts mkt = some m0 ∧ 0 < (Market.readBytes m0.data).liqFeeBps ∧
    coreOk cF pid ms [liqOwner] ixF = true ∧
    (runCore cF pid ms [liqOwner] ixF).accts dex = some d' ∧
    (runCore cF pid ms [liqOwner] ixF).accts pfl = some pF' ∧
    (runCore cF pid ms [liqOwner] ixF).accts liqPfl = some lpF' ∧
    (Dex.readBytes d'.data).vaultBalance < (Dex.readBytes d0.data).vaultBalance ∧
    (legAt pF'.data 0).rawBasis = 0 ∧ 0 < (legAt lpF'.data 0).rawBasis ∧
    LocalTxSetup cP ms [liqOwner] ixP pid ∧ VaultLive cP ms ∧
    cP.accts pfl = some p0 ∧
    coreOk cP pid ms [liqOwner] ixP = true ∧
    (runCore cP pid ms [liqOwner] ixP).accts dex = some dP' ∧
    (runCore cP pid ms [liqOwner] ixP).accts pfl = some pP' ∧
    (runCore cP pid ms [liqOwner] ixP).accts liqPfl = some lpP' ∧
    (Dex.readBytes dP'.data).vaultBalance < (Dex.readBytes d0.data).vaultBalance ∧
    0 < (legAt pP'.data 0).rawBasis ∧
    (legAt pP'.data 0).rawBasis = (legAt p0.data 0).rawBasis - 500_000 ∧
    (legAt lpP'.data 0).rawBasis = 500_000

def LiquidateRejectsInvalidNV : Prop :=
  ∃ c pid dex mkt pfl liqTok mint vault liqPfl liqOwner,
    let ms := liquidateMetas dex mkt pfl liqTok mint vault splTokenProgId (some (liqPfl, liqOwner))
    let msAlias := liquidateMetas dex mkt pfl vault mint vault splTokenProgId (some (liqPfl, liqOwner))
    let ix := liquidateIx 1 0
    AgaveTxBounds c ms [] ix ∧
    coreOk c pid ms [] ix = false ∧ (runCore c pid ms [] ix).accts = c.accts ∧
    AgaveTxBounds c msAlias [liqOwner] ix ∧
    coreOk c pid msAlias [liqOwner] ix = false ∧
    (runCore c pid msAlias [liqOwner] ix).accts = c.accts

/-- Bundled Op 12 (`LiquidateDsl`) audit promises and 1-to-1 non-vacuity witnesses. -/
def LiquidateDslPromises : Prop :=
  LiquidateMode0BankruptcySafety ∧ LiquidateMode1TakeoverAndPartial ∧ LiquidateRejectsInvalid ∧
  LiquidateMode0BankruptcySafetyNV ∧ LiquidateMode1TakeoverAndPartialNV ∧ LiquidateRejectsInvalidNV

end Percolator.Core.Audit
