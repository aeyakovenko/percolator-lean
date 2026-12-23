import Percolator.Core.Impl.Core
import Percolator.Core.Audit.Withdraw
import Percolator.Core.Audit.BufferAndIns
import Percolator.Core.Audit.AdminAndOracle
import Percolator.Core.Audit.InitPortfolio
import Percolator.Core.Audit.Deposit
import Percolator.Core.Audit.Pots
import Percolator.Core.Audit.PotsExact
import Percolator.Core.Audit.WindDown
import Percolator.Core.Audit.TradeAndLiq
import Percolator.Core.Audit.LiquidateDsl
import Percolator.Core.Audit.Ledger
import Percolator.Core.Audit.Money
import Percolator.Core.Dispatch
import Percolator.Layout

/-!
# Percolator.Core.Audit.Core

User-facing promises for DSL Op 14 (`startWindDownHandler`), stated directly over its declared
`VerifiedHandlerEv` model (`RefinesEv`),
plus permissionless liveness, owner-only signer auth, rejection guarantees, `*NV` witnesses, and
the master `AllPromises` bundle.

## Named Trust Assumptions
- **`ClockSysvar`:** The Solana runtime Clock sysvar supplies the chain slot `c.slot`.
- **`Keeper`:** Permissionless keepers submit `StartWindDown` once a market's oracle
  exceeds `maxStaleness` slots without an update.
-/
namespace Percolator.Core.Audit

open LeanSVM LeanSVM.Verify LeanSVM.Verify.ConstructiveChainAuto
open Percolator Percolator.Core Percolator.Core.Impl

/-! ### Op 14 (`startWindDownHandler`). The promises of Ops 19, 22 and 26 are in `Audit/OwnerOps.lean`. -/

def StartWindDownPermissionless : Prop :=
  RefinesEv IxOp.startWindDown startWindDownHandler Chain.slot ∧
  ∀ c pid mktKey ix a, let ms := windDownMetas mktKey
    LocalTxSetup c ms [] ix pid → 0 < ix.size → byteArrayRead ix 0 = IxOp.startWindDown →
    c.accts mktKey = some a → a.owner = pid → a.lamports ≠ 0 → a.data.size = Market.size.toNat →
    (Market.readBytes a.data).magic = MAGIC_MARKET → (Market.readBytes a.data).status = STATUS_ACTIVE →
    ¬ mktOracleFresh (Market.readBytes a.data) c.slot →
    coreOk c pid ms [] ix = true ∧
    (∃ a', (runCore c pid ms [] ix).accts mktKey = some a' ∧
      Market.readBytes a'.data = { Market.readBytes a.data with status := STATUS_WINDDOWN }) ∧
    (∀ k, k ≠ mktKey → (runCore c pid ms [] ix).accts k = c.accts k)

def StartWindDownRejectsFresh : Prop :=
  ∀ c pid mkt rest sg ix, let ms := mkt :: rest
    let m := Market.readBytes (c.acctOrEmpty mkt.key).data
    LocalTxSetup c ms sg ix pid → 0 < ix.size → byteArrayRead ix 0 = IxOp.startWindDown →
    (m.status ≠ STATUS_ACTIVE ∨ mktOracleFresh m c.slot) →
    coreOk c pid ms sg ix = false ∧ (runCore c pid ms sg ix).accts = c.accts

/-! ### Concrete Existential Non-Vacuity Witnesses (Op 14) -/

def StartWindDownPermissionlessNV : Prop :=
  ∃ c pid mktKey ix a a', let ms := windDownMetas mktKey
    LocalTxSetup c ms [] ix pid ∧ 0 < ix.size ∧ byteArrayRead ix 0 = IxOp.startWindDown ∧
    c.accts mktKey = some a ∧ (Market.readBytes a.data).status = STATUS_ACTIVE ∧
    coreOk c pid ms [] ix = true ∧ (runCore c pid ms [] ix).accts mktKey = some a' ∧
    (Market.readBytes a'.data).status = STATUS_WINDDOWN

def StartWindDownRejectsFreshNV : Prop :=
  ∃ c pid mktKey ix a, let ms := windDownMetas mktKey
    LocalTxSetup c ms [] ix pid ∧ 0 < ix.size ∧ byteArrayRead ix 0 = IxOp.startWindDown ∧
    c.accts mktKey = some a ∧ (Market.readBytes a.data).status = STATUS_ACTIVE ∧
    mktOracleFresh (Market.readBytes a.data) c.slot ∧
    coreOk c pid ms [] ix = false ∧ (runCore c pid ms [] ix).accts = c.accts

/-! ### Master Audit Bundle -/

@[irreducible] def AllPromises : Prop :=
  StartWindDownPermissionless ∧ StartWindDownRejectsFresh ∧ 
  WithdrawCollateralBooksAndOwner ∧ WithdrawCollateralIMAtCurrentMarks ∧ WithdrawCollateralRejectsUnsigned ∧
  DepositPromises ∧ PotsPromises ∧ PotsExact ∧
  ClaimRewardBooksAndAuth ∧ ClaimRewardRejectsUnauthorized ∧
  InitDexGenesisAndVault ∧ InitDexRejectsAlreadyInitOrUnsigned ∧
  InitPortfolioPromises ∧
  UpdateOracleAuthAndBudget ∧ UpdateOracleRejectsUnauthorizedOrSameSlot ∧
  CreateMarketInitAndDexId ∧ CreateMarketRejectsBadParams ∧
  ResolveMarketTransitions ∧ ResolveMarketRejectsInvalid ∧
  ClearDeadLegSettlesAndClears ∧ ClearDeadLegRejectsResolved ∧
  ClaimResolvedPayoutAndSolvency ∧ ClaimResolvedRejectsNonResolved ∧
  RefreshLegSafetyAndFrame ∧ RefreshLegRejectsResolved ∧
  TradeAuthSolvencyAndFrame ∧ TradeRejectsUnsignedOrAliased ∧
  TradeWithMatcherAuthSolvencyAndFrame ∧ TradeWithMatcherRejectsUnsignedOrBadMatcher ∧
  LiquidateMode0BankruptcySafety ∧ LiquidateMode1TakeoverAndPartial ∧
  LiquidateRejectsInvalid ∧ LiquidateRejectsHealthyOrStale ∧ LiquidateKeepsOtherLegs ∧
  CoreBucketVaultLedger ∧ PflMarginHeaderLedger ∧
  StartWindDownPermissionlessNV ∧ StartWindDownRejectsFreshNV ∧ 
  WithdrawCollateralBooksAndOwnerNV ∧ WithdrawCollateralIMAtCurrentMarksNV ∧ WithdrawCollateralRejectsUnsignedNV ∧
  DepositPromisesNV ∧ PotsPromisesNV ∧ PotsExactNV ∧
  ClaimRewardBooksAndAuthNV ∧ ClaimRewardRejectsUnauthorizedNV ∧
  InitDexGenesisAndVaultNV ∧ InitDexRejectsAlreadyInitOrUnsignedNV ∧
  InitPortfolioPromisesNV ∧
  UpdateOracleAuthAndBudgetNV ∧ UpdateOracleRejectsUnauthorizedOrSameSlotNV ∧
  CreateMarketInitAndDexIdNV ∧ CreateMarketRejectsBadParamsNV ∧
  ResolveMarketTransitionsNV ∧ ResolveMarketRejectsInvalidNV ∧
  ClearDeadLegSettlesAndClearsNV ∧ ClearDeadLegRejectsResolvedNV ∧
  ClaimResolvedPayoutAndSolvencyNV ∧ ClaimResolvedRejectsNonResolvedNV ∧
  RefreshLegSafetyAndFrameNV ∧ RefreshLegRejectsResolvedNV ∧
  TradeAuthSolvencyAndFrameNV ∧ TradeRejectsUnsignedOrAliasedNV ∧
  TradeWithMatcherAuthSolvencyAndFrameNV ∧ TradeWithMatcherRejectsUnsignedOrBadMatcherNV ∧
  LiquidateKeepsOtherLegsNV ∧ LiquidateMode0BankruptcySafetyNV ∧ LiquidateMode1TakeoverAndPartialNV ∧
  LiquidateRejectsInvalidNV ∧ LiquidateRejectsHealthyOrStaleNV ∧
  CoreBucketVaultLedgerNV ∧ PflMarginHeaderLedgerNV

end Percolator.Core.Audit
