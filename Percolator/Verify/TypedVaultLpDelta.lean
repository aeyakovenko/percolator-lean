import Percolator.Verify.TypedVaultLpVaultLink
import Percolator.Verify.TypedVaultLpRequestLink
import Percolator.Verify.TypedVaultLpWithdrawLink
import Percolator.Verify.TypedVaultLpTakeoverLink
import Percolator.Verify.TypedVaultLpDepositLink
import Percolator.Verify.TypedVaultLpCoreCpi
import Percolator.Verify.TypedVaultLpOracleAmmBound
import Percolator.Verify.TypedVaultLpTakeoverCore
import LeanSVM.Verify.LinkedCpiAuto
import Percolator.Verify.AbstractOpenOwnerDelta

/-! Vault-LP configuration, compiled gate certificates, delta algebra, and derived NAV non-dilution. -/
set_option autoImplicit false
namespace Percolator.Verify.TypedVaultLpDelta
open LeanSVM LeanSVM.Verify LeanSVM.Verify.LinkedCpiAuto
open Percolator Percolator.PercolatorVault Percolator.OracleAmmMatcher
open Percolator.Core.TradeAndLiqOps
open Percolator.Verify.TypedChainComposition Percolator.Verify.AbstractOpenOwnerBase
open Percolator.Verify.AbstractOpenOwnerDelta Percolator.Verify.AbstractOpenOwnerMatcherDefs
open Percolator.Verify.TypedReduceOnlyMultiLegDispatch
open Percolator.Verify.TypedShareLedgerTrace Percolator.Verify.TypedVaultLpNavMath
open Percolator.Verify.TypedVaultLpCoreFrame Percolator.Verify.TypedVaultLpOracleAmmBound
open Percolator.Verify.TypedVaultLpOracleAmmHandler Percolator.Verify.TypedVaultLpOracleAmmWriteback
open Percolator.Verify.TypedVaultLpTakeoverCert Percolator.Verify.TypedVaultLpDeferredCpi
open Percolator.Verify.TypedVaultLpWithdrawPre

/-- Multi-program deployment configuration for a Vault LP portfolio (`ownerKey = vaultAuthPda`). -/
structure VaultLpConfig where
  w : TypedWorld
  vaultProgId : Pubkey
  vaultKey : Pubkey
  vaultAuthPda : Pubkey
  lpPflKey : Pubkey
  allowedMatcherProg : Pubkey
  hProgNeSpl : w.progId ≠ splTokenProgId
  hVaultNeCore : vaultProgId ≠ w.progId
  hVaultNeSpl : vaultProgId ≠ splTokenProgId
  hVaultNe2022 : vaultProgId ≠ splToken2022ProgId
  hMatcherNeSpl : allowedMatcherProg ≠ splTokenProgId
  hMatcherNeSys : allowedMatcherProg ≠ systemProgId

/-- Classification of Vault-LP transitions: `.capitalFlow` unconditionally preserves NAV per share,
while `.marketOrTakeover` preserves `vaultTotalShares`. -/
inductive VaultStepKind where
  | capitalFlow | marketOrTakeover
deriving DecidableEq

/-- Authentic linked-CPI handler & serialized input for `PercolatorVault` with `Core` linked. -/
abbrev vaultLinkedCpi (cfg : VaultLpConfig) : VerifyCpiHandler :=
  calleeLinkedProgramCpiHandler cfg.w.progId Core.dispatch defaultCpiHandler
abbrev vaultLinkedPre (cfg : VaultLpConfig) (c : AccountDb) (metas : List TxAccMeta)
    (signers : List Pubkey) (ix : ByteArray) : SvmState :=
  LinkedCpiAuto.serializeTxWithLinkedCpi c metas signers ix cfg.vaultProgId
    (vaultLinkedCpi cfg) [pubkeyToBytes cfg.w.progId]
/-- Compiled `PercolatorVault` withdrawal gate certificate under authentic linked Core CPI. -/
inductive VaultWithdrawGateCert (cfg : VaultLpConfig) (c : AccountDb) (after : ChainAcct)
    (burnSh payout : UInt64) : Prop where
  | mk (pvMetas : List TxAccMeta) (pvSigners : List Pubkey) (pvIx : ByteArray)
      (a : TypedVaultWithdrawExists.Accs) (mk nm : UInt64) (uB2 tPv : SvmState)
      (hPre : pvWithdrawPreCpi ACC_MEM_LO (vaultLinkedPre cfg c pvMetas pvSigners pvIx) =
          .ok (a, payout, mk, nm) uB2)
      (hCpiTail : TypedVaultWithdrawExists.hwCpi a payout mk nm uB2 = .ok () tPv)
      (hFullRun : handleWithdrawVault ACC_MEM_LO (vaultLinkedPre cfg c pvMetas pvSigners pvIx) =
          .ok () tPv)
      (hBurnEq : byteArrayReadU64 pvIx 1 = burnSh) (hBurnPos : 0 < burnSh.toNat)
      (hDead : DEAD_PV_SHARES.toNat ≤ vaultTotalShares c cfg.vaultKey - burnSh.toNat)
      (hPostExitGate : payout = 0 ∨ (pflOf after).totalIm = 0 ∨
        (pflOf after).totalIm.toNat ≤ VaultRealizedEquity after / 5)
/-- Compiled `PercolatorVault` takeover gate certificate under authentic linked Core CPI. -/
inductive VaultTakeoverGateCert (cfg : VaultLpConfig) (c : AccountDb) (after : ChainAcct) : Prop where
  | mk (pvMetas : List TxAccMeta) (pvSigners : List Pubkey) (pvIx : ByteArray)
      (sPv tPv : SvmState) (bPv : TxSlotBundle c pvMetas pvSigners pvIx cfg.vaultProgId 13)
      (accs qty count gap preRaw : UInt64) (trail : AccountView) (bump : UInt8)
      (sGap s0 s1 : SvmState)
      (hPreEq : sPv = vaultLinkedPre cfg c pvMetas pvSigners pvIx)
      (hRun : handleVaultTakeoverLiquidate ACC_MEM_LO sPv = .ok () tPv)
      (hPaused : sPv.readU8 (bPv.dataPtr 1 + AmmOff.paused) = 1)
      (hMatcherEq : readPubkey sPv (AccountView.keyPtr (bPv.slotPtr 1)) =
        readPubkey sPv (bPv.dataPtr 9 + PflOff.matcherCtx))
      (hSpotGap : pvTakeoverSpotGap (bPv.dataPtr 1) (bPv.dataPtr 3) (bPv.slotPtr 12)
        (sPv.readU64 (bPv.dataPtr 3 + MktOff.marketId)) sPv = .ok gap sGap)
      (hPreRaw : pvLegRawByMid (bPv.dataPtr 4) (sPv.readU64 (bPv.dataPtr 3 + MktOff.marketId))
        0 sGap = .ok preRaw sGap)
      (hLiq : cpiTakeoverLiquidateSigned (bPv.slotPtr 11) accs qty
        (AccountView.keyPtr (bPv.slotPtr 0)) bump trail count s0 = .ok () s1)
      (hFeeLe : sPv.readU64 (bPv.dataPtr 5 + 64) ≤ s1.readU64 (bPv.dataPtr 5 + 64))
      (hPostImCommitted : (pflOf after).totalIm.toNat ≤ VaultRealizedEquity after / 10)
/-- Compiled `PercolatorVault` one-shot `SetVaultMatcher` certificate (`matcherCtx = Pubkey.zero`). -/
inductive VaultSetMatcherGateCert : Prop where
  | mk (pvIn : Ptr) (sPv tPv : SvmState)
      (vault payer vaultPfl vaultAuthPda percProg mc : AccountView)
      (hRun : handleSetVaultMatcher pvIn sPv = .ok () tPv)
      (hWasZero : readPubkey sPv (AccountView.dataPtr vaultPfl + PflOff.matcherCtx) = Pubkey.zero)
      (hMcSize : sPv.readU64 (mc + ABI.accDataLenOffset) = AmmOff.size)
      (hMcMagic : sPv.readU32 (mc.dataPtr + 0) = MAGIC_MRET)
/-- Linked `OracleAmmMatcher` + Core Op 23 LP-fill certificate pinned to `cfg.allowedMatcherProg`,
the Vault account's immutable `allowedMatcherProg`, and chain clock `(c.slot, c.unixTimestamp)`. -/
inductive OracleAmmLpFillCert (cfg : VaultLpConfig) (c c' : AccountDb) : Prop where
  | mk (metas : List TxAccMeta) (signers : List Pubkey) (ix : ByteArray)
      (post : SvmState) (b : TxSlotBundle c metas signers ix cfg.w.progId 6)
      (hMatcherProg : b.key 4 = cfg.allowedMatcherProg)
      (hVaultMatcher : ∀ va, c.accts cfg.vaultKey = some va →
        byteArrayReadPubkey va.data PvOff.allowedMatcherProg.toNat = cfg.allowedMatcherProg)
      (coreRun : handleTradeWithMatcher ACC_MEM_LO
        (serializeTxWithCpi c metas signers ix cfg.w.progId
          (oracleAmmCpiHandler cfg.allowedMatcherProg c.slot c.unixTimestamp)) = .ok () post)
      (hCommit : c' = commitTx c metas signers post)
      (f : MatcherFront) (sM sC settlePre cs0 tQuote : SvmState) (ctxAcc : AccountView)
      (reqSeq maxQty : UInt64)
      (hFront : matcherFront ACC_MEM_LO
        (serializeTxWithCpi c metas signers ix cfg.w.progId
          (oracleAmmCpiHandler cfg.allowedMatcherProg c.slot c.unixTimestamp)) = .ok f sM)
      (hSyscall : sysInvokeSignedC f.wire.1 f.wire.2.1 f.wire.2.2 0 0 sM = .ok 0 sC)
      (hMarshal : marshalCpiCalleeState cfg.allowedMatcherProg sM.mem
        (decodeCpiInvocation sM.mem f.wire.1 f.wire.2.1 f.wire.2.2 0 0
          sM.callerProgramId sM.txDataAllocated sM.callerSlotPrivileges
          sM.slot sM.epochStartTimestamp sM.epoch sM.leaderScheduleEpoch
          sM.unixTimestamp sM.rent sM.callerSlotOrigDataLens) = some cs0)
      (ammRun : handleOracleAmmQuote ACC_MEM_LO
        { cs0 with slot := c.slot, unixTimestamp := c.unixTimestamp } = .ok () tQuote)
      (hBack : matcherBackSetup f sC = .ok () settlePre)
      (hLoop : settleMatcherOffersLoop (b.dataPtr 0) (b.dataPtr 1) (b.dataPtr 3) f.ctxBuf 0 settlePre =
        .ok () post)
      (ammBound : OracleAmmPinnedQuoteBound ACC_MEM_LO
        { cs0 with slot := c.slot, unixTimestamp := c.unixTimestamp } tQuote cfg.lpPflKey)
      (hkIx : f.k = (TxBuilderAuto.byteArrayReadU8 ix 1).toUInt64) (hKLo : 1 ≤ f.k.toNat) (hKHi : f.k.toNat ≤ 8)
      (hC16 : settlePre.readU64 (f.ctxBuf + 16) = b.dataPtr 5) (hC24 : settlePre.readU64 (f.ctxBuf + 24) = f.k)
      (hPtrEq : ctxAcc.dataPtr = AccountView.dataPtr (ACC_MEM_LO + 8))
      (hCtxKey : readPubkey { cs0 with slot := c.slot, unixTimestamp := c.unixTimestamp }
        (AccountView.keyPtr ctxAcc) = b.key 5)
      (hWriteback32 : ∀ off : UInt64, off.toNat < 32 →
        settlePre.readU8 (b.dataPtr 5 + off) = tQuote.readU8 (ctxAcc.dataPtr + off))
      (hMagC : settlePre.readU32 (b.dataPtr 5 + AmmOff.magic) = MAGIC_MRET)
      (hStatC : settlePre.readU32 (b.dataPtr 5 + AmmOff.status) = 0)
      (hSeqC : settlePre.readU64 (b.dataPtr 5 + AmmOff.seq) = reqSeq)
      (hPxEq : matcherPrice settlePre f.ctxBuf 0 = tQuote.readU64 (ctxAcc.dataPtr + AmmOff.quotesBase))
      (hQtyEq : settlePre.readU64 (settlePre.readU64 (f.ctxBuf + 16) + 16 + 8) =
        tQuote.readU64 (ctxAcc.dataPtr + AmmOff.quotesBase + 8))
      (hQtyLe : (tQuote.readU64 (ctxAcc.dataPtr + AmmOff.quotesBase + 8)).toNat ≤ maxQty.toNat)
      (hLim0 : MatcherLimitRule settlePre f.ctxBuf 0)
      (hLimAll : ∀ (i : UInt64) (s : SvmState),
        MatcherLoopVisit (b.dataPtr 0) (b.dataPtr 1) (b.dataPtr 3) f.ctxBuf settlePre i s →
        i < MAX_LEGS ∧ i < s.readU64 (f.ctxBuf + 24) → MatcherLimitRule s f.ctxBuf i)
      (hBandRules : ConcreteMatcherFillRules b post)

/-- Kind-indexed rule-bounded single-step delta on `cfg.lpPflKey` WITH committed `vaultTotalShares`
tracking. `NavPerShareNonDecreasing` is NEVER assumed here — it is **derived** below! -/
inductive VaultLpPortfolioDelta (cfg : VaultLpConfig) :
    VaultStepKind → AccountDb → AccountDb → ChainAcct → ChainAcct → Prop where
  | stutter {k : VaultStepKind} {c c' : AccountDb} {before after : ChainAcct}
      (ownerEq : after.owner = before.owner) (dataEq : after.data = before.data)
      (totShEq : vaultTotalShares c' cfg.vaultKey = vaultTotalShares c cfg.vaultKey) :
      VaultLpPortfolioDelta cfg k c c' before after
  | vaultDeposit {c c' : AccountDb} {before after : ChainAcct}
      (amount mintSh : UInt64)
      (credit : PositiveCollateralDelta before after amount)
      (equityEq : VaultRealizedEquity after = VaultRealizedEquity before + amount.toNat)
      (mintEq : mintSh.toNat =
        amount.toNat * vaultTotalShares c cfg.vaultKey / VaultRealizedEquity before)
      (totShEq : vaultTotalShares c' cfg.vaultKey = vaultTotalShares c cfg.vaultKey + mintSh.toNat) :
      VaultLpPortfolioDelta cfg .capitalFlow c c' before after
  | vaultWithdraw {c c' : AccountDb} {before after : ChainAcct}
      (burnSh payout : UInt64)
      (zeroOrDebit : (payout = 0 ∧ after.owner = before.owner ∧ after.data = before.data) ∨
        (0 < payout.toNat ∧ NegativeCollateralDelta before after payout))
      (equityEq : VaultRealizedEquity after = VaultRealizedEquity before - payout.toNat)
      (burnLe : burnSh.toNat ≤ vaultTotalShares c cfg.vaultKey)
      (payLe : payout.toNat ≤ VaultRealizedEquity before)
      (totShEq : vaultTotalShares c' cfg.vaultKey = vaultTotalShares c cfg.vaultKey - burnSh.toNat)
      (proRata : payout.toNat * vaultTotalShares c cfg.vaultKey ≤
        burnSh.toNat * VaultRealizedEquity before)
      (gateCert : VaultWithdrawGateCert cfg c after burnSh payout) :
      VaultLpPortfolioDelta cfg .capitalFlow c c' before after
  | vaultSetMatcher {c c' : AccountDb} {before after : ChainAcct}
      (newCtx : Pubkey) (bindDelta : MatcherBindDelta before after newCtx)
      (totShEq : vaultTotalShares c' cfg.vaultKey = vaultTotalShares c cfg.vaultKey)
      (gateCert : VaultSetMatcherGateCert) :
      VaultLpPortfolioDelta cfg .capitalFlow c c' before after
  | ownerScopedCore {c c' : AccountDb} {before after : ChainAcct}
      (metas : List TxAccMeta) (signers : List Pubkey) (ix : ByteArray) (cpi : VerifyCpiHandler)
      (hExec : c' = executeChainTxnWithCpi c cfg.w.progId Core.dispatch metas signers ix cpi)
      (hNoLpMatcherFill : byteArrayRead ix 0 = IxOp.tradeWithMatcher →
        (metas[3]?).map TxAccMeta.key ≠ some cfg.lpPflKey)
      (delta : OpenPortfolioRuleDeltaWith false before after)
      (totShEq : vaultTotalShares c' cfg.vaultKey = vaultTotalShares c cfg.vaultKey) :
      VaultLpPortfolioDelta cfg .marketOrTakeover c c' before after
  | oracleAmmFill {c c' : AccountDb} {before after : ChainAcct}
      (delta : OpenPortfolioRuleDelta before after)
      (matcherEnabled : (pflOf before).matcherCtx ≠ Pubkey.zero)
      (cert : OracleAmmLpFillCert cfg c c')
      (totShEq : vaultTotalShares c' cfg.vaultKey = vaultTotalShares c cfg.vaultKey) :
      VaultLpPortfolioDelta cfg .marketOrTakeover c c' before after
  | vaultTakeover {c c' : AccountDb} {before after : ChainAcct}
      (totShEq : vaultTotalShares c' cfg.vaultKey = vaultTotalShares c cfg.vaultKey)
      (gateCert : VaultTakeoverGateCert cfg c after) :
      VaultLpPortfolioDelta cfg .marketOrTakeover c c' before after

/-- Unconditional **derived** `NavPerShareNonDecreasing` on every `.capitalFlow` delta. -/
theorem VaultLpPortfolioDelta.navPerShare_of_capitalFlow {cfg : VaultLpConfig} {c c' : AccountDb}
    {before after : ChainAcct} (d : VaultLpPortfolioDelta cfg .capitalFlow c c' before after) :
    NavPerShareNonDecreasing (VaultRealizedEquity before) (VaultRealizedEquity after)
      (vaultTotalShares c cfg.vaultKey) (vaultTotalShares c' cfg.vaultKey) := by
  cases d with
  | stutter _ dataEq totShEq =>
    rw [show VaultRealizedEquity after = VaultRealizedEquity before by
      simp only [VaultRealizedEquity, pflOf, dataEq], totShEq]
    exact navPerShare_nonDecreasing_refl _ _
  | vaultSetMatcher _ bindDelta totShEq _ =>
    rw [show VaultRealizedEquity after = VaultRealizedEquity before by
      simp only [VaultRealizedEquity, congrArg PortfolioHeader.capital bindDelta.2.2.1,
        congrArg PortfolioHeader.totalLockedMm bindDelta.2.2.1], totShEq]
    exact navPerShare_nonDecreasing_refl _ _
  | vaultDeposit amount mintSh _ equityEq mintEq totShEq =>
    rw [equityEq, totShEq]
    exact navPerShare_nonDecreasing_of_deposit_ge (Nat.le_refl _) mintEq
  | vaultWithdraw burnSh payout _ equityEq burnLe payLe totShEq proRata _ =>
    rw [equityEq, totShEq]
    exact navPerShare_nonDecreasing_of_withdraw burnLe payLe proRata
/-- Every `.marketOrTakeover` delta preserves `vaultTotalShares`. -/
theorem VaultLpPortfolioDelta.navPerShare_of_market {cfg : VaultLpConfig} {c c' : AccountDb}
    {before after : ChainAcct} (d : VaultLpPortfolioDelta cfg .marketOrTakeover c c' before after)
    (hPnl : VaultRealizedEquity before ≤ VaultRealizedEquity after) :
    NavPerShareNonDecreasing (VaultRealizedEquity before) (VaultRealizedEquity after)
      (vaultTotalShares c cfg.vaultKey) (vaultTotalShares c' cfg.vaultKey) := by
  unfold NavPerShareNonDecreasing
  cases d with
  | stutter _ dataEq totShEq =>
    rw [show VaultRealizedEquity after = VaultRealizedEquity before by
      simp only [VaultRealizedEquity, pflOf, dataEq], totShEq]
    exact Nat.le_refl _
  | ownerScopedCore _ _ _ _ _ _ _ totShEq => exact totShEq ▸ Nat.mul_le_mul_left _ hPnl
  | oracleAmmFill _ _ _ totShEq => exact totShEq ▸ Nat.mul_le_mul_left _ hPnl
  | vaultTakeover totShEq _ => exact totShEq ▸ Nat.mul_le_mul_left _ hPnl
/-- Unified **derived** `NavPerShareNonDecreasing` on any `VaultLpPortfolioDelta cfg k`. -/
theorem VaultLpPortfolioDelta.navPerShare_derived {cfg : VaultLpConfig} {k : VaultStepKind}
    {c c' : AccountDb} {before after : ChainAcct}
    (d : VaultLpPortfolioDelta cfg k c c' before after)
    (hPnl : k = .marketOrTakeover → VaultRealizedEquity before ≤ VaultRealizedEquity after) :
    NavPerShareNonDecreasing (VaultRealizedEquity before) (VaultRealizedEquity after)
      (vaultTotalShares c cfg.vaultKey) (vaultTotalShares c' cfg.vaultKey) := by
  cases k with
  | capitalFlow => exact d.navPerShare_of_capitalFlow
  | marketOrTakeover => exact d.navPerShare_of_market (hPnl rfl)
/-- Transitive trace of rule-bounded Vault-LP portfolio deltas with positive committed share supply. -/
inductive VaultLpPortfolioTrace (cfg : VaultLpConfig) :
    Bool → AccountDb → ChainAcct → AccountDb → ChainAcct → Prop where
  | refl (onlyCap : Bool) (c : AccountDb) (a : ChainAcct) :
      VaultLpPortfolioTrace cfg onlyCap c a c a
  | snocCapital {onlyCap : Bool} {c0 c1 c2 : AccountDb} {a0 a1 a2 : ChainAcct}
      (prev : VaultLpPortfolioTrace cfg onlyCap c0 a0 c1 a1)
      (hPos1 : 0 < vaultTotalShares c1 cfg.vaultKey)
      (step : VaultLpPortfolioDelta cfg .capitalFlow c1 c2 a1 a2) :
      VaultLpPortfolioTrace cfg onlyCap c0 a0 c2 a2
  | snocMarket {c0 c1 c2 : AccountDb} {a0 a1 a2 : ChainAcct}
      (prev : VaultLpPortfolioTrace cfg false c0 a0 c1 a1)
      (hPos1 : 0 < vaultTotalShares c1 cfg.vaultKey)
      (step : VaultLpPortfolioDelta cfg .marketOrTakeover c1 c2 a1 a2) :
      VaultLpPortfolioTrace cfg false c0 a0 c2 a2
/-- General trace where market/takeover steps have non-negative realized equity change. -/
inductive VaultLpNonNegPnlTrace (cfg : VaultLpConfig) :
    AccountDb → ChainAcct → AccountDb → ChainAcct → Prop where
  | refl (c : AccountDb) (a : ChainAcct) : VaultLpNonNegPnlTrace cfg c a c a
  | snocCapital {c0 c1 c2 : AccountDb} {a0 a1 a2 : ChainAcct}
      (prev : VaultLpNonNegPnlTrace cfg c0 a0 c1 a1) (hPos1 : 0 < vaultTotalShares c1 cfg.vaultKey)
      (step : VaultLpPortfolioDelta cfg .capitalFlow c1 c2 a1 a2) :
      VaultLpNonNegPnlTrace cfg c0 a0 c2 a2
  | snocMarket {c0 c1 c2 : AccountDb} {a0 a1 a2 : ChainAcct}
      (prev : VaultLpNonNegPnlTrace cfg c0 a0 c1 a1) (hPos1 : 0 < vaultTotalShares c1 cfg.vaultKey)
      (step : VaultLpPortfolioDelta cfg .marketOrTakeover c1 c2 a1 a2)
      (hNonNegEquity : VaultRealizedEquity a1 ≤ VaultRealizedEquity a2) :
      VaultLpNonNegPnlTrace cfg c0 a0 c2 a2
/-- Unconditional **derived** `NavPerShareNonDecreasing` across any capital-flow/admin trace. -/
theorem VaultLpPortfolioTrace.capitalFlow_navPerShare_nonDecreasing {cfg : VaultLpConfig}
    {c0 cN : AccountDb} {a0 aN : ChainAcct} (tr : VaultLpPortfolioTrace cfg true c0 a0 cN aN) :
    NavPerShareNonDecreasing (VaultRealizedEquity a0) (VaultRealizedEquity aN)
      (vaultTotalShares c0 cfg.vaultKey) (vaultTotalShares cN cfg.vaultKey) := by
  generalize hCap : true = b at tr
  induction tr with
  | refl => exact navPerShare_nonDecreasing_refl _ _
  | snocCapital _ hPos1 step ih =>
    exact navPerShare_nonDecreasing_trans hPos1 (ih hCap) step.navPerShare_of_capitalFlow
  | snocMarket => cases hCap
/-- **Derived** end-to-end `NavPerShareNonDecreasing` across any `VaultLpNonNegPnlTrace`. -/
theorem VaultLpNonNegPnlTrace.navPerShare_nonDecreasing {cfg : VaultLpConfig}
    {c0 cN : AccountDb} {a0 aN : ChainAcct} (tr : VaultLpNonNegPnlTrace cfg c0 a0 cN aN) :
    NavPerShareNonDecreasing (VaultRealizedEquity a0) (VaultRealizedEquity aN)
      (vaultTotalShares c0 cfg.vaultKey) (vaultTotalShares cN cfg.vaultKey) := by
  induction tr with
  | refl => exact navPerShare_nonDecreasing_refl _ _
  | snocCapital _ hPos1 step ih =>
    exact navPerShare_nonDecreasing_trans hPos1 ih step.navPerShare_of_capitalFlow
  | snocMarket _ hPos1 step hPnl ih =>
    exact navPerShare_nonDecreasing_trans hPos1 ih (step.navPerShare_of_market hPnl)
#print axioms VaultLpPortfolioDelta.navPerShare_of_capitalFlow
#print axioms VaultLpPortfolioDelta.navPerShare_of_market
#print axioms VaultLpPortfolioDelta.navPerShare_derived
#print axioms VaultLpPortfolioTrace.capitalFlow_navPerShare_nonDecreasing
#print axioms VaultLpNonNegPnlTrace.navPerShare_nonDecreasing
end Percolator.Verify.TypedVaultLpDelta
open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedVaultLpDelta."
