import Percolator.Vault.Records
import Percolator.Vault.Impl.Layout

/-!
# Percolator.Vault.Proofs.Records

The records of `Percolator.Vault.Records` are at the bytes of `PvOff` and `PvRecOff`, and have their sizes.
-/
set_option autoImplicit false

namespace Percolator.Vault.Rec

open Percolator Percolator.PercolatorVault

theorem vault_bytes :
    Vault.magicOff = PvOff.magic ∧
    Vault.pdaBumpOff = PvOff.pdaBump ∧
    Vault.allowedCountOff = PvOff.allowedCount ∧
    Vault.percProgOff = PvOff.percProg ∧
    Vault.dexOff = PvOff.dex ∧
    Vault.vaultPortfolioOff = PvOff.vaultPortfolio ∧
    Vault.vaultFeeTokOff = PvOff.vaultFeeTok ∧
    Vault.lockupSlotsOff = PvOff.lockupSlots ∧
    Vault.depositCapOff = PvOff.depositCap ∧
    Vault.totalSharesOff = PvOff.totalShares ∧
    Vault.minDepositOff = PvOff.minDeposit ∧
    Vault.allowedMatcherProgOff = PvOff.allowedMatcherProg ∧
    Vault.withdrawDelaySlotsOff = PvOff.withdrawDelaySlots ∧
    Vault.totalDepositedOff = PvOff.totalDeposited ∧
    Vault.totalTakeoverFeesOff = PvOff.totalTakeoverFees ∧
    Vault.totalTakeoverCountOff = PvOff.totalTakeoverCount ∧
    Vault.totalPendingSharesOff = PvOff.totalPendingShares ∧
    Vault.ammExitEpochOff = PvOff.ammExitEpoch ∧
    Vault.armedPendingSharesOff = PvOff.armedPendingShares ∧
    Vault.market0Off = PvOff.allowedMarkets + 0 ∧
    Vault.market1Off = PvOff.allowedMarkets + 8 ∧
    Vault.market2Off = PvOff.allowedMarkets + 16 ∧
    Vault.market3Off = PvOff.allowedMarkets + 24 ∧
    Vault.market4Off = PvOff.allowedMarkets + 32 ∧
    Vault.market5Off = PvOff.allowedMarkets + 40 ∧
    Vault.market6Off = PvOff.allowedMarkets + 48 ∧
    Vault.market7Off = PvOff.allowedMarkets + 56 ∧
    Vault.oracleProgOff = PvOff.oracleProg ∧
    Vault.size = PvOff.fullSize := by decide

theorem receipt_bytes :
    Receipt.magicOff = PvRecOff.magic ∧
    Receipt.vaultOff = PvRecOff.vault ∧
    Receipt.ownerOff = PvRecOff.owner ∧
    Receipt.sharesOff = PvRecOff.shares ∧
    Receipt.lastDepositSlotOff = PvRecOff.lastDepositSlot ∧
    Receipt.pendingWithdrawSharesOff = PvRecOff.pendingWithdrawShares ∧
    Receipt.withdrawUnlockSlotOff = PvRecOff.withdrawUnlockSlot ∧
    Receipt.startSlotOff = PvRecOff.startSlot ∧
    Receipt.withdrawRequestSlotOff = PvRecOff.withdrawRequestSlot ∧
    Receipt.exitCapPayoutOff = PvRecOff.exitCapPayout ∧
    Receipt.minSharesOff = PvRecOff.minShares ∧
    Receipt.cumShareSlotsOff = PvRecOff.cumShareSlots ∧
    Receipt.lastAccrualSlotOff = PvRecOff.lastAccrualSlot ∧
    Receipt.size = PvRecOff.size := by decide

end Percolator.Vault.Rec
