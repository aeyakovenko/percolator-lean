import LeanSVM.Verify.TypedRecordForm

/-!
# Percolator.Vault.Records

The vault's two records, at the bytes of `PvOff` and `PvRecOff` (proved in `Percolator.Vault.Proofs.Records`).
-/
set_option autoImplicit false

namespace Percolator.Vault.Rec

open LeanSVM

svm_struct Vault unmarked where
  | magic              : u32    @ 0
  | pdaBump            : u8     @ 4
  | allowedCount       : u8     @ 5
  | reserved           : u16    @ 6
  | percProg           : pubkey @ 8
  | dex                : pubkey @ 40
  | vaultPortfolio     : pubkey @ 72
  | vaultFeeTok        : pubkey @ 104
  | lockupSlots        : u64    @ 136
  | depositCap         : u64    @ 144
  | totalShares        : u64    @ 152
  | minDeposit         : u64    @ 160
  | allowedMatcherProg : pubkey @ 168
  | withdrawDelaySlots : u64    @ 264
  | totalDeposited     : u64    @ 272
  | totalTakeoverFees  : u64    @ 280
  | totalTakeoverCount : u64    @ 288
  | totalPendingShares : u64    @ 296
  | ammExitEpoch       : u64    @ 304

svm_struct Receipt unmarked where
  | magic                 : u32    @ 0
  | reserved              : u32    @ 4
  | vault                 : pubkey @ 8
  | owner                 : pubkey @ 40
  | shares                : u64    @ 72
  | lastDepositSlot       : u64    @ 80
  | pendingWithdrawShares : u64    @ 88
  | withdrawUnlockSlot    : u64    @ 96
  | startSlot             : u64    @ 104
  | withdrawRequestSlot   : u64    @ 112
  | exitCapPayout         : u64    @ 120
  | minShares             : u64    @ 128
  | cumShareSlots         : u64    @ 136
  | lastAccrualSlot       : u64    @ 144

end Percolator.Vault.Rec
