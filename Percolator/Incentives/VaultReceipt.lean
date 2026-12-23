import LeanSVM.Verify.TypedRecordForm
import Percolator.Layout

/-!
# Percolator.Incentives.VaultReceipt

The receipt that a target of kind 0 counts: the shares of one depositor in a vault. The program that writes it is not
in this repository at present (percolator-lean#409), so the layout stands here. Bytes 4 to 7 are not read.
-/
set_option autoImplicit false

namespace Percolator.Incentives

open LeanSVM

svm_struct VaultReceipt marker "PVLR" error Percolator.PErr.invalidMagic where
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

end Percolator.Incentives
