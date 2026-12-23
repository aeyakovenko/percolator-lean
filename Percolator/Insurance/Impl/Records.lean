import LeanSVM.Verify.TypedRecordForm
import Percolator.Insurance.Impl.Layout

/-!
# Percolator.Insurance.Impl.Records

The insurance receipt and pool as records (`lean-svm#213`), at the offsets of `InsRecOff` and `InsPoolOff` (proved in
`Percolator.Insurance.Proofs.Records`). Bytes 4 to 7 of a receipt are unused. `reserved` names bytes 6 and 7 of a
pool: they are stored together with `bump` and `poolKind`.
-/
set_option autoImplicit false

namespace Percolator.InsuranceModule.Rec

open LeanSVM

/-- One depositor's record. -/
svm_struct Receipt marker "INSR" error Percolator.PErr.invalidMagic where
  | shares                : u64
  | pool                  : pubkey
  | owner                 : pubkey
  | lastDepositSlot       : u64
  | pendingWithdrawShares : u64
  | withdrawUnlockSlot    : u64
  | startSlot             : u64
  | withdrawRequestSlot   : u64
  | exitCapPayout         : u64
  | minShares             : u64

/-- One insurance or buffer pool. -/
svm_struct Pool marker "INSP" error Percolator.PErr.invalidMagic where
  | bump               : u8     @ 4
  | poolKind           : u8     @ 5
  | reserved           : u16    @ 6
  | cooldownSlots      : u64    @ 8
  | totalShares        : u64    @ 16
  | percolatorProg     : pubkey @ 24
  | dex                : pubkey @ 56
  | market             : pubkey @ 88
  | quoteMint          : pubkey @ 120
  | withdrawDelaySlots : u64    @ 152
  | marketId           : u64    @ 160

end Percolator.InsuranceModule.Rec
