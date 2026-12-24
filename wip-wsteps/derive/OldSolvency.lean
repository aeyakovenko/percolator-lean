import Percolator.Core.Proofs.Booked
import Percolator.Core.Proofs.PotPayout

/-!
# `Audit/ExitStepSolvency.withdrawInsurance_solventVC` and `_solvent_targetStep`

The old sum was of five totals stored in the DEX, which are gone (accepted). For what the accounts record:
`PotPayout.TheMoneyIsThere` gives that a vault which covered it still does, for a payout from insurance or buffer.
-/
set_option autoImplicit false

namespace WstepsOldSolvency

open LeanSVM LeanSVM.Verify Percolator Percolator.Core Percolator.Core.Audit

theorem payout_keeps_covers {pot : PotPayout.Pot} (d : PotPayout.Call pot) (ok : d.ok)
    (funded : FundedTransfer d.vault.old d.dest.old d.amount)
    (covers : VaultCovers d.c d.pid d.dex.key d.vault.key) :
    VaultCovers d.after d.pid d.dex.key d.vault.key :=
  Percolator.Core.Proofs.Booked.balanced_keeps (List.pairwise_singleton _ _)
    (PotPayout.theMoneyIsThere pot d ok funded).1 covers

#print axioms payout_keeps_covers

end WstepsOldSolvency
