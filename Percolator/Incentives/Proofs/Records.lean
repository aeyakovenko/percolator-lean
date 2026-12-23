import LeanSVM.Verify.TypedRecord
import Percolator.Incentives.Records

/-! # Percolator.Incentives.Proofs.Records: reads and writes of the Incentives records.

Not yet part of the deployed program: the Incentives module still runs the old handlers.
-/
set_option autoImplicit false

namespace Percolator.Incentives

open LeanSVM LeanSVM.Verify

svm_record_theorems IncentiveConfig
svm_record_theorems EpochPool
svm_record_theorems ReceiptCheckpoint
svm_record_theorems IncentiveTarget
svm_record_theorems GovProposal
svm_record_theorems AppliedProposal

end Percolator.Incentives
