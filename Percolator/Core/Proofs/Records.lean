import LeanSVM.Verify.TypedRecord
import Percolator.Records

/-!
# Percolator.Core.Proofs.Records

The statements about Core's records (`svm_record_theorems`: a read is a field of `readBytes`, a `set` list changes
the named fields only, ...).
-/
set_option autoImplicit false

namespace Percolator.Rec

open LeanSVM LeanSVM.Verify

svm_record_theorems Dex
svm_record_theorems Market
svm_record_theorems Portfolio
svm_record_theorems Leg

end Percolator.Rec
