import LeanSVM.Verify.TypedRecord
import Percolator.LimitBook.Records

/-!
# Read and write lemmas of the records of a book (`percolator-lean#277`)
-/
set_option autoImplicit false

namespace Percolator.LimitBook

svm_record_theorems Head
svm_record_theorems Order
svm_record_theorems Quote

end Percolator.LimitBook
