import LeanSVM.Verify.TypedRecord
import Percolator.LimitBook.Impl.Records

/-!
# Read and write lemmas of the records of a book
-/
set_option autoImplicit false

namespace Percolator.LimitBook

svm_record_theorems Head
svm_record_theorems Order
svm_record_theorems Quote

end Percolator.LimitBook
