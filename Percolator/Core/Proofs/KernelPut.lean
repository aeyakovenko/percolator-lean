import LeanSVM.Verify.ExampleHistory
import LeanSVM.Verify.OfferCall

/-!
# Writing the words of a part in a way the kernel can run

`OfferCall.put` builds the data with `Array.ofFn`, which costs the kernel the square of the length for each word.
`applyFast` costs one pass for each word. For concrete examples only.
-/
set_option autoImplicit false

namespace Percolator.Core.Proofs.KernelPut
open LeanSVM LeanSVM.Verify.OfferCall LeanSVM.Verify.OfferCall.OfferCall LeanSVM.Verify.ExampleHistory

def putFast (d : ByteArray) (at_ : Nat) (ws : LeanSVM.Writes) : ByteArray :=
  applyFast d (ws.words.map fun p => (p.1 + UInt64.ofNat at_, p.2))

theorem put_fast (d : ByteArray) (at_ : Nat) (ws : LeanSVM.Writes) : put d at_ ws = putFast d at_ ws :=
  apply_fast _ _

end Percolator.Core.Proofs.KernelPut
