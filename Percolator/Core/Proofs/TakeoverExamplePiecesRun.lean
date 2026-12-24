import Percolator.Core.Proofs.TakeoverExamplePiecesChain

/-! The two calculations of this example, evaluated by the kernel. -/

set_option autoImplicit false

namespace Percolator.Core.Proofs.TakeoverExample.Pieces
open LeanSVM LeanSVM.Verify Percolator Percolator.Core Percolator.Core.Audit Percolator.Core.Audit.Positions
open Percolator.Core.Audit.TakeoverText
open LeanSVM.Verify.OfferCall Percolator.Core.Proofs.KernelPut Percolator.Core.Proofs.KernelRecords


def good (o : List (Pubkey × ByteArray)) : Bool :=
  decide (heldBy chain o ∧ AgaveTxBounds (patched chain o) (metas passed) signers (data asked passed)) &&
  (written (patched chain o) asked passed).any fun p => decide (heldBy (patched chain o) p)

theorem checked : (written chain asked passed).any good = true := by
  decide +kernel

end Percolator.Core.Proofs.TakeoverExample.Pieces
