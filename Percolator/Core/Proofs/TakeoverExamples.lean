import Percolator.Core.Proofs.TakeoverExampleCredit
import Percolator.Core.Proofs.TakeoverExamplePieces
import Percolator.Core.Proofs.TakeoverExampleFloor
import Percolator.Core.Proofs.TakeoverExampleFull

/-! # Takeover: the sentences are about something (`PromisesNV` of the page) -/
set_option autoImplicit false

namespace Percolator.Core.Proofs.TakeoverExamples
open Percolator Percolator.Core.Audit.TakeoverText Percolator.Core.Proofs.TakeoverExample

theorem promisesNV : PromisesNV := by
  obtain ⟨piece, two⟩ := Pieces.examples
  obtain ⟨r, happened, all, left, full, short⟩ := Credit.example_
  obtain ⟨whole, floor, second⟩ := Floor.examples
  exact ⟨piece, ⟨r, happened, all, left, full⟩, whole, floor, ⟨r, happened, short⟩, second, two, Full.refused⟩

end Percolator.Core.Proofs.TakeoverExamples

#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Core.Proofs.TakeoverExamples."
