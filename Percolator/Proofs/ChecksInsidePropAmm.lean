import Percolator.Audit.ChecksInside
import Percolator.Matchers.Proofs.PropAmmSetup
import Percolator.Matchers.Proofs.PropAmmUpdate
import Percolator.Matchers.Proofs.PropAmmQuote
import Percolator.Matchers.Proofs.PropAmmQuoteLoop
import Percolator.Matchers.Proofs.PropAmmNote

set_option autoImplicit false

namespace Percolator
open LeanSVM LeanSVM.Verify Percolator.PropAmm Percolator.PropAmm.Proofs Percolator.PropAmm.Steps

theorem propAmmChecksInside : PropAmmChecksInside := by
  have table : PropAmm.entry = CheckedDispatch.dispatchRows PropAmm.rows PErr.invalidInstruction := rfl
  unfold PropAmmChecksInside
  rw [table]
  refine .table _ _ fun r member => ?_
  simp only [PropAmm.rows, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl
  · rw [initEntry_eq]
    exact .exactly _ _ (.handler _ _ fun _ => init_bounded)
  · rw [updateEntry_eq]
    exact .exactly _ _ (.handler _ _ fun _ => update_bounded)
  · rw [quoteEntry_eq]
    exact .exactly _ _ (.timed _ _ fun now => quote_bounded ⟨now.slot, now.unixTime⟩)
  · rw [noteEntry_eq]
    exact .exactly _ _ (.timed _ _ fun now => note_bounded ⟨now.slot, now.unixTime⟩)

end Percolator
