import LeanSVM.Verify.PromiseHistory
import Percolator.Incentives.Impl.Dispatch
import Percolator.Incentives.Audit.Vocabulary

/-!
# Percolator.Incentives.Audit.History

Not yet part of the deployed program: the Incentives module still runs the old handlers.

Sentences over whole histories of the program.
-/
set_option autoImplicit false

namespace Percolator.Incentives

open LeanSVM LeanSVM.Verify

/-- Every target, checkpoint, pool and marker is at the one address of its own fields. -/
def RecordsAtTheirAddress : Prop := ∀ (dep : Deployment) (c : Chain), Reached entry dep c → ∀ k : Pubkey,
  let a := c.acctOrEmpty k
  (IsRecord a dep.progId IncentiveTarget.size TARGET →
    let r := IncentiveTarget.readBytes a.data
    AtCanonical (u32ToLeBytes seedTarget ++ pubkeyToBytes r.cfg ++ pubkeyToBytes r.targetKey) dep.progId k) ∧
  (IsRecord a dep.progId ReceiptCheckpoint.size CHECKPOINT →
    let r := ReceiptCheckpoint.readBytes a.data
    AtCanonical (u32ToLeBytes seedCheckpoint ++ pubkeyToBytes r.cfg ++ pubkeyToBytes r.receiptKey) dep.progId k) ∧
  (IsRecord a dep.progId EpochPool.size POOL →
    let r := EpochPool.readBytes a.data
    AtCanonical (u32ToLeBytes seedPool ++ pubkeyToBytes r.target ++ u64ToLeBytes r.epoch) dep.progId k) ∧
  (IsRecord a dep.progId AppliedProposal.size MARKER →
    let r := AppliedProposal.readBytes a.data
    AtCanonical (u32ToLeBytes seedMarker ++ pubkeyToBytes r.cfg ++ pubkeyToBytes r.proposalKey) dep.progId k)

end Percolator.Incentives
