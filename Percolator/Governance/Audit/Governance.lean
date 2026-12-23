import Percolator.Governance.Audit.Close
import Percolator.Governance.Audit.Decide
import Percolator.Governance.Audit.History
import Percolator.Governance.Audit.Lock
import Percolator.Governance.Audit.OpenRealm
import Percolator.Governance.Audit.Propose
import Percolator.Governance.Audit.Vote

/-!
# All promises of the Governance program

One file for each part. The sentences about single operations say who can call it, that every such call succeeds, and
what it changes. `History.lean` says what holds over any sequence of transactions. Each `NV` says that the calls that
the sentences speak of exist.
-/
namespace Percolator.Governance.Audit

@[irreducible] def AllPromises : Prop :=
  OpenRealmPromises ∧ OpenRealmPromisesNV ∧
  LockPromises ∧ LockPromisesNV ∧
  ProposePromises ∧ ProposePromisesNV ∧
  VotePromises ∧ VotePromisesNV ∧
  DecidePromises ∧ DecidePromisesNV ∧
  ClosePromises ∧ ClosePromisesNV ∧
  HistoryPromises ∧ HistoryPromisesNV

end Percolator.Governance.Audit
