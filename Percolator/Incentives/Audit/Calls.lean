import Percolator.Incentives.Audit.AddFirst
import Percolator.Incentives.Audit.AddTarget
import Percolator.Incentives.Audit.ApplyRate
import Percolator.Incentives.Audit.ApplyWeight
import Percolator.Incentives.Audit.Claim
import Percolator.Incentives.Audit.CloseApplied
import Percolator.Incentives.Audit.CloseCheckpoint
import Percolator.Incentives.Audit.Init
import Percolator.Incentives.Audit.OpenCheckpoint
import Percolator.Incentives.Audit.OpenPool
import Percolator.Incentives.Audit.Submit
import Percolator.Incentives.Audit.Veto

/-!
# Percolator.Incentives.Audit.Calls

Which instructions there are, and which other programs they call.
-/
set_option autoImplicit false

namespace Percolator.Incentives

open LeanSVM LeanSVM.Verify

/-- The instruction `d` is the entry of a history that led from `c` to `c'`. -/
def Ran {op : UInt8} {n : Nat} (d : Attempt entry op n) (dep : Deployment) (c : Chain)
    (entry : TxEntry) (c' : Chain) : Prop :=
  d.ok ∧ d.pid = dep.progId ∧ d.c = c ∧ d.committed = c' ∧ entry = .ours d.metas d.sg d.ix d.calls

/-- Every call of the program in a history that succeeds is one of the fourteen instructions, with all the accounts
that it takes. So the sentences about them say everything that the program can do. No data, another first byte
or too few accounts are refused. -/
def EveryCallIsDescribed : Prop := ∀ (dep : Deployment) (c c' : Chain) (ms : List TxAccMeta) (signers : List Pubkey)
  (data : ByteArray) (calls : List CpiCall), dep.entrypoint = entry →
  EntryStep dep c (.ours ms signers data calls) c' →
  let entry : TxEntry := .ours ms signers data calls
  (∃ d : Init, Ran d dep c entry c') ∨ (∃ d : OpenPool, Ran d dep c entry c') ∨ (∃ d : Submit, Ran d dep c entry c') ∨
  (∃ d : Claim, Ran d dep c entry c') ∨ (∃ d : ApplyRate, Ran d dep c entry c') ∨
  (∃ d : AddFirst, Ran d dep c entry c') ∨ (∃ d : CloseCheckpoint, Ran d dep c entry c') ∨
  (∃ d : CloseApplied, Ran d dep c entry c') ∨ (∃ d : VetoRate, Ran d dep c entry c') ∨
  (∃ d : AddTarget, Ran d dep c entry c') ∨ (∃ d : VetoWeight, Ran d dep c entry c') ∨
  (∃ d : VetoAdd, Ran d dep c entry c') ∨ (∃ d : ApplyWeight, Ran d dep c entry c') ∨
  (∃ d : OpenCheckpoint, Ran d dep c entry c')

/-- Of the fourteen instructions only the claim calls the token program: it makes one call, a mint of the payout
(`Claim.Effect`), which stays within the pool's cap (`Claim.Allowed`). Of the others, six create a record and call only
the System program, and seven call nobody. -/
def OnlyClaimCallsToken : Prop :=
  (∀ d : OpenPool, d.ok → ∀ call ∈ d.calls, call.programIs systemProgId) ∧
  (∀ d : ApplyRate, d.ok → ∀ call ∈ d.calls, call.programIs systemProgId) ∧
  (∀ d : AddFirst, d.ok → ∀ call ∈ d.calls, call.programIs systemProgId) ∧
  (∀ d : AddTarget, d.ok → ∀ call ∈ d.calls, call.programIs systemProgId) ∧
  (∀ d : ApplyWeight, d.ok → ∀ call ∈ d.calls, call.programIs systemProgId) ∧
  (∀ d : OpenCheckpoint, d.ok → ∀ call ∈ d.calls, call.programIs systemProgId) ∧
  (∀ d : Init, d.ok → d.calls = []) ∧ (∀ d : Submit, d.ok → d.calls = []) ∧
  (∀ d : CloseCheckpoint, d.ok → d.calls = []) ∧ (∀ d : CloseApplied, d.ok → d.calls = []) ∧
  (∀ d : VetoRate, d.ok → d.calls = []) ∧ (∀ d : VetoWeight, d.ok → d.calls = []) ∧
  (∀ d : VetoAdd, d.ok → d.calls = [])

end Percolator.Incentives
