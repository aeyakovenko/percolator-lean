import Percolator.Matchers.Proofs.PropAmmHistory
/-! A PropAMM context keeps its owner and its list of markets for ever, from the sentences of the PropAMM page.

Old theorems of ProgramInstancesMatchers. A name without a file is in this one.
- prop_binding_trace: binding
- prop_cpi_binding_trace: binding (`EntryStep` also has the calls by other programs)
-/
set_option autoImplicit false
open LeanSVM LeanSVM.Verify Percolator Percolator.PropAmm Percolator.PropAmm.Audit
namespace DerivePropAmmOwner

/-- From a successful `InitPropAmm` on, over any history: the account exists, it is the program's, it is a context, and
its owner, its count and its list are the ones of that call. -/
theorem binding (d : Init) (ok : d.ok) {dep : Deployment} (this : dep.entrypoint = entry) (at_ : dep.progId = d.pid)
    {cN : Chain} {history : List TxEntry} (path : HistoryPath (EntryStep dep) d.after history cN) :
    ∃ a, cN.accts d.context.key = some a ∧ a.owner = d.pid ∧ byteArrayReadU32 a.data 0 = Context.marker ∧
      (view a.data).owner = d.owner.key ∧ (view a.data).allowedCount = d.count ∧
      ∀ i < 8, byteArrayReadU64 a.data (208 + 8 * i) = d.market i := by
  obtain ⟨⟨marker, all, -⟩, ⟨live, same, size⟩, -, -⟩ := Proofs.initEffect d ok
  have fresh := ((Proofs.initExactlyWhenAllowed.2 d).mp ok).2.2.2.2.2.1
  have start : IsContext (d.after.acctOrEmpty d.context.key) dep.progId := by
    show IsContext d.context.new _
    refine ⟨?_, ?_, size.trans fresh.2.2.1, marker⟩
    · rw [same]
      exact live
    · rw [same, at_]
      exact fresh.2.1
  obtain ⟨⟨-, own, long, mark⟩, owner, count, list⟩ := Proofs.ownerStays dep d.after cN history this path _ start
  have there : ∃ a, cN.accts d.context.key = some a := by
    cases get : cN.accts d.context.key with
    | some a => exact ⟨a, rfl⟩
    | none =>
      rw [Chain.acctOrEmpty, get] at long
      exact absurd (show 0 = 272 from long) (by decide)
  obtain ⟨a, get⟩ := there
  have is : cN.acctOrEmpty d.context.key = a := by rw [Chain.acctOrEmpty, get]
  rw [is] at own mark owner count list
  refine ⟨a, get, own.trans at_, mark, ?_, ?_, fun i hi => ?_⟩
  · rw [owner]
    exact congrArg Context.owner all
  · rw [count]
    exact congrArg Context.allowedCount all
  · rw [list i hi]
    have (j : Nat) (hj : j < 8) : byteArrayReadU64 d.context.new.data (208 + 8 * j) = d.market j := by
      match j, hj with
      | 0, _ => exact congrArg Context.market0 all
      | 1, _ => exact congrArg Context.market1 all
      | 2, _ => exact congrArg Context.market2 all
      | 3, _ => exact congrArg Context.market3 all
      | 4, _ => exact congrArg Context.market4 all
      | 5, _ => exact congrArg Context.market5 all
      | 6, _ => exact congrArg Context.market6 all
      | 7, _ => exact congrArg Context.market7 all
    exact this i hi
end DerivePropAmmOwner
#print axioms DerivePropAmmOwner.binding
