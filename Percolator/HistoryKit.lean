import LeanSVM.Verify.PromiseHistory
import LeanSVM.Verify.RecordAddress
import LeanSVM.Verify.HandlerContract
import LeanSVM.Verify.CallLamports

/-!
Tools for a concrete history: each call of the program is run by the kernel on the chain that the step before left,
and the accounts that it wrote are written down. For the examples that show that a sentence's premises can hold.
-/
set_option autoImplicit false

namespace Percolator.HistoryKit
open LeanSVM LeanSVM.Verify LeanSVM.Verify.HandlerContract

deriving instance DecidableEq for ChainAcct

/-- `c` with the accounts `new`. -/
def update (c : Chain) (new : List ChainAcct) : Chain :=
  { c with
    accts := fun k => (new.find? fun a => a.key == k).or (c.accts k)
    keysConsistent := fun k a h => by
      cases found : new.find? fun a => a.key == k with
      | none =>
        rw [found] at h
        exact c.keysConsistent k a h
      | some b =>
        rw [found] at h
        obtain rfl := Option.some.inj h
        simpa using List.find?_some found }

variable {entry : Ptr → SolanaM Unit} {pid : Pubkey}

/-- A call, with the runtime's own handler for the calls that it makes. -/
def call (entry : Ptr → SolanaM Unit) (pid : Pubkey) (op : UInt8) (n : Nat) (c : Chain) (ms : List TxAccMeta)
    (sg : List Pubkey) (ix : ByteArray) (enough : n ≤ ms.length) (fits : AgaveTxBounds c ms sg ix)
    (opcode : 0 < ix.size ∧ byteArrayRead ix 0 = op) : Attempt entry op n :=
  { c, pid, sg, ix, metas := ms, cpi := defaultCpiHandler, linked := [], returns := fun _ _ => none,
    enough, fits, opcode, policy := defaultCpiHandler_satisfies_cpiPolicyNested _, unlinked := unlinked_nil }

/-- The call succeeds and leaves exactly `update c new`. -/
def leaves (entry : Ptr → SolanaM Unit) (pid : Pubkey) (c : Chain) (ms : List TxAccMeta) (sg : List Pubkey)
    (ix : ByteArray) (new : List ChainAcct) : Bool :=
  match entry ACC_MEM_LO (serializeTx c ms sg ix pid) with
  | .ok _ post => new.all (fun a => metaIsWritable ms a.key) && ms.all fun m => !metaIsWritable ms m.key ||
      decide ((commitIx c ms sg post).accts m.key = (update c new).accts m.key)
  | .err _ _ => false

/-- The program refuses the call. -/
def refuses (entry : Ptr → SolanaM Unit) (pid : Pubkey) (c : Chain) (ms : List TxAccMeta) (sg : List Pubkey)
    (ix : ByteArray) : Bool :=
  !Contract.succeeded (entry ACC_MEM_LO (serializeTx c ms sg ix pid))

variable {op : UInt8} {n : Nat} {c : Chain} {ms : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray}
  {enough : n ≤ ms.length} {fits : AgaveTxBounds c ms sg ix} {opcode : 0 < ix.size ∧ byteArrayRead ix 0 = op}

theorem call_start : (call entry pid op n c ms sg ix enough fits opcode).start = serializeTx c ms sg ix pid :=
  serializeTxWithCpi_default ..

theorem call_refused (bad : refuses entry pid c ms sg ix = true) :
    ¬ (call entry pid op n c ms sg ix enough fits opcode).ok := by
  intro ⟨post, run⟩
  rw [call_start] at run
  unfold refuses at bad
  rw [run] at bad
  exact Bool.noConfusion bad

theorem call_leaves {new : List ChainAcct} (good : leaves entry pid c ms sg ix new = true) :
    (call entry pid op n c ms sg ix enough fits opcode).ok ∧
      (call entry pid op n c ms sg ix enough fits opcode).committed = update c new := by
  unfold leaves at good
  cases run : entry ACC_MEM_LO (serializeTx c ms sg ix pid) with
  | err _ _ =>
    rw [run] at good
    exact Bool.noConfusion good
  | ok _ post =>
    rw [run] at good
    have run' : entry ACC_MEM_LO (call entry pid op n c ms sg ix enough fits opcode).start = .ok () post := by
      rw [call_start, run]
    refine ⟨⟨post, run'⟩, ?_⟩
    have committed : (call entry pid op n c ms sg ix enough fits opcode).committed = commitIx c ms sg post := by
      unfold Attempt.committed
      rw [run']
      rfl
    rw [committed]
    simp only [Bool.and_eq_true, List.all_eq_true, Bool.or_eq_true, Bool.not_eq_true', decide_eq_true_eq] at good
    obtain ⟨written, same⟩ := good
    have accts : (commitIx c ms sg post).accts = (update c new).accts := by
      funext k
      by_cases writable : metaIsWritable ms k = true
      · obtain ⟨m, listed, is⟩ := List.any_eq_true.mp writable
        obtain rfl : m.key = k := by simpa using (Bool.and_eq_true_iff.mp is).1
        exact (same m listed).resolve_left (by simp [writable])
      · rw [Handler.commitIx_untouched post k (by simpa using writable)]
        have none_ : new.find? (fun a => a.key == k) = none := List.find?_eq_none.mpr fun a listed is => by
          obtain rfl : a.key = k := by simpa using is
          exact writable (written a listed)
        simp only [update, none_, Option.none_or]
    simp only [commitIx, update] at accts ⊢
    congr 1

/-- Another program changes one of its accounts, or gives a zeroed one away. -/
theorem other {dep : Deployment} {c : Chain} {p : Pubkey} {a old : ChainAcct} (notOurs : p ≠ dep.progId)
    (notToken : p ≠ splTokenProgId) (found : c.accts a.key = some old) (owns : old.owner = p)
    (zeroed : a.owner ≠ p → ∀ i, byteArrayRead a.data i = 0) :
    EntryStep dep c (.other p) (update c [a]) := by
  have same : ∀ k, k ≠ a.key → (update c [a]).accts k = c.accts k := fun k h => by
    simp only [update, List.find?_cons, beq_false_of_ne (Ne.symm h), List.find?_nil, Option.none_or]
  have this_ : (update c [a]).accts a.key = some a := by
    simp only [update, List.find?_cons, beq_self_eq_true, Option.some_or]
  refine .other notOurs ⟨Nat.le_refl _, fun k b here foreign => ?_, fun target k b new before there owned i _ => ?_,
    fun token => absurd token notToken⟩ rfl
  · by_cases h : k = a.key
    · subst h
      obtain rfl := Option.some.inj (found.symm.trans here)
      exact absurd owns foreign
    · exact ⟨b.lamports, Nat.le_refl _, (same k h).trans here⟩
  · by_cases h : k = a.key
    · subst h
      obtain rfl := Option.some.inj (this_.symm.trans there)
      exact zeroed (fun e => new (owned.symm.trans e)) i
    · rw [same k h] at there
      rcases before with none_ | ⟨x, was, different⟩
      · exact nomatch none_.symm.trans there
      · obtain rfl := Option.some.inj (was.symm.trans there)
        exact absurd owned different

/-- A successful call, with signers that Solana would accept, is a step of a history. -/
theorem stepped {dep : Deployment} (d : Attempt entry op n) (ours : d.pid = dep.progId) (ok : d.ok)
    (runs : dep.entrypoint = entry) (signed : ExtendedSignerOk dep.isOffCurve dep.userSigns dep.pdaSigns d.sg) :
    Stepped dep d := by
  obtain ⟨post, run⟩ := ok
  have committed : d.committed = commitIx d.c d.metas d.sg post := by
    unfold Attempt.committed
    rw [run]
  have calls : d.calls = post.cpiCalls := by
    unfold Attempt.calls
    rw [run]
  refine ⟨ours, ?_⟩
  rw [committed, calls]
  refine .ours (cpi := d.cpi) (linked := d.linked) (returns := d.returns) (ours ▸ d.policy) signed d.fits d.unlinked
    ?_ rfl
  have start : d.start = { serializeTxWithCpi d.c d.metas d.sg d.ix d.pid d.cpi with
      linkedCalleeProgs := d.linked, cpiReturnDataHandler := d.returns } := rfl
  rw [runs, ← ours, ← run, start]

end Percolator.HistoryKit
