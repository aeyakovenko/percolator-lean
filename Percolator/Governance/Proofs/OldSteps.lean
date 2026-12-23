import LeanSVM.Verify.HandlerMeets
import Percolator.Governance.Proofs.Lock
import Percolator.Governance.Audit.Governance

/-!
# From the older one-instruction model to `Did`

The promises about all opcodes in `Governance/Audit/Governance.lean` speak of `govOk` and `runGov`. A handler that is
declared on `Handler` has its promise about `Did`. This file carries one over to the other: to `Did` for
Ops 1 and 2, to an `Attempt` for Ops 0 and 3.
-/
set_option autoImplicit false

namespace Percolator.Governance.Proofs
open LeanSVM LeanSVM.Verify LeanSVM.Verify.HandlerContract Percolator.GovernanceModule Percolator.Governance.Audit

/-- What the end of a transaction leaves of one account. -/
def reaped (o : Option ChainAcct) : Option ChainAcct :=
  match o with
  | some a => if a.lamports == 0 then none else some a
  | none => none

private theorem commit_both (metas : List TxAccMeta) (specs : List SerializedAccSpec) (post : SvmState)
    (k : Pubkey) (before : Option ChainAcct) :
    ∀ (idx : Nat) (ms : List TxAccMeta) (ss : List SerializedAccSpec) (ix tx : Pubkey → Option ChainAcct),
      (tx k = reaped (ix k) ∨ (tx k = before ∧ ix k = before)) →
      let ix' := commitIxAcctsGo metas specs post idx ms ss ix k
      let tx' := commitAcctsGo metas specs post idx ms ss tx k
      tx' = reaped ix' ∨ (tx' = before ∧ ix' = before) := by
  intro idx ms
  induction ms generalizing idx with
  | nil => exact fun _ _ _ rel => rel
  | cons m rest ih =>
    intro ss ix tx rel
    cases ss with
    | nil => exact rel
    | cons spec specs' =>
      unfold commitIxAcctsGo commitAcctsGo
      refine ih (idx + 1) specs' _ _ ?_
      by_cases used : (metaIsWritable metas m.key && !spec.isDup) = true
      · simp only [used, ↓reduceIte]
        by_cases here : (k == m.key) = true
        · simp only [here, ↓reduceIte]
          exact Or.inl rfl
        · simp only [here, Bool.false_eq_true, ↓reduceIte]
          exact rel
      · simp only [used, Bool.false_eq_true, ↓reduceIte]
        exact rel

/-- The chain after the instruction, `c'`, and after the older one-instruction transaction, `d`. -/
def Ends (c c' d : Chain) : Prop :=
  ∀ k, d.accts k = reaped (c'.accts k) ∨ (d.accts k = c.accts k ∧ c'.accts k = c.accts k)

theorem step_of_old {c : Chain} {pid : Pubkey} {ms : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray}
    (bounds : AgaveTxBounds c ms sg ix) (ok : govOk c pid ms sg ix = true) :
    ∃ calls c', EntryStep (governance pid (fun _ => False) fun _ => False) c (.ours ms sg ix calls) c' ∧
      Ends c c' (runGov c pid ms sg ix) := by
  cases run : dispatch ACC_MEM_LO (serializeTx c ms sg ix pid) with
  | err _ _ =>
    rw [govOk, run] at ok
    exact Bool.noConfusion ok
  | ok u post =>
    cases u
    refine ⟨post.cpiCalls, commitIx c ms sg post, ?_, ?_⟩
    · refine EntryStep.ours (linked := []) (returns := fun _ _ => none) (cpi := defaultCpiHandler) ?_
        (fun _ _ => Or.inl ⟨trivial, id⟩) bounds unlinked_nil ?_ rfl
      · exact defaultCpiHandler_satisfies_cpiPolicyNested _
      · rw [serializeTxWithCpi_default]
        exact run
    · intro k
      rw [show runGov c pid ms sg ix = commitTx c ms sg post by
        unfold runGov executeChainTxn
        dsimp only
        rw [run]]
      exact commit_both ms _ post k (c.accts k) 0 ms _ c.accts c.accts (Or.inr ⟨rfl, rfl⟩)

theorem did_of_old {c : Chain} {pid : Pubkey} {ms : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray} {op : UInt8}
    {accounts : List Pubkey} (bounds : AgaveTxBounds c ms sg ix) (ok : govOk c pid ms sg ix = true)
    (long : 0 < ix.size) (tag : byteArrayRead ix 0 = op) (names : (ms.take accounts.length).map (·.key) = accounts) :
    ∃ c', Did pid op accounts sg ix c c' ∧ Ends c c' (runGov c pid ms sg ix) := by
  obtain ⟨calls, c', step, ends⟩ := step_of_old bounds ok
  exact ⟨c', ⟨⟨_, _, ms, calls, step, names⟩, long, tag⟩, ends⟩

/-- A successful call of the older model, as an attempt. -/
theorem attempt_of_old {c : Chain} {pid : Pubkey} {ms : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray} {op : UInt8}
    (bounds : AgaveTxBounds c ms sg ix) (long : 0 < ix.size) (tag : byteArrayRead ix 0 = op)
    (ok : govOk c pid ms sg ix = true) :
    ∃ a : Attempt dispatch op 0, a.c = c ∧ a.pid = pid ∧ a.metas = ms ∧ a.sg = sg ∧ a.ix = ix ∧ a.ok ∧
      Ends c a.committed (runGov c pid ms sg ix) := by
  obtain ⟨_, _, step, ends⟩ := step_of_old bounds ok
  subst tag
  obtain ⟨a, chain, program, signers, data, metas, ok, same, _⟩ := Attempt.ofStep step long
  exact ⟨a, chain, program, metas, signers, data, ok, same ▸ ends⟩

/-- The same for an opcode that takes exactly `n` accounts. -/
theorem attempt_of_old_exactly {c : Chain} {pid : Pubkey} {ms : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray}
    {op : UInt8} {n : Nat} {run : Ptr → SolanaM Unit} {tooMany : UInt64}
    (member : (op, CheckedDispatch.exactly n run tooMany) ∈ rows) (bounds : AgaveTxBounds c ms sg ix)
    (long : 0 < ix.size) (tag : byteArrayRead ix 0 = op) (ok : govOk c pid ms sg ix = true)
    (fits : n < 2 ^ 64 := by decide) :
    ∃ d : Attempt dispatch op n, d.c = c ∧ d.pid = pid ∧ d.metas = ms ∧ d.sg = sg ∧ d.ix = ix ∧ d.ok ∧
      Ends c d.committed (runGov c pid ms sg ix) := by
  obtain ⟨a, rfl, rfl, rfl, rfl, rfl, ok, ends⟩ := attempt_of_old bounds long tag ok
  obtain ⟨count, _⟩ := RanCalling.exactly a.fits (a.ran_routed (.of_rows Lock.dispatch_eq member) ok) fits
  exact ⟨{ a with enough := Nat.le_of_eq count.symm }, rfl, rfl, rfl, rfl, rfl, ok, ends⟩

/-- An account that holds lamports afterwards is still there. -/
theorem Ends.live {c c' d : Chain} (ends : Ends c c' d) {k : Pubkey} (live : (c'.acctOrEmpty k).lamports ≠ 0) :
    d.accts k = some (c'.acctOrEmpty k) := by
  cases found : c'.accts k with
  | none =>
    refine absurd ?_ live
    simp [Chain.acctOrEmpty, found]
  | some a =>
    have same : c'.acctOrEmpty k = a := by simp [Chain.acctOrEmpty, found]
    rw [same] at live ⊢
    rcases ends k with there | ⟨there, before⟩
    · rw [there, found, reaped]
      simp [live]
    · rw [there, ← before, found]

theorem Ends.some {c c' d : Chain} (ends : Ends c c' d) {k : Pubkey} {a : ChainAcct} (there : d.accts k = some a) :
    a = c'.acctOrEmpty k := by
  rcases ends k with eq | ⟨eq, before⟩
  · rw [there] at eq
    cases found : c'.accts k with
    | none =>
      rw [found] at eq
      cases eq
    | some b =>
      rw [found, reaped] at eq
      split at eq
      · cases eq
      · simpa [Chain.acctOrEmpty, found] using eq
  · simp [Chain.acctOrEmpty, before, ← eq, there]

theorem Ends.frame {c c' d : Chain} (ends : Ends c c' d) {k : Pubkey} (same : c'.acctOrEmpty k = c.acctOrEmpty k) :
    d.accts k = c.accts k ∨ (d.accts k = none ∧ (c.acctOrEmpty k).lamports = 0) := by
  by_cases live : (c.acctOrEmpty k).lamports = 0
  · cases there : d.accts k with
    | none => exact Or.inr ⟨rfl, live⟩
    | some a =>
      rcases ends k with eq | ⟨eq, _⟩
      · exfalso
        have is := ends.some there
        rw [same] at is
        rw [there] at eq
        cases found : c'.accts k with
        | none =>
          rw [found] at eq
          cases eq
        | some b =>
          rw [found, reaped] at eq
          split at eq
          · cases eq
          · next no =>
            obtain rfl := Option.some.inj eq
            exact no (by
              rw [is, live]
              rfl)
      · exact Or.inl (there ▸ eq)
  · refine Or.inl ?_
    rw [ends.live (same ▸ live), same]
    cases found : c.accts k with
    | none => simp [Chain.acctOrEmpty, found] at live
    | some a => simp [Chain.acctOrEmpty, found]

end Percolator.Governance.Proofs
