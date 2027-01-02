import Percolator.Core.Audit.Calls
import Percolator.Core.Proofs.Program

/-!
# An entry of a history is an attempt of its operation

For `EveryCallIsDescribed`: an operation needs only its number of accounts, shown from one successful attempt.
-/
set_option autoImplicit false

namespace Percolator.Core.Proofs.Described

open LeanSVM LeanSVM.Verify Percolator Percolator.Core
open Percolator.Core.Audit Percolator.Core.Audit.Program

/-- The entry is an attempt with `n` accounts, if every successful attempt with this first byte has them. -/
theorem of_count {dep : Deployment} {c c' : Chain} {ms : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray}
    {calls : List CpiCall} {op : UInt8} {n : Nat} (program_ : dep.entrypoint = program)
    (step : EntryStep dep c (.ours ms sg ix calls) c') (long : 0 < ix.size) (byte : byteArrayRead ix 0 = op)
    (count : ∀ d : Attempt program op 0, d.ok → n ≤ d.metas.length) :
    ∃ d : Attempt program op n, Ran d dep c (.ours ms sg ix calls) c' := by
  obtain ⟨progId, entry, offCurve, progPda, user, pda⟩ := dep
  dsimp only at program_
  subst program_
  obtain ⟨a, chain, pid, signers, data, metas, ok, committed, made⟩ :=
    Attempt.ofStepAt step ⟨long, byte⟩ (Nat.zero_le _)
  have same : TxEntry.ours ms sg ix calls = .ours a.metas a.sg a.ix a.calls := by rw [metas, signers, data, made]
  exact ⟨{ a with enough := count a ok }, ok, pid, chain, committed, same⟩

/-- The number of accounts of a handler that takes exactly so many. -/
theorem of_exactly {op : UInt8} {n : Nat} {run : Ptr → SolanaM Unit}
    (routed : Attempt.Routes program op (CheckedDispatch.exactly n run)) (d : Attempt program op 0) (ok : d.ok)
    (small : n < 2 ^ 64 := by decide) : n ≤ d.metas.length := by
  obtain ⟨st, post, same, _, _, _, _, _, _, _, _, _, _, ran, _, _⟩ := d.ran_routed routed ok
  exact Nat.le_of_eq (CheckedDispatch.exactly_ok d.fits same ran small).1.symm

end Percolator.Core.Proofs.Described

#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Core.Proofs.Described."
