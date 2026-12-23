import Percolator.Incentives.Proofs.AddressesOps

/-!
# Percolator.Incentives.Proofs.History

The audit's sentences over histories.
-/
set_option autoImplicit false

namespace Percolator.Incentives

open LeanSVM LeanSVM.Verify

/-- Every record is where its fields say, in every chain that the program can be in. -/
theorem addressed_of_reached (kind : Addressed) (dep : Deployment) (c : Chain) (reached : Reached entry dep c) :
    kind.record.AtTheirAddress dep.progId c := by
  refine RecordKind.atTheirAddress_of_reached kind.record (fun data zeros is => ?_)
    (fun dep c c' ms sg ix calls same notSystem step => ?_) dep c reached
  · have zero : byteArrayReadU32 data 0 = 0 := by
      have long : 4 ≤ data.size := by
        rw [is.1]
        cases kind <;> decide
      unfold byteArrayReadU32
      simp only [zeros 0 (by omega), zeros 1 (by omega), zeros 2 (by omega), zeros 3 (by omega), Nat.zero_add]
      rfl
    have tagged := is.2.symm.trans zero
    cases kind <;> exact absurd tagged (by decide)
  · refine ours_cases (P := fun c c' => kind.record.KeepsAddresses dep.progId c c') same step
      ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;>
      · intro d program ok
        have user : d.pid ≠ systemProgId := by
          rw [program]
          exact notSystem
        rw [← program]
        refine keeps_of_fine user (fun k => ?_) kind
        first
        | exact init_fine d ok k
        | exact openPool_fine d ok k
        | exact submit_fine d ok k
        | exact claim_fine d ok k
        | exact applyRate_fine d ok k
        | exact addFirst_fine d ok k
        | exact closeCheckpoint_fine d user ok k
        | exact closeApplied_fine d user ok k
        | exact vetoRate_fine d ok k
        | exact addTarget_fine d ok k
        | exact vetoWeight_fine d ok k
        | exact vetoAdd_fine d user ok k
        | exact applyWeight_fine d ok k
        | exact openCheckpoint_fine d ok k

theorem recordsAtTheirAddress : RecordsAtTheirAddress := by
  intro dep c reached k
  have at_ (kind : Addressed) (record : IsRecord (c.acctOrEmpty k) dep.progId kind.size kind.tag) :
      AtCanonical (kind.seeds (c.acctOrEmpty k).data) dep.progId k := by
    obtain ⟨lamports, owner, size, tag⟩ := record
    cases get : c.accts k with
    | none => exact absurd (by simp [Chain.acctOrEmpty, get]) lamports
    | some a =>
      have now : c.acctOrEmpty k = a := by simp only [Chain.acctOrEmpty, get]
      rw [now] at owner size tag ⊢
      exact addressed_of_reached kind dep c reached k a get owner ⟨size, tag⟩
  exact ⟨at_ .target, at_ .checkpoint, at_ .pool, at_ .marker⟩

end Percolator.Incentives
