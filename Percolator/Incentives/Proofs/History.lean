import Percolator.Incentives.Proofs.AddressesOps
import Percolator.Incentives.Proofs.Pools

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

/-! ### Pools -/

theorem SamePool.trans {pid : Pubkey} {a b c : Chain} {k : Pubkey} (first : SamePool pid a b k)
    (then_ : SamePool pid b c k) : SamePool pid a c k := by
  obtain ⟨-, c₁, t₁, e₁, m₁, n₁⟩ := first
  obtain ⟨pool, c₂, t₂, e₂, m₂, n₂⟩ := then_
  exact ⟨pool, c₂.trans c₁, t₂.trans t₁, e₂.trans e₁, m₂.trans m₁, Nat.le_trans n₁ n₂⟩

theorem step_stays (dep : Deployment) (same : dep.entrypoint = entry) (notSystem : dep.progId ≠ systemProgId)
    (c c' : Chain) (e : TxEntry) (step : EntryStep dep c e c') (k : Pubkey) : Stays dep.progId c c' k := by
  cases e with
  | ours ms sg ix calls =>
    refine ours_cases (P := fun c c' => Stays dep.progId c c' k) same step
      ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;>
      · intro d program ok
        have user : d.pid ≠ systemProgId := by
          rw [program]
          exact notSystem
        rw [← program]
        first
        | exact init_stays d ok k
        | exact openPool_stays d user ok k
        | exact submit_stays d ok k
        | exact claim_stays d ok k
        | exact applyRate_stays d user ok k
        | exact addFirst_stays d user ok k
        | exact closeCheckpoint_stays d ok k
        | exact closeApplied_stays d ok k
        | exact vetoRate_stays d ok k
        | exact addTarget_stays d user ok k
        | exact vetoWeight_stays d ok k
        | exact vetoAdd_stays d ok k
        | exact applyWeight_stays d user ok k
        | exact openCheckpoint_stays d user ok k
  | other p =>
    cases step with
    | other notOurs rules _ =>
      intro pool
      cases had : c.accts k with
      | none => exact absurd (by simp [Chain.acctOrEmpty, had]) pool.1
      | some a =>
        have old : c.acctOrEmpty k = a := by simp only [Chain.acctOrEmpty, had]
        have mine : a.owner = dep.progId := old ▸ pool.2.1
        obtain ⟨lam, more, now⟩ := rules.ownerRule k a had (fun same => notOurs (same.symm.trans mine))
        refine stays_lamports (l := lam) ?_ (fun live zero => live (UInt64.toNat_inj.mp ?_)) pool
        · rw [old]
          simp only [Chain.acctOrEmpty, now]
        · have z : lam.toNat = 0 := by rw [zero]; rfl
          rw [old]
          show a.lamports.toNat = 0
          omega

theorem poolsKept : PoolsKept := by
  intro dep c c' history k reached path pool
  obtain ⟨same, notSystem, -⟩ := reached
  induction path with
  | nil => exact ⟨pool, rfl, rfl, rfl, rfl, Nat.le_refl _⟩
  | @entry a b _ e _ step _ ih =>
    have first := step_stays dep same notSystem a b e step k pool
    exact first.trans (ih first.1)
  | @reap a _ _ _ ih =>
    have first : SamePool dep.progId a (reapZeroLamportAccounts a) k := by
      refine stays_same ?_ pool
      cases had : a.accts k with
      | none => exact absurd (by simp [Chain.acctOrEmpty, had]) pool.1
      | some x =>
        have old : a.acctOrEmpty k = x := by simp only [Chain.acctOrEmpty, had]
        have kept := reapZeroLamportAccounts_accts_some.mpr ⟨had, old ▸ pool.1⟩
        rw [old]
        simp only [Chain.acctOrEmpty, kept]
    exact first.trans (ih first.1)
  | @time a b _ _ _ accts _ ih =>
    have first : SamePool dep.progId a b k := by
      refine stays_same ?_ pool
      simp only [Chain.acctOrEmpty, accts]
    exact first.trans (ih first.1)

end Percolator.Incentives
