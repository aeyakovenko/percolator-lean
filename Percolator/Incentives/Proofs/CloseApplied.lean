import Percolator.Incentives.Proofs.Shared
import Percolator.Incentives.Audit.CloseApplied

/-!
# Percolator.Incentives.Proofs.CloseApplied

Not yet part of the deployed program: the Incentives module still runs the old handlers.

What a successful op 7 had and did.
-/
set_option autoImplicit false

namespace Percolator.Incentives

open LeanSVM LeanSVM.Verify LeanSVM.Verify.Query LeanSVM.Verify.CallRecord LeanSVM.Verify.VerifiedHandler
open LeanSVM.Verify.DslMultiWrite
open ConstructiveChainAuto TxForward

theorem appliedEntry_eq : closeAppliedEntry =
    CheckedDispatch.exactly 2 (Handler.entry closeApplied getClockSlot 1) Err.invalidArgument := rfl

theorem applied_safe (now : UInt64) : (closeAppliedBase now).toUpdateN.Safe := by
  refine (closeAppliedBase now).toVerifiedHandlerN.safe
    (tSpecs := fun _ => AppliedProposal.account { writable := true })
    (fun i j ne => absurd (Subsingleton.elim (α := Fin 1) i j) ne) (fun _ => List.Mem.head _)
    (fun _ => rfl) (fun _ => rfl) (fun _ _ _ _ _ _ _ _ _ _ => ?_)
  intro f hf
  cases hf

theorem applied_bounded (now : UInt64) : (closeAppliedBase now).toUpdateN.Bounded := by
  refine (closeAppliedBase now).toVerifiedHandlerN.bounded (fun p hp => ?_) (fun x _ _ _ => ?_)
  · simp only [closeAppliedBase, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl
    · exact ⟨trivial, show 0 + 4 ≤ 120 by decide⟩
    · exact ⟨trivial, trivial⟩
  · rename_i sat _
    have held : UInt64.ofNat (x.acct CloseAcc.applied).data.size = 120 :=
      (sat _ (List.Mem.head _)).exactSize 120 rfl
    simp only [closeAppliedBase]
    repeat' first
      | exact trivial
      | apply And.intro
      | intro _ _
    all_goals
      show (_ : Nat) ≤ (UInt64.ofNat (x.acct CloseAcc.applied).data.size).toNat
      rw [held]
      decide

def AppliedAllowed (d : CloseApplied) : Prop :=
  let m := d.applied.before
  d.Distinct ∧ d.metas.length = 2 ∧ d.ix.size = 1 ∧ d.applied.writable ∧ d.payer.writable ∧
  IsRecord d.applied.old d.pid AppliedProposal.size AppliedProposal.marker ∧
  m.closeSlot.toNat ≤ d.c.slot.toNat ∧ d.payer.key = m.payer ∧
  d.payer.old.lamports.toNat + d.applied.old.lamports.toNat < 2 ^ 64

def AppliedEffect (d : CloseApplied) : Prop :=
  d.applied.Closed ∧ d.payer.new.lamports.toNat = d.payer.old.lamports.toNat + d.applied.old.lamports.toNat ∧
  d.payer.new = { d.payer.old with lamports := d.payer.new.lamports } ∧
  d.OnlyChanges [d.applied.key, d.payer.key]

theorem applied_both (d : CloseApplied) (h : d.ok) : AppliedAllowed d ∧ AppliedEffect d := by
  have ran := d.row (rows := rows) rfl (by simp [rows] : ((7 : UInt8), closeAppliedEntry) ∈ rows) h
  rw [appliedEntry_eq] at ran
  obtain ⟨two, ran⟩ := RanCalling.exactly d.fits ran (show 2 < 2 ^ 64 by decide)
  obtain ⟨c₁, count, first, shut⟩ := Handler.ran_closes closeAppliedBase 0 CloseAcc.payer
    (applied_safe d.c.slot) (applied_bounded d.c.slot) ⟨_, List.Mem.head _, rfl, rfl⟩
    ⟨_, List.Mem.tail _ (List.Mem.head _), rfl, rfl⟩ (by
      change (0 : Fin 2) ≠ 1
      decide) d.fits ran (show 2 < 2 ^ 64 by decide)
  obtain ⟨_, v, _, _, _, _, saw, sat, read, computed, _⟩ := Handler.ran closeAppliedBase (applied_safe d.c.slot)
    (applied_bounded d.c.slot) d.fits first (show 2 < 2 ^ 64 by decide)
  have key := d.key_eq saw
  have applied := sat _ (List.Mem.head _)
  have payer := sat _ (List.Mem.tail _ (List.Mem.head _))
  have held : UInt64.ofNat (d.c.acctOrEmpty (d.key CloseAcc.applied)).data.size = 120 := by
    have h' := applied.exactSize 120 rfl
    rwa [saw.acct, ← key] at h'
  have size : (d.c.acctOrEmpty (d.key CloseAcc.applied)).data.size = 120 := by
    have small : (d.c.acctOrEmpty (d.key CloseAcc.applied)).data.size < 2 ^ 64 := by
      have := d.fits.2.1 (d.metas[CloseAcc.applied.val]'(Nat.lt_of_lt_of_le (by decide) d.enough))
        (List.getElem_mem _)
      exact Nat.lt_of_le_of_lt (Nat.le_add_right _ _) this
    have := congrArg UInt64.toNat held
    rwa [UInt64.toNat_ofNat', Nat.mod_eq_of_lt small] at this
  simp only [closeAppliedBase, query_bind] at read
  obtain ⟨len, hlen, _, long, same_, hsame, _, payerOk, hclose⟩ := read
  have data : (trailingInputs d.c d.metas d.sg d.ix d.pid (prefixIndex CloseAcc.count count)
      CloseAcc.count).acct CloseAcc.applied = d.c.acctOrEmpty (d.key CloseAcc.applied) := by
    rw [saw.acct, ← key]
  have one : d.ix.size = 1 := by
    have l : UInt64.ofNat d.ix.size = len := by
      injection hlen with e
    have is1 : (len == 1) = true := by
      change (if (len == 1) then Except.ok () else Except.error _) = _ at long
      split at long
      · assumption
      · cases long
    have small : d.ix.size < 2 ^ 64 := by
      have := d.fits.2.2
      omega
    have := congrArg UInt64.toNat (l.trans (eq_of_beq is1))
    rwa [UInt64.toNat_ofNat', Nat.mod_eq_of_lt small] at this
  have yes : same_ = true := by
    change (if same_ then Except.ok () else Except.error _) = _ at payerOk
    split at payerOk
    · assumption
    · cases payerOk
  have payerIs : d.key CloseAcc.payer = d.applied.before.payer := by
    injection hsame with e
    rw [yes] at e
    have e' := of_decide_eq_true e
    change byteArrayReadPubkey _ 88 = _ at e'
    rw [data] at e'
    rw [key]
    exact e'.symm
  have early : d.applied.before.closeSlot.toNat ≤ d.c.slot.toNat := by
    have v_ : v = d.applied.before.closeSlot := by
      injection hclose with e
      rw [← e]
      change byteArrayReadU64 _ 80 = byteArrayReadU64 _ 80
      rw [data]
      rfl
    change (if (v <= d.c.slot : Bool) then Except.ok () else Except.error _) = _ at computed
    split at computed
    · next le => exact v_ ▸ UInt64.le_iff_toNat_le.mp (of_decide_eq_true le)
    · cases computed
  have apart : d.key CloseAcc.applied ≠ d.key CloseAcc.payer := by
    rw [key, key]
    exact shut.apart
  obtain ⟨a, get, bytes, owner, lamports⟩ := saw.account applied rfl
  have get' : d.c.accts (d.key CloseAcc.applied) = some a := by
    rw [key]
    exact get
  have is : d.c.acctOrEmpty (d.key CloseAcc.applied) = a := by simp only [Chain.acctOrEmpty, get']
  have record : IsRecord d.applied.old d.pid AppliedProposal.size AppliedProposal.marker := by
    refine ⟨?_, ?_, size, ?_⟩
    · change (d.c.acctOrEmpty (d.key CloseAcc.applied)).lamports ≠ 0
      rw [is]
      exact lamports
    · change (d.c.acctOrEmpty (d.key CloseAcc.applied)).owner = d.pid
      rw [is]
      exact owner
    · have t := applied.tag 0 AppliedProposal.marker rfl
      rwa [data] at t
  obtain ⟨closed, paid, sum, only, room⟩ := Handler.closes_effect closeAppliedBase 0 CloseAcc.payer
    d (applied_safe d.c.slot) (applied_bounded d.c.slot) ⟨_, List.Mem.head _, rfl, rfl⟩
    ⟨_, List.Mem.tail _ (List.Mem.head _), rfl, rfl⟩ (by
      change (0 : Fin 2) ≠ 1
      decide) (fun _ _ _ => rfl) (fun _ _ _ => rfl) (fun _ => record.1) h ran (show 2 < 2 ^ 64 by decide)
  refine ⟨⟨?_, two, one, ?_, ?_, record, early, payerIs, room⟩, closed _, sum, paid, only⟩
  · unfold Attempt.Distinct
    match m : d.metas, two with
    | [x, y], _ =>
      have : x.key ≠ y.key := by simpa [Attempt.key, CloseAcc.applied, CloseAcc.payer, m] using apart
      simpa using this
  · change metaIsWritable d.metas (d.key CloseAcc.applied) = true
    rw [key, ← saw.writable]
    exact applied.writable rfl
  · change metaIsWritable d.metas (d.key CloseAcc.payer) = true
    rw [key, ← saw.writable]
    exact payer.writable rfl

end Percolator.Incentives
