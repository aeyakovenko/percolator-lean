import LeanSVM.Verify.HandlerCloses
import Percolator.Incentives.Proofs.CloseApplied

/-!
# Percolator.Incentives.Proofs.CloseAppliedWorks

The audit's promises of op 7.
-/
set_option autoImplicit false

namespace Percolator.Incentives

open LeanSVM LeanSVM.Verify LeanSVM.Verify.Query LeanSVM.Verify.CallRecord LeanSVM.Verify.VerifiedHandler
open LeanSVM.Verify.DslMultiWrite
open ConstructiveChainAuto TxForward

/-! ### Success -/

theorem applied_works (d : CloseApplied) (distinct : d.Distinct) (two : d.metas.length = 2)
    (one : d.ix.size = 1) (writableA : d.applied.writable) (writableP : d.payer.writable)
    (record : IsRecord d.applied.old d.pid AppliedProposal.size AppliedProposal.marker)
    (late : d.applied.before.closeSlot.toNat ≤ d.c.slot.toNat) (payerIs : d.payer.key = d.applied.before.payer)
    (room : d.payer.old.lamports.toNat + d.applied.old.lamports.toNat < 2 ^ 64) : d.ok := by
  have count : CloseAcc.count ≤ d.metas.length := d.enough
  have unique : ((d.metas.take CloseAcc.count).map TxAccMeta.key).Nodup := by
    rw [List.take_of_length_le (Nat.le_of_eq two)]
    exact distinct
  let x := trailingInputs d.c d.metas d.sg d.ix d.pid (prefixIndex CloseAcc.count count) CloseAcc.count
  have saw : Saw x d.c d.metas d.sg d.ix d.pid := by
    have s := Saw.of_inputs (c := d.c) (sg := d.sg) (ix := d.ix) (pid := d.pid) count
    exact ⟨s.keys, s.acct, s.writable, s.signer, s.data, s.program⟩
  have key := d.key_eq saw
  have data : x.acct CloseAcc.applied = d.applied.old := by
    rw [saw.acct, ← key]
    rfl
  obtain ⟨lamports, owner, size, tag⟩ := record
  have size' : d.applied.old.data.size = 120 := size
  have sat : ∀ p ∈ (closeAppliedBase d.c.slot).specs, p.2.Sat x p.1 := by
    intro p listed
    simp only [closeAppliedBase, List.mem_cons, List.not_mem_nil, or_false] at listed
    rcases listed with rfl | rfl
    · refine ⟨fun _ => ?_, fun h => (by cases h), ?_, fun _ => ?_, (fun _ _ h => by cases h), fun off v h => ?_,
        fun _ => ?_, fun n h => ?_⟩
      · rw [saw.writable, ← key]
        exact writableA
      · change (x.acct CloseAcc.applied).owner = x.pid
        rw [data, saw.program]
        exact owner
      · change (120 : UInt64) ≤ UInt64.ofNat (x.acct CloseAcc.applied).data.size
        rw [data, size']
        decide
      · cases h
        change byteArrayReadU32 (x.acct CloseAcc.applied).data 0 = AppliedProposal.marker
        rw [data]
        exact tag
      · change (x.acct CloseAcc.applied).lamports ≠ 0
        rw [data]
        exact lamports
      · cases h
        change UInt64.ofNat (x.acct CloseAcc.applied).data.size = 120
        rw [data, size']
        rfl
    · refine ⟨fun _ => ?_, fun h => (by cases h), trivial, fun h => absurd h (by decide), (fun _ _ h => by cases h),
        (fun _ _ h => by cases h), fun h => (by cases h), fun _ h => (by cases h)⟩
      rw [saw.writable, ← key]
      exact writableP
  have read : (closeAppliedBase d.c.slot).read.eval x = .ok d.applied.before.closeSlot := by
    simp only [closeAppliedBase, query_bind]
    have len : UInt64.ofNat x.ix.size = 1 := by
      rw [saw.data, one]
      rfl
    have same_ : (decide (byteArrayReadPubkey (x.acct CloseAcc.applied).data 88 = x.key CloseAcc.payer)) =
        true := by
      refine decide_eq_true ?_
      rw [data, ← key]
      exact payerIs.symm
    refine ⟨1, congrArg Except.ok len, (), rfl, true, congrArg Except.ok same_, (), rfl, ?_⟩
    change Except.ok (byteArrayReadU64 (x.acct CloseAcc.applied).data 80) = _
    rw [data]
    rfl
  have computed : ((closeAppliedBase d.c.slot).compute d.applied.before.closeSlot d.c.slot).eval = .ok () := by
    change (if (d.applied.before.closeSlot <= d.c.slot : Bool) then Except.ok () else Except.error _) = _
    rw [ite_eq_left (decide_eq_true (UInt64.le_iff_toNat_le.mpr late))]
  let dep : Deployment :=
    { progId := d.pid, entrypoint := Handler.entry closeAppliedBase getClockSlot 1, isOffCurve := fun _ => False,
      isProgPda := fun _ => False, userSigns := fun _ => True, pdaSigns := fun _ => True }
  have works := Handler.works closeAppliedBase (applied_safe d.c.slot) (applied_bounded d.c.slot) (dupErr := 1) dep
    (ms := d.metas) (sg := d.sg) (ix := d.ix) (cpi := d.cpi) (linked := d.linked) (returns := d.returns)
    d.policy d.unlinked rfl (fun k _ => Or.inl ⟨trivial, fun h => h⟩) d.fits count unique
    (show UInt64.toNat 1 ≤ d.ix.size by rw [one]; decide) sat
    (fun p listed => (List.not_mem_nil listed).elim) read computed (fun s at_ => ⟨s, rfl, at_.synced.1.endAccepted⟩)
  obtain ⟨_, _, _, post, atCall, after, _, run, rfl, _, agree, _, calls, accepted⟩ := works
  cases after
  obtain ⟨a, get⟩ : ∃ a, d.c.accts (d.key CloseAcc.applied) = some a := by
    obtain ⟨a, get, _⟩ := saw.account (sat _ (List.Mem.head _)) rfl
    exact ⟨a, by rw [key]; exact get⟩
  have old : d.applied.old = a := by
    change d.c.acctOrEmpty (d.key CloseAcc.applied) = a
    simp only [Chain.acctOrEmpty, get]
  have written := atCall.wrote.written (d.key CloseAcc.applied, []) (List.mem_ofFn.mpr ⟨0, by
    rw [key]
    rfl⟩) a get
  have applied_ : (commitIx d.c d.metas d.sg post).acctOrEmpty (d.key CloseAcc.applied) = d.applied.old := by
    rw [old]
    unfold Chain.acctOrEmpty
    rw [agree, written]
    rfl
  have payer_ : (commitIx d.c d.metas d.sg post).acctOrEmpty (d.key CloseAcc.payer) = d.payer.old := by
    unfold Chain.acctOrEmpty
    rw [agree]
    refine atCall.wrote.others _ fun member => ?_
    obtain ⟨p, listed, eq_⟩ := List.mem_map.mp member
    obtain ⟨_, rfl⟩ := List.mem_ofFn.mp listed
    have eq' : d.key CloseAcc.applied = d.key CloseAcc.payer := (key _).trans eq_
    unfold Attempt.Distinct at distinct
    match m : d.metas, two with
    | [u, v], _ =>
      rw [m] at distinct
      have ne : u.key ≠ v.key := by simpa using distinct
      exact ne (by simpa [Attempt.key, CloseAcc.applied, CloseAcc.payer, m] using eq')
  obtain ⟨post', run', -, accepted', -⟩ := Handler.works_closes (c := d.c) (ms := d.metas) (sg := d.sg) (ix := d.ix)
    (pid := d.pid) closeAppliedBase 0 CloseAcc.payer (applied_safe d.c.slot) (applied_bounded d.c.slot)
    ⟨_, List.Mem.head _, rfl, rfl⟩ ⟨_, List.Mem.tail _ (List.Mem.head _), rfl, rfl⟩ (by
      change (0 : Fin 2) ≠ 1
      decide) (dupErr := 1) d.fits d.policy d.unlinked run count (.inl ⟨calls.trans atCall.calls, accepted⟩) (by
      intro y
      change ((commitIx d.c d.metas d.sg post).acctOrEmpty (d.key CloseAcc.payer)).lamports.toNat +
        ((commitIx d.c d.metas d.sg post).acctOrEmpty (d.key CloseAcc.applied)).lamports.toNat < 2 ^ 64
      rw [payer_, applied_]
      exact room) (show 2 < 2 ^ 64 by decide)
  refine ⟨post', ?_, accepted'⟩
  have handler : entry ACC_MEM_LO d.start = closeAppliedEntry ACC_MEM_LO d.start := by
    have member : (byteArrayRead d.ix 0, closeAppliedEntry) ∈ rows := by
      rw [d.opcode.2]
      simp [rows]
    exact Handler.dispatchRows_run d.fits d.opcode.1 member
  have counted : closeAppliedEntry ACC_MEM_LO d.start =
      Handler.entry closeApplied getClockSlot 1 ACC_MEM_LO d.start := by
    rw [appliedEntry_eq, CheckedDispatch.exactly_run (st := d.start) d.fits rfl (show 2 < 2 ^ 64 by decide),
      ite_eq_right (by omega), ite_eq_right (by omega)]
  rw [handler, counted]
  exact run'

theorem closeApplied_onlyIf : ∀ d : CloseApplied, d.ok → d.Allowed := fun d h => (applied_both d h).1

theorem closeApplied_works : ∀ d : CloseApplied, d.Allowed → d.ok := fun d h => by
  obtain ⟨distinct, two, one, wa, wp, record, late, payerIs, room⟩ := h
  exact applied_works d distinct two one wa wp record late payerIs room

theorem closeApplied_effect : CloseApplied.Effect := fun d h => (applied_both d h).2

theorem closeApplied_whoCan : CloseApplied.WhoCan := fun d => ⟨closeApplied_onlyIf d, closeApplied_works d⟩

#print axioms closeApplied_whoCan
#print axioms closeApplied_effect

end Percolator.Incentives
