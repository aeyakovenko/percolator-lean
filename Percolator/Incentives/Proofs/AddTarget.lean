import LeanSVM.Verify.HandlerMeets
import LeanSVM.Verify.PromiseCreate
import LeanSVM.Verify.TransactionHandlerCreate
import Percolator.Incentives.Audit.AddTarget
import Percolator.Incentives.Proofs.OpenPool
import Percolator.Incentives.Proofs.Records
import Percolator.Incentives.Proofs.Shared

/-!
# Percolator.Incentives.Proofs.AddTarget

The handler of op 9 in the words of its audit: what it checks, reads, calculates and the address it checks.
-/
set_option autoImplicit false

namespace Percolator.Incentives

open LeanSVM LeanSVM.Verify ConstructiveChainAuto HandlerContract
open LeanSVM.Verify.Query LeanSVM.Verify.VerifiedHandler LeanSVM.Verify.DslPdaExt LeanSVM.Verify.DslPubkeyQuery
open LeanSVM.Verify.DslMultiWrite

theorem addTargetCreate_eq :
    addTargetCreate = Handler.createEntry addedTarget addTarget Err.invalidAccountData := rfl

theorem addTarget_safe (now : UInt64) : (addTarget now).toUpdateN.Safe := by
  refine (addTarget now).safe (tSpecs := fun _ => IncentiveConfig.account { writable := true })
    (fun i j ne => absurd (Subsingleton.elim (α := Fin 1) i j) ne) (fun _ => List.Mem.head _)
    (fun _ => rfl) (fun _ => rfl) (fun _ _ _ _ _ _ _ _ _ _ => ?_)
  exact fun f hf => IncentiveConfig.set_inside _ f hf

theorem addTarget_accepted_iff (x : Query.Inputs (Fin AddAcc.count)) : addedTarget.address.matchesPda x = true ↔
    AtCanonical (u32ToLeBytes seedTarget ++ pubkeyToBytes (x.key AddAcc.cfg) ++ pubkeyToBytes (x.key AddAcc.rewarded))
      x.pid (x.key AddAcc.target) := by
  have bytes : addedTarget.address.flatBytes x =
      u32ToLeBytes seedTarget ++ pubkeyToBytes (x.key AddAcc.cfg) ++ pubkeyToBytes (x.key AddAcc.rewarded) := by
    rw [List.append_assoc]
    rfl
  constructor
  · intro ok
    rw [PdaCheck.matchesPda_iff] at ok
    unfold PdaSeeds.canonical at ok
    rw [bytes] at ok
    exact ⟨_, ok⟩
  · rintro ⟨bump, found⟩
    rw [PdaCheck.matchesPda_iff]
    unfold PdaSeeds.canonical
    rw [bytes]
    have same : addedTarget.address.bump x = bump := by
      unfold PdaCheck.bump PdaSeeds.canonical
      rw [bytes]
      exact congrArg (fun r : Option (List UInt8 × UInt8) => (r.map Prod.snd).getD 0) found
    rw [same]
    exact found

/-- What the check of the proposal account says. -/
theorem addTargetProp_sat_iff (d : AddTarget) : AccountSpec.Sat d.inputs AddAcc.prop proposalSpec ↔
    d.prop.old.data.size = 144 ∧ d.prop.before.magic = PROPOSAL := by
  have small : d.prop.old.data.size < 2 ^ 64 := by
    have := d.fits.2.1 (d.metas[AddAcc.prop.val]'(Nat.lt_of_lt_of_le (by decide) d.enough))
      (List.getElem_mem _)
    exact Nat.lt_of_le_of_lt (Nat.le_add_right _ _) this
  have length : UInt64.ofNat d.prop.old.data.size = 144 ↔ d.prop.old.data.size = 144 := by
    rw [← UInt64.toNat_inj, UInt64.toNat_ofNat', Nat.mod_eq_of_lt small]
    exact Iff.rfl
  constructor
  · intro sat
    exact ⟨length.mp (sat.exactSize 144 rfl), sat.tag 0 0x50525647 rfl⟩
  · rintro ⟨size, magic⟩
    have len := length.mpr size
    exact {
      writable := nofun
      signer := nofun
      owner := trivial
      minSize := fun _ => UInt64.le_of_eq len.symm
      magic := nofun
      tag := fun _ _ same => by
        cases same
        exact magic
      lamports := nofun
      exactSize := fun _ same => by
        cases same
        exact len }

theorem addTarget_specs_iff (d : AddTarget) : (∀ p ∈ (addTarget d.c.slot).specs, p.2.Sat d.inputs p.1) ↔
    (d.cfg.writable ∧ IsRecord d.cfg.old d.pid IncentiveConfig.size IncentiveConfig.marker) ∧
    AccountSpec.Sat d.inputs AddAcc.prop proposalSpec ∧ (d.payer.writable ∧ d.payer.signed) ∧ d.target.writable := by
  spec_facts [addTarget, IncentiveConfig.account, IncentiveConfig.accountOf]
  exact Iff.rfl

theorem addTarget_bounded (now : UInt64) : (addTarget now).toUpdateN.Bounded := by
  refine (addTarget now).bounded (fun p hp => ?_) (fun x long sat _ => ?_)
  · simp only [addTarget, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl
    · exact ⟨trivial, show 0 + 4 ≤ 208 by decide⟩
    · exact ⟨trivial, show 0 + 4 ≤ 144 by decide⟩
    · exact ⟨trivial, trivial⟩
    · exact ⟨trivial, trivial⟩
  · have cfgSize : UInt64.ofNat (x.acct AddAcc.cfg).data.size = 208 :=
      (sat _ (List.Mem.head _)).exactSize 208 rfl
    have propSize : UInt64.ofNat (x.acct AddAcc.prop).data.size = 144 :=
      (sat _ (List.Mem.tail _ (List.Mem.head _))).exactSize 144 rfl
    change 1 ≤ x.ix.size at long
    simp only [addTarget]
    repeat' first
      | exact trivial
      | apply And.intro
      | intro _ _
    all_goals first
      | (show (_ : Nat) ≤ (UInt64.ofNat (x.acct AddAcc.cfg).data.size).toNat
         rw [cfgSize]
         decide)
      | (show (_ : Nat) ≤ (UInt64.ofNat (x.acct AddAcc.prop).data.size).toNat
         rw [propSize]
         decide)
      | exact Nat.le_trans (show _ ≤ 1 by decide) long

def addTargetView (d : AddTarget) : AddTargetView :=
  let c := d.cfg.before
  let p := d.prop.before
  ⟨c.genesisSlot, c.epochLenSlots, c.activationDelayEpochs, c.targetCount, c.maxTargets, c.weightReserve,
    p.votingEndSlot, p.newValue, p.proposalId, p.targetKind, d.rewarded.key, p.receiptProgram, d.cfg.key, d.payer.key⟩

theorem addTarget_reads_iff (d : AddTarget) (v : AddTargetView) :
    (addTarget d.c.slot).read.eval d.inputs = .ok v ↔
    UInt64.ofNat d.ix.size = 1 ∧ d.prop.old.owner = d.cfg.before.govProgram ∧ d.prop.old.lamports ≠ 0 ∧
    d.prop.before.realm = d.cfg.before.govRealm ∧ d.prop.before.passed = PASSED ∧
    d.prop.before.actionKind = ADD_TARGET ∧ d.prop.before.targetKey = d.rewarded.key ∧ addTargetView d = v := by
  have program (h) : (pubkeyField (ι := Fin AddAcc.count) (l := 1) AddAcc.prop 80).eval d.inputs =
      .ok d.prop.before.receiptProgram := h
  have program' := program (by rfl)
  simp only [addTarget]
  query_ok [GovProposal.q.realm, GovProposal.q.targetKey, IncentiveConfig.q.govProgram, IncentiveConfig.q.govRealm,
    GovProposal.eval_q.passed, GovProposal.eval_q.actionKind, GovProposal.eval_q.votingEndSlot,
    GovProposal.eval_q.newValue, GovProposal.eval_q.proposalId, GovProposal.eval_q.targetKind,
    IncentiveConfig.eval_q.genesisSlot, IncentiveConfig.eval_q.epochLenSlots,
    IncentiveConfig.eval_q.activationDelayEpochs, IncentiveConfig.eval_q.targetCount,
    IncentiveConfig.eval_q.maxTargets, IncentiveConfig.eval_q.weightReserve, readKey, program']
  exact Iff.rfl

private theorem bind_eq_ok {ε α β : Type} {x : Except ε α} {f : α → Except ε β} {c : β} :
    (x >>= f) = .ok c ↔ ∃ a, x = .ok a ∧ f a = .ok c := by
  cases x
  · exact ⟨fun h => (by cases h), fun ⟨_, h, _⟩ => (by cases h)⟩
  · exact ⟨fun h => ⟨_, rfl, h⟩, fun ⟨_, e, h⟩ => by injection e with e; subst e; exact h⟩

/-- The values that the handler calculates. -/
def addTargetOut (d : AddTarget) : AddTargetOut :=
  let c := d.cfg.before
  ⟨UInt64.ofNat (startAfter c (epochAt c d.c.slot)), c.targetCount + 1,
    c.weightReserve + d.prop.before.newValue⟩

theorem addTarget_computed_iff (d : AddTarget) (out : AddTargetOut) :
    ((addTarget d.c.slot).compute (addTargetView d) d.c.slot).eval = .ok out ↔
    1 ≤ d.cfg.before.activationDelayEpochs.toNat ∧ 0 < d.cfg.before.epochLenSlots.toNat ∧
    d.cfg.before.genesisSlot.toNat ≤ d.c.slot.toNat ∧ applyDeadline d.cfg.before d.prop.before < 2 ^ 64 ∧
    d.c.slot.toNat < applyDeadline d.cfg.before d.prop.before ∧
    startAfter d.cfg.before (epochAt d.cfg.before d.c.slot) < 2 ^ 64 ∧
    d.prop.before.newValue.toNat ≤ FULL ∧ d.prop.before.targetKind.toNat ≤ 2 ∧
    d.cfg.before.targetCount.toNat < d.cfg.before.maxTargets.toNat ∧ d.cfg.before.maxTargets.toNat ≤ 1024 ∧
    d.cfg.before.weightReserve.toNat + d.prop.before.newValue.toNat ≤ FULL ∧ out = addTargetOut d := by
  have le (a b : UInt64) : a ≤ b ↔ a.toNat ≤ b.toNat := UInt64.le_iff_toNat_le
  have lt (a b : UInt64) : a < b ↔ a.toNat < b.toNat := UInt64.lt_iff_toNat_lt
  have byteLe (a b : UInt8) : a ≤ b ↔ a.toNat ≤ b.toNat := UInt8.le_iff_toNat_le
  have nat (n : Nat) (small : n < 2 ^ 64) : (UInt64.ofNat n).toNat = n := by
    rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt small]
  have sum (a b : UInt64) (small : a.toNat + b.toNat < 2 ^ 64) : (a + b).toNat = a.toNat + b.toNat := by
    rw [UInt64.toNat_add, Nat.mod_eq_of_lt small]
  have one : (1 : UInt64).toNat = 1 := rfl
  have two : (2 : UInt64).toNat = 2 := rfl
  have two8 : (2 : UInt8).toNat = 2 := rfl
  have full : (10000 : UInt64).toNat = 10000 := rfl
  have most : (1024 : UInt64).toNat = 1024 := rfl
  have now (start : d.cfg.before.genesisSlot ≤ d.c.slot) :
      ((d.c.slot - d.cfg.before.genesisSlot) / d.cfg.before.epochLenSlots).toNat = epochAt d.cfg.before d.c.slot := by
    rw [UInt64.toNat_div, UInt64.toNat_sub_of_le _ _ start]
    rfl
  -- the three steps of the deadline, given that it fits
  have steps (len : 0 < d.cfg.before.epochLenSlots.toNat)
      (fits : applyDeadline d.cfg.before d.prop.before < 2 ^ 64) :
      d.cfg.before.activationDelayEpochs.toNat + 2 < 2 ^ 64 ∧
      (d.cfg.before.activationDelayEpochs.toNat + 2) * d.cfg.before.epochLenSlots.toNat < 2 ^ 64 := by
    unfold applyDeadline at fits
    have grow := Nat.le_mul_of_pos_right (d.cfg.before.activationDelayEpochs.toNat + 2) len
    exact ⟨by omega, by omega⟩
  have deadline (len : 0 < d.cfg.before.epochLenSlots.toNat)
      (fits : applyDeadline d.cfg.before d.prop.before < 2 ^ 64) :
      d.prop.before.votingEndSlot.toNat + (UInt64.ofNat
        ((d.cfg.before.activationDelayEpochs + 2).toNat * d.cfg.before.epochLenSlots.toNat)).toNat =
        applyDeadline d.cfg.before d.prop.before := by
    obtain ⟨a, b⟩ := steps len fits
    have e : (d.cfg.before.activationDelayEpochs + 2).toNat = d.cfg.before.activationDelayEpochs.toNat + 2 :=
      sum _ _ (by rw [two]; exact a)
    rw [e, nat _ b]
    rfl
  simp only [addTarget, Scalar.eval_bind, bind_eq_ok, Scalar.eval_ok_require]
  change (∃ _, decide (1 ≤ d.cfg.before.activationDelayEpochs) = true ∧
    ∃ _, decide (0 < d.cfg.before.epochLenSlots) = true ∧
    ∃ _, decide (d.cfg.before.genesisSlot ≤ d.c.slot) = true ∧
    ∃ epochs, (Scalar.add d.cfg.before.activationDelayEpochs 2).eval = .ok epochs ∧
    ∃ span, (Scalar.mulDiv epochs d.cfg.before.epochLenSlots 1).eval = .ok span ∧
    ∃ deadline, (Scalar.add d.prop.before.votingEndSlot span).eval = .ok deadline ∧
    ∃ _, decide (d.c.slot < deadline) = true ∧
    ∃ activate, (startEpoch ((d.c.slot - d.cfg.before.genesisSlot) / d.cfg.before.epochLenSlots)
      d.cfg.before.activationDelayEpochs).eval = .ok activate ∧
    ∃ _, (decide (d.prop.before.newValue ≤ 10000) && decide (d.prop.before.targetKind ≤ 2)) = true ∧
    ∃ _, (decide (d.cfg.before.targetCount < d.cfg.before.maxTargets) &&
      decide (d.cfg.before.maxTargets ≤ 1024)) = true ∧
    ∃ count, (Scalar.add d.cfg.before.targetCount 1).eval = .ok count ∧
    ∃ reserve, (Scalar.add d.cfg.before.weightReserve d.prop.before.newValue).eval = .ok reserve ∧
    ∃ _, decide (reserve ≤ 10000) = true ∧
    Except.ok (AddTargetOut.mk activate count reserve) = .ok out) ↔ _
  simp only [Bool.and_eq_true, decide_eq_true_eq, le, lt, byteLe, add_ok, startEpoch_ok, mulOne_ok,
    one, two, two8, full, most, FULL]
  constructor
  · rintro ⟨_, delay, _, len, _, start, epochs, ⟨epochFits, rfl⟩, span, ⟨spanFits, rfl⟩, dl, ⟨dlFits, rfl⟩, _, soon,
      activate, ⟨actFits, rfl⟩, _, ⟨value, kind⟩, _, ⟨room, max⟩, count, ⟨-, rfl⟩, reserve, ⟨resFits, rfl⟩, _, under,
      result⟩
    have start' := (le _ _).mpr start
    have fits : applyDeadline d.cfg.before d.prop.before < 2 ^ 64 := by
      have e : (d.cfg.before.activationDelayEpochs + 2).toNat = d.cfg.before.activationDelayEpochs.toNat + 2 :=
        sum _ _ (by rw [two]; exact epochFits)
      have grow := dlFits
      rw [nat _ spanFits, e] at grow
      exact grow
    rw [sum _ _ resFits] at under
    refine ⟨delay, len, start, fits, ?_, ?_, value, kind, room, max, under, ?_⟩
    · rw [sum _ _ dlFits] at soon
      rwa [deadline len fits] at soon
    · rw [now start'] at actFits
      exact actFits
    · injection result with result
      rw [← result]
      unfold addTargetOut
      congr 1
      rw [now start'] at actFits
      refine UInt64.toNat_inj.mp ?_
      have first : ((d.c.slot - d.cfg.before.genesisSlot) / d.cfg.before.epochLenSlots).toNat +
          d.cfg.before.activationDelayEpochs.toNat < 2 ^ 64 := by
        rw [now start']
        omega
      rw [sum _ _ (by rw [sum _ _ first, now start', one]; exact actFits), sum _ _ first, now start', one]
      exact (nat _ actFits).symm
  · rintro ⟨delay, len, start, fits, soon, next, value, kind, room, max, under, rfl⟩
    have start' := (le _ _).mpr start
    obtain ⟨a, b⟩ := steps len fits
    have e : (d.cfg.before.activationDelayEpochs + 2).toNat = d.cfg.before.activationDelayEpochs.toNat + 2 :=
      sum _ _ (by rw [two]; exact a)
    have big := d.cfg.before.maxTargets.toNat_lt
    have resFits : d.cfg.before.weightReserve.toNat + d.prop.before.newValue.toNat < 2 ^ 64 := by
      have : FULL = 10000 := rfl
      omega
    have actFits : ((d.c.slot - d.cfg.before.genesisSlot) / d.cfg.before.epochLenSlots).toNat +
        d.cfg.before.activationDelayEpochs.toNat + 1 < 2 ^ 64 := by
      rw [now start']
      exact next
    refine ⟨(), delay, (), len, (), start, _, ⟨a, rfl⟩, _, ⟨by rw [e]; exact b, rfl⟩, _,
      ⟨by rw [deadline len fits]; exact fits, rfl⟩, (), ?_, _, ⟨actFits, rfl⟩, (), ⟨value, kind⟩, (), ⟨room, max⟩,
      _, ⟨by omega, rfl⟩, _, ⟨resFits, rfl⟩, (), ?_, ?_⟩
    · rw [sum _ _ (by rw [deadline len fits]; exact fits), deadline len fits]
      exact soon
    · rw [sum _ _ resFits]
      exact under
    · refine congrArg Except.ok ?_
      unfold addTargetOut
      congr 1
      have first : ((d.c.slot - d.cfg.before.genesisSlot) / d.cfg.before.epochLenSlots).toNat +
          d.cfg.before.activationDelayEpochs.toNat < 2 ^ 64 := by omega
      refine UInt64.toNat_inj.mp ?_
      rw [sum _ _ (by rw [sum _ _ first, one]; exact actFits), sum _ _ first, now start', one, nat _ next]
      rfl

end Percolator.Incentives
