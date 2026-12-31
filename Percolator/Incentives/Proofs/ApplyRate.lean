import LeanSVM.Verify.HandlerMeets
import LeanSVM.Verify.PromiseCreate
import LeanSVM.Verify.TransactionHandlerCreate
import Percolator.Incentives.Audit.ApplyRate
import Percolator.Incentives.Proofs.OpenPoolRun

/-!
# Percolator.Incentives.Proofs.ApplyRate

The handler of op 4 in the words of its audit: what it checks, reads and calculates.
-/
set_option autoImplicit false

namespace Percolator.Incentives

open LeanSVM LeanSVM.Verify ConstructiveChainAuto HandlerContract
open LeanSVM.Verify.Query LeanSVM.Verify.VerifiedHandler LeanSVM.Verify.DslPdaExt LeanSVM.Verify.DslPubkeyQuery

theorem applyRateCreate_eq : applyRateCreate = Handler.createEntry rateMark applyRate Err.invalidAccountData := rfl

theorem rateApply_safe (now : UInt64) : (applyRate now).toUpdateN.Safe := by
  refine (applyRate now).safe (tSpecs := fun _ => IncentiveConfig.account { writable := true })
    (fun i j ne => absurd (Subsingleton.elim (α := Fin 1) i j) ne) (fun _ => List.Mem.head _)
    (fun _ => rfl) (fun _ => rfl) (fun _ _ _ _ _ _ _ _ _ _ => ?_)
  exact fun f hf => IncentiveConfig.set_inside _ f hf

def rateView (d : ApplyRate) : ApplyRateView :=
  let c := d.cfg.before
  let p := d.prop.before
  ⟨c.genesisSlot, c.epochLenSlots, c.activationDelayEpochs, c.activeMintBps, c.pendingMintBps,
    c.pendingMintActivateEpoch, p.votingEndSlot, p.newValue, p.proposalId, d.cfg.key, d.prop.key, d.payer.key⟩

theorem rateApply_specs_iff (d : ApplyRate) : (∀ p ∈ (applyRate d.c.slot).specs, p.2.Sat d.inputs p.1) ↔
    (d.cfg.writable ∧ IsRecord d.cfg.old d.pid IncentiveConfig.size IncentiveConfig.marker) ∧
    AccountSpec.Sat d.inputs RateApplyAcc.prop proposalSpec ∧ d.applied.writable ∧
    (d.payer.writable ∧ d.payer.signed) := by
  spec_facts [applyRate, IncentiveConfig.account, IncentiveConfig.accountOf]
  exact Iff.rfl

/-- What the check of the proposal account says. -/
theorem prop_sat_iff (d : ApplyRate) : AccountSpec.Sat d.inputs RateApplyAcc.prop proposalSpec ↔
    d.prop.old.data.size = 144 ∧ d.prop.before.magic = PROPOSAL := by
  have small : d.prop.old.data.size < 2 ^ 64 := by
    have := d.fits.2.1 (d.metas[RateApplyAcc.prop.val]'(Nat.lt_of_lt_of_le (by decide) d.enough))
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

theorem rateApply_bounded (now : UInt64) : (applyRate now).toUpdateN.Bounded := by
  refine (applyRate now).bounded (fun p hp => ?_) (fun x long sat _ => ?_)
  · simp only [applyRate, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl
    · exact ⟨trivial, show 0 + 4 ≤ 208 by decide⟩
    · exact ⟨trivial, show 0 + 4 ≤ 144 by decide⟩
    · exact ⟨trivial, trivial⟩
    · exact ⟨trivial, trivial⟩
  · have cfgSize : UInt64.ofNat (x.acct RateApplyAcc.cfg).data.size = 208 :=
      (sat _ (List.Mem.head _)).exactSize 208 rfl
    have propSize : UInt64.ofNat (x.acct RateApplyAcc.prop).data.size = 144 :=
      (sat _ (List.Mem.tail _ (List.Mem.head _))).exactSize 144 rfl
    change 1 ≤ x.ix.size at long
    simp only [applyRate]
    repeat' first
      | exact trivial
      | apply And.intro
      | intro _ _
    all_goals first
      | (show (_ : Nat) ≤ (UInt64.ofNat (x.acct RateApplyAcc.cfg).data.size).toNat
         rw [cfgSize]
         decide)
      | (show (_ : Nat) ≤ (UInt64.ofNat (x.acct RateApplyAcc.prop).data.size).toNat
         rw [propSize]
         decide)
      | exact Nat.le_trans (show _ ≤ 1 by decide) long

private theorem bind_eq_ok {ε α β : Type} {x : Except ε α} {f : α → Except ε β} {c : β} :
    (x >>= f) = .ok c ↔ ∃ a, x = .ok a ∧ f a = .ok c := by
  cases x
  · exact ⟨fun h => (by cases h), fun ⟨_, h, _⟩ => (by cases h)⟩
  · exact ⟨fun h => ⟨_, rfl, h⟩, fun ⟨_, e, h⟩ => by injection e with e; subst e; exact h⟩

private theorem add_eq_ok {a b c : UInt64} :
    (Scalar.add a b).eval = .ok c ↔ a.toNat + b.toNat < 2 ^ 64 ∧ c = a + b := by
  change (if a.toNat + b.toNat < 2 ^ 64 then Except.ok (a + b) else Except.error _) = .ok c ↔ _
  split
  · simp [*, eq_comm]
  · simp [*]

private theorem mulOne_eq_ok {a b c : UInt64} : (Scalar.mulDiv a b 1).eval = .ok c ↔
    a.toNat * b.toNat < 2 ^ 64 ∧ c = UInt64.ofNat (a.toNat * b.toNat) := by
  change (if (1 : UInt64) ≠ 0 ∧ a.toNat * b.toNat / (1 : UInt64).toNat < 2 ^ 64
    then Except.ok (UInt64.ofNat (a.toNat * b.toNat / (1 : UInt64).toNat)) else Except.error _) = .ok c ↔ _
  rw [show (1 : UInt64).toNat = 1 from rfl, Nat.div_one]
  split
  · rename_i h
    simp [h.2, eq_comm]
  · rename_i h
    exact iff_of_false (fun e => by cases e) (fun p => h ⟨by decide, p.1⟩)

theorem rateApply_reads_iff (d : ApplyRate) (v : ApplyRateView) :
    (applyRate d.c.slot).read.eval d.inputs = .ok v ↔
    UInt64.ofNat d.ix.size = 1 ∧ d.prop.old.owner = d.cfg.before.govProgram ∧ d.prop.old.lamports ≠ 0 ∧
    d.prop.before.realm = d.cfg.before.govRealm ∧ d.prop.before.passed = PASSED ∧
    d.prop.before.actionKind = SET_RATE ∧ d.cfg.before.pendingMintPropId ≤ d.prop.before.proposalId ∧
    rateView d = v := by
  simp only [applyRate]
  query_ok [GovProposal.q.realm, IncentiveConfig.q.govProgram, IncentiveConfig.q.govRealm,
    GovProposal.eval_q.passed, GovProposal.eval_q.actionKind, GovProposal.eval_q.votingEndSlot,
    GovProposal.eval_q.newValue, GovProposal.eval_q.proposalId, IncentiveConfig.eval_q.genesisSlot,
    IncentiveConfig.eval_q.epochLenSlots, IncentiveConfig.eval_q.activationDelayEpochs,
    IncentiveConfig.eval_q.activeMintBps, IncentiveConfig.eval_q.pendingMintBps,
    IncentiveConfig.eval_q.pendingMintActivateEpoch,
    IncentiveConfig.eval_q.pendingMintPropId, readKey]
  exact Iff.rfl

/-- The values that the handler calculates. -/
def rateOut (d : ApplyRate) : ApplyRateOut :=
  let c := d.cfg.before
  ⟨UInt64.ofNat (applyDeadline c d.prop.before),
    inForce c.activeMintBps c.pendingMintBps c.pendingMintActivateEpoch (epochAt c d.c.slot),
    UInt64.ofNat (startAfter c (epochAt c d.c.slot))⟩

theorem rateApply_computed_iff (d : ApplyRate) (out : ApplyRateOut) :
    ((applyRate d.c.slot).compute (rateView d) d.c.slot).eval = .ok out ↔
    1 ≤ d.cfg.before.activationDelayEpochs.toNat ∧ 0 < d.cfg.before.epochLenSlots.toNat ∧
    d.cfg.before.genesisSlot.toNat ≤ d.c.slot.toNat ∧ applyDeadline d.cfg.before d.prop.before < 2 ^ 64 ∧
    d.c.slot.toNat < applyDeadline d.cfg.before d.prop.before ∧
    startAfter d.cfg.before (epochAt d.cfg.before d.c.slot) < 2 ^ 64 ∧
    d.prop.before.newValue.toNat ≤ FULL ∧ out = rateOut d := by
  have le (a b : UInt64) : a ≤ b ↔ a.toNat ≤ b.toNat := UInt64.le_iff_toNat_le
  have lt (a b : UInt64) : a < b ↔ a.toNat < b.toNat := UInt64.lt_iff_toNat_lt
  have nat (n : Nat) (small : n < 2 ^ 64) : (UInt64.ofNat n).toNat = n := by
    rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt small]
  have sum (a b : UInt64) (small : a.toNat + b.toNat < 2 ^ 64) : (a + b).toNat = a.toNat + b.toNat := by
    rw [UInt64.toNat_add, Nat.mod_eq_of_lt small]
  have one : (1 : UInt64).toNat = 1 := rfl
  have two : (2 : UInt64).toNat = 2 := rfl
  have zero : (0 : UInt64).toNat = 0 := rfl
  have full : (10000 : UInt64).toNat = 10000 := rfl
  have now (start : d.cfg.before.genesisSlot ≤ d.c.slot) :
      ((d.c.slot - d.cfg.before.genesisSlot) / d.cfg.before.epochLenSlots).toNat = epochAt d.cfg.before d.c.slot := by
    rw [UInt64.toNat_div, UInt64.toNat_sub_of_le _ _ start]
    rfl
  have inNow (start : d.cfg.before.genesisSlot ≤ d.c.slot) :
      inEffect d.cfg.before.activeMintBps d.cfg.before.pendingMintBps d.cfg.before.pendingMintActivateEpoch
        ((d.c.slot - d.cfg.before.genesisSlot) / d.cfg.before.epochLenSlots) = (rateOut d).inForce := by
    rw [inEffect_eq, now start]
    rfl
  -- the three steps of the deadline, given that it fits
  have steps (len : 0 < d.cfg.before.epochLenSlots.toNat)
      (fits : applyDeadline d.cfg.before d.prop.before < 2 ^ 64) :
      d.cfg.before.activationDelayEpochs.toNat + 2 < 2 ^ 64 ∧
      (d.cfg.before.activationDelayEpochs.toNat + 2) * d.cfg.before.epochLenSlots.toNat < 2 ^ 64 := by
    unfold applyDeadline at fits
    have grow := Nat.le_mul_of_pos_right (d.cfg.before.activationDelayEpochs.toNat + 2) len
    exact ⟨by omega, by omega⟩
  simp only [applyRate, Scalar.eval_bind, Scalar.eval_pure, bind_eq_ok, Scalar.eval_ok_require, Except.ok.injEq]
  change (∃ _, decide (1 ≤ d.cfg.before.activationDelayEpochs) = true ∧
    ∃ _, decide (0 < d.cfg.before.epochLenSlots) = true ∧
    ∃ _, decide (d.cfg.before.genesisSlot ≤ d.c.slot) = true ∧
    ∃ epochs, (Scalar.add d.cfg.before.activationDelayEpochs 2).eval = .ok epochs ∧
    ∃ span, (Scalar.mulDiv epochs d.cfg.before.epochLenSlots 1).eval = .ok span ∧
    ∃ deadline, (Scalar.add d.prop.before.votingEndSlot span).eval = .ok deadline ∧
    ∃ _, decide (d.c.slot < deadline) = true ∧
    ∃ activate, (startEpoch ((d.c.slot - d.cfg.before.genesisSlot) / d.cfg.before.epochLenSlots)
      d.cfg.before.activationDelayEpochs).eval = .ok activate ∧
    ∃ _, decide (d.prop.before.newValue ≤ 10000) = true ∧
    (⟨deadline, inEffect d.cfg.before.activeMintBps d.cfg.before.pendingMintBps d.cfg.before.pendingMintActivateEpoch
      ((d.c.slot - d.cfg.before.genesisSlot) / d.cfg.before.epochLenSlots), activate⟩ : ApplyRateOut) = out) ↔ _
  simp only [decide_eq_true_eq, le, lt, add_eq_ok, startEpoch_ok, mulOne_eq_ok, one, two, zero, full, FULL]
  have value (len : 0 < d.cfg.before.epochLenSlots.toNat)
      (fits : applyDeadline d.cfg.before d.prop.before < 2 ^ 64) :
      d.prop.before.votingEndSlot + UInt64.ofNat
        ((d.cfg.before.activationDelayEpochs + 2).toNat * d.cfg.before.epochLenSlots.toNat) =
        (rateOut d).deadline ∧
      d.prop.before.votingEndSlot.toNat + (UInt64.ofNat
        ((d.cfg.before.activationDelayEpochs + 2).toNat * d.cfg.before.epochLenSlots.toNat)).toNat =
        applyDeadline d.cfg.before d.prop.before := by
    obtain ⟨a, b⟩ := steps len fits
    have e : (d.cfg.before.activationDelayEpochs + 2).toNat = d.cfg.before.activationDelayEpochs.toNat + 2 :=
      sum _ _ (by rw [two]; exact a)
    rw [e]
    have total : d.prop.before.votingEndSlot.toNat + (UInt64.ofNat
        ((d.cfg.before.activationDelayEpochs.toNat + 2) * d.cfg.before.epochLenSlots.toNat)).toNat =
        applyDeadline d.cfg.before d.prop.before := by
      rw [nat _ b]
      rfl
    refine ⟨UInt64.toNat_inj.mp ?_, total⟩
    rw [sum _ _ (by rw [total]; exact fits), total]
    exact (nat _ fits).symm
  have next (start : d.cfg.before.genesisSlot ≤ d.c.slot)
      (fits : startAfter d.cfg.before (epochAt d.cfg.before d.c.slot) < 2 ^ 64) :
      (d.c.slot - d.cfg.before.genesisSlot) / d.cfg.before.epochLenSlots + d.cfg.before.activationDelayEpochs + 1 =
        (rateOut d).activate := by
    unfold startAfter at fits
    have first : ((d.c.slot - d.cfg.before.genesisSlot) / d.cfg.before.epochLenSlots).toNat +
        d.cfg.before.activationDelayEpochs.toNat < 2 ^ 64 := by
      rw [now start]
      omega
    refine UInt64.toNat_inj.mp ?_
    rw [sum _ _ (by rw [sum _ _ first, now start, one]; exact fits), sum _ _ first, now start, one]
    exact (nat _ fits).symm
  constructor
  · rintro ⟨_, delay, _, len, _, start, epochs, ⟨f1, rfl⟩, span, ⟨f2, rfl⟩, deadline, ⟨f3, rfl⟩, _, before, activate,
      ⟨f4, rfl⟩, _, part, rfl⟩
    have start' := (le _ _).mpr start
    have e : (d.cfg.before.activationDelayEpochs + 2).toNat = d.cfg.before.activationDelayEpochs.toNat + 2 :=
      sum _ _ (by rw [two]; exact f1)
    have fits : applyDeadline d.cfg.before d.prop.before < 2 ^ 64 := by
      rw [nat _ f2, e] at f3
      exact f3
    obtain ⟨same, total⟩ := value len fits
    rw [now start'] at f4
    change startAfter d.cfg.before (epochAt d.cfg.before d.c.slot) < 2 ^ 64 at f4
    rw [sum _ _ f3, total] at before
    refine ⟨delay, len, start, fits, before, f4, part, ?_⟩
    rw [same, inNow start', next start' f4]
  · rintro ⟨delay, len, start, fits, before, soon, part, rfl⟩
    have start' := (le _ _).mpr start
    obtain ⟨a, b⟩ := steps len fits
    have e : (d.cfg.before.activationDelayEpochs + 2).toNat = d.cfg.before.activationDelayEpochs.toNat + 2 :=
      sum _ _ (by rw [two]; exact a)
    obtain ⟨same, total⟩ := value len fits
    have f3 : d.prop.before.votingEndSlot.toNat + (UInt64.ofNat
        ((d.cfg.before.activationDelayEpochs + 2).toNat * d.cfg.before.epochLenSlots.toNat)).toNat < 2 ^ 64 := by
      rw [total]
      exact fits
    refine ⟨(), delay, (), len, (), start, _, ⟨a, rfl⟩, _, ⟨by rw [e]; exact b, rfl⟩, _, ⟨f3, rfl⟩, (), ?_, _,
      ⟨by rw [now start']; exact soon, rfl⟩, (), part, ?_⟩
    · rw [sum _ _ f3, total]
      exact before
    · rw [same, inNow start', next start' soon]

end Percolator.Incentives
