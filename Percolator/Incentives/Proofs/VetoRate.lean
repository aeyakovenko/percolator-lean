import Percolator.Incentives.Proofs.Shared
import Percolator.Incentives.Audit.Veto

/-!
# Percolator.Incentives.Proofs.VetoRate

Not yet part of the deployed program: the Incentives module still runs the old handlers.

Op 8: success means the vetoed rate was pending.
-/
set_option autoImplicit false

namespace Percolator.Incentives

open LeanSVM LeanSVM.Verify LeanSVM.Verify.Query LeanSVM.Verify.CallRecord LeanSVM.Verify.VerifiedHandler
open LeanSVM.Verify.DslMultiWrite
open ConstructiveChainAuto TxForward

theorem rateEntry_eq : vetoRateEntry =
    CheckedDispatch.exactly 2 (Handler.entry vetoRate getClockSlot 1) Err.invalidArgument := rfl

theorem rate_safe (now : UInt64) : (vetoRate now).toUpdateN.Safe := by
  refine (vetoRate now).toVerifiedHandlerN.safe
    (tSpecs := fun _ => IncentiveConfig.account { writable := true })
    (fun i j ne => absurd (Subsingleton.elim (α := Fin 1) i j) ne) (fun _ => List.Mem.head _)
    (fun _ => rfl) (fun _ => rfl) (fun _ _ _ _ _ _ _ _ _ _ => ?_)
  intro f hf
  exact IncentiveConfig.set_inside _ f hf

theorem rate_bounded (now : UInt64) : (vetoRate now).toUpdateN.Bounded := by
  refine (vetoRate now).toVerifiedHandlerN.bounded (fun p hp => ?_) (fun x long sat _ => ?_)
  · simp only [vetoRate, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl
    · exact ⟨trivial, show 0 + 4 ≤ 208 by decide⟩
    · exact ⟨trivial, show 0 + 4 ≤ 144 by decide⟩
  · have cfgSize : UInt64.ofNat (x.acct VetoRateAcc.cfg).data.size = 208 :=
      (sat _ (List.Mem.head _)).exactSize 208 rfl
    have propSize : UInt64.ofNat (x.acct VetoRateAcc.prop).data.size = 144 :=
      (sat _ (List.Mem.tail _ (List.Mem.head _))).exactSize 144 rfl
    change 1 ≤ x.ix.size at long
    simp only [vetoRate]
    repeat' first
      | exact trivial
      | apply And.intro
      | intro _ _
    all_goals first
      | (show (_ : Nat) ≤ (UInt64.ofNat (x.acct VetoRateAcc.cfg).data.size).toNat
         rw [cfgSize]
         decide)
      | (show (_ : Nat) ≤ (UInt64.ofNat (x.acct VetoRateAcc.prop).data.size).toNat
         rw [propSize]
         decide)
      | exact Nat.le_trans (show _ ≤ 1 by decide) long

def RateAllowed (d : VetoRate) : Prop :=
  let c := d.cfg.before
  let p := d.prop.before
  d.Distinct ∧ d.metas.length = 2 ∧ d.ix.size = 1 ∧ d.cfg.writable ∧
  IsRecord d.cfg.old d.pid IncentiveConfig.size IncentiveConfig.marker ∧
  d.prop.old.owner = c.govProgram ∧ d.prop.old.data.size = 144 ∧ d.prop.old.lamports ≠ 0 ∧
  p.magic = PROPOSAL ∧ p.realm = c.govRealm ∧ p.passed = VETOED ∧ p.actionKind = SET_RATE ∧
  0 < c.epochLenSlots.toNat ∧ c.genesisSlot.toNat ≤ d.c.slot.toNat ∧
  epochAt c d.c.slot < c.pendingMintActivateEpoch.toNat ∧ c.pendingMintPropId = p.proposalId

theorem rate_onlyIf (d : VetoRate) (h : d.ok) : RateAllowed d := by
  have ran := d.row (rows := rows) rfl (by simp [rows] : ((8 : UInt8), vetoRateEntry) ∈ rows) h
  rw [rateEntry_eq] at ran
  obtain ⟨two, ran⟩ := RanCalling.exactly d.fits ran (show 2 < 2 ^ 64 by decide)
  obtain ⟨count, v, new, b, before, done, saw, sat, read, computed, _, slots, _⟩ :=
    Handler.ran vetoRate (rate_safe d.c.slot) (rate_bounded d.c.slot) d.fits ran (show 2 < 2 ^ 64 by decide)
  have key := d.key_eq saw
  have cfgSat := sat _ (List.Mem.head _)
  have propSat := sat _ (List.Mem.tail _ (List.Mem.head _))
  have data (i : Fin VetoRateAcc.count) := show (trailingInputs d.c d.metas d.sg d.ix d.pid
      (prefixIndex VetoRateAcc.count count) VetoRateAcc.count).acct i = d.c.acctOrEmpty (d.key i) by
    rw [saw.acct, ← key]
  have cfgSize : (d.c.acctOrEmpty (d.key VetoRateAcc.cfg)).data.size = 208 := by
    refine record_size d _ 208 ?_
    have h' := cfgSat.exactSize 208 rfl
    rwa [data] at h'
  have propSize : (d.c.acctOrEmpty (d.key VetoRateAcc.prop)).data.size = 144 := by
    refine record_size d _ 144 ?_
    have h' := propSat.exactSize 144 rfl
    rwa [data] at h'
  have cfgRecord : IsRecord d.cfg.old d.pid IncentiveConfig.size IncentiveConfig.marker := by
    obtain ⟨a, get, _, owner, lamports⟩ := saw.account cfgSat rfl
    have is : d.c.acctOrEmpty (d.key VetoRateAcc.cfg) = a := by
      rw [key]
      simp only [Chain.acctOrEmpty, get]
    refine ⟨?_, ?_, cfgSize, ?_⟩
    · change (d.c.acctOrEmpty (d.key VetoRateAcc.cfg)).lamports ≠ 0
      rw [is]
      exact lamports
    · change (d.c.acctOrEmpty (d.key VetoRateAcc.cfg)).owner = d.pid
      rw [is]
      exact owner
    · have t := cfgSat.tag 0 IncentiveConfig.marker rfl
      rwa [data] at t
  have magic : d.prop.before.magic = PROPOSAL := by
    have t := propSat.tag 0 0x50525647 rfl
    rwa [data] at t
  simp only [vetoRate, query_bind, query_pure] at read
  obtain ⟨len, hlen, _, c0, s1, hs1, _, c1, lam, hlam, _, c2, s3, hs3, _, c3, passed, hpassed, _, c4,
    kind, hkind, _, c5, id, hid, pending, hpending, _, c6, g, hg, l, hl, act, hact, hv⟩ := read
  have one : d.ix.size = 1 := by
    refine ix_size d len 1 ?_ (eq_of_beq (check_true c0))
    injection hlen with q
  have govIs : d.prop.old.owner = d.cfg.before.govProgram := by
    injection hs1 with q
    rw [check_true c1] at q
    have q' := of_decide_eq_true q
    change (Inputs.acct _ _).owner = byteArrayReadPubkey (Inputs.acct _ _ ).data 40 at q'
    rw [data, data] at q'
    exact q'
  have lamports : d.prop.old.lamports ≠ 0 := by
    have b2 := check_true c2
    injection hlam with q
    rw [← q, data] at b2
    change (d.c.acctOrEmpty (d.key VetoRateAcc.prop)).lamports ≠ 0
    simpa using b2
  have realm : d.prop.before.realm = d.cfg.before.govRealm := by
    injection hs3 with q
    rw [check_true c3] at q
    have q' := of_decide_eq_true q
    change byteArrayReadPubkey (Inputs.acct _ _).data 8 = byteArrayReadPubkey (Inputs.acct _ _ ).data 72 at q'
    rw [data, data] at q'
    exact q'
  have vetoed : d.prop.before.passed = VETOED := by
    have b4 := eq_of_beq (check_true c4)
    injection hpassed with q
    rw [← q] at b4
    change byteArrayRead (Inputs.acct _ _).data 4 = 2 at b4
    rw [data] at b4
    exact b4
  have rate : d.prop.before.actionKind = SET_RATE := by
    have b5 := eq_of_beq (check_true c5)
    injection hkind with q
    rw [← q] at b5
    change byteArrayRead (Inputs.acct _ _).data 5 = 2 at b5
    rw [data] at b5
    exact b5
  have same : d.cfg.before.pendingMintPropId = d.prop.before.proposalId := by
    have b6 := eq_of_beq (check_true c6)
    injection hid with q
    injection hpending with q'
    rw [← q, ← q'] at b6
    change byteArrayReadU64 (Inputs.acct _ _).data 40 = byteArrayReadU64 (Inputs.acct _ _).data 192 at b6
    rw [data, data] at b6
    exact b6.symm
  have vIs : v = ⟨d.cfg.before.genesisSlot, d.cfg.before.epochLenSlots, d.cfg.before.pendingMintActivateEpoch⟩ := by
    rw [← hv]
    have a1 : g = d.cfg.before.genesisSlot := by
      injection hg with q
      rw [← q]
      change byteArrayReadU64 (Inputs.acct _ _).data 136 = _
      rw [data]
      rfl
    have a2 : l = d.cfg.before.epochLenSlots := by
      injection hl with q
      rw [← q]
      change byteArrayReadU64 (Inputs.acct _ _).data 128 = _
      rw [data]
      rfl
    have a3 : act = d.cfg.before.pendingMintActivateEpoch := by
      injection hact with q
      rw [← q]
      change byteArrayReadU64 (Inputs.acct _ _).data 176 = _
      rw [data]
      rfl
    rw [a1, a2, a3]
  simp only [vetoRate, Scalar.eval_ok_bind, Scalar.eval_ok_require] at computed
  obtain ⟨since, hsince, now, hnow, early⟩ := computed
  obtain ⟨started, positive, is⟩ := now_ok hsince hnow
  rw [vIs] at started positive is early
  have distinct : d.Distinct := by
    have apart : d.key VetoRateAcc.cfg ≠ d.key VetoRateAcc.prop := by
      intro e
      have ni := (slots VetoRateAcc.cfg).1
      have nj := (slots VetoRateAcc.prop).1
      have := txAccSpecs_nonDup_unique d.c d.metas d.sg (prefixIndex VetoRateAcc.count count VetoRateAcc.cfg).isLt
        (prefixIndex VetoRateAcc.count count VetoRateAcc.prop).isLt (b.hNonDup _ ni) (b.hNonDup _ nj) e
      exact absurd this (show 0 ≠ 1 by decide)
    unfold Attempt.Distinct
    match m : d.metas, two with
    | [x, y], _ =>
      have : x.key ≠ y.key := by simpa [Attempt.key, VetoRateAcc.cfg, VetoRateAcc.prop, m] using apart
      simpa using this
  have writable : d.cfg.writable := by
    change metaIsWritable d.metas (d.key VetoRateAcc.cfg) = true
    rw [key, ← saw.writable]
    exact cfgSat.writable rfl
  refine ⟨distinct, two, one, writable, cfgRecord, govIs, propSize, lamports, magic, realm, vetoed, rate,
    positive, started, ?_, same⟩
  unfold epochAt
  rw [← is]
  exact UInt64.lt_iff_toNat_lt.mp (of_decide_eq_true early)

end Percolator.Incentives
