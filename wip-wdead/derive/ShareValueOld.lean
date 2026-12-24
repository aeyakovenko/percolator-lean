import Percolator.Core.Proofs.InsurersRows
import Percolator.Core.Proofs.RowTables
import Percolator.Insurance.Proofs.ShareInsurance
import Percolator.Insurance.Proofs.ShareLoan
import Percolator.Insurance.Audit.ShareValue

/-!
The old theorems about what a share of a pool is worth (`PromiseCoreMktInsLaw`, `AbstractInsuranceSpecs`), from the
page `Percolator/Insurance/Audit/ShareValue.lean` and the sentences of Core that it rests on. What each operation of
Core does to a buffer is in `BufferByRow.lean`, next to this file.

- ins_lp_share_conservation_unconditional_core: insurance_share (over a real history of both programs, any other
  programs in between; the old one spoke of a list of numbers)
- CompiledInsStep.combined: helper: a step of ins_lp_share_conservation_unconditional_core. Its two cases are
  core_step_is_a_pool_trace here, and w272: DeriveWithdraw.is_a_pool_step, DeriveDeposit.fair_price
- core_mktInsStepLaw_refines_insPoolTrace: law_is_a_pool_trace, core_step_is_a_pool_trace
- insPoolTrace_res_implies_f_zero: resolved_has_lent_nothing (on the chain), pool_trace_resolved (in the old model)
- buf_lp_share_conservation_noBadDebt_core: buffer_share
- core_buf_trace_preserves: buffer_stays_over_a_history
- law_of_insRel, law_of_resolveRel, law_kept, law_deposit, law_withdraw: helper: the cases of core_op_mktInsStepLaw.
  What each operation does to the insurance says wmain: OldFromNewInsurance.insurance_by_row

"No bad debt" was: the market's counter of bad debt paid does not rise. The counter is gone, by the user's decision. It
rose by exactly what the buffer paid for losses. So here it is: no Op 12 takes from this buffer. For every other
operation nothing is assumed, the page of Core proves it (`onlyOp12Pays`).
-/
set_option autoImplicit false

namespace OldFromNewShares
open LeanSVM LeanSVM.Verify Percolator Percolator.InsuranceModule.Rec
open Percolator.Insurance.Audit Percolator.Core.Audit Percolator.Core.Audit.Headline Percolator.Core.Audit.Never
open Percolator.Core.Proofs.Never Percolator.Insurance.Audit.ShareValue
open Percolator.Insurance.Proofs.ShareCore Percolator.Insurance.Proofs.ShareInsurance
open Percolator.Insurance.Proofs.ShareBuffer Percolator.Insurance.Proofs.ShareLoan

variable {ins core : Deployment} {k : Pubkey} {a b c c' : Chain}

/-! ### The insurance -/

/-- `ins_lp_share_conservation_unconditional_core`: lying and lent insurance per share does not fall, over any history
of both programs at whose end the market is there and not resolved. -/
theorem insurance_share (never : InsuranceNeverFalls) {es : List TxEntry} (was : Pooled ins core c k)
    (kind : (poolAt c k).poolKind = 0) (path : HistoryPath (AnyStep ins core) c es c') (start : Paired core c k)
    (end_ : Paired core c' k) (live : (marketOf c' k).status ≠ STATUS_RESOLVED) :
    let m := marketOf c k; let m' := marketOf c' k
    0 < shares c' k ∧ (m.insurance.toNat + m.insFronted.toNat) * shares c' k ≤
      (m'.insurance.toNat + m'.insFronted.toNat) * shares c k := by
  have kind' : (poolAt c' k).poolKind = 0 := by
    obtain ⟨_, ours⟩ := forUs_all path
    rw [(stays was ours).2.1]
    exact kind
  have fair := never ins core k c c' es was kind path end_ live
  unfold NoLess behind at fair
  rw [backing_paired start, backing_paired end_, ite_eq_left kind, ite_eq_left kind'] at fair
  exact fair

/-- The old model of an insurance pool: lying, lent, shares, resolved. -/
inductive InsPoolStep (maxFrontBps : Nat) : (Nat × Nat × Nat × Bool) → (Nat × Nat × Nat × Bool) → Prop
  | deposit (I F S amt m : Nat) (res : Bool) (hNav : 0 < I + F) (hM : m ≤ (amt * S) / (I + F)) :
      InsPoolStep maxFrontBps (I, F, S, res) (I + amt, F, S + m, res)
  | donate (I F S amt : Nat) (res : Bool) : InsPoolStep maxFrontBps (I, F, S, res) (I + amt, F, S, res)
  | withdraw (I F S b p : Nat) (res : Bool) (hLt : b < S) (hP : p ≤ (b * I) / S) :
      InsPoolStep maxFrontBps (I, F, S, res) (I - p, F, S - b, res)
  | fronting (I F S fromIns : Nat) (hLe : fromIns ≤ I) (hCap : (F + fromIns) * 10_000 ≤ (I + F) * maxFrontBps) :
      InsPoolStep maxFrontBps (I, F, S, false) (I - fromIns, F + fromIns, S, false)
  | repay (I F S rep : Nat) (res : Bool) (hLe : rep ≤ F) :
      InsPoolStep maxFrontBps (I, F, S, res) (I + rep, F - rep, S, res)
  | resolveSweep (I F S : Nat) (res : Bool) : InsPoolStep maxFrontBps (I, F, S, res) (I, 0, S, true)
abbrev InsPoolTrace (maxFrontBps : Nat) := Star (InsPoolStep maxFrontBps)

/-- `insPoolTrace_res_implies_f_zero`, in the old model. -/
theorem pool_trace_resolved {bps : Nat} {x y : Nat × Nat × Nat × Bool} (trace : InsPoolTrace bps x y)
    (start : x.2.2.2 = true → x.2.1 = 0) : y.2.2.2 = true → y.2.1 = 0 := by
  induction trace with
  | refl => exact start
  | snoc _ step ih =>
    cases step with
    | fronting => exact nofun
    | repay => exact fun r => by have := ih r; dsimp only at this ⊢; omega
    | resolveSweep => exact fun _ => rfl
    | _ => exact ih

/-- The same on the chain, over every history: a resolved market has lent nothing. -/
theorem resolved_has_lent_nothing {dex q : Pubkey} (reached : Reached Percolator.Core.program core c)
    (is : MarketOf c core.progId dex q) (resolved : (marketAt c q).status = STATUS_RESOLVED) :
    (marketAt c q).insFronted = 0 :=
  (((reached_sane opsStep reached).2 dex).2.2.1 q is).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 resolved

/-- What an instruction that the insurance's key does not sign does to the insurance: the old `MktInsStepLaw`. Where the
old one kept the sum exactly while lending, here the sum does not fall. That is enough for the old model. -/
def Law (m m' : Rec.Market) : Prop :=
  (m.status = STATUS_RESOLVED → m'.status = STATUS_RESOLVED) ∧
  (m'.status = STATUS_RESOLVED → m'.insFronted.toNat = 0 ∧ m.insurance.toNat ≤ m'.insurance.toNat) ∧
  (m'.status ≠ STATUS_RESOLVED → insurers m ≤ insurers m' ∧
    (m'.insFronted.toNat ≤ m.insFronted.toNat ∨ m'.insFronted.toNat * 10_000 ≤ insurers m' * m.maxFrontBps.toNat))

def state (m : Rec.Market) (shares : Nat) : Nat × Nat × Nat × Bool :=
  (m.insurance.toNat, m.insFronted.toNat, shares, decide (m.status = STATUS_RESOLVED))

theorem one {bps : Nat} {x y : Nat × Nat × Nat × Bool} (step : InsPoolStep bps x y) : InsPoolTrace bps x y :=
  .snoc (.refl x) step

/-- `core_mktInsStepLaw_refines_insPoolTrace`. -/
theorem law_is_a_pool_trace {m m' : Rec.Market} (law : Law m m') (S : Nat) :
    InsPoolTrace m.maxFrontBps.toNat (state m S) (state m' S) := by
  obtain ⟨stays, ended, open_⟩ := law
  unfold state
  generalize bps : m.maxFrontBps.toNat = cap at open_ ⊢
  generalize lies : m.insurance.toNat = I at ended open_ ⊢
  generalize lent : m.insFronted.toNat = F at open_ ⊢
  by_cases now : m'.status = STATUS_RESOLVED
  · obtain ⟨none, more⟩ := ended now
    rw [decide_eq_true now, none]
    refine .snoc (one (.resolveSweep _ _ _ _)) ?_
    have := InsPoolStep.donate (maxFrontBps := cap) I 0 S (m'.insurance.toNat - I) true
    rwa [Nat.add_sub_cancel' more] at this
  · have before : m.status ≠ STATUS_RESOLVED := fun r => now (stays r)
    rw [decide_eq_false now, decide_eq_false before]
    obtain ⟨sum, how⟩ := open_ now
    unfold insurers at sum how
    rw [lies, lent] at sum
    generalize m'.insurance.toNat = I' at sum how ⊢
    generalize m'.insFronted.toNat = F' at sum how ⊢
    by_cases less : F' ≤ F
    · have first := InsPoolStep.repay (maxFrontBps := cap) I F S (F - F') false (Nat.sub_le _ _)
      have second := InsPoolStep.donate (maxFrontBps := cap) (I + (F - F')) F' S (I' - (I + (F - F'))) false
      rw [Nat.sub_sub_self less] at first
      rw [Nat.add_sub_cancel' (by omega)] at second
      exact .snoc (one first) second
    · have limit := how.resolve_left less
      have first := InsPoolStep.donate (maxFrontBps := cap) I F S (I' + F' - (I + F)) false
      have second := InsPoolStep.fronting (maxFrontBps := cap) (I' + (F' - F)) F S (F' - F) (Nat.le_add_left _ _)
        (by rw [show F + (F' - F) = F' by omega, show I' + (F' - F) + F = I' + F' by omega]; exact limit)
      rw [show I + (I' + F' - (I + F)) = I' + (F' - F) by omega] at first
      rw [Nat.add_sub_cancel, show F + (F' - F) = F' by omega] at second
      exact .snoc (one first) second

/-- One instruction of Core on a chain that it can be in, for a market whose insurance has a key that does not sign. -/
theorem core_law (falls : InsuranceFallsOnlyByItsKey) (lends : LendsOnlyUpToTheLimit)
    (rules : AMarketStaysUntilItHasEnded) {dex q : Pubkey} {metas : List TxAccMeta} {sg : List Pubkey}
    {data : ByteArray} {calls : List CpiCall} (next : Next core dex a (.ours metas sg data calls) b)
    (was : MarketOf a core.progId dex q) (is : MarketOf b core.progId dex q)
    (key : (marketAt a q).insuranceAuth ≠ Pubkey.zero) (unsigned : (marketAt a q).insuranceAuth ∉ sg) :
    Law (marketAt a q) (marketAt b q) := by
  have reached' := reached_then next.1 (.entry next.2.2 (.nil _))
  obtain ⟨kept, up, most⟩ : OnlyMarketCounters (marketNow a q) (marketNow b q) ∧
      (marketNow a q).status ≤ (marketNow b q).status ∧ (marketNow b q).status ≤ STATUS_RESOLVED := by
    rcases rules core dex q a b _ next was with ⟨-, rest⟩ | ⟨-, gone⟩
    · exact rest
    · exact absurd (gone.symm.trans is.2.1) (by decide)
  have cap : (marketAt b q).maxFrontBps = (marketAt a q).maxFrontBps := by
    have now : marketAt b q = _ := kept
    rw [now]
    rfl
  have money := falls core dex q a b metas sg ⟨next.1.1, (reached_sane opsStep next.1).2 dex, data, calls, next.2.2⟩
    was fun _ => unsigned
  refine ⟨fun r => UInt8.le_antisymm most ?_, fun r => ⟨?_, money.2 r key⟩, fun open_ => ⟨money.1 open_, ?_⟩⟩
  · have r : (marketNow a q).status = STATUS_RESOLVED := r
    rw [r] at up
    exact up
  · rw [resolved_has_lent_nothing reached' is r]
    rfl
  · by_cases more : (marketAt a q).insFronted.toNat < (marketAt b q).insFronted.toNat
    · refine .inr ?_
      have bound := lends core dex q a b _ next was is more
      have bound := (Nat.le_div_iff_mul_le (by decide : 0 < BPS_DEN.toNat)).mp bound
      rw [← cap]
      exact Nat.le_trans bound (Nat.mul_le_mul_right _ (Nat.min_le_left _ _))
    · exact .inl (Nat.le_of_not_lt more)

/-- The Core case of `CompiledInsStep.combined`, down to the old model. -/
theorem core_step_is_a_pool_trace (falls : InsuranceFallsOnlyByItsKey)
    (lends : LendsOnlyUpToTheLimit) (rules : AMarketStaysUntilItHasEnded) {dex q : Pubkey} {metas : List TxAccMeta}
    {sg : List Pubkey} {data : ByteArray} {calls : List CpiCall}
    (next : Next core dex a (.ours metas sg data calls) b)
    (was : MarketOf a core.progId dex q) (is : MarketOf b core.progId dex q)
    (key : (marketAt a q).insuranceAuth ≠ Pubkey.zero) (unsigned : (marketAt a q).insuranceAuth ∉ sg) (S : Nat) :
    InsPoolTrace (marketAt a q).maxFrontBps.toNat (state (marketAt a q) S) (state (marketAt b q) S) :=
  law_is_a_pool_trace (core_law falls lends rules next was is key unsigned) S

/-! ### The buffer -/

/-- What the old theorems called "no bad debt": an Op 12 took nothing from the buffer of the pool `p`. -/
def NoBadDebt (core : Deployment) (p : Pool) (k : Pubkey) (r : CoreRun) : Prop :=
  ∀ data calls, EntryStep core r.before (.ours r.metas r.signers data calls) r.after →
    byteArrayRead data 0 = IxOp.liquidate → backing core p k r.before ≤ backing core p k r.after

theorem instruction_keeps {p : Pool} {metas : List TxAccMeta} {sg : List Pubkey} {data : ByteArray}
    {calls : List CpiCall} (reached : Reached Percolator.Core.program core a)
    (run : EntryStep core a (.ours metas sg data calls) b) (kind : p.poolKind ≠ 0) (real : k ≠ Pubkey.zero)
    (unsigned : k ∉ sg) (none : NoBadDebt core p k ⟨a, b, metas, sg⟩) : backing core p k a ≤ backing core p k b := by
  by_cases op : byteArrayRead data 0 = IxOp.liquidate
  · exact none data calls run op
  · exact onlyOp12Pays reached run kind real unsigned op

/-- `buf_lp_share_conservation_noBadDebt_core`: the buffer per share does not fall over any history of both programs in
which no Op 12 takes from it. -/
theorem buffer_share (never : BufferNeverFallsOtherwise) {es : List TxEntry} (was : Pooled ins core c k)
    (kind : (poolAt c k).poolKind ≠ 0)
    (path : HistoryPath (fun a e b => ∃ runs, Step ins core a e runs b ∧
      ∀ r ∈ runs, NoBadDebt core (poolAt a k) k r) c es c') : NoLess core c c' k := by
  refine never ins core k c c' es was kind ?_
  induction path with
  | nil => exact .nil _
  | entry step _ ih =>
    obtain ⟨runs, step, none⟩ := step
    obtain ⟨_, ours⟩ := forUs step
    obtain ⟨now, rules⟩ := pooled_then was ours (core_reached was.2.1 (forCore step))
    refine .entry ⟨runs, step, fun r mem unsigned => ?_⟩ (ih now (by rw [rules]; exact kind))
    obtain ⟨⟨_, first⟩, ⟨_, _, run⟩, _⟩ := between (forCore step) mem
    exact instruction_keeps (reached_then was.2.1 first) run kind
      (Percolator.Insurance.Proofs.ShareBuffer.real was) unsigned (none r mem)
  | reap _ ih =>
    obtain ⟨now, rules⟩ := pooled_then was (.reap (.nil _)) (reached_then was.2.1 (.reap (.nil _)))
    exact .reap (ih now (by rw [rules]; exact kind))
  | time slot accts _ ih =>
    obtain ⟨now, rules⟩ := pooled_then was (.time slot accts (.nil _))
      (reached_then was.2.1 (.time slot accts (.nil _)))
    exact .time slot accts (ih now (by rw [rules]; exact kind))

/-- `core_buf_trace_preserves`: over a history of Core that the buffer's key signs nothing in, and in which no Op 12
takes from the buffer, everything that the DEX's sentences assume stays true, and the buffer never drops. `p` names the
market by its address and number, as a pool does; no such pool has to exist. -/
theorem buffer_stays_over_a_history {p : Pool} {es : List TxEntry} (kind : p.poolKind ≠ 0)
    (real : k ≠ Pubkey.zero) (reached : Reached Percolator.Core.program core c)
    (path : HistoryPath (fun a e b => EntryStep core a e b ∧ ∀ metas sg data calls, e = .ours metas sg data calls →
      k ∉ sg ∧ NoBadDebt core p k ⟨a, b, metas, sg⟩) c es c')
    (start : PairedWith core p k c) (end_ : PairedWith core p k c') :
    Positions.Sane c' core.progId p.dex ∧ (marketAt c p.market).buffer ≤ (marketAt c' p.market).buffer := by
  suffices both : Reached Percolator.Core.program core c' ∧ backing core p k c ≤ backing core p k c' by
    refine ⟨(reached_sane opsStep both.1).2 p.dex, ?_⟩
    have le := both.2
    rw [backing_paired start, backing_paired end_, ite_eq_right kind, ite_eq_right kind] at le
    exact UInt64.le_iff_toNat_le.mpr le
  clear start end_
  induction path with
  | nil => exact ⟨reached, Nat.le_refl _⟩
  | @entry _ _ _ e _ step _ ih =>
    obtain ⟨step, quiet⟩ := step
    obtain ⟨there, rest⟩ := ih (reached_then reached (.entry step (.nil _)))
    refine ⟨there, Nat.le_trans ?_ rest⟩
    cases e with
    | ours metas sg data calls =>
      obtain ⟨unsigned, none⟩ := quiet _ _ _ _ rfl
      exact instruction_keeps reached step kind real unsigned none
    | other q => exact backing_quiet reached (quiet_other reached.2.1 step)
  | reap _ ih =>
    obtain ⟨there, rest⟩ := ih (reached_then reached (.reap (.nil _)))
    exact ⟨there, Nat.le_trans (backing_quiet reached (quiet_reap reached.2.1)) rest⟩
  | time slot accts _ ih =>
    obtain ⟨there, rest⟩ := ih (reached_then reached (.time slot accts (.nil _)))
    exact ⟨there, Nat.le_trans (backing_quiet reached (quiet_time accts)) rest⟩

end OldFromNewShares

/-! Nothing assumed: the sentences of the pages, applied to their proofs. -/
namespace OldFromNewShares.Proved
open Percolator.Insurance.Proofs Percolator.Core.Proofs
def insurance_share := @OldFromNewShares.insurance_share (never := ShareInsurance.insuranceNeverFalls)
def buffer_share := @OldFromNewShares.buffer_share (never := ShareBuffer.bufferNeverFallsOtherwise)
def core_step := @OldFromNewShares.core_step_is_a_pool_trace (falls := Insurers.insuranceFallsOnlyByItsKey_holds)
  (lends := Lend.lendsOnlyUpToTheLimit) (rules := MarketEach.aMarketStaysUntilItHasEnded)
#print axioms insurance_share
#print axioms buffer_share
#print axioms core_step
end OldFromNewShares.Proved
#print axioms OldFromNewShares.buffer_stays_over_a_history
