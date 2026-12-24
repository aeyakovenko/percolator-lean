import Percolator.Core.Proofs.RowTables
import Percolator.Insurance.Proofs.ShareInsurance

/-! The old promises about the value of a share over a history (PromiseInsuranceLp, PromiseCoreMktInsLaw at 2e9683bc^,
AbstractInsuranceSpecs) from `ShareValue.Promises`, `HistoryPromises` and Core's pages.

* `conserved`: `ins_lp_share_conservation`, `_compiled` and `_unconditional_core`, over real histories of both programs.
* `claims`, `receipts_claims`: its last part. The parts of all holders together are at most what is there, the other
  one speaks of the real receipts.
* `core_refines`: `core_mktInsStepLaw_refines_insPoolTrace`, for one instruction of Core.
* `no_loan_when_resolved`: `insPoolTrace_res_implies_f_zero`.
* `buffer_conserved`: `buf_lp_share_conservation_noBadDebt_core`. The market no longer counts
  the bad debt that was paid, so "no bad debt was paid" is now "no position of the calls lost more than its own
  money". -/
set_option autoImplicit false
namespace DeriveShareValue
open LeanSVM LeanSVM.Verify Percolator Percolator.InsuranceModule.Rec Percolator.Insurance.Audit
open Percolator.Core.Audit Percolator.Core.Audit.Headline Percolator.Insurance.Audit.ShareValue

variable {ins core : Deployment} {k : Pubkey} {c c' : Chain} {es : List TxEntry}

/-! ### Insurance over a history -/

theorem div_add_div_le (x y s : Nat) : x / s + y / s ≤ (x + y) / s := by
  rcases Nat.eq_zero_or_pos s with rfl | pos
  · simp
  · refine (Nat.le_div_iff_mul_le pos).mpr ?_
    have hx := Nat.div_mul_le_self x s
    have hy := Nat.div_mul_le_self y s
    rw [Nat.add_mul]
    omega

/-- The parts of all holders together are at most what is there. -/
theorem claims (all total : Nat) (holders : List Nat) (fits : holders.sum ≤ total) :
    (holders.map fun mine => mine * all / total).sum ≤ all := by
  suffices h : (holders.map fun mine => mine * all / total).sum ≤ holders.sum * all / total from
    Nat.le_trans h (Nat.div_le_of_le_mul (Nat.mul_le_mul_right all fits))
  clear fits
  induction holders with
  | nil => simp
  | cons mine rest ih =>
    simp only [List.map_cons, List.sum_cons, Nat.add_mul]
    exact Nat.le_trans (Nat.add_le_add_left ih _) (div_add_div_le _ _ _)

/-- `(I₀ + F₀) * S ≤ (I + F) * S₀`, and `S > 0`: from any state to any later one that is not resolved. -/
theorem conserved (page : ShareValue.Promises) (was : Pooled ins core c k) (kind : (poolAt c k).poolKind = 0)
    (path : HistoryPath (AnyStep ins core) c es c') (before : Paired core c k) (after : Paired core c' k)
    (live : (marketOf c' k).status ≠ STATUS_RESOLVED) :
    0 < shares c' k ∧ insurers (marketOf c k) * shares c' k ≤ insurers (marketOf c' k) * shares c k := by
  obtain ⟨some_, value⟩ := page.1 ins core k c c' es was kind path after live
  have rules := (page.2.2.2.2.2 ins core k c c' was).1 ⟨es, path⟩
  have kind' : (poolAt c' k).poolKind = 0 := by
    rw [rules]
    exact kind
  unfold behind at value
  rw [Insurance.Proofs.ShareCore.backing_paired before, Insurance.Proofs.ShareCore.backing_paired after,
    ite_eq_left kind, ite_eq_left kind'] at value
  exact ⟨some_, value⟩

/-- The same for the real receipts of a pool, in any state of any history. -/
theorem receipts_claims (history : HistoryPromises) (was : Pooled ins core c k) (receipts : List Pubkey)
    (distinct : receipts.Nodup) (of : ∀ r ∈ receipts, IsReceipt c ins.progId r ∧ (receiptAt c r).pool = k) :
    ((receipts.map fun r => (receiptAt c r).shares.toNat).map fun mine =>
      mine * behind core c k / shares c k).sum ≤ behind core c k := by
  refine claims _ _ _ ?_
  rcases (history.1 ins c k receipts was.1 was.2.2.2.1 distinct of).1 with some_ | ⟨-, none_⟩
  · exact Nat.le_trans (Nat.le_add_right _ _) some_
  · exact Nat.le_trans (Nat.le_of_eq none_) (Nat.zero_le _)

/-! ### One instruction of Core on the old ledger -/

/-- Cash, what is lent, shares, resolved. -/
abbrev Ledger := Nat × Nat × Nat × Bool
/-- The old `InsPoolStep`, unchanged. -/
inductive PoolStep (bps : Nat) : Ledger → Ledger → Prop
  | deposit (I F S amt m : Nat) (res : Bool) (nav : 0 < I + F) (most : m ≤ amt * S / (I + F)) :
      PoolStep bps (I, F, S, res) (I + amt, F, S + m, res)
  | donate (I F S amt : Nat) (res : Bool) : PoolStep bps (I, F, S, res) (I + amt, F, S, res)
  | withdraw (I F S b p : Nat) (res : Bool) (lt : b < S) (most : p ≤ b * I / S) :
      PoolStep bps (I, F, S, res) (I - p, F, S - b, res)
  | fronting (I F S x : Nat) (le : x ≤ I) (cap : (F + x) * 10000 ≤ (I + F) * bps) :
      PoolStep bps (I, F, S, false) (I - x, F + x, S, false)
  | repay (I F S rep : Nat) (res : Bool) (le : rep ≤ F) : PoolStep bps (I, F, S, res) (I + rep, F - rep, S, res)
  | resolveSweep (I F S : Nat) (res : Bool) : PoolStep bps (I, F, S, res) (I, 0, S, true)
inductive PoolTrace (bps : Nat) : Ledger → Ledger → Prop
  | refl (a : Ledger) : PoolTrace bps a a
  | snoc {a b d : Ledger} (path : PoolTrace bps a b) (step : PoolStep bps b d) : PoolTrace bps a d

/-- The market `m` with `S` shares on that ledger. -/
def ledger (m : Rec.Market) (S : Nat) : Ledger :=
  (m.insurance.toNat, m.insFronted.toNat, S, decide (m.status = STATUS_RESOLVED))

variable {a b : Chain} {p : Pool}

/-- A resolved market has lent nothing, in every state that Core can be in. -/
theorem no_loan_when_resolved (reached : Reached Percolator.Core.program core a) (is : PairedWith core p k a)
    (resolved : (marketAt a p.market).status = STATUS_RESOLVED) : (marketAt a p.market).insFronted.toNat = 0 :=
  congrArg UInt64.toNat (Insurance.Proofs.ShareLoan.no_loan reached is resolved)

/-- A loan that comes back, and money that somebody adds. -/
theorem back (bps I F S I' F' : Nat) (less : F' ≤ F) (sum : I + F ≤ I' + F') :
    PoolTrace bps (I, F, S, false) (I', F', S, false) := by
  have one := PoolStep.repay (bps := bps) I F S (F - F') false (Nat.sub_le _ _)
  have two := PoolStep.donate (bps := bps) (I + (F - F')) F' S (I' - (I + (F - F'))) false
  rw [Nat.sub_sub_self less] at one
  rw [Nat.add_sub_cancel' (by omega)] at two
  exact .snoc (.snoc (.refl _) one) two

/-- Money that somebody adds, and then a loan within the limit. -/
theorem lend (bps I F S I' F' : Nat) (more : F < F') (sum : I + F ≤ I' + F') (cap : F' * 10000 ≤ (I' + F') * bps) :
    PoolTrace bps (I, F, S, false) (I', F', S, false) := by
  have one := PoolStep.donate (bps := bps) I F S (I' + F' - (I + F)) false
  have total : I + (I' + F' - (I + F)) = I' + (F' - F) := by omega
  rw [total] at one
  have two := PoolStep.fronting (bps := bps) (I' + (F' - F)) F S (F' - F) (Nat.le_add_left _ _) (by
    rw [show F + (F' - F) = F' by omega, show I' + (F' - F) + F = I' + F' by omega]
    exact cap)
  rw [Nat.add_sub_cancel, show F + (F' - F) = F' by omega] at two
  exact .snoc (.snoc (.refl _) one) two

theorem within (lent sum most bps : Nat) (cap : lent ≤ min sum most * bps / BPS_DEN.toNat) :
    lent * 10000 ≤ sum * bps :=
  Nat.le_trans (Nat.mul_le_of_le_div _ _ _ cap) (Nat.mul_le_mul_right _ (Nat.min_le_left _ _))

theorem still_resolved {e : TxEntry} (reached : Reached Percolator.Core.program core a) (run : EntryStep core a e b)
    (is : PairedWith core p k a) (still : PairedWith core p k b)
    (was : (marketAt a p.market).status = STATUS_RESOLVED) : (marketAt b p.market).status = STATUS_RESOLVED := by
  have each := Core.Proofs.MarketEach.marketOpSteps
  have next := Insurance.Proofs.ShareCore.reached_then reached (.entry run (.nil _))
  rcases (Core.Proofs.Never.marketsLast_entry each reached (Core.Proofs.Never.reached_statuses each reached) run).stays
    _ _ is.1 with ⟨-, -, up, -⟩ | ⟨-, gone⟩
  · exact Insurance.Proofs.ShareInsurance.resolved_after next still up was
  · exact absurd (gone.symm.trans still.1.2.1) (by decide)

/-- An instruction of Core that the pool does not sign moves the ledger only by its steps: somebody adds money, a loan
    within the limit, a loan that comes back, or the resolving that writes it off. -/
theorem core_refines {metas : List TxAccMeta} {sg : List Pubkey} {data : ByteArray} {calls : List CpiCall}
    (reached : Reached Percolator.Core.program core a) (run : EntryStep core a (.ours metas sg data calls) b)
    (kind : p.poolKind = 0) (real : k ≠ Pubkey.zero) (unsigned : k ∉ sg) (is : PairedWith core p k a)
    (still : PairedWith core p k b) (isDex : DexOf a core.progId p.dex) (S : Nat) :
    PoolTrace (marketAt a p.market).maxFrontBps.toNat (ledger (marketAt a p.market) S)
      (ledger (marketAt b p.market) S) := by
  have sane := (Core.Proofs.Never.reached_sane Core.Proofs.Never.opsStep reached).2 p.dex
  have key : (marketAt a p.market).insuranceAuth = k := by
    have := is.2.2
    rwa [ite_eq_left kind] at this
  obtain ⟨open_, resolved⟩ := Core.Proofs.Insurers.insuranceFallsOnlyByItsKey_holds core p.dex p.market a b metas sg
    ⟨reached.1, sane, data, calls, run⟩ is.1 fun _ => key ▸ unsigned
  unfold ledger
  by_cases now : (marketAt b p.market).status = STATUS_RESOLVED
  · have cash := resolved now (key ▸ real)
    have next := Insurance.Proofs.ShareCore.reached_then reached (.entry run (.nil _))
    rw [decide_eq_true now, no_loan_when_resolved next still now]
    have step := PoolStep.donate (bps := (marketAt a p.market).maxFrontBps.toNat) (marketAt a p.market).insurance.toNat
      0 S ((marketAt b p.market).insurance.toNat - (marketAt a p.market).insurance.toNat) true
    rw [Nat.add_sub_cancel' cash] at step
    exact .snoc (.snoc (.refl _) (.resolveSweep _ _ _ _)) step
  · have notBefore : (marketAt a p.market).status ≠ STATUS_RESOLVED := fun was =>
      now (still_resolved reached run is still was)
    have sum := open_ now
    unfold insurers at sum
    rw [decide_eq_false now, decide_eq_false notBefore]
    by_cases more : (marketAt a p.market).insFronted.toNat < (marketAt b p.market).insFronted.toNat
    · have cap := Core.Proofs.Lend.lendsOnlyUpToTheLimit core p.dex p.market a b _ ⟨reached, isDex, run⟩ is.1 still.1
        more
      have rate : (marketAt b p.market).maxFrontBps = (marketAt a p.market).maxFrontBps := by
        rcases Insurance.Proofs.ShareCore.paired_run reached run is with ⟨-, rules⟩ | ⟨-, gone⟩
        · rw [show marketAt b p.market = _ from rules]
        · exact absurd (gone.symm.trans still.1.2.1) (by decide)
      exact lend _ _ _ _ _ _ more sum (within _ _ _ _ (rate ▸ show (marketAt b p.market).insFronted.toNat ≤
        min ((marketAt b p.market).insurance.toNat + (marketAt b p.market).insFronted.toNat) Positions.most *
          (marketAt b p.market).maxFrontBps.toNat / BPS_DEN.toNat from cap))
    · exact back _ _ _ _ _ _ (Nat.not_lt.mp more) sum

/-! ### Buffer over a history -/

/-- One step of both programs in which no position of the calls lost more than its own money. -/
def NoBadDebt (ins core : Deployment) (k : Pubkey) (a : Chain) (e : TxEntry) (b : Chain) : Prop :=
  ∃ runs, ShareValue.Step ins core a e runs b ∧ (runs.map (lostBeyond core (poolAt a k))).sum = 0

theorem rules_kind {p q : Pool} {n : UInt64} (rules : q = { p with totalShares := n }) (kind : p.poolKind ≠ 0) :
    q.poolKind ≠ 0 := by
  rw [rules]
  exact kind

open Insurance.Proofs.ShareBuffer Insurance.Proofs.ShareCore Core.Proofs.Never in
theorem buffer_conserved (page : ShareValue.Promises) (was : Pooled ins core c k) (kind : (poolAt c k).poolKind ≠ 0)
    (path : HistoryPath (NoBadDebt ins core k) c es c') : NoLess core c c' k := by
  induction path with
  | nil => exact noLess_refl was.2.2.2.2.2.2
  | entry one _ ih =>
    obtain ⟨runs, step, none_⟩ := one
    obtain ⟨_, ours⟩ := forUs step
    obtain ⟨now, rules⟩ := pooled_then was ours (core_reached was.2.1 (forCore step))
    refine noLess_trans ?_ (ih now (rules_kind rules kind))
    rcases page.2.2.2.1 ins core k _ _ _ runs was kind step with fine | ⟨fewer, paid⟩
    · exact fine
    · rw [none_] at paid
      exact noLess_of now.2.2.2.2.2.2 fewer paid
  | reap _ ih =>
    obtain ⟨now, rules⟩ := pooled_then was (.reap (.nil _)) (reached_then was.2.1 (.reap (.nil _)))
    exact noLess_trans (noLess_quiet was (.reap (.nil _)) (quiet_reap was.2.1.2.1))
      (ih now (rules_kind rules kind))
  | time slot accts _ ih =>
    obtain ⟨now, rules⟩ := pooled_then was (.time slot accts (.nil _))
      (reached_then was.2.1 (.time slot accts (.nil _)))
    exact noLess_trans (noLess_quiet was (.time slot accts (.nil _)) (quiet_time accts))
      (ih now (rules_kind rules kind))

#print axioms conserved
#print axioms receipts_claims
#print axioms core_refines
#print axioms no_loan_when_resolved
#print axioms buffer_conserved
end DeriveShareValue
