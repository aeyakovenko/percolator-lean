import Percolator.Core.Proofs.BufferRows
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
- ins_lp_share_conservation, ins_lp_share_conservation_compiled: insurance_share, and for all holders together claims,
  receipts_claims
- CompiledInsStep.combined: core_law for an instruction of Core; a deposit: OldDepositRow.pool_step (next to this file);
  a withdrawal: DeriveWithdraw.is_a_pool_step (wip-w185/DeriveOldWithdraw.lean)
- core_mktInsStepLaw_refines_insPoolTrace: law_is_a_pool_trace, core_step_is_a_pool_trace
- insPoolTrace_res_implies_f_zero: resolved_has_lent_nothing (on the chain), pool_trace_resolved (in the old model)
- buf_lp_share_conservation_noBadDebt_core: buffer_share
- core_buf_trace_preserves: buffer_stays_over_a_history
- law_of_insRel, law_of_resolveRel: core_law (any instruction, resolving included)
- law_kept, law_deposit, law_withdraw: wmain: OldFromNewInsurance.insurance_by_row (`Stays`, Op 8, Op 9)

"No bad debt" was: the market's counter of bad debt paid does not rise. The counter is gone, by the user's decision. It
rose by exactly what the buffer paid for broke positions. So here it is: no Op 12 finds a broke position in this market
(`NoBadDebt`). For every other operation nothing is assumed: none of them takes from a buffer without its key.
If somebody is broke, the buffer pays at most the losses: sentence 4 of the page.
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

/-- The parts of all real receipts of a pool together are at most what is behind it, in any state of any history. -/
theorem receipts_claims (history : HistoryPromises) (was : Pooled ins core c k) (receipts : List Pubkey)
    (distinct : receipts.Nodup) (of : ∀ r ∈ receipts, IsReceipt c ins.progId r ∧ (receiptAt c r).pool = k) :
    ((receipts.map fun r => (receiptAt c r).shares.toNat).map fun mine =>
      mine * behind core c k / shares c k).sum ≤ behind core c k := by
  refine claims _ _ _ ?_
  rcases (history.1 ins c k receipts was.1 was.2.2.2.1 distinct of).1 with some_ | ⟨-, none_⟩
  · exact Nat.le_trans (Nat.le_add_right _ _) some_
  · exact Nat.le_trans (Nat.le_of_eq none_) (Nat.zero_le _)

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

/-- What the old theorems called "no bad debt", said of the chain before the instruction `r` of Core: if it is an Op 12,
no position that it looks at in the market of the pool `p` is broke. (`Broke`, on Core's portfolio page: the loss is
more than the unpaid gain, the lock and the owner's free money.) -/
def NoBadDebt (core : Deployment) (p : Pool) (r : CoreRun) : Prop :=
  ∀ d : PortfolioText.Call IxOp.liquidate, d.c = r.before → d.pid = core.progId → d.metas = r.metas →
    d.sg = r.signers → d.ok → ∀ l ∈ d.mine, l.market = p.market → ¬ d.Broke l

open Percolator.Core.Proofs in
/-- An Op 12 that finds nobody broke in this market takes nothing from its buffer. -/
theorem op12_leaves (r : PortfolioText.Call IxOp.liquidate) (ok : r.ok) {dex q : Pubkey}
    (sane : Positions.Sane r.c r.pid dex) (is : MarketOf r.c r.pid dex q)
    (none : ∀ l ∈ r.mine, l.market = q → ¬ r.Broke l) :
    (marketAt r.c q).buffer.toNat ≤ (marketAt r.committed q).buffer.toNat := by
  obtain ⟨only, -, -⟩ := PortfolioRan.onlyTheseAccounts r (.inr rfl) ok
  by_cases mine : q ∈ r.portfolio.key :: r.markets.map (·.key)
  case neg =>
    rw [show marketAt r.committed q = marketAt r.c q from
      congrArg (fun x : ChainAcct => Rec.Market.readBytes x.data) (only q mine)]
    exact Nat.le_refl _
  obtain ⟨f, -⟩ := PortfolioAttempt.facts Percolator.Core.Impl.PortfolioProgram.closeBroken.wellFormed r
    (PortfolioRan.close_ran ok)
  rcases List.mem_cons.mp mine with first | listed
  · exact absurd (f.pfl.2.1.symm.trans (first ▸ is.2.1)) (by decide)
  obtain ⟨account, inside, same_⟩ := List.mem_map.mp listed
  have same : r.dex.key = dex := (f.market account inside).1.2.2.2.symm.trans (same_ ▸ is.2.2.2)
  have happened : r.Happened := ⟨ok, same ▸ sane⟩
  obtain ⟨l, member, market⟩ := List.mem_map.mp
    ((PortfolioRan.wholePortfolio r (.inr rfl) happened).2.2.1.mem_iff.mp listed)
  have paid := (PortfolioMoney.marketMoney r (.inr rfl) happened l member).2.2.2.1
  have nothing : r.missing l = 0 := Nat.eq_zero_of_not_pos (none l member market)
  simp only [PortfolioText.Call.m, market, nothing, Nat.zero_min, Nat.add_zero] at paid
  by_cases gone : (r.after.acctOrEmpty q).data.size = 0
  · have empty : marketAt r.after q = Rec.Market.readBytes ByteArray.empty := by
      unfold marketAt
      rw [ByteArray.size_eq_zero_iff.mp gone]
    have zero : (Rec.Market.readBytes ByteArray.empty).buffer.toNat = 0 := by decide
    rw [← paid, empty, zero]
    exact Nat.zero_le _
  · rw [show marketAt r.committed q = marketAt r.after q from
      congrArg (fun x : ChainAcct => Rec.Market.readBytes x.data) (Pays.committed_after ok gone)]
    exact Nat.le_of_eq paid.symm

/-- Any instruction of Core that the pool does not sign, if it is no Op 12 that finds somebody broke in the market. -/
theorem instruction_keeps {p : Pool} {metas : List TxAccMeta} {sg : List Pubkey} {data : ByteArray}
    {calls : List CpiCall} (reached : Reached Percolator.Core.program core a)
    (run : EntryStep core a (.ours metas sg data calls) b) (kind : p.poolKind ≠ 0) (real : k ≠ Pubkey.zero)
    (unsigned : k ∉ sg) (none : NoBadDebt core p ⟨a, b, metas, sg⟩) : backing core p k a ≤ backing core p k b := by
  by_cases op : byteArrayRead data 0 = IxOp.liquidate
  case neg => exact onlyOp12Pays reached run kind real unsigned op
  by_cases is : PairedWith core p k a
  case neg =>
    rw [backing_unpaired is]
    exact Nat.zero_le _
  rcases paired_run reached run is with ⟨still, -⟩ | ⟨ended, -⟩
  case inr =>
    rw [ended_empty reached is ended]
    exact Nat.zero_le _
  rw [backing_paired is, backing_paired still, ite_eq_right kind, ite_eq_right kind]
  refine Percolator.Core.Proofs.Pays.of_call (op := IxOp.liquidate) Percolator.Core.itself
    (Q := fun x => (marketAt a p.market).buffer.toNat ≤ (marketAt x p.market).buffer.toNat) reached.1 op run
    fun d ok pid chain metas_ signers => ?_
  let r : PortfolioText.Call IxOp.liquidate :=
    { d with enough := Percolator.Core.Proofs.PortfolioRan.close_count ok }
  have sane := (reached_sane opsStep reached).2 p.dex
  have keeps := op12_leaves r ok (dex := p.dex) (q := p.market)
    (by rwa [show r.pid = _ from pid, show r.c = _ from chain])
    (by rw [show r.pid = _ from pid, show r.c = _ from chain]; exact is.1) (none r chain pid metas_ signers ok)
  rwa [show r.c = a from chain] at keeps

/-- `buf_lp_share_conservation_noBadDebt_core`: the buffer per share does not fall over any history of both programs in
which no Op 12 finds somebody broke in the pool's market. -/
theorem buffer_share (never : BufferNeverFallsOtherwise) {es : List TxEntry} (was : Pooled ins core c k)
    (kind : (poolAt c k).poolKind ≠ 0)
    (path : HistoryPath (fun a e b => ∃ runs, Step ins core a e runs b ∧
      ∀ r ∈ runs, NoBadDebt core (poolAt a k) r) c es c') : NoLess core c c' k := by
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
finds somebody broke in the market, everything that the DEX's sentences assume stays true, and the buffer never drops.
`p` names the market by its address and number, as a pool does; no such pool has to exist. -/
theorem buffer_stays_over_a_history {p : Pool} {es : List TxEntry} (kind : p.poolKind ≠ 0)
    (real : k ≠ Pubkey.zero) (reached : Reached Percolator.Core.program core c)
    (path : HistoryPath (fun a e b => EntryStep core a e b ∧ ∀ metas sg data calls, e = .ours metas sg data calls →
      k ∉ sg ∧ NoBadDebt core p ⟨a, b, metas, sg⟩) c es c')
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
