import LeanSVM.Verify.PromiseHandler
import Percolator.Core.Audit.Headline
import Percolator.Insurance.Audit.InsuranceCancel
import Percolator.Insurance.Audit.InsuranceClose
import Percolator.Insurance.Audit.InsuranceForfeit
import Percolator.Insurance.Audit.InsuranceWithdraw

/-
The old promises of `Request`, `CancelWithdraw`, `CloseReceipt` and of the withdrawal that pays nothing
(`Percolator/Verify/PromiseInsBufDelayedExitFwd.lean`, `PromiseInsBufWithdrawCpi.lean`), from the new promises.
Refusals keep "nothing changes"; the error codes are not kept (the port may change them).

alias_error: Cancel.OnlyAndAlwaysIfAllowed, CloseReceipt.OnlyAndAlwaysIfAllowed, Request.OnlyAndAlwaysIfAllowed
alias_rollback: Attempt.refused
extra_error: Cancel.ExactlyThisManyAccounts, CloseReceipt.ExactlyThisManyAccounts, Request.ExactlyThisManyAccounts
close_alias: CloseReceipt.OnlyAndAlwaysIfAllowed
close_refines: CloseReceipt.OnlyAndAlwaysIfAllowed, CloseReceipt.ReceiptIsGone
cancel_record: Cancel.RequestIsGone, Cancel.NothingElse
ins_buf_cancel_exists: Cancel.OnlyAndAlwaysIfAllowed, Cancel.RequestIsGone
request_record: Request.IsQueued, Request.NothingElse
ins_buf_request_withdraw_exists: Request.OnlyAndAlwaysIfAllowed, Request.IsQueued
alias_checked: weaker: the statement about the pinned ELF is left to the certification of the new program
cancel_checked: weaker: as alias_checked
request_checked: weaker: as alias_checked
close_checked: weaker: as alias_checked
withdraw_zero_checked: weaker: as alias_checked
handleWithdrawK_rejects_below_minPayout: never_below_least
withdraw_reaped_zero: replaced by decision 5 (user, 2026-12-24): a withdrawal that pays nothing is refused
withdraw_zero_refines: replaced by decision 5 (user, 2026-12-24): a withdrawal that pays nothing is refused
withdraw_zero_enabled_iff: replaced by decision 5 (user, 2026-12-24): a withdrawal that pays nothing is refused
withdraw_zero_ledger: replaced by decision 5 (user, 2026-12-24): a withdrawal that pays nothing is refused
reaped_market_burn_and_close: replaced by decision 5: shares are kept; forfeit_then_close is the way out
reaped_market_withdraw_close_trace: replaced by decision 5; its history part is covered_in_every_history
InsExitStep.toLedgerTrace: covered_in_every_history
InsExitTrace.toLedgerTrace: covered_in_every_history
patch_u32_disjoint: helper: a step of reaped_market_burn_and_close and cancel_request_withdraw_close_trace
patch_pk_disjoint: helper: a step of reaped_market_burn_and_close and cancel_request_withdraw_close_trace

The handler-level statements about `Withdraw`, `Deposit` and `InitPool` (`AbstractInsuranceSpecs`,
`PromiseInsuranceTxSpecs`, `PromiseCompBackwardSafety`). `DeriveWithdraw.*` is in `DeriveOldWithdraw.lean`, `OldDepositRow.*`
in `wip-wdead/derive/`.

compiled_insWithdraw_refines_gen: DeriveWithdraw.cash_only_and_bounds
tx_insWithdraw_refines_gen: DeriveWithdraw.cash_only_and_bounds
compiled_withdraw_timer_gate: DeriveWithdraw.cash_only_and_bounds
tx_withdraw_consumes_pending: DeriveWithdraw.cash_only_and_bounds
insuranceModule_withdrawK_payout_requires_live_matching_marketId: DeriveWithdraw.asks_for_the_payout
compiled_insWithdraw_refines_insPoolStep: DeriveWithdraw.is_a_pool_step
handleWithdrawK_minPayout_enforced: never_below_least
insuranceModule_withdrawK_mismatched_marketId_zero_payout_no_cpi: replaced by decision 5 (user, 2026-12-24): a withdrawal that pays nothing is refused
withdraw_exact_payout_nonzero: DeriveReduce.payout_nonzero (wip-w143/derive/Reduce.lean, origin/w143-derive 4e3c523a)
tx_withdraw_mktCallerWritable: market_writable
tx_insDeposit_refines_gen: OldDepositRow.deposit_does, OldDepositRow.fair_price, OldDepositRow.nothing_lent
insuranceModule_initPool_enforces_rent_floor_168: InitPoolCall.PayerPaysTheRent (the rent in force, not a fixed floor)

Proof steps of the old code, each with an old statement that uses it (searched in the old files):

Kit.withdrawPost: helper: a step of compiled_withdraw_live_binds_marketId and insuranceModule_withdrawK_payout_requires_live_matching_marketId
Kit.cappedPayout: helper: a step of compiled_withdraw_live_binds_marketId and insuranceModule_withdrawK_payout_requires_live_matching_marketId
Kit.withdrawLayoutAfterWrites: helper: a step of compiled_withdraw_live_binds_marketId and insuranceModule_withdrawK_payout_requires_live_matching_marketId
Kit.signedWithdrawal: helper: a step of compiled_withdraw_live_binds_marketId and insuranceModule_withdrawK_payout_requires_live_matching_marketId
Kit.withdrawComputeEval_ok: helper: a step of handleWithdrawK_minPayout_enforced
Kit.withdrawKPeel: helper: a step of handleWithdrawK_minPayout_enforced
Kit.withdrawalRun: helper: a step of compiled_withdraw_live_binds_marketId and insuranceModule_withdrawK_payout_requires_live_matching_marketId
compiled_withdraw_consumes_pending: DeriveWithdraw.cash_only_and_bounds
insPoolTrace_res_implies_f_zero:
  helper of ins_lp_share_conservation_unconditional_core: `wip-wdead/derive/ShareValueOld.lean`
core_mktInsStepLaw_refines_insPoolTrace:
  helper of ins_lp_share_conservation_unconditional_core: `wip-wdead/derive/ShareValueOld.lean`
matching_of_pos_payout: helper: a step of withdraw_cpi_settled
distinct10_of_prefix: helper: a step of delayed_settlement_of_ledger
withdraw_cpi_writeback: helper: a step of withdraw_cpi_validates
InsExitStep.preserves_ledgerFunds: helper: a step of cancel_request_withdraw_close_trace (every account funded, wrapped SOL backed)
InsExitStep.slot_mono: helper: a step of cancel_request_withdraw_close_trace
InsExitTrace.preserves_ledgerFunds: helper: a step of cancel_request_withdraw_close_trace (every account funded, wrapped SOL backed)
InsExitTrace.slot_mono: helper: a step of cancel_request_withdraw_close_trace
clock_at: helper: a step of cancel_record and request_record
cancel_verified: helper: a step of ins_buf_cancel_exists
cancel_refines: helper: a step of cancel_checked
packet_of: helper: a step of ins_buf_cancel_exists
request_dispatch: helper: a step of request_record
request_verified: helper: a step of request_checked
request_refines: helper: a step of request_checked
request_forward: helper: a step of ins_buf_request_withdraw_exists
ins_buf_request_matures_after_delay: helper: a step of delayed_settlement_of_ledger
ins_buf_cancel_and_rerequest_exists: helper: a step of cancel_request_withdraw_close_trace
close_at: helper: a step of close_refines
close_verified: helper: a step of close_refines
close_same: helper: a step of close_refines
close_commits: helper: a step of reaped_market_burn_and_close
close_step_reaped: helper: a step of reaped_market_burn_and_close
close_rent_reclaimed: helper: a step of reaped_market_burn_and_close
close_step_ledger: helper: a step of reaped_market_burn_and_close
withdraw_route: helper: a step of handleWithdrawK_rejects_below_minPayout
withdraw_zero_verified: helper: a step of withdraw_zero_refines
tx_withdraw_timer_gate: DeriveWithdraw.cash_only_and_bounds
tx_buffer_pool_withdraw_cpi_op25: DeriveWithdraw.asks_for_the_payout
law_of_insRel: helper: a step of core_op_mktInsStepLaw
law_of_resolveRel: helper: a step of core_op_mktInsStepLaw
law_kept: helper: a step of core_op_mktInsStepLaw
law_deposit: helper: a step of core_op_mktInsStepLaw
law_withdraw: helper: a step of core_op_mktInsStepLaw
bufLaw_kept: helper: a step of core_op_mktInsStepLaw
bufLaw_deposit: helper: a step of core_op_mktInsStepLaw
bufLaw_withdraw: helper: a step of core_op_mktInsStepLaw
market_post: helper: a step of core_op_mktInsStepLaw
core_op_mktStepLaws: helper: a step of core_op_mktInsStepLaw
core_dispatch_mktStepLaws: helper: a step of core_op_mktInsStepLaw
core_dispatch_buf_drop_only_authed_or_badDebt: helper of core_buf_trace_preserves: `wip-wdead/derive/ShareValueOld.lean`
-/
set_option autoImplicit false

namespace Percolator.Insurance.Derive.ExitOps
open LeanSVM LeanSVM.Verify Percolator Percolator.InsuranceModule Percolator.Insurance.Audit

theorem never_below_least (new : Withdraw.Promises) {kind : PoolKind} (d : Withdraw kind) (ok : d.ok) :
    0 < d.least ∧ d.least ≤ d.payout := ((new.1.2 d).1 ok).2.2.2

theorem market_writable (new : Withdraw.Promises) {kind : PoolKind} (d : Withdraw kind) (ok : d.ok) :
    d.mkt.writable := by
  obtain ⟨⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, writes, _⟩, _⟩ := (new.1.2 d).1 ok
  exact writes.2.2.1

/-- A market that was closed: the owner forfeits, and closing the receipt then works and pays its lamports back. -/
theorem forfeit_then_close (forfeits : Forfeit.Promises) (closes : CloseReceipt.Promises) (f : Forfeit)
    (e : CloseReceipt) (formed : f.WellFormed) (gone : f.c.accts f.mkt.key = none)
    (some : 0 < f.receipt.before.shares) (held : f.receipt.before.shares ≤ f.pool.before.totalShares)
    (left_ : e.receipt.old = f.receipt.new) (program : e.pid = f.pid) (same_ : e.owner.key = f.owner.key)
    (shut : e.metas.length = 2 ∧ e.Distinct ∧ e.receipt.writable ∧ e.owner.writable ∧ e.owner.signed ∧
      e.owner.old.lamports.toNat + e.receipt.old.lamports.toNat < 2 ^ 64) :
    f.ok ∧ e.ok ∧ e.receipt.Closed ∧
      e.owner.committed = { e.owner.old with lamports := e.owner.old.lamports + e.receipt.old.lamports } := by
  have nothing : f.worth = 0 := by
    have size : f.mkt.old.data.size = 0 := by
      have empty : f.mkt.old = f.c.acctOrEmpty f.mkt.key := rfl
      rw [empty]
      unfold Chain.acctOrEmpty
      rw [gone]
      rfl
    unfold Forfeit.worth
    refine ite_eq_right fun there => ?_
    have long := there.2.1
    rw [size] at long
    exact absurd long (by decide)
  obtain ⟨may, emptied, _, unchanged, _⟩ := forfeits
  have first : f.ok := (may.2 f).mpr ⟨formed, some, held, nothing⟩
  obtain ⟨_, _, _, _, record, _⟩ := unchanged f first
  have read : e.receipt.before = f.receipt.after :=
    congrArg Rec.Receipt.readBytes (congrArg ChainAcct.data left_)
  have now := emptied f first
  obtain ⟨two, apart, writes, pays, signs, fits⟩ := shut
  have owns : e.receipt.before.owner = e.owner.key := by
    rw [read, now, same_]
    exact formed.2.2.2.2.2.2.2.1
  have second : e.ok := (closes.1.2 e).mpr ⟨two, apart, writes, pays, by rw [left_, program]; exact record, owns, signs,
    by rw [read, now], fits⟩
  exact ⟨first, second, (closes.2.1 e second).1, (closes.2.1 e second).2.1⟩

/-- Insurance's instructions, and its calls of Core, are entries of a history of Core (lean-svm writes a call as
consecutive entries). So Core's history sentence holds over all of them: the vault covers what is recorded.
(`dep` is any deployment of Core; for Insurance to call it, `dep.pdaSigns` holds the pool's address.)
The old statement: Insurance's exits extend Core's `LedgerTrace`. This one: they are inside Core's histories. -/
theorem covered_in_every_history (sane : Percolator.Core.Audit.Headline.StaysSane) {dep : Deployment} {c : Chain}
    {dex : Pubkey} (reached : Reached Percolator.Core.program dep c)
    (is : Percolator.Core.Audit.DexOf c dep.progId dex)
    (only : Percolator.Core.Audit.Headline.OnlyItSigns dep (Percolator.Core.Audit.dexAt c dex).vaultPda) :
    Percolator.Core.Audit.VaultCovers c dep.progId dex (Percolator.Core.Audit.dexAt c dex).vaultPda :=
  ((sane dep c dex reached is).2 only).2

end Percolator.Insurance.Derive.ExitOps

#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Insurance.Derive.ExitOps."
