import LeanSVM.Verify.PromiseHandler
import Percolator.Core.Audit.Accounts
import Percolator.Core.Audit.Plain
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
withdraw_reaped_zero: weaker: a withdrawal that pays nothing is refused now; `Forfeit` takes its place
withdraw_zero_refines: weaker: as withdraw_reaped_zero
withdraw_zero_enabled_iff: weaker: as withdraw_reaped_zero (who may forfeit: Forfeit.OnlyAndAlwaysIfAllowed)
withdraw_zero_ledger: weaker: as withdraw_reaped_zero; keeps_vault_covers for the operations that remain
reaped_market_burn_and_close: forfeit_then_close (all shares only, as before)
reaped_market_withdraw_close_trace: weaker: forfeit_then_close; all shares only, and no history statement
InsExitStep.toLedgerTrace: weaker: only keeps_vault_covers, one instruction, its premise on owners not shown per operation; no history
InsExitTrace.toLedgerTrace: weaker: only keeps_vault_covers, one instruction, its premise on owners not shown per operation; no history
patch_u32_disjoint: helper: a fact about bytes, used only in proofs
patch_pk_disjoint: helper: a fact about bytes, used only in proofs

The handler-level statements about `Withdraw`, `Deposit` and `InitPool` (`AbstractInsuranceSpecs`,
`PromiseInsuranceTxSpecs`, `PromiseCompBackwardSafety`). `DeriveWithdraw.*` and `DeriveDeposit.*` are w272's, on branch
w272-pool-scratch, `wip-w272/derive/`.

compiled_insWithdraw_refines_gen: DeriveWithdraw.cash_only_and_bounds
tx_insWithdraw_refines_gen: DeriveWithdraw.cash_only_and_bounds
compiled_withdraw_timer_gate: DeriveWithdraw.cash_only_and_bounds
tx_withdraw_consumes_pending: DeriveWithdraw.cash_only_and_bounds
insuranceModule_withdrawK_payout_requires_live_matching_marketId: DeriveWithdraw.asks_for_the_payout
compiled_insWithdraw_refines_insPoolStep: DeriveWithdraw.is_a_pool_step
handleWithdrawK_minPayout_enforced: never_below_least
insuranceModule_withdrawK_mismatched_marketId_zero_payout_no_cpi: weaker: as withdraw_reaped_zero
withdraw_exact_payout_nonzero: helper: arithmetic about the old payout formula, no program in it
tx_withdraw_mktCallerWritable: market_writable
tx_insDeposit_refines_gen: DeriveDeposit.fair_price, DeriveDeposit.nothing_else_changes, DeriveDeposit.right_market
insuranceModule_initPool_enforces_rent_floor_168: InitPoolCall.PayerPaysTheRent (the rent in force, not a fixed floor)

Proof steps of the old code, taken from the mechanical list (not checked one by one):

Kit.withdrawPost: helper: used only by withdrawalKRun
Kit.cappedPayout: helper: used only by withdrawWritable and 1 more
Kit.withdrawLayoutAfterWrites: helper: used only by Kit.signedWithdrawal and 1 more
Kit.signedWithdrawal: helper: used only by withdrawalKRun
Kit.withdrawComputeEval_ok: helper: used only by Kit.withdrawKPeel
Kit.withdrawKPeel: helper: used only by handleWithdrawK_minPayout_enforced and 2 more
Kit.withdrawalRun: helper: used only by compiled_buffer_pool_withdraw_cpi_op25 and 6 more
compiled_withdraw_consumes_pending: helper: used only by certified_insuranceModule_withdraw_sound and 1 more
insPoolTrace_res_implies_f_zero: helper: used only by combinedInsTrace_refines_insPoolTrace
core_mktInsStepLaw_refines_insPoolTrace: helper: used only by combinedInsStep_refines_insPoolTrace
matching_of_pos_payout: helper: used only by grants_and_body_enabled and 2 more
distinct10_of_prefix: helper: used only by delayed_settlement_of_ledger and 8 more
withdraw_cpi_writeback: helper: used only by withdraw_cpi_validates
InsExitStep.preserves_ledgerFunds: helper: used only by InsExitStep.toLedgerTrace and 2 more
InsExitStep.slot_mono: helper: used only by cancel_request_withdraw_close_trace
InsExitTrace.preserves_ledgerFunds: helper: used only by InsExitStep.toLedgerTrace and 2 more
InsExitTrace.slot_mono: helper: used only by cancel_request_withdraw_close_trace
clock_at: helper: used only by cancel_record and 2 more
cancel_verified: helper: used only by cancel_checked and 2 more
cancel_refines: helper: used only by cancel_checked and 2 more
packet_of: helper: used only by ins_buf_cancel_exists and 1 more
request_dispatch: helper: used only by request_record
request_verified: helper: used only by request_checked and 2 more
request_refines: helper: used only by delayed_exit_live and 4 more
request_forward: helper: used only by ins_buf_request_withdraw_exists
ins_buf_request_matures_after_delay: helper: used only by delayed_settlement_of_ledger
ins_buf_cancel_and_rerequest_exists: helper: used only by cancel_request_withdraw_close_trace and 1 more
close_at: helper: used only by close_outcome and 1 more
close_verified: helper: used only by close_checked and 1 more
close_same: helper: used only by close_checked and 2 more
close_commits: helper: used only by close_rent_reclaimed and 1 more
close_step_reaped: helper: used only by paid_withdraw_and_close_step and 1 more
close_rent_reclaimed: helper: used only by paid_withdraw_and_close_step and 1 more
close_step_ledger: helper: used only by InsExitStep.preserves_ledgerFunds and 1 more
withdraw_route: helper: used only by handleWithdrawK_rejects_below_minPayout and 2 more
withdraw_zero_verified: helper: used only by withdraw_zero_checked and 2 more
tx_withdraw_timer_gate: helper: used only by tx_buffer_pool_withdraw_cpi_op25
tx_buffer_pool_withdraw_cpi_op25: helper: used only by moduleBufStep_conserves
law_of_insRel: helper: used only by law_kept and 3 more
law_of_resolveRel: helper: used only by stepLaws_of_opRel
law_kept: helper: used only by market_post
law_deposit: helper: used only by market_post
law_withdraw: helper: used only by market_post
bufLaw_kept: helper: used only by market_post and 1 more
bufLaw_deposit: helper: used only by market_post
bufLaw_withdraw: helper: used only by market_post
market_post: helper: used only by coreOpContract and 1 more
core_op_mktStepLaws: helper: used only by core_dispatch_mktStepLaws and 2 more
core_dispatch_mktStepLaws: helper: used only by core_dispatch_mktBufStepLaw and 1 more
core_dispatch_buf_drop_only_authed_or_badDebt: helper: used only by core_buf_trace_preserves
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

/-- An instruction that only changes data of accounts that are not Core's, and lamports, keeps what the vault
    covers. Every account is one of the two kinds: unchanged, or in neither chain owned by Core. -/
theorem covers_kept {c c' : Chain} {core dex vault : Pubkey}
    (each : ∀ k, c'.acctOrEmpty k = c.acctOrEmpty k ∨
      ((c.acctOrEmpty k).owner ≠ core ∧ (c'.acctOrEmpty k).owner ≠ core))
    (same : c'.acctOrEmpty vault = c.acctOrEmpty vault)
    (covers : Percolator.Core.Audit.VaultCovers c core dex vault) :
    Percolator.Core.Audit.VaultCovers c' core dex vault := by
  intro ks once
  have one : ∀ k, Percolator.Core.Audit.owedBy c' core dex k = Percolator.Core.Audit.owedBy c core dex k := by
    intro k
    rcases each k with unchanged | ⟨before, after⟩
    · simp only [Percolator.Core.Audit.owedBy, Percolator.Core.Audit.MarketOf, Percolator.Core.Audit.PortfolioOf,
        Percolator.Core.Audit.marketAt, Percolator.Core.Audit.portfolioAt, unchanged]
      rfl
    · simp only [Percolator.Core.Audit.owedBy, Percolator.Core.Audit.MarketOf,
        Percolator.Core.Audit.PortfolioOf, before, after, false_and, ↓reduceIte]
  have all : Percolator.Core.Audit.owedByAll c' core dex ks = Percolator.Core.Audit.owedByAll c core dex ks := by
    unfold Percolator.Core.Audit.owedByAll
    rw [List.map_congr_left fun k _ => one k]
  have held : Percolator.Core.Audit.tokens c' vault = Percolator.Core.Audit.tokens c vault := by
    unfold Percolator.Core.Audit.tokens
    rw [same]
  rw [all, held]
  exact covers ks once

/-- `Cancel`, `Request`, `CloseReceipt` and `Forfeit` move no money that Core records: whatever the vault covered it
    still covers. `changed` are the accounts that the call changes, as `NothingElse` of each operation names them. -/
theorem keeps_vault_covers {entry : Ptr → SolanaM Unit} {op : UInt8} {n : Nat} (d : Attempt entry op n)
    {core dex vault : Pubkey} {changed : List Pubkey} (ok : d.ok) (only : d.OnlyChanges changed)
    (ours : ∀ k ∈ changed, (d.c.acctOrEmpty k).owner ≠ core ∧ (d.after.acctOrEmpty k).owner ≠ core)
    (apart : vault ∉ changed)
    (covers : Percolator.Core.Audit.VaultCovers d.c core dex vault) :
    Percolator.Core.Audit.VaultCovers d.after core dex vault := by
  have stays : ∀ k, k ∉ changed → d.after.acctOrEmpty k = d.c.acctOrEmpty k := fun k other =>
    (d.after_acct ok (Or.inr (only k other))).trans (only k other)
  refine covers_kept (fun k => ?_) (stays vault apart) covers
  by_cases listed : k ∈ changed
  · exact Or.inr (ours k listed)
  · exact Or.inl (stays k listed)

end Percolator.Insurance.Derive.ExitOps

#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Insurance.Derive.ExitOps."
