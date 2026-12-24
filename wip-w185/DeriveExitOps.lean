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
withdraw_zero_ledger: keeps_vault_covers
reaped_market_burn_and_close: forfeit_then_close (all shares only, as before)
reaped_market_withdraw_close_trace: forfeit_then_close, keeps_vault_covers
InsExitStep.toLedgerTrace: keeps_vault_covers
InsExitTrace.toLedgerTrace: keeps_vault_covers (one step; a history is its repetition)
patch_u32_disjoint: helper: a fact about bytes, used only in proofs
patch_pk_disjoint: helper: a fact about bytes, used only in proofs
-/
set_option autoImplicit false

namespace Percolator.Insurance.Derive.ExitOps
open LeanSVM LeanSVM.Verify Percolator Percolator.InsuranceModule Percolator.Insurance.Audit

theorem never_below_least (new : Withdraw.Promises) {kind : PoolKind} (d : Withdraw kind) (ok : d.ok) :
    0 < d.least ∧ d.least ≤ d.payout := ((new.1.2 d).1 ok).2.2.2

/-- A market that was closed: the owner forfeits, and closing the receipt then works. -/
theorem forfeit_then_close (forfeits : Forfeit.Promises) (closes : CloseReceipt.Promises) (f : Forfeit)
    (e : CloseReceipt) (formed : f.WellFormed) (gone : f.c.accts f.mkt.key = none)
    (some : 0 < f.receipt.before.shares) (held : f.receipt.before.shares ≤ f.pool.before.totalShares)
    (after : e.receipt.before = f.receipt.after)
    (shut : e.metas.length = 2 ∧ e.Distinct ∧ e.receipt.writable ∧ e.owner.writable ∧
      IsRecord e.receipt.old e.pid Rec.Receipt.size Rec.Receipt.marker ∧
      e.receipt.before.owner = e.owner.key ∧ e.owner.signed ∧
      e.owner.old.lamports.toNat + e.receipt.old.lamports.toNat < 2 ^ 64) : f.ok ∧ e.ok := by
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
  obtain ⟨may, emptied, _⟩ := forfeits
  have first : f.ok := (may.2 f).mpr ⟨formed, some, held, nothing⟩
  obtain ⟨two, apart, writes, pays, record, owns, signs, fits⟩ := shut
  refine ⟨first, (closes.1.2 e).mpr ⟨two, apart, writes, pays, record, owns, signs, ?_, fits⟩⟩
  rw [after, emptied f first]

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
