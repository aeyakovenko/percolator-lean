import Percolator.Core.Audit.PotPayout
import Percolator.Insurance.Audit.InsuranceDeposit
import Percolator.Insurance.Audit.InsuranceWithdraw

/-! The old promises about a pool's calls into Core (`PromiseLinkedCoreCpi`) and about Core's side of a payout
(`PromiseCoreDebitFwd`), from the pages of the pools and of Core's Op 9 and 25.

PromiseLinkedCoreCpi: a call that succeeds.
- `linked_core_withdraw_allowed`: `draw_is_allowed`
- `linked_core_cash`, `linked_core_cash_writeback`, `CashEffect.commit`, `linked_core_credit`, `debit_headers`:
  `draw_arrives` (Op 9 and 25), `payment_arrives` (Op 8 and 24)
- `linked_core_cpi_frame`: `draw_frame`
- `linked_core_cpi_run`, `linked_core_cpi_handler`, `callee_words`, `linked_core_slot_words`: how a call is laid out in
  memory; proof steps of the above
- `Payout.collateral` (Op 7 called by the Vault): the Vault is out (percolator-lean#409)
PromiseCoreDebitFwd: a payout that should work does.
- `dispatch_paid`, `linked_paid_exact`, `invoke`, `linked_core_debit_realizes_contract`,
  `coreDebitContract_enabled_iff_splTransfer`, `coreDebitContract_apply_effects`: `pot_pays`; through a pool: `settles` in `wip-w185/DeriveRealWithdraw.lean`
- `collat_*`, `coreCollatContract_*`: Op 7 called by the Vault, which is out; Op 7 itself:
  `wip-w143/derive/Withdraw.lean`
- the others: layout in memory and proof steps -/
set_option autoImplicit false

namespace OldFromNewLinkedCore
open LeanSVM LeanSVM.Verify Percolator Percolator.InsuranceModule Percolator.Insurance.Audit
open LeanSVM.Verify.ConstructiveChainAuto

/-- Core pays at most what lies in the market. Said for any program in Core's place. -/
theorem draw_is_allowed (stay : Withdraw.OthersDoNotLose) (onlyIf : Withdraw.OnlyAndAlwaysIfAllowed) {kind : PoolKind}
    (d : Withdraw kind) (ok : d.ok) : 0 < d.payout ∧ d.payout ≤ d.cash := by
  obtain ⟨-, -, -, positive, least⟩ := (onlyIf.2 d).1 ok
  exact ⟨by omega, (stay d ok).1⟩

/-- With the real Core exactly the payout leaves the pot and arrives, and the rest of the market is the same. -/
theorem draw_arrives (arrives : Withdraw.ThePayoutArrives) {kind : PoolKind} (d : Withdraw kind) (ok : d.ok)
    (real : d.CoreIsDeployed) :
    Transferred d.c d.committed d.pool.before.quoteMint d.vault.key d.dest.key d.vault.key (UInt64.ofNat d.payout) ∧
    cashIn kind (Percolator.Core.Audit.marketAt d.committed d.mkt.key) + d.payout = d.cash ∧
    OnlyCashChanges kind d.mkt.before (Percolator.Core.Audit.marketAt d.committed d.mkt.key) :=
  let all := arrives d ok real
  ⟨all.1, all.2.1, all.2.2.1⟩

/-- With the real Core exactly the amount that is paid in arrives in the pot, and the rest of the market is the same. -/
theorem payment_arrives (arrives : Deposit.TheMoneyArrives) (d : Deposit) (ok : d.ok) (real : d.CoreIsDeployed) :
    Transferred d.c d.committed d.pool.before.quoteMint d.src.key d.vault.key d.owner.key (UInt64.ofNat d.amount) ∧
    cashIn d.kind (Percolator.Core.Audit.marketAt d.committed d.mkt.key) = d.cash + d.amount ∧
    OnlyCashChanges d.kind d.mkt.before (Percolator.Core.Audit.marketAt d.committed d.mkt.key) :=
  let all := arrives d ok real
  ⟨all.2.1, all.2.2.1, all.2.2.2⟩

/-- Accounts that are not named stay. -/
theorem draw_frame (nothing : Withdraw.NothingElse) {kind : PoolKind} (d : Withdraw kind) (ok : d.ok) :
    d.OnlyChanges [d.pool.key, d.receipt.key, d.mkt.key, d.dest.key, d.vault.key] := (nothing d ok).1

open Percolator.Core.Audit in
/-- Op 9 and 25 themselves: whenever the amount is in the pot and the token accounts are in order, the key holder's call
succeeds. The pot falls by the amount, which arrives, and nothing else of the market changes. -/
theorem pot_pays (works : PotPayout.Works) (only : PotPayout.OnlyThisPotPays) (arrive : PotPayout.TokensArrive)
    (nothing : PotPayout.NothingElseChanges) {pot : PotPayout.Pot} (d : PotPayout.Call pot) (may : d.Allowed)
    (ready : d.TokensReady) (usual : LocalTxSetup d.c d.metas d.sg d.ix d.pid) :
    d.ok ∧ d.mkt.after = pot.take d.mkt.before d.amount ∧
    Transferred d.c d.committed d.dex.before.quoteMint d.vault.key d.dest.key d.vault.key d.amount ∧
    d.OnlyChanges [d.mkt.key, d.dest.key, d.vault.key] :=
  have ok := works pot d may ready usual
  ⟨ok, (only pot d ok).1, (arrive pot d ok).2.2, (nothing pot d ok).1⟩

end OldFromNewLinkedCore
