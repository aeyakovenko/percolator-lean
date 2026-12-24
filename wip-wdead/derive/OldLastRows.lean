import Percolator.Core.Proofs.Booked
import Percolator.Core.Proofs.PotPayout
import Percolator.Core.Proofs.PotPayoutExample
import Percolator.Core.Proofs.ClaimReward
import Percolator.Core.Proofs.ClaimRewardExample
import Percolator.Core.Proofs.Cranks
import Percolator.Core.Proofs.PayIn
import Percolator.Reward.Audit.StartEpoch
import Percolator.Reward.Proofs.InitRewardPromises
import Percolator.Verify.TypedCertifiedCore

/-!
Old statements that no other file here names. Old theorem: what derives it.

`Verify/TypedCertifiedCore`:
- `certified_core_chain_step_preserves_globalInv`: `step_of_the_elf`: a step of the checked ELF is a step of a
  history, and the chain after it is one that the program can be in; `Never` and `Headline` speak of every such chain
- `certified_core_full_cursor_replay_chain_step`: `commit_of_the_elf`, then `step_of_the_elf`
- `certified_core_chain_txn_commit`: `commit_of_the_elf`
- `certified_core_refines_dispatch_ok`, `certified_core_refines_dispatch_err`, `certified_core_unknown_opcode_rejects`,
  `certified_core_empty_ix_rejects`: the theorems of the same names on main (`#check` below)

`Audit/ExitStepInstances`, `ExitStepSolvency` (Ops 9, 25 and 21):
- `payout_exitStep_v1`, `withdrawInsurance_exitStep_v1`, `withdrawBuffer_exitStep_v1`,
  `withdrawInsurance_splV1_iff_of_exitStep`, `withdrawBuffer_splV1_iff_of_exitStep`: `pot_exact`, `pot_effect`
- `claimReward_exitStep_v1`, `claimReward_splV1_iff_of_exitStep`: `claim_exact`, `claim_effect`
- `withdrawInsurance_exitStep_toStage`: `pot_exact` (a call that is allowed succeeds) with `pot_effect`
- `withdrawInsurance_solventVC`, `withdrawInsurance_solvent_targetStep`: `pot_covered`. The transfer must leave both
  token accounts with lamports; the old one asked that both have some before
- `withdrawInsurance_exitStep_dyn2022`, `withdrawBuffer_exitStep_dyn2022`,
  `withdrawInsurance_splDyn2022_iff_of_exitStep`, `withdrawBuffer_splDyn2022_iff_of_exitStep`: gone by decision:
  Token-2022 is refused

`Core/Audit/Deposit`, `InitPortfolio`, `Pots`:
- `RefusalChangesNothing`: `refused_changes_nothing`; with another number of accounts: `deposit_count`, `pot_count`
- `InitPortfolio.NothingElseChanges`: `initPortfolio_nothing_else`

`Reward/Audit/StartEpoch`:
- `Promises`: `startEpoch_old`: its six sentences are on the page; the page has one more. The epoch record no longer has
  two fields that nothing read

`Reward/Audit/InitReward`:
- `NothingLeftOut`: `reward_nothing_left_out`; the page's sentence also refuses every other number of accounts

Rows that another file here derives under its own name:
- `core_wave_handlers`: OldHistory `staysInOrder` (wip-wrip/derive)
- `coreBucketVaultLedger_proved`: OldHistoryRows `vault_reached`, `vault_falls` (wip-wmain/derive)
- `pflMarginHeaderLedger_proved`: OldHistoryRows `sums_reached` (wip-wmain/derive)
- `prop_genesis_nonempty`: PropAmmOld `init_nv`; `prop_quote_nonempty`: `quote_nv`; `MatcherPromises`: `init_promise`,
  `update_promise`, `quote_promise`, `rejects` and their four `_nv` (wip-wrecord/derive)
- `handleTrade_spec`: BackwardSafety `both_signed` (wip-w143/derive), for Op 11; for Op 23
  OldTradeHandlers `tradeWithMatcher_auth`
-/
set_option autoImplicit false

namespace OldLastRows
open LeanSVM LeanSVM.Verify LeanSVM.Verify.ConstructiveChainAuto Percolator Percolator.Core Percolator.Core.Audit

section Certified
open Percolator.Verify.TypedCertifiedCore

def step_of_the_elf := @certified_core_chain_step_history
def commit_of_the_elf := @certified_core_chain_txn_commit

#check @certified_core_refines_dispatch_ok
#check @certified_core_refines_dispatch_err
#check @certified_core_unknown_opcode_rejects
#check @certified_core_empty_ix_rejects

end Certified

section Pots
open Percolator.Core.Audit.PotPayout Percolator.Core.Audit.Payment

/-- When the token program accepts the payment, a call succeeds exactly when it is allowed. -/
theorem pot_exact {pot : Pot} (d : Call pot) (ready : d.TokensReady)
    (usual : LocalTxSetup d.c d.metas d.sg d.ix d.pid) : d.ok ↔ d.Allowed :=
  ⟨Audit.PotPayout.onlyIf.1 pot d, fun may => Audit.PotPayout.works pot d may ready usual⟩

/-- What it then does: the pot pays, the tokens arrive, no other account changes. -/
theorem pot_effect {pot : Pot} (d : Call pot) (ok : d.ok) :
    d.mkt.after = pot.take d.mkt.before d.amount ∧
    Transferred d.c d.committed d.dex.before.quoteMint d.vault.key d.dest.key d.vault.key d.amount ∧
    d.OnlyChanges [d.mkt.key, d.dest.key, d.vault.key] :=
  ⟨(Audit.PotPayout.onlyThisPotPays pot d ok).1, (Audit.PotPayout.tokensArrive pot d ok).2.2,
    (Audit.PotPayout.promises.2.2.2.1 pot d ok).1⟩

/-- A vault that covered what the program records still does. -/
theorem pot_covered {pot : Pot} (d : Call pot) (ok : d.ok) (funded : FundedTransfer d.vault.old d.dest.old d.amount)
    (covers : VaultCovers d.c d.pid d.dex.key d.vault.key) : VaultCovers d.after d.pid d.dex.key d.vault.key :=
  Proofs.Booked.balanced_keeps (by simp) (Audit.PotPayout.theMoneyIsThere pot d ok funded).1 covers

theorem pot_count : ∀ pot : Pot, Attempt.Exactly Core.program pot.op Impl.PotPayout.PotPayout.count :=
  Audit.PotPayout.onlyIf.2

theorem pot_premises : PotPayout.PromisesNV := Audit.PotPayout.promisesNV

end Pots

section Claims
open Percolator.Core.Audit.ClaimReward Percolator.Core.Audit.Payment

theorem claim_exact (d : Call) (ready : d.TokensReady) (usual : LocalTxSetup d.c d.metas d.sg d.ix d.pid) :
    d.ok ↔ d.Allowed :=
  ⟨Audit.ClaimReward.onlyIf.1 d, fun may => Audit.ClaimReward.works d may ready usual⟩

theorem claim_effect (d : Call) (ok : d.ok) :
    d.mkt.after = { d.mkt.before with rewardAccrued := d.mkt.before.rewardAccrued - d.amount } ∧
    Transferred d.c d.committed d.dex.before.quoteMint d.vault.key d.dest.key d.vault.key d.amount ∧
    d.OnlyChanges [d.mkt.key, d.dest.key, d.vault.key] :=
  ⟨(Audit.ClaimReward.onlyTheRewardPays d ok).1, (Audit.ClaimReward.tokensArrive d ok).2.2,
    (Audit.ClaimReward.promises.2.2.2.1 d ok).1⟩

theorem claim_premises : ClaimReward.PromisesNV := Audit.ClaimReward.promisesNV

end Claims

/-- A refused call leaves the chain as it was. It is the runtime's rule, for every instruction of every program. -/
theorem refused_changes_nothing {entry : Ptr → SolanaM Unit} {op : UInt8} {n : Nat} (d : Attempt entry op n)
    (no : ¬ d.ok) : d.after = d.c := d.refused no

theorem deposit_count : PayIn.Call.ExactlyThisManyAccounts := Audit.PayIn.onlyIf.2

/-- Every other account stays, and the SOL of the portfolio account too. -/
theorem initPortfolio_nothing_else (effect : Cranks.NewPfl.Effect) (d : Cranks.NewPfl) (ok : d.ok) :
    (∀ k, k ≠ d.pfl.key → d.after.acctOrEmpty k = d.c.acctOrEmpty k) ∧
    (d.after.acctOrEmpty d.pfl.key).lamports = (d.c.acctOrEmpty d.pfl.key).lamports := by
  obtain ⟨-, -, -, data, only⟩ := effect d ok
  have same : d.pfl.new.lamports = d.pfl.old.lamports := by rw [data.2.1]
  exact ⟨fun k other => d.after_of_onlyChanges ok only (by simpa using other), same⟩

theorem startEpoch_old (page : Reward.Audit.StartEpoch.Promises) :
    Reward.Audit.StartEpoch.OnlyIf ∧ Reward.Audit.StartEpoch.Works ∧ Reward.Audit.StartEpoch.ClaimsWhatAccrued ∧
    Reward.Audit.StartEpoch.PotIsConserved ∧ Reward.Audit.StartEpoch.OpensTheNextEpoch ∧
    Reward.Audit.StartEpoch.NothingElseChanges :=
  ⟨page.1, page.2.1, page.2.2.1, page.2.2.2.1, page.2.2.2.2.1, page.2.2.2.2.2.1⟩

theorem reward_nothing_left_out : ∀ d : Reward.Audit.InitReward.Call, d.ok → d.metas.length = 10 ∧ 25 ≤ d.ix.size :=
  Reward.Proofs.InitReward.nothingLeftOut.1

end OldLastRows
