# The promises over several programs: what they say, who reads them, what says it afterwards

For w271's removal of the old Core code. Files: `Verify/Promise6Prog*` (9), `Audit/Program*` (they stand on ExitStep), `Verify/PromiseCrossProgramAudit`, `Verify/PromiseCrossProgram6`, `Audit/CrossProgramCustody`, `Audit/ExitStep*` (14). Read on percolator-lean main 3cc2e417; new texts on core-headline 0a92d4e0, w143-gov-vote 3c4b483c, w-works dfa5bc19 (Reward history), w272-close 3eabf32f and `w272/PoolDraft.lean`.

**This table is the gate for removing the old Core code:** a file goes only when each of its rows is on main and derived. wfull keeps it current; tell wfull when a row changes.

Made by reading the statements. Nothing was built and nothing derived in Lean, so a file still goes only after its derivation.

States: **main**, **branch** (proved there), **written** (a text without a complete proof), **NOTHING YET**.

## Why most of it is easier now

The new sentences are about `Reached`/`EntryStep`. There a history has steps of the one program and, between them, any step of any other program that Solana allows. A call from Insurance into Core is three steps for Core: Insurance's, Core's own, Insurance's. So "any mix of the eight programs" is inside every new history sentence. The old theorems left out almost every call from another program into Core (only `InsuranceModule` Op 2 was in).

Two things do not come along by themselves:
- A sentence about the records of TWO programs. For Insurance the call is its own step with an unknown answer, for Core it is a step of its own. No lemma joins the two views of one transaction. This is behind rows A1, A2 and V1.
- The old files prove from the compiled code that our own programs keep Solana's rules about foreign accounts (`limitMatcher_external`, `companion_nonCpi_coreRely`, `incentives_coreRely`). `EntryStep` assumes it of every other program. This is no loss (lead, 2026-12-23): Solana enforces that only the owner changes an account's data, and lean-svm's step says so.

## A. NOTHING YET (without the Vault)

| # | The old promise, in one sentence | Where | Who reads it | What exists | Owner | State |
|---|---|---|---|---|---|---|
| A1 | Whoever withdraws from an insurance or buffer pool gets exactly the payout in their token account, through the REAL Core and the real token transfer; their shares fall by what they asked; Core's vault still covers all it owes | `CrossProgramCustody.InsuranceWithdrawLinkedCoreCpiPreservesC13AndClaim` (+ `NV`, + `_proved` in PromiseCrossProgramAudit), `Promise6ProgLinkedCpi.linkedInsWithdraw_preserves_inv_and_buckets`, `insurance_op2_linked_preserves_c13_and_claim`, `insurance_linked_multiProg_witness` | INVARIANTS row 24, G2; PROOFS 1586-1587, 2123; PromiseMasterIndex | Both halves, not joined. Insurance asks Core for exactly the payout: `Withdraw.PaysThePayout`, `ReceiptHasFewer` (written, w272). Core pays exactly that: `PotPayout.TokensArrive`, `TheMoneyIsThere` (branch core-headline). Same gap as no. 3 in `protected-files.md` | w272 | open (assigned 2026-12-23) |
| A2 | The same for a reward: `StartEpoch` with fees gets them from the real Core into the reward's vault | `Reward/CrossAudit.FeeFundedStartEpochViaCore` (+2 `NV`). Not in the lead's list, but it stands on `CrossProgramCustody` | `Reward/AUDIT.md` 21-68, 329 | Reward's half: `StartEpoch.ClaimsWhatAccrued` (main). Core's half: `ClaimReward.TokensArrive` (branch). The Reward history ASSUMES the join as `CoreDelivers` | wreward, with the lemma that A1 shares | open (assigned 2026-12-23) |
| A3 | Core's vault stays usable in every history: it is there, an initialised token account of the DEX's mint, it owns itself, nobody has an allowance on it and nobody else may close it | Part of C13 (`dexBucketVaultSolvent`), kept by `percolator6_multiProg_preserves_c13`, `compiled_6prog_trace_preserves_core_inv` | INVARIANTS row 24, G2; PROOFS 1538, 1586 | Only at the start: `InitDex.ExactlyAnEmptyVault` (written). `StaysSane` and `Backed` speak of the balance only. The payments ASSUME it: `TokensReady` (`VaultReady`) in every `Works`, `Locked` for other DEXes. So "I can always take my money out" lacks this. Governance has it for its vault (`OnlyFor` in `TheVaultHoldsEveryStake`); one more line in `Headline.StaysSane` would do | w271 | open (assigned 2026-12-23) |
| A4 | All shares waiting for withdrawal in an insurance pool together are never more than the pool's shares, over any history of requests and cancels | `Promise6ProgCompiledRefinement.Insurance.history`, `cancel_safe`, `request_safe`, `replace` | INVARIANTS row 24 ("LP solvency"); PROOFS 1846-1859 | The better sentence is on main and proved, but in the old form, for one instruction at a time: `ShareLedgerGenesis` (all receipts of a pool together hold at most `totalShares`) and `OwnerOnlyReceiptFrame` (without my signature my receipt stays), both in `Insurance/Audit/InsuranceCpi.lean`, read by `Insurance/AUDIT.md` 48-50. They speak of the old handlers and records and go with them. Over the new history: nothing, Insurance has no history page. One call each is there: `Request.*`, `Cancel.*` (main). It belongs with the LP share value (no. 4 in `protected-files.md`) | w272 | open (assigned 2026-12-23) |
| A5 | The settings of an EWMA oracle (market, program, feeds, limits, expiry) never change after `InitEwmaOracle` | `ProgramInstancesOracle.ewma_binding_trace`. Stands on `ExitStepCorollaries` through `Audit/Program` | no document names it | One call each on main: `Cranked` and `Settled` list every word that is written. Over a history only the settled price: `SettlePriceIsFinal`, and that one leaves out `InitEwmaOracle` | wrepro | open (assigned 2026-12-23) |
| A6 | A PropAMM context stays the program's, with the same owner and the same list of markets, over any history, also when Core calls it | `ProgramInstancesMatchers.prop_binding_trace`, `prop_cpi_binding_trace` | no document names it | One call each on branch propamm: `UpdateEffect` (only the four settings change), `QuoteEffect`. Over a history: `PropAmm.Audit.OwnerStays`, theorem `Matchers/Proofs/PropAmmHistory.lean` `ownerStays` (13995d29): any `HistoryPath (EntryStep dep)`, so also transactions of other programs that call it | wrecord | proved on branch propamm, not on main; the old two not derived from it yet |
| A7 | Whatever instruction is sent: a receipt's shares earn from now or from the receipt's old start, never more than before, and a receipt never changes its pool | `Insurance/Audit/InsuranceStart.EarningStartsNow` (+ `NV`), proof `Insurance/Proofs/EarningStarts` | `Insurance/AUDIT.md`; IncentivesModule relies on it (nobody earns for time before the shares were there) | On the new records only the deposit says it (w185, by reading). For any instruction: nothing | not assigned | open |
| A8 | `InitPool` refuses a bad setup and creates a pool bound to its market | `Insurance/Audit/Insurance.lean` `InitPoolRejectsBadSetup`, `InitPoolCreatesBoundPool` (+2 `NV`) | `Insurance/AUDIT.md` | New: `InitPoolCall`, proved on w185-insall (w185). The old two are not derived from it | w185 | derivation open |
| A9 | A failed call to the insurance program changes no account | `Insurance/Audit/InsuranceDeposit.FailedCallChangesNothing` (`InsuranceCpiComplete`) | `Insurance/AUDIT.md` | No new sentence. It says what the model does with every failed transaction, so one line for all programs may be enough | not assigned | open |
| A10 | No handler reads past an account's length, and the bytes beyond it change nothing (SIMD-0460, #235) | `Verify/Simd0460Safety`, `Simd0460DslSafety`, both on the old handlers | INVARIANTS 438-455, PROOFS 1695-1758, README 60 | The general part is about any bounded `Query` (`growthReserve_poison_invariant`). For the new handlers: nothing. The user has not been asked whether it may end | not assigned | open |

A1 and A2 need the same tool: one lemma that turns a call recorded in `ours` of the caller into the callee's own `ok`. With it both joined sentences are short.

## B. A new sentence exists (without the Vault)

| The old promise, in one sentence | Where | Who reads it | New sentence | State |
|---|---|---|---|---|
| In any mix of our programs Core's books stay right | `compiled_6prog_trace_preserves_core_inv`, `percolator6_multiProg_preserves_inv`, `core_txTrace_inv` | row 24, G2; PROOFS 1538, 1583, 1586, 2122 | `Headline.StaysSane` (`Sane` part) | written; most finished operations keep `Sane` on branches |
| At any time the vault holds at least all that Core owes | `compiled_6prog_trace_vault_custody`, `percolator6_compiled_trace_safe`, `percolator6_multiProg_preserves_c13` | row 24, G2; PROOFS 1539, 1585-1586, 2122 | `Headline.StaysSane` (`Backed` part). It sums the records themselves. The old equality "five totals in the DEX = `vaultBalance`" is about sums that no new promise uses | written; per operation `TheMoneyIsThere` (branch) |
| Only a Core transaction lowers the vault's balance | `compiled_6prog_trace_vault_custody` (last part) | same | `Never.VaultFallsOnlyForSigners`. Stronger: also who signed, and at most what their records give up | written |
| A market's rules and keys never change | `FrozenAlong` in `compiled_6prog_trace_preserves_core_inv`; `rulesFrozen` in `GlobalSafe` | same | `Never.RulesNeverChange`, `ADexStays` | first: proved from the list `OpsStep`, which is not complete; second: written |
| Each Core operation changes the five totals only in its own way, and nothing else is possible | `CoreOpSpec`, `coreOpContract`, `core_compiled_refines_opStep`, `core_compiled_refines_star`, `core_invalid_op_fails` | row 24, G2; PROOFS 1581-1584; AUDIT_CORE 18-22 | The `OnlyIf`, `Effect`, `NothingElseChanges` of each operation, and `Balanced` for the money | payments, cranks, claim: branch. Trade, takeover: written |
| A certified Core run is a step of such a history | `PromiseCertifiedForward.certified_core_exec_6prog_step` (outside the chains, stands on Promise6ProgRg) | PROOFS | Follows once the Core leaf speaks of the new entry | with the switch |
| An insurance, buffer or reward key can take out exactly what is in its pot, never more, and nobody else can | `ExitStepInstances`: Ops 9, 21, 25 (classic token), `ExitStepSolvency` (Op 9) | no document names them; Core/Proofs/RiskInstances, RiskTradeInstances use them | `PotPayout.OnlyIf`, `Works`, `TokensArrive`, `TheMoneyIsThere`; the same four of `ClaimReward` | branch core-headline |
| Only I can ask for my insurance shares, with a price limit and a date, and nobody can stop me | `ExitStepQueueInstances.insRequest_exitStep`, `ExitStepReadback.insRequest_receipt_ni`, `ins_requestWithdraw_live_witness`, `insurance_request_refines` | PROOFS 1628, 2107 | `Request.OnlyTheOwner`, `RequestIsQueued`, `OwnerCanRequest`, `NothingElseChanges` | main |
| Only I can cancel, at any time, and the request is gone | `insCancel_exitStep`, `ins_cancel_effect`, `insurance_cancel_refines` | PROOFS 1846, 2108 | `Cancel.OnlyTheOwner`, `RequestIsGone`, `OwnerCanAlwaysCancel` | main |
| I can close my empty receipt and get the rent back, nobody else can | `insClose_exitStep` | none | `CloseReceipt.OnlyAndAlwaysIfAllowed`, `ReceiptIsGone` | main (9d8b5c19) |
| After a cancel I can ask again, also later, at the price of that moment; if the pool gained, the limit is not lower | `ExitStepQueueChains`: `insCancelRequeue_compose`, `ins_cancel_requeue_cap_growth` | none | No sentence of its own; should follow from Cancel 3 and Request 4 and 7 (main). To be derived. The premise that my receipt is untouched in between is a premise in the old one too | parts on main |
| A reward never pays more than its pot, and its authority never changes | `rewardConserved` in `GlobalSafe`, MODEL only | row 24 | Reward History `RewardFixed`, `VaultCovers`, `SharesCovered` | written (w-works dfa5bc19) |
| The governance vault holds every stake | `escrowReserved` in `GlobalSafe`, MODEL only | row 24 | `TheVaultHoldsEveryStake` | main (252c3b49), waits for the full build |
| A governance vault covers all stakes locked in it, over any history of one realm | `ProgramInstances.gov_solvency_trace` (real program, but it leaves out transactions that the realm's own authority signs) | no document names it | `TheVaultHoldsEveryStake` | main (252c3b49), waits for the full build |
| A limit order book keeps its owner, its Percolator program and its DEX, over any history | `ProgramInstancesMatchers.limit_binding_trace`, `limit_cpi_binding_trace` | no document names it | `OwnerStays` | main (48694c17). The old theorems are gone |

"MODEL only": `Percolator6ChainRel` ties only Core's totals, `vNav ≤ userCash` and `iReserved = 0` to the chain. The fields for the reward, the escrow, the oracle, the AMM and the Vault's shares are free numbers there. So row 24 never said anything about the real Reward, Governance, Vault or oracle records, and the new history sentences say more. Row 24 says this openly (INVARIANTS.md, 2026-12-23) until it is replaced.

Also MODEL only, with no new history sentence, and nothing about the deployed code is lost: the price is positive and below a cap, the funding below its cap (`oracleBounded`). The nearest sentence is Core's limit on one price move, `Cranks.Price.Allowed` (written).

## C. Ends by the user's decision

- Token-2022: `ExitStepToken2022` (all of it), the `_dyn2022` half of `ExitStepInstances`, `Core/Proofs/ExitStepToken2022Instances`. INVARIANTS row 25 ends for now; in its place only classic SPL Token is accepted (`InitDex.Money`, written).

## D. Goes with the Vault and the OracleAmm

Decided by the user on 2026-12-23: both leave main now (w143; percolator-lean#409). V1 to V7 go with them: nothing is promised about a program that is not there. No row here holds up the removal of the old Core code any more once they are gone. The table stays as a record for a later port.

| # | The old promise, in one sentence | Where | Who reads it | New sentence | State |
|---|---|---|---|---|---|
| V1 | A vault LP's tokens arrive through the real Core | Not in these chains (it is in PromiseVaultPayFwd, no. 3 in `protected-files.md`); named here because it is the twin of A1 | row 20, G3 | `Payout.PaysExactly` for the sum, draft `Withdraw.PaysThroughCore` | **NOTHING YET** for the join |
| V2 | Only I can ask for my vault shares, also with open positions, with a limit at today's value and a date | `ExitStepVaultRequest.pvRequest_exitStep`, `ExitStepVaultScan.scan_inv`, `ExitStepReadback.compiled_pv_requestWithdraw_locks_timer_and_cap`, `vault_request_delayed_exists`, `vault_requestWithdraw_open_leg_witness`, `vault_request_refines` | G4; PROOFS 2099; leaf TypedCertifiedPercolatorVault | `Queue.OnlyYouRequest`, `RequestRecords`, `RequestOnlyUpToDate`, `RequestWorks` | main. They read Core's old position layout; w271 moves them to the new one |
| V3 | Only I can cancel, and the request is gone | `pvCancel_exitStep`, `compiled_pv_cancelWithdraw_resets_start_slot`, `vault_cancel_refines` | G4; PROOFS 2100 | `Queue.OnlyYouCancel`, `CancelClears`, `CancelWorks` | main |
| V4 | After a cancel I can ask again, later, at the price of that moment | `vault_cancel_request_exists`, `vault_cancel_requeue_cap_growth` | none | No sentence of its own; should follow from V2 and V3 | parts on main, to be derived |
| V5 | The shares that wait in a vault are never more than its shares; the vault's money is covered by Core's user money | `vaultLpSolvent` in `GlobalSafe`, MODEL only | row 24 | None: the Vault has no history page (`CancelWorks` says so and names lean-svm#390) | **NOTHING YET**, but nothing about the deployed code is lost |
| V6 | The Oracle AMM's margin is at most a tenth of its equity | `ammIm` in `GlobalSafe`, MODEL only | row 24 | None | **NOTHING YET**, same remark; goes with the OracleAmm decision |
| V7 | An Oracle AMM context stays the program's, with the same portfolio, DEX, program, list, waiting time and pause flag | `ProgramInstancesOracleAmm.oracleAmm_binding_trace`, `oracleAmm_cpi_binding_trace` | no document names it | None | **NOTHING YET**; goes with the OracleAmm decision |

## E. Tools, no promise of their own

They go with their last user: `ExitStep`, `ExitStepProofs`, `ExitStepShort`, `ExitStepCorollaries`, `ExitStepChain`, `Promise6ProgCompanionKit`, `CompanionSteps`, `CompanionCpi`, `GovIncSteps` and `GovIncExtra` (both deleted in 252c3b49), `PromiseCrossProgram6.percolator6_pairwise_compatible`.

Other files that import the chains, so removing them needs a change there:
- `Core/Audit/Risk`, `Core/Proofs/OpOutcome`, `OpOutcomeBridge`, `RiskInstances`, `RiskTradeInstances`, `ExitStepToken2022Instances` (ExitStep files)
- `Audit/Program` with its `ProgramInstances*` (ExitStepCorollaries). They hold history promises of their own: A5, A6, V7 and two rows in B
- `Verify/Ripsolve/Step` (ExitStep)
- `Verify/HandlerExternal` (Promise6ProgRg, for `CoreRely`), and through it **new code**: `Incentives/Proofs/CoreRely`. `Incentives/AUDIT.md` 71 reads it too ("the whole transaction keeps what Core relies on", for all fourteen operations). So this one is not only row 24: `EntryStep.other` takes its place (lead, 2026-12-23), and line 71 says so since 85566425 (main). **Not before core-headline is on main:** Core's history sentence on main today (`CoreAuditReachable`) leaves out a transaction whose calls write accounts that the outer program does not own, such as the mint in Incentives' `Claim`. Until then `HandlerExternal` and `CoreRely` stay (wwords)
- `Verify/PromiseCertifiedForward` (Promise6ProgRg), `Reward/CrossAudit` with `RewardCrossStep` and `RewardCrossNVSetup` (CrossProgramCustody)
- `PromiseMasterIndex` (imports, text, and a witness that uses `percolator6_trace_witness`)

INVARIANTS and PROOFS name no theorem of `Audit/ExitStep*`. Row 24, G2 and G4 are the readers of the rest. Other documents that name something from these files (searched by name in every .md): AUDIT_CORE 17-22, 407 (`CoreOpSpec`, `CoreRely`, `Percolator6World`), README 65, SWAP.md 14, ZTS.md 53-55, `Reward/AUDIT.md` 356, 369, 425 (`coreLinkedCpiRuntime`), `Matchers/AUDIT.md` (the shape `ExitStepIff`).

The Incentives history page (main) was checked too: it replaces nothing here. These files say of Incentives only that it leaves Core's money alone.
