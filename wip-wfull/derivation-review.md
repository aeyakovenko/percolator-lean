# Do the derivations say what the old promises said?

Read only; nothing was built. "Derived" below compares statements, it does not check that a file compiles.
Old statements: percolator-lean origin/main (20b68f11). Tags: NEW = a loss or gap I found no user decision for;
open = already listed as not done; ok = accepted or harmless, listed so that nobody finds it again.

## w185-insall (commit 3848a28d, first read at 05836a37: wip-w185/Derive*.lean)

| tag | old name | derived name | what is lost for a user |
|---|---|---|---|
| open | ShareLedgerGenesis | deposit_totals, withdraw_totals, forfeit_totals, others_totals | No statement any more that in every history all receipts of a pool together hold at most the pool's total shares, so that the pool can serve everybody. Only one call at a time is said (author: weaker). Still so at 3848a28d; with the lead. |
| open | ins_lp_share_conservation_unconditional_core, buf_lp_share_conservation_noBadDebt_core, CompiledInsStep.combined (INVARIANTS row 18) | none | No proof that your share's value never falls over a history. wip-w272/ShareValue.lean is a draft, "NOT PROVED". At 3848a28d the author labels these "open" too. |
| open | insPoolTrace_res_implies_f_zero, core_mktInsStepLaw_refines_insPoolTrace, law_*, bufLaw_*, market_post, core_*_mktStepLaws | "helper" (DeriveExitOps) | Same gap. These are steps under the row-18 promises, not dead helpers (PROOFS.md names "buffer falls only by its key or bad debt"). "helper" is right only once row 18 is replaced; protected-files.md says "no" for the first two. At 3848a28d the author labels these "open" too. |
| closed eb4dd929 | core_dispatch_buf_drop_only_authed_or_badDebt | History.buffer_stays, Histories.resolved_stays | Nothing beyond the dropped bad-debt counter. |
| closed eb4dd929 | core_op_ and core_dispatch_mktInsStepLaw | insurance_law, resolved_stays (w143) | Nothing: insurance_by_row says per operation what happens to the insurance, whoever signs, markets without a key included. The lending limit is LendsOnlyUpToTheLimit. Not compiled by me. |
| ok (lead) | core_op_ and core_dispatch_mktBufStepLaw | Headline.BufferPaysOnlyPriceRisk (core-switch, proved) | Lead's decision, counter gone by the user. Still unsaid against the old law: what a call signed by the buffer key may do to the buffer (PotPayout covers WithdrawBuffer only); the buffer of a market without that key once it is resolved; that a call which takes buffer takes no insurance or lent insurance. |
| closed 3848a28d | DispatchRejectsUnknownOpcode (AUDIT.md) | Program.OnlyListed (Insurance page, proved) | Nothing. |
| closed 3848a28d | OwnerOnlyReceiptFrame | DeriveAudit.any_instruction, receipt_over_history | Nothing. One fact comes from InitPool's proof, not from its page (author says so). |
| closed 3848a28d | InsExitStep.toLedgerTrace, InsExitTrace.toLedgerTrace (INVARIANTS.md) | DeriveExitOps.covered_in_every_history | The vault stays covered in every history of Core, calls from Insurance included. Rests on lean-svm writing a call as entries of a history. |
| closed (user decision 5, 2026-12-24) | withdraw_reaped_zero, withdraw_zero_refines, withdraw_zero_enabled_iff, reaped_market_*, insuranceModule_withdrawK_mismatched_marketId_zero_payout_no_cpi | Forfeit + CloseReceipt | Zero payout is refused. Forfeit counts lent money as worth, so in a pool without waiting time with all insurance lent you can neither leave nor forfeit nor get the receipt's SOL back until repayment (old: burn for 0 and close). protected-files.md says "approved" only in the author's own table; I found no user decision there or in #409. Accepted by the user (question 5). |
| ok | withdraw_cpi_settled, instant_, withdraw_checked_settled, delayed_settlement_of_ledger, cancel_request_withdraw_close_trace | settles, request_then_withdraw, all_succeed | New premise in place of the old linked-program model: CoreAnswers ("Solana runs a call that would succeed", assumed). Also CoreIsDeployed for the effects. Dex totals are gone (accepted). |
| ok | alias_checked, cancel_checked, request_checked, close_checked, withdraw_zero_checked, withdraw_cpi_checked, withdraw_checked_settled, certified_insuranceModule_withdraw_sound | left to the InsuranceModule leaf | The clause "the pinned binary does this" is in no derivation. The new leaf has to say it; check at the switch. |
| ok | rows that named an error code (alias_*, handleWithdrawK_rejects_*, DispatchRejects) | Attempt refused | Which error you get is no longer promised. |
| ok | InitPoolCreatesBoundPool | DeriveInitPool.created | Adds premise OnChain (payer and pool are not programs, usual rent). The stored bump is not restated (ExactlyThisPool has it). |
| ok | InitPoolRejectsBadSetup | DeriveInitPool.refused | "A signing pool address is refused" is gone; a program address cannot sign from outside. |
| ok | tx_withdraw_timer_gate, compiled_withdraw_consumes_pending | "helper" | Label only: gated_and_exact says both. |

Table error: protected-files.md (w185 section) cites wip-w185/DeriveWithdraw.lean with `settled`, `consumed`,
`timer_gate`, `exact_payout`, `owner_market_minimum`. No such file or name is on w185-insall or w272-pool-scratch.
Fixed since: the section was rewritten; the names in it exist (checked at 3848a28d and 219b9719).

Rows without a difference: DeriveExitOps 16, DeriveExitTrace 2 (DeriveExitRow is their concrete example),
DeriveInitPool 0, DeriveRealWithdraw 5 (but see the CoreAnswers line), DeriveAudit 5.
Helper lines: none of the names is itself named in an AUDIT.md or INVARIANTS.md, and each has a user;
exceptions are the two "open" rows above.
The 7 DeriveExitOps rows and WithdrawCashOnlyAndBounds, WithdrawRejectsInvalidCall are judged in the w272 section.

## w272-pool-scratch (commit 219b9719: wip-w272/derive)

The copies of the old pages (OldCancel, OldDeposit, OldForfeit, OldRequest) are identical, comments aside, to the
pages before ab09741e (only the bundle of all old names is left out). OldWithdraw was compared with
Audit/InsuranceCpi.lean on main by reading.

| tag | old name | derived name | what is lost for a user |
|---|---|---|---|
| closed 35e3c089 | tx_insDeposit_refines_gen (PromiseInsuranceTxSpecs) | fair_price, nothing_else_changes, right_market (named by w185) | Old: if Core does its part, the market's insurance or buffer rises by exactly your amount and lent money and status stay. None of the three says it, and neither does the new Deposit page ("Core's promise"). A deposit joined with the real Core is missing. promises.md row 470 points to never_below_least, which says nothing about deposits. Deposit.TheMoneyArrives (proved) with the other Deposit sentences. It holds for the real Core, the old one for any Core that credits. |
| ok | Deposit.Works, and the "there is a working example" half of Deposit.Refused | refused | No example that an ordinary deposit works (lead accepted this for Works; Refused is the same case). |
| ok | WithdrawLive, DelayedExitLive | live, delayed_exit_live | That the tokens and the market moved is now said only when Core is the real one (old: for any Core assumed to do it). A least amount above 0 must be named; the pool must be exactly a pool in size and address. |
| ok | Cancel, Request and Forfeit sentences; CashOnlyAndBounds, RejectsInvalidCall | DeriveCancel, DeriveExit, DeriveWithdraw | New premises: the called program obeys Solana's rules and no program is linked; OwnerCanRequest, OwnerCanForfeit, RequestOrForfeit also need a pool of exact size. |
| ok | WithdrawCashOnlyAndBounds, WithdrawRejectsInvalidCall | cash_only_and_bounds, rejects_invalid_call | Calls with 9 bytes of data or extra accounts are refused now; zero payout is refused (see w185). |
| ok | compiled_insWithdraw_refines_gen, tx_insWithdraw_refines_gen | cash_only_and_bounds (named by w185) | It does not say that lent money and status stay. is_a_pool_step and the page's sentence 8 do (real Core). |

Rows without a difference: DeriveCancel 7, DeriveExit and DeriveRest (Request 8, Forfeit 11), DeriveDeposit 9
(old 1 to 9), DeriveWithdraw 6 (asks_for_the_payout for 5 old names, is_a_pool_step 1).
The rows of w185 that were waiting for these files are judged in the table above.

## w143-derive (commit a7a5b52a: wip-w143/derive)

Read at 9c004a14; the four files changed since then were compared again. Old statements: origin/main 0f07fd4f.
"Page has it" = the new Audit page states it, so the user loses nothing, but the derivation does not show it.

| tag | old name | derived name | what is lost for a user |
|---|---|---|---|
| ok (lead) | outage_winddown_permissionless_progress, winddown_bounded_exit_game, exit_value_cases | Exit.NobodyStuck, OwnExit, KeepsTheirMoney (proved) | Accepted: the user was told 2026-12-24 01:55 UTC and did not object (3 calls for my own position, 2 + 3 per holder until the gain is paid, one more per other market with too old a price, money less losses at the last prices plus the gain at the ratio). Calls in between: the sentences hold in every reached state, so who is interrupted starts again with the same bound. Fees: the floor subtracts only losses, so none can hide in it. The gain cut is settled. The old statement was a model with one trader. |
| closed 45c08ff0 | resolved_with_open_legs_excluded, pro_rata_claims_fit_pool | Resolve.ResolveCall.OnlyIf, Covers, KeepsCovered, PoolCoversEveryPay (proved) | Nothing. |
| ok | condition of the user's decision 3 (Op 10 skips a resolved market) | refresh_resolved_reached (wsteps-derive 12c6affe, wip-wsteps/derive/OldRefreshClearClaim.lean) | Nothing: record and position unchanged, it gives and takes no cash, on every reached chain. CORRECTION (wfull): the two holes named here before were wrong. `SumsExact`, part of `Sane`, already says that a flat position has no lock and no stored margins. |
| ok | closeAccount_effect, market half | closeMarket_effect | Nobody has to sign (Op 26): decided by the user 2026-12-24. |
| ok | resolveDustSweepPure | sweep_same | Premise "insurance key or reward recipient" (Op 2): told to the user, no objection. |
| closed eb4dd929 | mktInsStepLaw, insurance part | insurance_law, insurance_stays | See core_op_mktInsStepLaw. |
| ok | core_dispatch_nonbankrupt_preserves_buffer_21 | buffer_stays | Old: exactly unchanged outside Ops 13, 16, 17, 24, 25 and a bankruptcy. New: does not fall, if no portfolio of the DEX has a shortfall there. Accepted by the lead: what it may pay is bounded by BufferPaysOnlyPriceRisk. promises.md names `solvent`, another sentence. |
| NEW | op10_refreshLeg_constructive | op10_refresh | Says only that the call succeeds. Missing: dex and market unchanged, side and units stay, margins are the new ones. Page has it (Portfolio 7, 8, 10, 2a). At 0d30e734 and wsteps f8d10a1b: still no theorem says that side and units stay or what the new margins are; wsteps lists PositionsStay as a premise and does not use it for the positions. |
| closed 0d30e734 | op13_clearDeadLeg_constructive, ClearDeadLegSettlesAndClears | op13_clearDeadLeg | Missing: money, price, status and rules of the market stay; the other positions stay (it only says that no new one appears). Page has it (ClearPosition 2, 3). Now: all money, price, status, rules and the other positions stay (Clear.op13_clearDeadLeg). |
| closed 3ca1f6e2 | close_reaped, closeAccount_effect (portfolio) | closePortfolio_effect | Nothing: closePortfolio_empty gives closed and all SOL for every successful close (OldSimpleSpecs). |
| ok | core_dispatch_oracle_field_frame_21 (INVARIANTS) | none | Never 8 `PricesMoveOnlyInAPriceUpdate` says it; no derivation names it. |
| ok | dex totals, exact error codes, exact data length and account counts, receiver of a portfolio's SOL, place in Op 17, `Sane` in Ops 13 and 17 | several | Accepted or harmless. |

INVARIANTS.md names these, but promises.md calls them helper, unclear, file-only or gone. Each needs its new name there
at the switch: handleUpdateOracle_spec, op14_startWindDown_constructive (now windDownPermissionless),
typedChainTrace_preserves_globalInv, LiveOp.isOutflow_iff, core_step_preserves_ledger_withCpi,
core_compiled_trace_no_unauthorized_outflow, updateOracle_summary, withdrawCollateral_summary, liquidate_summary,
five_step_cumulative_move_bound, window_survival, effMaxMove_matches, liquidation_waterfall_conserves_value,
healthy_position_immune_to_liquidation (now healthyRefused, wrip), the five names of PromiseCrossProgram6,
cumBadDebtPaid_21 (gone by decision), the Token-2022 names (gone by decision).

Files without a difference for a user: BackwardSafety, Censorship (its own part), CutSide, Losses, Shares, InitDex,
Create, End, Withdraw, Op2Open, Payments; Histories except insurance_stays.

Old audit rows of Ops 2, 16, 17 and 19 (Core/Audit/AdminAndOracle and WindDown), compared 2026-12-24:

| tag | old name | derived name | what is lost for a user |
|---|---|---|---|
| closed 3ca1f6e2 | CloseAccountAuthAndRentReturn | closePortfolio_effect, closeMarket_effect | Nothing: closePortfolio_empty, closeMarket_empty, closeMarket_counts. The counts use never-page sentence 9, on a reached chain (proved on core-landing-wmain-counts 0d7b195e, not yet merged). |
| closed 3ca1f6e2 | CloseAccountRejectsUnauthorizedOrNonEmpty | none | Nothing: closePortfolio_refused, closeMarket_refused; open interest or units left follows from closeMarket_counts, on a reached chain. |
| closed 3ca1f6e2 | ResolveMarketTransitions | resolveMarket_effect, op16_resolveMarket | Nothing: resolve_noGain, resolve_pots. |
| closed 3ca1f6e2 | ClaimResolvedPayoutAndSolvency | claim_exact, op17_claimResolved; claim_both, claim_keeps, claim_auth, claim_frame (wsteps) | Nothing: claim_last, claim_keeps. |
| ok | CreateMarketInitAndDexId | createMarket_effect | Everything is there except "lent insurance is 0", which ExactlyAsAsked gives. ADL factors are gone, and no price is given at creation. |
| ok | CreateMarketRejectsBadParams | none | Not derived; follows at once from Works (`d.ok` exactly when `Allowed`: 209 bytes, account never used). |
| ok | ResolveMarketRejectsInvalid, ClaimResolvedRejectsNonResolved | none | Follow at once from OnlyIf. |

## oracle-records (commit bfe4cf35: Percolator/Oracles/Proofs/AdapterOldPromises.lean) and Core Op 4, rows of wrecord

The adapter changes its design: a separate Record instruction reads the feed, the crank uses what was recorded in the
same slot. The file is on oracle-records only, not on main or core-landing.

| tag | old name | derived name | what is lost for a user |
|---|---|---|---|
| closed | AdapterCrankGuardAndClamp: the price comes from the pinned feed | LivePriceWasRecorded, SidesComeFromTheFeed | Over any history a live side was live before or was read from the feed fixed at Init. On branch wrecord-adapter-history (3dd17c4d), read, not yet compiled by wfull; not on main. |
| closed | AdapterCrankGuardAndClamp: AdapterImmutableEq | SettingsFixed | Every field except the average and the two recorded sides is fixed over any history, and the account stays. Same commit 3dd17c4d, read, not yet compiled by wfull. |
| NEW | AdapterCrankGuardAndClamp: `UpdateOracleCpiBound` | none | Old: the crank signs with the seeds of its own adapter. New (`Cranked`): account 2 signs, but nothing says that it is this adapter's address. Same as for EwmaOracle below; Core accepts only the market's oracle authority. |
| closed | AdapterUnknownOpRejects | OnlyThreeInstructions | A successful run is Init, Crank or one of the eight record entries; empty data refused. Same commit 3dd17c4d, read, not yet compiled by wfull. |
| NEW | AdapterCrankGuardAndClamp: move plus funding within the step, no funding in an empty market, price bounds | none | Not derived. Page has it (AdapterCrank `Steps`, `PriceSource`, `Age`). Core's own limit is derived (budget_old). At 0cd44316: move_and_funding_within_step is about the pure decision; that the price moves toward the feed is in no theorem. |
| NEW | AdapterCrankRejectsStaleOrBadFeed | none | Not derived. Page has it (AdapterCrank `Possible`, `Good`; AdapterRead). At 0cd44316: no_price_without_good_base and bad_publication_is_not_good speak of the pure decision; no theorem joins them to a successful run (the page Cranked does). |
| closed 0cd44316 | AdapterInitAuthAndPin, AdapterInitRejectsBadAuthOrParams | init_pins_feed_and_market, init_maxFeedAge_capped, init_pythV2_rejects_zero_feedId | Missing: the adapter signed and was never used, the feed account and its owner are stored, the market is genuine, limits on confidence and funding, no other account changes. Page has it (AdapterInit OnlyIf, Effect). AdapterOldPromises.init_rest and init_pins_feed_and_market; the stored limits are in AdapterInit.Init.record. |
| ok | Cranked | same name | Only the names and places of the market fields changed. |
| ok | core_op4_oracle_auth_and_clamp, core_dispatch_funding_cap, UpdateOracleAuthAndBudget, UpdateOracleRejectsUnauthorizedOrSameSlot | oracleAuthAndClamp, fundingCap, updateOracleAuthAndBudget, updateOracleRejects (w143 Cranks) | No difference. promises.md has the last one as open. |
| ok | oracleAdapter_hybrid_ah_horizon_bounded, oracleAdapter_carry_preserves_base_clock, oracleAdapter_maxOracleStaleness_rejects_extremes | hybrid_horizon_bounded, carry_preserves_clock, init_maxFeedAge_capped | No difference. For the last one promises.md names wip-wreward/DerivePropAmm.lean, the wrong file. |
| open | certified_oracleAdapter_crank_sound, _init_sound, _unknown_opcode_rejects | none | The new certified leaf has to say it. |

## EwmaOracle crank and settle (on main since c1c03bd2)

Old statements: c1c03bd2^ (`Audit/EwmaOracle` promises 3 to 7, TypedEwmaAndOcoSpecs, TypedCompanionFixes, the certified
leaf). New: main 0f07fd4f. Compared by reading. **No derivation of these rows exists**, so none is compiled.

| tag | old name | derived name | what is lost for a user |
|---|---|---|---|
| NEW | EwmaCrankGuardAndBounds: `UpdateOracleCpiBound` | none | Old: the crank signs the call with the seeds of its own config and the stored bump. New (`Cranked`): account 3 signs, but nothing says that account 3 is this oracle's address. Init says it for the authority of that time (`Allowed.authority`, `named`). No money is known to depend on it, because Core accepts only the market's oracle authority. One clause in `Cranked` is enough. |
| closed d29d3ae5 | EwmaCrankGuardAndBounds (the rest), EwmaCrankRejectsTerminatedOrSpoofed | none | Not derived. Pages have it (`Cranked`, `Refusals`, `SettlingStepsToSettledPrice`, `UsableQuoteStepsToFeed`, `FeedDownDriftsWithPremium`, `FeedDownNeverRepeatsThePrice`; unchanged settings: `SettingsFixed`). Now derived (wsteps-ewma section below). |
| closed d29d3ae5 | EwmaTriggerSettleMonotonicAndFrame, EwmaTriggerSettleRejectsAfterHoursOrPremature | none | Not derived. Page has it (`Settled`, `Allowed`), and `SettleWorks` is more than before. Now derived (wsteps-ewma section below). |
| closed d29d3ae5 | ewmaOracle_crank_price_clamp_and_horizon, ewmaOracle_terminal_monotonic, ewmaOracle_triggerSettle_requires_active_and_fresh_pyth, certified_ewmaOracle_crank_sound | same names, restated on main | The names stay and now state the new pages. The old statements are not derived. promises.md row 518 names a wrong file for the third. Looked at: the names state the new pages and nobody loses anything (wsteps). |
| ok | clampAfterHoursBandU64_zero | none | Old: a band of 0 means no band. Init now refuses a band of 0 (`EwmaInit.Band`). |
| ok | "refused before any call" (promise 4) | none | The new pages speak of successful runs. A refused instruction changes nothing and its calls are undone, so nothing is lost. |

Rows without a difference: EwmaUnknownOpRejects (kept word for word). The crank and settle witnesses are kept, with
the new instruction bytes.

## wrip-takeover-run (commit f85d50ad: wip-wrip/derive, OldLiq, OldHistory, OldHistoryEver)

| tag | old name | derived name | what is lost for a user |
|---|---|---|---|
| ok | LiquidateRejectsHealthyOrStale (floor 1/2) | healthyRefused (floor 3/5) | A position can be taken from 3/5 of its own margin instead of 1/2, although the whole portfolio is covered. Settled with the user on 2026-12-23, floor included. |
| ok | LiquidateRejectsHealthyOrStale, #338 | fullLockStays | The healthy side of a hedge can be taken when the whole portfolio is not covered. Decided by the user 2026-12-23: WARNING only. |
| ok | LiquidateMode1TakeoverAndPartial, liqSplFlow | none | The fee is cash in the taker's portfolio instead of tokens from the vault. Told to the user 2026-12-24, not an explicit yes. |
| closed 45c08ff0 | LiquidateMode0BankruptcySafety | waterfall | "There are some lent and givenBack with ..." only fixes the sum of lying and lent insurance. Old: insurance does not fall in a bankruptcy. Follows from Portfolio 8 and 12 for the closed position (its gain is 0, so nothing is lent). Now: insuranceStays. |
| closed 45c08ff0 | LiquidateMode1TakeoverAndPartial | none | The cap of the liquidator's fee is in no theorem. Page has it (Takeover 6 `TheFee`); `Promises` in OldLiq lacks it. Now: feeCapped. |
| closed 45c08ff0 | LiquidateMode1TakeoverAndPartial | onlyTheTarget | Not said: how many units leave the loser and arrive at the taker (old: exactly closeQty on both sides). Page has it (Takeover 3, 8). Now: unitsMoved: exactly closeQty, except up to one contract of rounding on a side that was cut (old: exact). |
| closed 45c08ff0 | LiquidateMode1TakeoverAndPartial | marketKept | The comment says prices, rules and money stay; the statement has only contracts, status, insurance and buffer, and that units do not rise. `MarketStays` gives all of it. Now: marketKept: all but raw units and position count stay; raw units may only fall (old: unchanged). |
| closed 45c08ff0 | LiquidateMode0BankruptcySafety | sideCut | The comment says only the closed side loses raw units; the statement does not. Page has it (Portfolio 14). Now: sideCut states the raw units. |
| ok | LiquidateMode0BankruptcySafety | header "WAITS FOR THE USER: closing a broke position pays nobody" | Wrong label, no loss: the old promise already says `d1.vaultBalance = d0.vaultBalance`, so nothing was paid in this case (lead agrees). |
| ok | LiquidateKeepsOtherLegs | otherStays, otherLocks | The other positions are settled instead of untouched; no loss (lead). |
| ok | partial takeover leaves the rest covered | none | Follows from the user's rule of 2026-12-22, "taken = min(requested, needed)"; not listed in the header. |
| ok | noSatLoss | OldHistory | Another condition (number of price updates), disclosed by the author. |

Rows without a difference: takerConsents, onlyActiveAndYoung, fullLockStays, takerCovered, moneyAndFrame, onlyBankrupt,
priceAge, closingMoney, worthKept; withdrawalKeepsMargin, lateDepositorFloor, staysInOrder, neverLessCovered(Ever),
outflowOnlySigned.
promises.md: the five `Liquidate*` rows are "open" under wmain although OldLiq is meant for them.

## reward-history (commit ed9b2235: wip-wreward/DeriveAudit, DeriveReward, DerivePropAmm)

The files are `example` blocks without names. Old statements: origin/main. Nothing compiled.
"Page has it" = the new Audit page states it, so the user loses nothing, but the derivation does not show it.

| tag | old name | derived name | what is lost for a user |
|---|---|---|---|
| NEW | ReachableClaimQuoteForwardLiveness | History.ClaimNeverStuck | "A bidder can always collect" now assumes the vault holds the payment (`TokensReady` includes the balance). The old one did not ask that: it got it from the reachable state. It should follow from SharesCovered + VaultCoversDebts, but nobody shows it. |
| NEW | RewardLedgerReachable, ReachableClaimQuoteForwardLiveness | VaultCoversDebts, EscrowHoldsBids, ClaimNeverStuck | New premises: the Core named in the reward runs Percolator Core; every called program keeps the token rule; no other reward has the same authority; nobody outside signs for program addresses. The old ledger held whatever program StartEpoch called, because it measured what arrived. The new code books the number in the call. AUDIT.md says so; I found no user decision. The premise of the real Core is decided by the user (6); the rest is open. |
| NEW | FeeFundedStartEpochViaCore (part 2) | StartEpoch.ClaimArrives | Only the quote vault is shown (+claim). Not derived: the market's unclaimed reward goes to zero, the DEX vault goes down by that amount, and the call succeeds with the real Core. Part 1: the books are on Core's ClaimReward page, the ledger is kept by the History sentences. |
| NEW | rewardModule_startEpoch_recreated_clears, _recreated_submin_clears | DeriveReward blocks | Old: with a replaced market the call SUCCEEDS and drains the rollover. Derived: only what holds if it succeeds (a comment says "succeeds"; the statement assumes it). `StartEpoch.Works` is there, but `Allowed` is not shown from the old conditions. Same for the success half of `startEpochTail_terminal_dust_succeeds` (already "open"). |
| NEW | rewardModule_deposit_claim_conserved | none | "The program accepts only instruction numbers 0 to 4" is in no block and in no new page. Same gap as w185. |
| NEW | RewardLedgerReachable | none | The reserve rate stays between its bounds in every reachable state: only shown for one settle. |
| ok | SettleEpochForwardLiveness | SettleEpoch.works | `Allowed` asks for the escrow and the authority also when there are no bids. The token movements are on the page (TokensAreBurned), not in the block. |
| ok | SubmitBidTransfersEscrowAndCreditsReceipt | SubmitBid block | The receipt's new amount and owner ("credits the receipt") are not in the block. Page has it (CountsTheBid). |
| ok | SettleEpochClearingAndConservation | Settle block | Not in the block: which epoch and which accounts are allowed; with no bids nothing else changes. Page has it. |
| ok | InitRewardBindsConfigAndPda / ...Rejects... | Init blocks | "The authority did not sign" is gone; it is a program address and cannot sign. |
| ok | SubmitBidRejects..., StartEpochRejects..., Settle..., Claim... | refusal blocks | They say "refused", not "nothing changes" (a failed transaction changes nothing). The bid block omits "no open epoch"; `Allowed` has it. |
| ok | oracleAdapter_maxOracleStaleness_rejects_extremes | DerivePropAmm | "Adapter cap equals MAX_STALENESS" is dropped: on this branch Core's MAX_STALENESS is 1,512,000 and the adapter's cap 9,000. |
| closed b5682f36 | basePublicationId_pure, prepareHybridBase_pure, commitBasePublication_preserves_config, limitMatcher_trailing_trigger_direction | none | promises.md names a file that does not contain them. Now in wip-wmain/derive/RewardCompanions.lean (section below). |

Rows without a difference: Reward.lean 2, RewardInitBid.lean 0, RewardLiveness.lean 1, TypedRewardModuleSpecs 4,
PromiseRewardClaimFwd 2, TypedCompanionFixes 5 (and two matcher sentences not in the table), RewardResolvedDrain 1. New InitReward and StartEpoch pages against
main: nothing weaker (StartEpoch gains NothingFromAnotherMarket).

## wsteps-derive (commit ce4ae0b7: wip-wsteps/derive/OldRefreshClearClaim, OldTradeHandlers)

Old statements: origin/main. Nothing compiled. Both files prove named theorems from the page sentences, taken as
hypotheses (`refresh_resolved` also uses a program proof; it is not an old promise). The old relations InsRel and
BufRel are restated field for field; `oldSweep` matches main's `dustSweepSpec`.

| tag | old name | derived name | what is lost for a user |
|---|---|---|---|
| closed dbcdf9ad | trade_both, tradeWithMatcher_both | OldTradeHandlers.trade_both, .tradeWithMatcher_both | Nothing. 11b AccountsStay (owner, size, SOL) is on the Trade page; 11 keeps the market record. |
| ok | refreshLeg_auth_spec, claimResolved_both | refresh_auth, claim_both | A resolved market may be among them: accepted (protected-files.md, question 3, condition met by `refresh_resolved_reached`). "No exchange-wide totals" is there as "told without objection", not an explicit yes. |
| ok | tradeWithMatcher_auth_spec | tradeWithMatcher_auth | "The matcher program is executable" is gone: accepted (protected-files.md, question 2). |
| closed ce4ae0b7 | trade_both, tradeWithMatcher_both | OldTradeHandlers.rules_kept | Nothing. |
| closed ce4ae0b7 | refreshLeg_both, clearDeadLeg_both, claimResolved_both | refresh_money, clear_money, claim_money | Nothing. |
| closed ce4ae0b7 | claimResolved_dex_auth_spec | claim_money | Nothing. |

Rows without a difference: refreshLeg_auth_spec apart from the note above, clearDeadLeg_auth_spec, trade_auth_spec.
`cumBadDebtPaid`: decision is in protected-files.md.

## core-386-wmain-derive (commit a050768a: wip-wmain/derive/Old*Rows)

Read: the index OldPageRows and the six files (18 old statements). Its rows that point to w143 and wrip files are
reviewed in those sections. Old statements: origin/main. Nothing compiled.

| tag | old name | derived name | what is lost for a user |
|---|---|---|---|
| ok | TradeAuthSolvencyAndFrame | OldTradeRows.op11_old | Op 11 with all quantities 0 succeeds and changes nothing: now in protected-files.md, as told (not an explicit yes). |
| ok | RefreshLegSafetyAndFrame | OldOtherRows.refresh_old | The data byte 2 refresh is gone: now in protected-files.md, as told (not an explicit yes). |
| closed a050768a | WithdrawCollateralIMReachable | OldWithdrawRows.withdraw_leaves_initial_margin | Stated now, premise a reached chain. |
| closed a050768a | ClearDeadLegSettlesAndClears | OldOtherRows.clear_old, clear_reached | No DEX premise any more; takes the page sentences StaysSane and EveryRecordNamesARealDex (proved in Proofs). |
| closed a050768a | TradeAuthSolvencyAndFrame, TradeWithMatcher... | op11_old, op23_old | op11_old and op23_old conclude MoneyIsThere now. |
| ok | TradeRejectsUnsignedOrAliased | op11_unsigned_refused, op11_price_refused | Price limit only on reached chains, and a too high price in a market with quantity 0 is ignored (nothing trades). |
| ok | SetMatcherOwnerOnly | matcher_owner_only | The two-account form that cleared the matcher is gone; naming the System program does it. |
| ok | RefreshLegRejectsResolved | none | Accepted (question 3). The condition is derived on wsteps (`refresh_resolved_reached`), not here. |
| ok | CoreBucketVaultLedger | vault_reached | Assumes `OnlyItSigns` for the vault (true of every program address on the real chain; on the page). |
| ok | ClearDeadLegSettlesAndClears | clear_old | The new clear does not settle first: an unsettled position needs a refresh before it (on the page). |

Rows without a difference: 10 (SetMatcherRejectsUnsigned, StartWindDown, UpdateOracle, CloseAccountRejects with
question 4 accepted, ResolveMarket, ClaimResolved and ClearDeadLeg rejects, TradeWithMatcherRejects with question 2
accepted, CoreBucketVaultLedger, PflMarginHeaderLedger with "reached chains").

## wpin-old-trade (commit 37543504: wip-wpin/derive/OldTrade.lean)

Old statements: origin/main. Nothing compiled. promises.md still points these rows at wwords-core-derive 49a75090.
`both_signed`, `opened_both`, `handed_over` for Op 11 are in the w143 section. PromiseCoreWaveHandlersTrade is not
claimed by this file; its refresh, claim and matcher theorems are in the wsteps section.

| tag | old name | derived name | what is lost for a user |
|---|---|---|---|
| ok | core_dispatch_bilateral_reduce_close_exists | reduce_at_mark, reduce_works (premise `others`) | Two owners who reduce are now refused if either has a position in ANOTHER market that is not up to date. Old did not look at other markets. A refresh first helps (same transaction). The page says it; no line in protected-files.md. Settled: told to the user without objection (protected-files.md). |
| ok | core_dispatch_bilateral_reduce_close_exists | payer_closes (premise `young`) | Closing in full away from the mark, in an active market, now needs a young price. Old `PayerOk` asked no age. No line in protected-files.md. Settled: told to the user without objection (protected-files.md). |
| closed 88c464c3 | core_dispatch_bilateral_reduce_close_exists (`Reduced`) | call_reduced | Nothing. ReducedState states the locks (full, or no free money) and that a fully closed place is free. Read, not built. |
| closed 88c464c3 | core_dispatch_bilateral_reduce_close_exists | call_reduced | Nothing. 11b AccountsStay is on the page (dbcdf9ad); at_mark_reduced and works_reduced join success with the state after. Read, not built. |
| ok | core_dispatch_bilateral_reduce_close_exists | reduce_works | Asks wider number bounds (`fits`, `count`, not reachable) and `VaultCovers` (holds over histories with `OnlyItSigns`). |
| ok | fundedLegPnl_le_pool | share_le_funds | A gain counts up to the pool plus insurance that may be lent (user decision). Premise `gain <= owed`. |
| ok | creditedLegPnl_stale | share_stopped | Old-price half given up: a booked gain of a closed position (protected-files.md). Open positions still need a young price to open; no theorem here says that. |
| ok | tradeWithMatcherEntry_auth_spec | matcher_auth | Executable matcher and "something is traded" gone (questions 2 and 1, accepted). |
| ok | matcherLeg_valid | only_valid_quotes | Nothing lost. But a traded market now needs a limit price (old: 0 meant none). On the page; no line in protected-files.md. |

Rows without a difference: 6 (matcherHeader_valid, creditedLegPnl_le, fundedLegPnl_le, requirePortfolioIm_header,
tradeCore_openImChecks, tradeCore_handOffImCheck; the margin ones are stricter in what gains count).

## Other programs that already run new pages on main (checked 2026-12-24, main 0f07fd4f)

"Run" = I compiled the derivation against the build of 0f07fd4f: no error, no `sorry`.

| Program | Protected files | Old Audit page |
|---|---|---|
| Governance | derived, run (`governance/Derive.lean`) | derived, run: branch gov-wmain-derive 4498eb47, `wip-wmain/governance/Derive.lean` (wmain; copy: `wfull-derive/governance/DeriveOldAudit.lean`). Two weaker points, see below |
| Incentives | derived, run (`DeriveIncentives.lean`) | **Not derived:** `Audit/Incentives.lean` (Op0 to Op8, `GlobalIssuanceCap`, `EpochCapSumInv`, `PoolScoreLedger`, `UnknownOpcodeRejects`), deleted in 24d7cf01 |
| LimitMatcher | derived, run (`limit/LimitProtected.lean`) | derived, run with the old files restored (`limit/LimitOldAudit.lean`). `paused` is not in it (accepted) |
| PropAMM | Init is restated as `PropAmmInit.Created` | on main only; core-switch deletes the old pages, see the last section |
| Insurance 1, 4, 5, 6 | the files stay and compile; what they say of the withdrawal is open until Op 2 switches | derived, run (`insurance/`); without the old `Deposit.Works` (no loss, lead) |
| Insurance 3 | - | derived, run (`w272/DeriveClose.lean`) |

Reward and OracleAdapter: new pages are on main, but the old programs still run and their old promises still stand.
Governance, closed 2026-12-24. I compiled wmain's file on 0f07fd4f (no error, no `sorry`, three standard axioms) and read its
statements against the old ones. `GovernanceRejectsUnknownOpcode`: `unknown_refused`, no difference.
`EscrowBytesOnlyOwnerOrVoteLock`: `escrow_only_owner`. `EscrowGenesisAndPreservation`: `escrow_solvent`, `opened_vault`.
Weaker, accepted by the team lead (as passed on by wmain): (1) the last two speak of chains that Governance can reach,
not of any chain; (2) an escrow that nobody touched keeps the same record, not said byte by byte.
Incentives: no derivation of the old page found in the notes or in the `wip-*` folders of the branches.
Incentives: compared by reading in the next section.
`DeriveClose.lean` does not print its axioms; the other files that print them show only the three standard ones.

## Incentives, the old page Audit/Incentives.lean (main before 24d7cf01) against the new pages (main 0f07fd4f)

Compared by reading. "D:" names a theorem that already exists in `wfull-derive/DeriveIncentives.lean` (it compiles on 0f07fd4f).
Result: no promise about money is lost. The caps and payouts are the same formulas.
Used below for "reached": the new history sentences speak of chains reached from a fresh deployment, the old ones of any
state with the invariant.

### Caps, and who can claim how much

| tag | old name | what says it now | what is lost, or left to derive |
|---|---|---|---|
| NEW | PoolScoreLedger, PoolScoreState: all unclaimed scores of a pool together fit | `ClaimNeverShort` (one checkpoint at a time), `ClaimsWithinPool` | No sentence adds them up: unclaimed scores together <= `totalScore`, and `totalMinted * totalScore + scores * cap <= totalScore * cap`. No owner is short by it, since `ClaimNeverShort` holds at every time and in any order of claims. |
| NEW | PoolScoreState: nothing is minted before claims open | `Claim.Allowed` (each claim) | No sentence about the pool over a history. |
| NEW | EpochCapState: no pool for an epoch that has not started | `OpenPool.Allowed` (each opening), D: no_earlier_pool | No sentence that says it for a reached chain. |
| NEW | GlobalIssuanceCap, last part: within the voted rate, for any epoch (old: if every pool has its cap at that rate) | `RunningEpochAtItsRate`, only while the epoch runs; D: global_epoch_cap | For a past epoch: join it with `PoolsKept` and `OpenPool.Allowed`. |
| open | GlobalIssuanceCap, EpochCapSumInv: caps and minted amounts of an epoch, over all targets, within the schedule | `EpochWithinSchedule`, `WeightsWithinWhole`, `PoolsKept` | Same bound. Not derived in the old form. "Within `terminalEpochMint`" follows from `scheduled`. |
| open | Op3ClaimEpoch: who, how much, tokens and supply rise by exactly the payout | `Claim.OnlyIf`, `Effect`, `Tokens`; D: claimed, claim_prefix | D has who and how much. Left: the tokens and the supply from "it succeeded" alone (`Claim.Tokens`; the mint's authority from `TokenRefusal`). |
| open | Op3ClaimEpochForward, ...FromLedger: a claim that is due succeeds | `Claim.Works`, `IncWaitClaimLiveness`; D: claim_epoch | The first is D. Left: the second, from `IncWaitClaimLiveness` with `Claim.Tokens`. That mint and destination are not executable was asked before too. |
| open | Op1InitEpochPool: the cap of a pool | `OpenPool.OnlyIf`, `Effect`; D: pool_opened | Same formula. Left: the cap is at most the schedule times the weight held back (D: weight_le_reservation gives the step). |
| open | Op2SubmitReceipt: what a submission adds | `Submit.OnlyIf`, `Scores`; D: submitted, resubmit_counts_nothing | Left: the checkpoint's new score and its fields. That target and checkpoint are at their addresses is now true for reached chains (`RecordsAtTheirAddress`), no longer a check of the call. |

### The other operations

| tag | old name | what says it now | what is lost, or left to derive |
|---|---|---|---|
| NEW | the examples of Ops 4 (three kinds), 6, 7, 8 (three kinds) | `SomeClaim` only covers a submission and a claim | For ApplyRate, ApplyWeight, AddTarget, the three vetoes, CloseCheckpoint and CloseApplied nothing shows any more that a call exists that is `Allowed`. `Works` alone does not show it. |
| open | Op7CloseAppliedProposal: not before the proposal's deadline | `CloseApplied.Allowed` (`closeSlot`), `Marks`; D: mark_closed, closed_no_reapply_* | The deadline is now stored in the mark. No sentence says that a mark keeps it until it is closed. What it is for, no second apply, is `NoApplyTwice`. The rent goes only to who paid it (before: to any account the caller named). |
| open | Op4ApplyGovProposal | `ApplyRate`, `ApplyWeight`, `AddTarget`; D: applied_rate, applied_weight, added_target, before_deadline, vetoed_never_applied | A new target has no mark. `OneTargetPerProposal` holds unless a VetoAdd came between; to exclude that too, join it with Governance `WhatPassedStays`. |
| open | Op8VetoPendingActivation | `VetoRate`, `VetoWeight`, `VetoAdd`; D: veto_rate, veto_weight, veto_add, veto_add_address, old_veto_add | A vetoed target is closed instead of emptied. |
| ok | Op0InitIncentives | `Init.OnlyIf`, `Effect`; D: born_and_mint, registry_born | The first targets come with `AddFirst`; until then no other operation accepts the config. |
| ok | Op6CloseReceiptCheckpoint, with its last part (nothing left at the address in the same transaction) | `CloseCheckpoint.*` (`Closed`); D: checkpoint_closed | - |
| ok | Op5AllocRecord | the operation is gone; `New`, `Paid` in the six that create a record; D: alloc_pool | - |
| ok | UnknownOpcodeRejects | `UnknownRefused` (from 14 on) | - |
| ok | every "is rejected" half | `OnlyIf` of the same operation | Follows at once. |

What the new program refuses and the old one did not say anything about: more accounts or more data bytes than asked, a
pool for a target of weight 0, and a rate or weight proposal with a lower number than the last one applied. The last one
is on the page (`NeverOlder`); I find no line in protected-files.md about it. An open withdrawal request no longer stops
the count of the remaining shares: accepted (protected-files.md, Incentives b).

## wwords-core-derive (commit 49a75090: wip-wwords/OldFromNewTrade.lean)

Rows of promises.md still point here. The file is proved over the draft text (trade_promises_v10), not over the page on
core-switch. Nothing compiled by me. Better proofs for six of the eight rows are in other sections.

| tag | old name | derived name | what is lost for a user |
|---|---|---|---|
| ok | matcherHeader_valid, matcherLeg_valid, creditedLegPnl_le, fundedLegPnl_le, creditedLegPnl_stale | see wpin-old-trade above | Point the rows there. For stale: MoreNeedsAll asks Priced before opening, so an old price counts only for a closed position (accepted). |
| ok | handleTrade_spec | wip-wrip/derive/OldTrade.signedByBoth (832bdabf, current pages) | Nothing: two different portfolios, both owners sign. Point the row there. |
| closed b9c61898 | reduce_only_never_increases_risk | wip-wwords/ReduceOldFromNew.buyer_reduces, seller_reduces | The side does not grow or flip. The margin clause is not derived; it follows from size by reading. |
| closed b9c61898 | compiled_close_strictly_reduces_position | ReduceOldFromNew.buyer_reduces, seller_reduces, others_keep | Strict only in an uncut market or for more than 1 smallest unit. The old kernel bounds went with the kernel. |

## wfull-notes (commit d4886d63: wip-wfull/limit/LimitProtected.lean)

The file is over main's Limit page (fills by CPI). core-switch has the quote page. At 79f9ae3a its own Verify files
proved the protected names from that page (840470bd deletes AbstractCompanionSuite and TypedCompanionFixes); judged
against those statements. Nothing compiled by me.

| tag | old name | derived name | what is lost for a user |
|---|---|---|---|
| ok | limitMatcher_place_requires_owner_signer, limitMatcher_cancelAll_requires_owner_signer, limitMatcher_crankTrailing_requires_active | same names on core-switch | Nothing. |
| ok | limitMatcher_match_checks_lpPfl_and_caller | same name: IsBook and FromPercolator | CallerIs has the same five instruction facts. `paused` is gone (accepted). |
| ok | limitMatcher_trigger_price_sound, limitMatcher_stop_trigger_direction, tryFillOrderSlot_untriggered_stop_requires_trigger | same names on core-switch | Nothing. The old mark, band and limit are now those of the request's row. |
| ok | AccountCounts, Effects, LimitAndSize, MarketOrderPrice, NeverBeyondSize | same names on the quote page | Same sentences over quote rows. |
| ok (lead) | FillWorks, SomeFill | QuoteWorks, SomeQuote (wip-wrecord/OldFill.lean 9654e277 says what differs) | Settled: main's page already answers each offer by one order (sentence 8, the first that fits), so part fills are not new; the best price for the taker is an improvement; no band exemption was accepted by the user (point 8 of percolator-lean#409); only reduce by the maker's position is what the flag means. |

## Rows of the old pages with no branch in promises.md (checked against core-switch 79f9ae3a)

| tag | old name | derived name | what is lost for a user |
|---|---|---|---|
| ok | RefusalChangesNothing (Deposit, InitPortfolio, Pots) | definition of Attempt.after and committed; Call.ExactlyThisManyAccounts | Nothing. The `NothingLeftOut` that promises.md names is another program's. |
| ok | claimReward_exitStep_v1, claimReward_splV1_iff_of_exitStep, payout_exitStep_v1, withdrawBuffer_*, withdrawInsurance_* (7) | DeriveW271 claimExact, potExact; effects: OnlyThisPotPays, OnlyTheRewardPays, NothingElseChanges, TokensArrive | Success is exact only when the token accounts are ready (lead). The effect half is by reading. |
| ok | ins_cancel_requeue_cap_growth | requestAfterCancel, limitNotLower, limitHigher | The two steps are not composed in Lean; that the new request succeeds is Request's "always" sentence. |
| ok | prop_genesis_nonempty, prop_quote_nonempty | contextExists, quoteFills with QuoteWorks | Examples only. |
| ok | MatcherPromises, Created (PropAmmInit) | wrecord/PropAmmOld.lean (backup folder only, no commit) | quote_promise does not restate "no old price"; QuoteExactlyWhenAllowed says it. The request's mode is gone with the request. |
| ok | WithdrawCashOnlyAndBounds, RealCoreWithdrawLive, RealCoreDelayedExitLive, RealCoreExitPromises | w185 and w272 sections | Payouts above 0 only (decision 5). |

## wsteps-ewma (commit d29d3ae5: wip-wsteps/derive/OldEwma.lean)

Read against EwmaOracle promises 3 to 6 before c1c03bd2; definitions and offsets compared. Not built by me.

| tag | old name | derived name | what is lost for a user |
|---|---|---|---|
| open | EwmaCrankGuardAndBounds | OldEwma.crank_accepted | Only what the header says: account 3 is not said to be the address of the config's seeds (wwords: signer theorem). |
| ok | EwmaCrankRejectsTerminatedOrSpoofed, EwmaTriggerSettleMonotonicAndFrame, EwmaTriggerSettleRejectsAfterHoursOrPremature | OldEwma.crank_rejects, .settle_accepted, .settle_rejects | Nothing beyond the header. |

## core-landing-wmain-derive (commit ac54e81c: wip-wmain/derive/OldSimpleSpecs.lean, header lines for AbstractSimpleSpecs)

The four handler specs on origin/main compared with the w143 theorems that the header names. Not compiled.

| tag | old name | derived name | what is lost for a user |
|---|---|---|---|
| ok | startWindDown_checked, startWindDown_effect, handleStartWindDown_spec | Cranks.windDownPermissionless, windDownRejectsFresh | Nothing: the premises of the first follow from a success by the page. |
| ok | initPortfolio_record, initPortfolio_effect, handleInitPortfolio_spec | Cranks.exactlyAnEmptyPortfolio, neverOverwritesOwnerSigned, genuineDex, nothingElseChanges | Nothing. |
| ok | setPortfolioMatcher_effect, handleSetPortfolioMatcher_spec | Owner.setPortfolioMatcher_effect | The two-account form is gone (on the page). |
| ok | oracle_effect, handleUpdateOracle_spec | Cranks.updateOracleAuthAndBudget, updateOracleRejects, oracleAuthAndClamp, fundingCap | Nothing. |
| ok | resolveMarket_effect, handleResolveMarket_spec, createMarket_effect, handleCreateMarket_spec, initDex_effect, initDex_genesis_effect, handleInitDex_spec, closeAccount_effect, handleCloseAccount_spec, close_reaped | End, Create, InitDex, Owner (w143) | Nothing beyond the dropped DEX sums, as in the w143 section. |
| ok | handleInitDex_rejects_accounting_extensions, handleInitDex_rejects_permanentDelegate, handleInitDex_accepts_kyc_extension, test92KycMint_layout, test92PermDelMint_rejected, test92KycMint_accepted, test92_initializeAccount3_syscall_exists | none | Token-2022 ends: decided by the user (protected files). |

## core-landing-wmain-derive (commit c5c70973: wip-wmain/derive/Invariant.lean)

Compared with `CustodyInv`, `AuthFrozen` and the two old statements. Not compiled.

| tag | old name | derived name | what is lost for a user |
|---|---|---|---|
| ok | core_compiled_trace_preserves_globalInv | OldInvariant.keeps_along_every_history | No stored DEX totals (so no equality with the vault) and no permanently retired market account: accepted by the lead as decided or told (header). Histories instead of any state: accepted. |
| ok | compiled_trace_backs_five_buckets | OldInvariant.vault_covers_five_kinds | Nothing. |


## core-landing-wmain-derive (commit b5682f36: wip-wmain/derive/RewardCompanions.lean)

Compared with the old statements on origin/main. Author says it compiles; not built by me.

| tag | old name | derived name | what is lost for a user |
|---|---|---|---|
| ok | limitMatcher_trailing_trigger_direction | OldRewardCompanions.trailing_row | Nothing: the answering order is the one the new matcher picks. |
| ok | commitBasePublication_preserves_config | OldRewardCompanions.record_keeps_setup | Recording also moves the smoothed price (word 296), which the old handler wrote in another step. |
| ok | basePublicationId_pure, prepareHybridBase_pure | header lines: helper, frame | Nothing: facts about internal functions of the old handler. |
| ok | MarketPaysThisReward | Reward.Proofs.InitReward.marketPaysThisReward | Nothing: the same sentence with the new record names. |


## core-386-wmain-derive (commit 3ca55217: OldPageRows.lean), weaker page rows accepted

| tag | old name | derived name | what is lost for a user |
|---|---|---|---|
| ok (lead) | DepositWorks, ExactlyAnEmptyPortfolio, InitWorks | OldPageRows lines | Accepted (team-lead): extra accounts are refused, the portfolio key signs at setup, unused bytes are not spoken of. |
| ok (lead) | TheDexCounts, OnlyThisPotPays, ExactPayout, WithdrawCollateralBooksAndOwner | OldPageRows lines | Accepted (team-lead): the DEX stores no totals; classic SPL Token only for now. |
| ok (lead) | PflMarginHeaderLedger, ClearDeadLegSettlesAndClears | OldPageRows lines | Accepted (team-lead): histories instead of any state; refresh first in the same transaction. |
| ok (lead) | TradeWithMatcherAuthSolvencyAndFrame, TradeWithMatcherRejectsUnsignedOrBadMatcher | OldPageRows lines | Accepted (user, yes to all 3): an executable matcher is not promised. |

## wwords-matcher-rows (commit b9c61898: wip-wwords/MatcherOldFromNew.lean)

| tag | old name | derived name | what is lost for a user |
|---|---|---|---|
| ok | MatcherInitPinsAuthorityAndFrame, InitPromises | PromisePropAmm.matcher_init_pins_authorities | Nothing beyond the decided rewrite of the matcher. |
| ok | MatcherQuoteBoundsReturnAndFrame | PromisePropAmm.matcher_match_return_header_and_bounds | New request and price rule (decided). |
| ok | MatcherRejectsBadAuthOrPausedOrUnknown, MatcherUpdateAuthAndImmutableAllowlist | PromisePropAmm.rejects, matcher_config_requires_authority, update_apart | Nothing. |
| ok | LimitBookPromises, MatchersAllPromises | limitBook_kept, matchers_all_complete | Fills by CPI became quotes (decided). |
