# Old promises: where each one is derived from the new pages

Every sentence of the pages and protected files as they were at `e2d03e89aff4`, before the switch
(percolator-lean#415, percolator-lean#420), with the file that derives it from the sentences of today's pages.

- Passed: `wip-w143/derive/run.sh` (every file alone, axioms checked). Main `6c7cb15c`: all 93 files of that time in one
  run, then `OldExit` (rewritten), `OldQueueRows` (new) and three files with a new header. Main `add69491`: `OldTrade`
  (now from the page alone), `OldCoreModel`, `OldLinkedCore`, `OldKeptPages`, `OldKernel`,
  `OldKernelClaims`, `OldSimpleBoth`. A page that is renumbered later is no
  reason to run a row again, unless a sentence that it uses got weaker.
- "weaker" and "replaced by decision" are said where they hold; the file has the details.
- A text without a theorem name is what the file's header says about the row.
- "Left to the certification" (withdrawals): `certified_insuranceModule_withdraw_sound` on main.
- Every row has a derivation, a decision that ended it, or a reason why it is not a promise; "no successor" marks what
  no sentence says today. 44 rows of this file say "weaker"; the section "Weaker
  points that stood only in the headers of the files" has the rest.
- Pages that are still there: of their 449 sentences and words, 342 are the same text today. The others were
  read one by one and are in the tables or in "Pages that are still there".

## Derived (438)

### `Verify/AbstractSimpleSpecs.lean`

| old statement | derived in |
|---|---|
| `startWindDown_checked` | wip-wmain/derive/OldSimpleSpecs: Cranks.windDownPermissionless, Cranks.windDownRejectsFresh |
| `startWindDown_effect` | wip-wmain/derive/OldSimpleSpecs: Cranks.windDownPermissionless, Cranks.windDownRejectsFresh |
| `handleStartWindDown_spec` | wip-wmain/derive/OldSimpleSpecs: Cranks.windDownPermissionless, Cranks.windDownRejectsFresh |
| `initPortfolio_record` | wip-wmain/derive/OldSimpleSpecs: Cranks.exactlyAnEmptyPortfolio, neverOverwritesOwnerSigned, genuineDex, nothingElseChanges |
| `initPortfolio_effect` | wip-wmain/derive/OldSimpleSpecs: Cranks.exactlyAnEmptyPortfolio, neverOverwritesOwnerSigned, genuineDex, nothingElseChanges |
| `handleInitPortfolio_spec` | wip-wmain/derive/OldSimpleSpecs: Cranks.exactlyAnEmptyPortfolio, neverOverwritesOwnerSigned, genuineDex, nothingElseChanges |
| `setPortfolioMatcher_effect` | wip-wmain/derive/OldSimpleSpecs: as handleSetPortfolioMatcher_spec |
| `handleSetPortfolioMatcher_spec` | wip-wmain/derive/OldSimpleSpecs: Owner.setPortfolioMatcher_effect |
| `resolveMarket_effect` | wip-wmain/derive/OldSimpleSpecs: as handleResolveMarket_spec |
| `handleResolveMarket_spec` | wip-wmain/derive/OldSimpleSpecs: End.resolveMarket_effect, Owner.sweep_same; resolve_noGain, resolve_pots (the DEX sums are gone) |
| `oracle_effect` | wip-wmain/derive/OldSimpleSpecs: Cranks.updateOracleAuthAndBudget, updateOracleRejects, oracleAuthAndClamp, fundingCap |
| `handleUpdateOracle_spec` | wip-wmain/derive/OldSimpleSpecs: Cranks.updateOracleAuthAndBudget, updateOracleRejects, oracleAuthAndClamp, fundingCap |
| `closeAccount_effect` | wip-wmain/derive/OldSimpleSpecs: as handleCloseAccount_spec |
| `handleCloseAccount_spec` | wip-wmain/derive/OldSimpleSpecs: Owner.closePortfolio_effect, Owner.closeMarket_effect; closePortfolio_empty, closeMarket_empty |
| `initDex_effect` | wip-wmain/derive/OldSimpleSpecs: InitDex.old_success |
| `handleInitDex_spec` | wip-wmain/derive/OldSimpleSpecs: InitDex.old_success |
| `createMarket_effect` | wip-wmain/derive/OldSimpleSpecs: as handleCreateMarket_spec |
| `handleCreateMarket_spec` | wip-wmain/derive/OldSimpleSpecs: Create.createMarket_effect (the DEX sums are gone) |
| `handleInitDex_rejects_accounting_extensions` | wip-wmain/derive/OldSimpleSpecs: ended by the user's decision (Token-2022) |
| `handleInitDex_rejects_permanentDelegate` | wip-wmain/derive/OldSimpleSpecs: ended by the user's decision (Token-2022) |
| `handleInitDex_accepts_kyc_extension` | wip-wmain/derive/OldSimpleSpecs: ended by the user's decision (Token-2022) |
| `test92KycMint_layout` | wip-wmain/derive/OldSimpleSpecs: ended by the user's decision (Token-2022) |
| `test92PermDelMint_rejected` | wip-wmain/derive/OldSimpleSpecs: ended by the user's decision (Token-2022) |
| `test92KycMint_accepted` | wip-wmain/derive/OldSimpleSpecs: ended by the user's decision (Token-2022) |
| `test92_initializeAccount3_syscall_exists` | wip-wmain/derive/OldSimpleSpecs: ended by the user's decision (Token-2022) |
| `initDex_genesis_effect` | wip-wmain/derive/OldSimpleSpecs: InitDex.old_genesis (the DEX sums are gone; `Sane` and `VaultCovers` take their place) |

### `Verify/PromiseCoreCranksFwd.lean`

| old statement | derived in |
|---|---|
| `closeLong` | wip-w143/derive/Clear: op13_clearDeadLeg (the case SIDE_LONG) |
| `closeShort` | wip-w143/derive/Clear: op13_clearDeadLeg (the other case) |
| `op13_clearDeadLeg_constructive` | wip-w143/derive/Clear: op13_clearDeadLeg |
| `op10_refreshLeg_constructive` | wip-w143/derive/Clear: Refresh.op10_refresh (it succeeds), and in wip-wsteps (what it does) OldRefreshClearClaim.refreshed, OldRefreshClearClaim.refresh_frame |
| `op17_claimResolved_constructive` | wip-w143/derive/Clear: End.op17_claimResolved |
| `refresh_witness` | wip-w143/derive/Clear: Witnesses.refresh |
| `clear_witness` | wip-w143/derive/Clear: Witnesses.clear |
| `claim_witness` | wip-w143/derive/Clear: Witnesses.claim |

### `Verify/PromiseCoreWindDownFwd.lean`

| old statement | derived in |
|---|---|
| `op19_closeAccount_constructive` | wip-w143/derive/Cranks: Owner.op19_closeAccount |
| `startWindDown_witness` | wip-w143/derive/Cranks: Witnesses.windDown |
| `closeAccount_witness` | wip-w143/derive/Cranks: Witnesses.close |
| `op16_resolveMarket_constructive` | wip-w143/derive/Cranks: End.op16_resolveMarket |
| `resolveMarket_witness` | wip-w143/derive/Cranks: Witnesses.resolve |

### `Verify/PromiseCoreFlatWithdrawFwd.lean`

| old statement | derived in |
|---|---|
| `ledger` | a step about memory inside the old withdrawal, used only by withdraw_runs |
| `withdraw_runs` | wip-w143/derive/Withdraw: helper: used only by op7_flat_withdraw_exists |
| `op7_flat_withdraw_exists` | wip-w143/derive/Withdraw: op7_flat_withdraw |
| `op7_flat_withdraw_witness` | wip-w143/derive/Withdraw: Witnesses.withdraw |

### `Verify/PromiseCoreBackwardSafety.lean`

| old statement | derived in |
|---|---|
| `tradeNettedCore_flip_bothIm` | wip-w143/derive/BackwardSafety: opened_both, handed_over |
| `handleTrade_bothIm` | wip-w143/derive/BackwardSafety: opened_both, handed_over |
| `handleLiquidate_partial_second_errors_of_post` | wip-w143/derive/BackwardSafety: not_twice, settled_refused |
| `handleClaimResolved_exact_payout` | wip-w143/derive/BackwardSafety: claim_exact, claim_once |

### `Verify/PromiseCoreCompiledBridge.lean`

| old statement | derived in |
|---|---|
| `compiled_trace_abstract_solvency` | wip-w143/derive/Histories: solvent |
| `close_reaped` | wip-w143/derive/Histories: Owner.closePortfolio_effect, Owner.closeMarket_effect |
| `reaped_trace_safety` | wip-w143/derive/Histories: market_stays, market_frozen |
| `LedgerTrace.handler` | wip-w143/derive/Histories: reached_next (any accepted call goes on from a reached chain, with no premise about funds) |
| `LedgerTrace.safety` | wip-w143/derive/Histories: market_stays, solvent, surplus_stays |
| `initDex_summary` | wip-w143/derive/Histories: InitDex.old_success |
| `updateOracle_summary` | wip-w143/derive/Histories: Cranks.updateOracleAuthAndBudget |
| `trade_summary` | wip-w143/derive/BackwardSafety: `both_signed` |
| `depositCollateral_summary` | wip-w143/derive/Histories: Payments.dep_onlyWithPermission, Payments.dep_tokensArrive, Payments.dep_goalGetsIt |
| `withdrawCollateral_summary` | wip-w143/derive/Histories: Op7Open.books |
| `liquidate_summary` | wip-w143/derive/Histories: in wip-wrip OldLiq.healthyRefused, OldLiq.onlyActiveAndYoung, OldLiq.onlyBankrupt |
| `initDex_rejects_token2022_accounting_extensions` | wip-w143/derive/Histories: ends by decision of the user (Token-2022 is not taken as money) |
| `collateral_mint_freeze_guard` | wip-w143/derive/Histories: InitDex.freeze_guard |
| `vault_owned_by_pda_no_delegate` | wip-w143/derive/Histories: vault_no_delegate |
| `compiled_trace_vault_no_delegate` | wip-w143/derive/Histories: vault_no_delegate |
| `globalInv_nonzero_cachedIm_witness` | wip-w143/derive/Histories: Witnesses.sane_with_positions |
| `initDex_establishes_globalInv` | wip-w143/derive/Histories: InitDex.old_genesis |
| `genesis_initDex_trace_globalInv` | wip-w143/derive/Histories: InitDex.old_genesis, solvent, margin_exact, surplus_stays, no_unauthorized_outflow (the old one also adds up what every step paid in and out; here it is said of each step) |
| `genesis_initDex_concrete_witness` | wip-w143/derive/Histories: InitDex.one_is_made, InitDex.old_genesis |

### `Verify/RefineWindDown.lean`

| old statement | derived in |
|---|---|
| `op14_startWindDown_constructive` | wip-w143/derive/Cranks: windDownPermissionless |

### `Verify/TypedAdlSafety.lean`

| old statement | derived in |
|---|---|
| `effQtyCeil_covers_true_notional` | wip-w143/derive/CutSide: covers_true_notional |
| `raw_le_thousand_oi_of_adl_min` | wip-w143/derive/CutSide: least_ratio |
| `rawB_le_thousand_eff` | wip-w143/derive/CutSide: units_le |
| `winnerGainK_toNat` | wip-w143/derive/CutSide: up_same |
| `gain_le_loss_le_gain_add_one` | wip-w143/derive/CutSide: rounding |
| `applySidePay_usd_roundtrip_bleed_bound` | wip-w143/derive/CutSide: rounding_cost |
| `five_step_cumulative_move_bound` | wip-w143/derive/CutSide: five_updates |
| `reduced_adl_five_move_keeper_firewall_unconditional` | wip-w143/derive/CutSide: five_updates |
| `reduced_adl_five_move_keeper_firewall_zero_hHead` | wip-w143/derive/CutSide: five_updates |
| `winnerGainK_core_refines` | wip-w143/derive/CutSide: up_same (the program's own formula, `Price.Effect`) |
| `effQtyCeil_core_covers_true_notional` | wip-w143/derive/CutSide: contracts_same, covers_true_notional |

### `Verify/AbstractCensorshipBounds.lean`

| old statement | derived in |
|---|---|
| `window_survival` | wip-w143/derive/Censorship: old_of_covers (from `MarginCoversMoves`, for the margin and fee of every market) |
| `censorship_schedule_m25_exact` | wip-w143/derive/Censorship: m25 |
| `censorship_schedule_m20_exact` | wip-w143/derive/Censorship: m20 |
| `censorship_schedule_m12_exact` | wip-w143/derive/Censorship: m12 |
| `censorship_schedule_m8_exact` | wip-w143/derive/Censorship: m8 |
| `censorship_schedule_m25_tight` | wip-w143/derive/Censorship: tight |
| `censorship_schedule_m20_tight` | wip-w143/derive/Censorship: tight |
| `censorship_schedule_m12_tight` | wip-w143/derive/Censorship: tight |
| `censorship_schedule_m8_tight` | wip-w143/derive/Censorship: tight |
| `compiled_handleUpdateOracle_effMaxMove_matches` | wip-w143/derive/Censorship: update_within |
| `compiled_handleUpdateOracle_is_reach_step` | wip-w143/derive/Censorship: update_is_step |
| `postAdl_open_preserves_adl_min` | wip-w143/derive/Censorship: Shares.op11, Shares.op23 and Shares.Kept.least |
| `sideCapAndRedU64_spec` | wip-w143/derive/Censorship: Shares.op11, Shares.op23, Shares.op15 (for a pure close, Shares.Kept is its inequality) |
| `postAdl_close_preserves_adl_min` | wip-w143/derive/Censorship: Shares.op11, Shares.op23, Shares.op15 and Shares.Kept.least |
| `active_funding_overcharge_bounded` | wip-w143/derive/Censorship: CutSide.rounding, CutSide.small_in_proportion |

### `Verify/PromiseCoreLiqAndAdl.lean`

| old statement | derived in |
|---|---|
| `compiled_liquidate_passes_guard` | wip-wrip/derive/OldLiq: `healthyRefused`, `onlyBankrupt` |
| `healthy_position_immune_to_liquidation` | wip-wrip/derive/OldLiq: `healthyRefused`, `onlyBankrupt` |
| `liquidation_waterfall_conserves_value` | wip-wrip/derive/OldLiq: `waterfall`, `insuranceStays`. Weaker: insurance bears no loss for good; it is lent and comes back (a model of the old order of losses). |
| `compiled_firewall_exhausts_equity_first` | wip-w143/derive/Losses: `own_money_first` |
| `compiled_buffer_absorbs_shortfall` | wip-w143/derive/Losses: `buffer_pays` |
| `adl_scale_monotone_and_bounded` | wip-w143/derive/Losses: `cut_shrinks` |
| `dust_leg_keeps_exposure_and_deletion_inflates` | ended by decision of the user, 2026-12-23: a position worth less than one contract may be cleared by anybody, also in an active market |
| `reduce_only_never_increases_risk` | wip-w143/derive/Reduce: reduces (the numbers), move_reduces (the function), seller, buyer (every accepted trade) |
| `compiled_close_strictly_reduces_position` | wip-w143/derive/Reduce: move_strict, Shares.move_keeps |

### `Verify/PromiseCoreWaveHandlersLiq.lean`

| old statement | derived in |
|---|---|
| `liq_mode1_auth_spec` | wip-wrip/derive/OldLiq: `takerConsents` |
| `core_handler_kept` | wip-wrip/derive/OldLiq: `OldHistory.staysInOrder` |
| `core_wave_handlers` | wip-wdead/derive/OldLastRows: OldHistory `staysInOrder` (wip-wrip/derive) |
| `core_dispatch_oracle_field_frame_21` | wip-wrip/derive/OldLiq: `pricesStay` |
| `core_dispatch_nonbankrupt_preserves_cumBadDebtPaid_21` | wip-wrip/derive/OldLiq: the field is gone; nothing counts lost money |
| `core_dispatch_nonbankrupt_preserves_buffer_21` | wip-w143/derive/History: `buffer_stays` |
| `core_compiled_trace_preserves_globalInv` | wip-wmain/derive/Invariant: keeps_along_every_history |
| `core_compiled_trace_pfl_margin_exact` | wip-w143/derive/Histories: `margin_exact` |
| `core_compiled_trace_no_unauthorized_outflow` | wip-wrip/derive/OldLiq: `OldHistory.outflowOnlySigned` |

### `Verify/LiquidateDslMode1.lean`

| old statement | derived in |
|---|---|
| `liquidateMode1TakeoverAndPartial_proved` | wip-wrip/derive/OldLiq: helper: the other theorems of  PromiseCoreWaveHandlersLiq  and  liquidateMode1Takeover |

### `Verify/AbstractTradeAndLiqSpecs.lean`

| old statement | derived in |
|---|---|
| `matcherHeader_valid` | wip-wpin/derive/OldTrade: `only_valid_quotes` |
| `matcherLeg_valid` | wip-wpin/derive/OldTrade: `only_valid_quotes` |
| `checkAllLegsFreshLoop_snapshot` | wip-wpin/derive/OldTrade: `opened` |
| `creditedLegPnl_le` | wip-wpin/derive/OldTrade: `share_le_gain` |
| `fundedLegPnl_le` | wip-wpin/derive/OldTrade: `share_le_gain` |
| `fundedLegPnl_le_pool` | wip-wpin/derive/OldTrade: `share_le_funds` |
| `creditedLegPnl_stale` | wip-wpin/derive/OldTrade: `share_stopped` |
| `requireTradeIm_header` | wip-wpin/derive/OldTrade: `opened` |
| `tradeCore_openImChecks` | wip-wpin/derive/OldTrade: `opened` |
| `handleTrade_spec` | wip-wdead/derive/OldLastRows: BackwardSafety `both_signed` (wip-w143/derive), for Op 11; for Op 23 OldTradeHandlers `tradeWithMatcher_auth` |
| `handleLiquidate_spec` | wip-wwords/AbstractOldFromNew: replaced by the takeover and close operations. `wip-wrip/derive/OldLiq.lean` derives `healthyRefused`, `fullLockStays` and `feeCapped` (a takeover's fee, paid by the loser to the taker). The old fee from the vault for closing a broke position is gone: the user decided that on 2026-12-23 (header of `OldLiq.lean`). |
| `tradeCore_handOffImCheck` | wip-wpin/derive/OldTrade: `took_over` |
| `tradeStage_qty` | wip-wpin/derive/OldTrade: `only_valid_quotes` |
| `settleOffersLoopDsl_spec` | wip-wpin/derive/OldTrade: `only_valid_quotes` |
| `tradeWithMatcherEntry_auth_spec` | wip-wpin/derive/OldTrade: `matcher_auth` |
| `dispatch_tradeWithMatcher_auth_spec` | wip-wwords/AbstractOldFromNew: `matcher_auth` (and `t.Accounts`, from `OnlyIf`, for the accounts). Weaker: that the matcher account is executable is not said (the runtime requires it of any call), and not that at least one market is traded. |

### `Verify/PromiseCoreTradeFwd.lean`

| old statement | derived in |
|---|---|
| `core_dispatch_bilateral_reduce_close_exists` | wip-wpin/derive/OldTrade: `reduce_at_mark`, `reduce_works`, `payer_closes`; the state afterwards (`Reduced`, `bilatMkt`): `call_reduced`; both together: `at_mark_reduced`, `works_reduced`. |
| `partial_witness` | wip-wpin/derive/OldTrade: `payer_witness` |

### `Verify/PromiseCoreWaveHandlersTrade.lean`

| old statement | derived in |
|---|---|
| `refreshLeg_both` | wip-wsteps/derive/OldRefreshClearClaim: `refresh_both` |
| `refreshLeg_auth_spec` | wip-wsteps/derive/OldRefreshClearClaim: `refresh_auth` |
| `claimResolved_both` | wip-wsteps/derive/OldRefreshClearClaim: `claim_both` |
| `claimResolved_dex_auth_spec` | wip-wsteps/derive/OldRefreshClearClaim: `claim_auth` |
| `clearDeadLeg_both` | wip-wsteps/derive/OldRefreshClearClaim: `clear_both` |
| `clearDeadLeg_auth_spec` | wip-wsteps/derive/OldRefreshClearClaim: `clear_auth` |

### `Verify/TypedChainComposition.lean`

| old statement | derived in |
|---|---|
| `dispatch_invalid_opcodes_err` | wip-w143/derive/Histories: `refused` |
| `entrypoint_invalid_opcodes_err` | wip-w143/derive/Reduce: unknown_refused, unknown (the error's number is not promised) |
| `entrypoint_empty_ix_err` | wip-w143/derive/Reduce: unknown_refused (the same) |
| `entrypoint_of_dispatch_ok` | wip-wrip/derive/OldHistory: about old code only (dispatch, the list of old operations, frames, Token-2022) |
| `dispatch_cases` | wip-wrip/derive/OldHistory: about old code only (dispatch, the list of old operations, frames, Token-2022) |
| `LiveOp.isOutflow_iff` | wip-wrip/derive/OldHistory: about old code only (dispatch, the list of old operations, frames, Token-2022) |
| `AuthFrozen.trans` | wip-wrip/derive/OldHistory: about old code only (dispatch, the list of old operations, frames, Token-2022) |
| `HandlerPost.map` | wip-wrip/derive/OldHistory: about old code only (dispatch, the list of old operations, frames, Token-2022) |
| `CustodyFrame.preserve` | wip-wrip/derive/OldHistory: `neverLessCovered`, `outflowOnlySigned`, `rulesFrozen` |
| `TypedChainStep.facts` | wip-wrip/derive/OldHistory: `neverLessCovered`, `outflowOnlySigned`, `rulesFrozen` |
| `typedChainTrace_preserves_globalInv` | wip-wrip/derive/OldHistory: `staysInOrder`, `neverLessCovered` |
| `typedChainTrace_vault_never_insolvent` | wip-w143/derive/Histories: `solvent` |
| `typedChainTrace_no_unauthorized_outflow` | wip-w143/derive/Histories: `no_unauthorized_outflow`; no other operation lowers the vault: wip-w143/derive/Outflow |
| `typedChainTrace_bounty_not_claimable` | wip-w143/derive/Histories: `surplus_stays` |
| `typedChainTrace_late_depositor_ins_floor` | wip-wrip/derive/OldHistory: `lateDepositorFloor` |
| `typedKDrift_noSatLoss` | sentence of the page: `SettledInTimeLosesInFull` (named in wip-w143/derive/Histories) |
| `keeper_rate_noSatLoss` | wip-wrip/derive/OldHistory: `nothingCutOff`, under another condition |
| `typedChainTrace_noSatLoss_discharge` | wip-wrip/derive/OldHistory: `nothingCutOff`, under another condition |
| `typedChainGlobalInvAt_v1_iff` | wip-wrip/derive/OldHistory: about old code only (dispatch, the list of old operations, frames, Token-2022) |

### `Verify/LedgerC13.lean`

| old statement | derived in |
|---|---|
| `dexBucketSum_eq_conserved` | wip-wrip/derive/OldHistory: `neverLessCovered`. Weaker: at most the vault (`≤`); the DEX stores no totals |
| `core_step_preserves_ledger_withCpi` | wip-wrip/derive/OldHistory: `staysInOrder`, `neverLessCovered` |
| `core_step_preserves_ledger` | wip-wrip/derive/OldHistory: the same two (a step without calls is one of the steps they speak of); an instruction that lowers the vault is one that somebody signed: `outflowOnlySigned`. weaker: the old sentence said that an instruction of another kind never lowers the vault; now it is who signed, not which instruction, that is said |
| `coreBucketVaultLedger_proved` | wip-wdead/derive/OldLastRows: OldHistoryRows `vault_reached`, `vault_falls` (wip-wmain/derive) |

### `Verify/LedgerC14.lean`

| old statement | derived in |
|---|---|
| `pflMarginHeaderLedger_proved` | wip-wdead/derive/OldLastRows: OldHistoryRows `sums_reached` (wip-wmain/derive) |
| `withdrawCollateralIMReachable_proved` | wip-wrip/derive/OldHistory: `withdrawalKeepsMargin` |

### `Verify/AbstractInsuranceSpecs.lean`

| old statement | derived in |
|---|---|
| `insuranceModule_initPool_enforces_rent_floor_168` | wip-w185/DeriveExitOps: InitPoolCall.PayerPaysTheRent (the rent in force, not a fixed floor) |
| `compiled_insWithdraw_refines_gen` | wip-w185/DeriveExitOps: DeriveOldWithdraw.cash_only_and_bounds |
| `compiled_withdraw_timer_gate` | wip-w185/DeriveExitOps: DeriveOldWithdraw.cash_only_and_bounds |
| `compiled_withdraw_consumes_pending` | wip-w185/DeriveExitOps: DeriveOldWithdraw.cash_only_and_bounds |
| `compiled_withdraw_exact_payout` | wip-w185/DeriveOldWithdraw: weaker: asks_for_the_payout; the market falls by the payout with the real Core only |
| `withdraw_exact_payout_nonzero` | wip-w143/derive/Reduce: payout_nonzero |
| `compiled_insWithdraw_refines_insPoolStep` | wip-w185/DeriveExitOps: DeriveOldWithdraw.is_a_pool_step |
| `compiled_buffer_pool_withdraw_cpi_op25` | wip-w185/DeriveOldWithdraw: weaker: asks_for_the_payout (op 25), is_a_pool_step (real Core), cash_only_and_bounds (the timer gate), kinds_differ (the two tags) |
| `insPoolTrace_res_implies_f_zero` | wip-wdead/derive/ShareValueOld: resolved_has_lent_nothing (on the chain), pool_trace_resolved (in the old model) |
| `core_mktInsStepLaw_refines_insPoolTrace` | wip-wdead/derive/ShareValueOld: law_is_a_pool_trace, core_step_is_a_pool_trace |
| `insuranceModule_withdrawK_payout_requires_live_matching_marketId` | wip-w185/DeriveExitOps: DeriveOldWithdraw.asks_for_the_payout |
| `compiled_withdraw_live_binds_marketId` | wip-w185/DeriveOldWithdraw: `asks_for_the_payout` |

### `Verify/PromiseInsBufWithdrawCpi.lean`

| old statement | derived in |
|---|---|
| `withdraw_cpi_validates` | wip-w185/DeriveRealWithdraw: settles |
| `withdraw_cpi_settled` | wip-w185/DeriveRealWithdraw: settles |
| `instant_withdraw_cpi_settled` | wip-w185/DeriveRealWithdraw: settles |
| `withdraw_cpi_checked` | wip-w185/DeriveRealWithdraw: weaker: the statement about the pinned ELF is left to the certification of the new program |
| `withdraw_checked_settled` | wip-w185/DeriveRealWithdraw: weaker: settles; the statement about the pinned ELF is left to certification |
| `delayed_settlement_of_ledger` | wip-w185/DeriveExitTrace: request_then_withdraw (what the withdrawal does: `DeriveRealWithdraw.settles`) |
| `InsExitStep.toLedgerTrace` | wip-w185/DeriveExitOps: covered_in_every_history |
| `InsExitTrace.toLedgerTrace` | wip-w185/DeriveExitOps: covered_in_every_history |
| `cancel_request_withdraw_close_trace` | wip-w185/DeriveExitTrace: all_succeed |
| `reaped_market_withdraw_close_trace` | wip-w185/DeriveExitOps: replaced by decision 5; its history part is covered_in_every_history |

### `Verify/PromiseInsBufDelayedExitFwd.lean`

| old statement | derived in |
|---|---|
| `alias_error` | wip-wdead/derive/OldQueueRows: `alias_refused` |
| `extra_error` | wip-wdead/derive/OldQueueRows: `extra_refused` |
| `alias_rollback` | wip-wdead/derive/OldQueueRows: `refused_changes_nothing` |
| `alias_checked` | wip-wdead/derive/OldQueueRows: `bytes_refuse` |
| `cancel_record` | wip-wdead/derive/OldQueueRows: `cancel_does` |
| `cancel_checked` | wip-wdead/derive/OldQueueRows: `bytes_succeed`, `bytes_refuse`, `cancel_does` |
| `ins_buf_cancel_exists` | wip-wdead/derive/OldQueueRows: `cancel_works` |
| `request_record` | wip-wdead/derive/OldQueueRows: `request_does` |
| `request_checked` | wip-wdead/derive/OldQueueRows: `bytes_succeed`, `bytes_refuse`, `request_does` |
| `ins_buf_request_withdraw_exists` | wip-wdead/derive/OldQueueRows: `request_works` |
| `close_refines` | wip-wdead/derive/OldQueueRows: `close_does`, `close_works` |
| `close_alias` | wip-wdead/derive/OldQueueRows: `alias_refused` |
| `close_checked` | wip-wdead/derive/OldQueueRows: `bytes_succeed`, `bytes_refuse`, `close_does` |
| `handleWithdrawK_rejects_below_minPayout` | wip-w185/DeriveExitOps: never_below_least |

### `Verify/PromiseInsuranceTxSpecs.lean`

| old statement | derived in |
|---|---|
| `tx_insDeposit_refines_gen` | wip-w185/DeriveExitOps: OldDepositRow.deposit_does, OldDepositRow.fair_price, OldDepositRow.nothing_lent |
| `tx_withdraw_mktCallerWritable` | wip-w185/DeriveExitOps: market_writable |
| `tx_withdraw_timer_gate` | wip-w185/DeriveExitOps: DeriveOldWithdraw.cash_only_and_bounds |
| `tx_insWithdraw_refines_gen` | wip-w185/DeriveExitOps: DeriveOldWithdraw.cash_only_and_bounds |
| `tx_withdraw_consumes_pending` | wip-w185/DeriveExitOps: DeriveOldWithdraw.cash_only_and_bounds |
| `tx_withdraw_exact_payout` | wip-w185/DeriveOldWithdraw: weaker: as compiled_withdraw_exact_payout |
| `tx_insWithdraw_refines_insPoolStep` | wip-w185/DeriveOldWithdraw: weaker: is_a_pool_step, with the real Core |
| `tx_buffer_pool_withdraw_cpi_op25` | wip-w185/DeriveExitOps: DeriveOldWithdraw.asks_for_the_payout |

### `Verify/PromiseCompBackwardSafety.lean`

| old statement | derived in |
|---|---|
| `handleWithdrawK_minPayout_enforced` | wip-w185/DeriveExitOps: never_below_least |
| `limitMatcher_cancelAll_requires_owner_signer` | wip-wdead/derive/OldLimitBookAndEwma: `limitMatcher_cancelAll_requires_owner_signer` |

### `Verify/PromiseCoreMktInsLaw.lean`

| old statement | derived in |
|---|---|
| `law_of_insRel` | wip-wdead/derive/ShareValueOld: core_law (any instruction, resolving included) |
| `law_of_resolveRel` | wip-wdead/derive/ShareValueOld: core_law (any instruction, resolving included) |
| `law_kept` | wip-wdead/derive/ShareValueOld: wip-wmain: OldFromNewInsurance.insurance_by_row (`Stays`, Op 8, Op 9) |
| `law_deposit` | wip-wdead/derive/ShareValueOld: wip-wmain: OldFromNewInsurance.insurance_by_row (`Stays`, Op 8, Op 9) |
| `law_withdraw` | wip-wdead/derive/ShareValueOld: wip-wmain: OldFromNewInsurance.insurance_by_row (`Stays`, Op 8, Op 9) |
| `bufLaw_kept` | wip-wdead/derive/BufferByRow: buffer_by_row (`Same`) |
| `bufLaw_deposit` | wip-wdead/derive/BufferByRow: buffer_by_row (Op 24) |
| `bufLaw_withdraw` | wip-wdead/derive/BufferByRow: buffer_by_row (Op 25) |
| `market_post` | wip-wdead/derive/BufferByRow: buffer_by_row for the buffer; wip-wmain: OldFromNewInsurance.insurance_by_row for the insurance; Histories.insurance_law, Histories.resolved_stays |
| `core_op_mktStepLaws` | wip-wdead/derive/BufferByRow: buffer_by_row for the buffer; wip-wmain: OldFromNewInsurance.insurance_by_row for the insurance; Histories.insurance_law, Histories.resolved_stays |
| `core_dispatch_mktStepLaws` | wip-wdead/derive/BufferByRow: buffer_by_row for the buffer; wip-wmain: OldFromNewInsurance.insurance_by_row for the insurance; Histories.insurance_law, Histories.resolved_stays |
| `core_op_mktInsStepLaw` | wip-w185/DeriveAudit: insurance_by_row (`wip-wmain/derive/InsuranceLaw.lean`, which says that nothing weaker is left), OldFromNewHistories.insurance_law and OldFromNewHistories.resolved_stays |
| `core_op_mktBufStepLaw` | wip-w185/DeriveAudit: weaker: buffer_by_row, resolved_stays, Headline.BufferPaysOnlyPriceRisk; no bad debt counter |
| `core_dispatch_mktInsStepLaw` | wip-wmain/derive/InsuranceLaw: Histories.insurance_law, Histories.resolved_stays; insurance_by_row (nothing weaker is left; replaces the line that asks for an insurance key) |
| `core_dispatch_mktBufStepLaw` | wip-w185/DeriveAudit: weaker: as core_op_mktBufStepLaw |
| `core_dispatch_buf_drop_only_authed_or_badDebt` | wip-wmain/derive/OldSimpleSpecs: History.buffer_stays, Histories.resolved_stays ("no bad debt" is now "no portfolio of the DEX is short there": the counter is gone by the user's decision) |
| `CompiledInsStep.combined` | wip-w185/DeriveAudit: `OldDepositRow.pool_step` (a deposit), `ShareValueOld.core_law` (Core), `DeriveOldWithdraw.is_a_pool_step` |
| `ins_lp_share_conservation_unconditional_core` | wip-w185/DeriveAudit: `insurance_share` (`wip-wdead/derive/ShareValueOld.lean`) |
| `core_buf_trace_preserves` | wip-w185/DeriveAudit: `buffer_stays_over_a_history` (`wip-wdead/derive/ShareValueOld.lean`) |
| `buf_lp_share_conservation_noBadDebt_core` | wip-w185/DeriveAudit: `buffer_share` (`wip-wdead/derive/ShareValueOld.lean`) |

### `Verify/TypedCertifiedInsuranceModule.lean`

| old statement | derived in |
|---|---|
| `certified_insuranceModule_withdraw_sound` | wip-w185/DeriveRealWithdraw: weaker: gated_and_exact; the pinned ELF is left to certification |

### `Verify/AbstractCompanionSuite.lean`

| old statement | derived in |
|---|---|
| `limitMatcher_place_requires_owner_signer` | wip-wrecord/LimitProtected: place_requires_owner_signer (the old sentence) |
| `limitMatcher_match_checks_lpPfl_and_caller` | wip-wrecord/LimitProtected: match_checks_lpPfl_and_caller (the old sentence over today's `FromPercolator`: the portfolio record is today's, and `CallerIs` asks 1 byte of instruction data where it asked 20) |
| `limitMatcher_trigger_price_sound` | wip-wrecord/LimitProtected: answered_row (`Price` of the answering order) |
| `limitMatcher_stop_trigger_direction` | wip-wrecord/LimitProtected: answered_row |
| `limitMatcher_trailing_trigger_direction` | wip-wmain/derive/RewardCompanions: trailing_row |
| `tryFillOrderSlot_untriggered_stop_requires_trigger` | wip-wrecord/LimitProtected: answered_row |
| `core_outflow_ops_exhaustive` | wip-w143/derive/Histories: `no_unauthorized_outflow`, `refused`; no other operation lowers the vault: wip-w143/derive/Outflow |

### `Verify/TypedCompanionFixes.lean`

| old statement | derived in |
|---|---|
| `basePublicationId_pure` | wip-wmain/derive/RewardCompanions: helper: used only by prepareHybridBase_pure |
| `prepareHybridBase_pure` | wip-wmain/derive/RewardCompanions: frame: a fact about an internal function of the old handler (it writes nothing while it reads the feed); of the declared handlers the pages say every write: `AdapterRecordProgram.Recorded` (only the words of `written`), `AdapterCrankProgram.Cranked` (no account outside the one call changes) |
| `oracleAdapter_hybrid_ah_horizon_bounded` | wip-wdead/derive/OldAdapter: `hybrid_horizon_bounded`. |
| `oracleAdapter_carry_preserves_base_clock` | wip-wdead/derive/OldAdapter: `carry_preserves_clock`. |
| `commitBasePublication_preserves_config` | wip-wmain/derive/RewardCompanions: record_keeps_setup |
| `rewardModule_virtBids_rejects_overcap` | wip-wreward/DeriveReward: old_virtBids_and_maxEpochPot |
| `rewardModule_maxEpochPot_at_maxRate` | wip-wreward/DeriveReward: helper (old_virtBids_and_maxEpochPot bounds the same) |
| `rewardModule_startEpoch_excess_rollover_conserved` | wip-wreward/DeriveReward: old_startEpoch_excess_rollover_and_never_belowMinBatch |
| `rewardModule_startEpoch_never_belowMinBatch_at_maxRate` | wip-wreward/DeriveReward: old_startEpoch_excess_rollover_and_never_belowMinBatch |
| `oracleAdapter_maxOracleStaleness_rejects_extremes` | wip-wreward/DerivePropAmm: `oracleAdapter_maxOracleStaleness_rejects_extremes`, said of every accepted Init (weaker: that the limit equals Core's is no longer so, it is tighter) |
| `ewmaOracle_triggerSettle_requires_active_and_fresh_pyth` | wip-wsteps/derive/OldEwma: `triggerSettle_requires_active_and_fresh_pyth` (weaker: what the file says about the scaled quote asks a confidence limit of at most 10000 bps, which is all that Init accepts) |
| `rewardModule_token2022_rejects_unsafe_extensions` | wip-wreward/DeriveReward: old_token2022_rejected (stronger) |
| `limitMatcher_crankTrailing_requires_active` | wip-wrecord/LimitProtected: crankTrailing_requires_active |

### `Verify/TypedRewardModuleSpecs.lean`

| old statement | derived in |
|---|---|
| `rewardModule_deposit_claim_conserved` | wip-wreward/DeriveReward: old_deposit_conserved, old_claim_conserved; of the other clauses: only |
| `rewardModule_init_pins_authorities` | wip-wreward/DeriveReward: old_init_pins_authorities |
| `rewardModule_nextReserveRate_virtZero_ok` | wip-wreward/DeriveReward: old_nextReserveRate_virtZero |
| `startEpochTail_terminal_dust_succeeds` | wip-wreward/DeriveReward: old_startEpoch_small_last_pot (a small last pot is taken, not refused) with old_startEpoch_recreated_succeeds startEpochTail_*_dust_succeeds, rewardModule_startEpoch_resolved_submin_clears: old_startEpoch_small_last_pot |
| `rewardModule_startEpoch_resolved_submin_clears` | wip-wreward/DeriveReward: `old_startEpoch_small_last_pot` |
| `rewardModule_startEpoch_requires_vault_owner` | wip-wreward/DeriveReward: old_startEpoch_requires_vault_owner |
| `rewardModule_startEpoch_recreated_clears` | wip-wreward/DeriveReward: old_startEpoch_recreated_clears |
| `rewardModule_startEpoch_recreated_submin_clears` | wip-wreward/DeriveReward: old_startEpoch_recreated_submin_clears, old_startEpoch_recreated_succeeds |

### `Verify/PromiseRewardClaimFwd.lean`

| old statement | derived in |
|---|---|
| `claim_reaches_transfer` | wip-wreward/DeriveReward: old_claim_reaches_transfer |
| `paying_claim` | wip-wreward/DeriveReward: old_claim_reaches_transfer |

### `Verify/TypedOracleAdapterSpecs.lean`

| old statement | derived in |
|---|---|
| `core_op4_oracle_auth_and_clamp` | wip-w143/derive/Cranks: `oracleAuthAndClamp` |
| `oracleAdapter_crank_respects_pin_and_auth` | wip-wdead/derive/OldAdapter: `crank_respects_accounts`, `pinned_pyth_id`. |
| `oracleAdapter_init_pins_feed_and_market` | wip-wdead/derive/OldAdapter: `init_pins_feed_and_market`. |
| `oracleAdapter_init_pythV2_rejects_zero_feedId` | wip-wdead/derive/OldAdapter: `init_pythV2_rejects_zero_feedId`. |
| `oracleAdapter_init_maxFeedAge_capped` | wip-wdead/derive/OldAdapter: `init_maxFeedAge_capped`. |

### `Verify/TypedCertifiedOracleAdapter.lean`

| old statement | derived in |
|---|---|
| `certified_oracleAdapter_crank_sound` | wip-wsteps/derive/OldCertified: `crank_certified`. The pins of this run: the program and the market that the adapter names. The Pyth feed id is no longer checked by a crank, which reads no feed (decided split: Record reads, `pinned_pyth_id`). |
| `certified_oracleAdapter_init_sound` | wip-wsteps/derive/OldCertified: `init_certified`. The pins of this run: marker, feed type, program, market and feed id (the old statement asked for the id only when the pin flag is set). |
| `certified_oracleAdapter_unknown_opcode_rejects` | wip-wsteps/derive/OldCertified: the leaf of the same name, from opcode 3 (opcode 2 is Record). |

### `Verify/TypedCertifiedCore.lean`

| old statement | derived in |
|---|---|
| `certified_core_chain_step_preserves_globalInv` | wip-wdead/derive/OldLastRows: `step_of_the_elf`: a step of the checked ELF is a step of a history, and the chain after it is one that the program can be in; `Never` and `Headline` speak of every such chain |
| `certified_core_full_cursor_replay_chain_step` | wip-wdead/derive/OldLastRows: `commit_of_the_elf`, then `step_of_the_elf` |
| `certified_core_refines_dispatch_ok` | the theorem of the same name is on main (checked in wip-wdead/derive/OldLastRows) |
| `certified_core_refines_dispatch_err` | the theorem of the same name is on main (checked in wip-wdead/derive/OldLastRows) |
| `certified_core_unknown_opcode_rejects` | the theorem of the same name is on main (checked in wip-wdead/derive/OldLastRows) |
| `certified_core_empty_ix_rejects` | the theorem of the same name is on main (checked in wip-wdead/derive/OldLastRows) |
| `certified_core_chain_txn_commit` | wip-wdead/derive/OldLastRows: `commit_of_the_elf` |

### `Verify/PromiseCoreOutageWindDown.lean`

| old statement | derived in |
|---|---|
| `outage_winddown_permissionless_progress` | wip-wrip/derive/OldExit: `progress` (weaker, said there) |
| `winddown_bounded_exit_game` | wip-wrip/derive/OldExit: `progress` with `own_way_out` (weaker, said there) |
| `exit_value_cases` | wip-wrip/derive/OldExit: `value_kept` (weaker, said there) |
| `resolved_with_open_legs_excluded` | wip-wrip/derive/OldExit: `resolved_without_units` |
| `pro_rata_claims_fit_pool` | wip-wrip/derive/OldExit: `claims_fit` |
| `resolve_freezes_ratio` | wip-wrip/derive/OldExit: `ratio_frozen` |
| `censorship_window_health_preservation` | wip-wrip/derive/OldExit: `upTo200` of `wip-w143/derive/Censorship.lean` |
| `payout_matches_compiled_claim` | wip-wrip/derive/OldExit: `claim_pays` |
| `compiled_startWindDown_needs_stale_oracle` | wip-wrip/derive/OldExit: `needs_an_old_price` |
| `compiled_withdraw_needs_owner_signature` | wip-wrip/derive/OldExit: `owner_signs` |

### `Verify/PromiseCoreFlatExit.lean`

| old statement | derived in |
|---|---|
| `compiled_trace_backs_five_buckets` | wip-w143/derive/Histories: solvent |

### `Audit/CrossProgramCustody.lean`

| old statement | derived in |
|---|---|
| `InsuranceWithdrawLinkedCoreCpiPreservesC13AndClaim` | wip-wmain/derive/OldCustodyWithdraw: `old_withdraw` |

### `Audit/ExitStepInstances.lean`

| old statement | derived in |
|---|---|
| `claimReward_exitStep_v1` | wip-wdead/derive/OldLastRows: `claim_exact`, `claim_effect` |
| `claimReward_splV1_iff_of_exitStep` | wip-wdead/derive/OldLastRows: `claim_exact`, `claim_effect` |
| `payout_exitStep_v1` | wip-wdead/derive/OldLastRows: `pot_exact`, `pot_effect` |
| `withdrawBuffer_exitStep_dyn2022` | wip-wdead/derive/OldLastRows: gone by decision: Token-2022 is refused |
| `withdrawBuffer_exitStep_v1` | wip-wdead/derive/OldLastRows: `pot_exact`, `pot_effect` |
| `withdrawBuffer_splDyn2022_iff_of_exitStep` | wip-wdead/derive/OldLastRows: gone by decision: Token-2022 is refused |
| `withdrawBuffer_splV1_iff_of_exitStep` | wip-wdead/derive/OldLastRows: `pot_exact`, `pot_effect` |
| `withdrawInsurance_exitStep_dyn2022` | wip-wdead/derive/OldLastRows: gone by decision: Token-2022 is refused |
| `withdrawInsurance_exitStep_v1` | wip-wdead/derive/OldLastRows: `pot_exact`, `pot_effect` |
| `withdrawInsurance_splDyn2022_iff_of_exitStep` | wip-wdead/derive/OldLastRows: gone by decision: Token-2022 is refused |
| `withdrawInsurance_splV1_iff_of_exitStep` | wip-wdead/derive/OldLastRows: `pot_exact`, `pot_effect` |

### `Audit/ExitStepQueueChains.lean`

| old statement | derived in |
|---|---|
| `insCancelRequeue_compose` | wip-w272/derive/DeriveRequeue: `requeue` |
| `insCapGrows` | wip-wmain/derive/OldCapGrows: cap_grows (a request again is a second `Request`, after a `Cancel`; both caps are `worth`) |
| `insRequeue_stage` | wip-wsteps/derive/OldRows: from a receipt with no request, `Request.OnlyAndAlwaysIfAllowed` gives the success (each old premise is a clause of `Request.Allowed`) and `Request.IsQueued` what is written. |
| `ins_cancel_requeue_cap_growth` | wip-w272/derive/DeriveRequeue: `limit_grows` |

### `Audit/ExitStepQueueInstances.lean`

| old statement | derived in |
|---|---|
| `insCancel_exitStep` | wip-wdead/derive/OldQueueRows: `cancel_does` |
| `insClose_exitStep` | wip-wdead/derive/OldQueueRows: `close_does` |
| `insRequest_exitStep` | wip-wdead/derive/OldQueueRows: `request_does` |

### `Audit/ExitStepReadback.lean`

| old statement | derived in |
|---|---|
| `insRequest_receipt_ni` | wip-wdead/derive/OldQueueRows: `request_does` |
| `ins_cancel_effect` | wip-wdead/derive/OldQueueRows: `cancel_does` |

### `Audit/ExitStepSolvency.lean`

| old statement | derived in |
|---|---|
| `withdrawInsurance_exitStep_toStage` | wip-wdead/derive/OldLastRows: `pot_exact` (a call that is allowed succeeds) with `pot_effect` |
| `withdrawInsurance_solventVC` | wip-wdead/derive/OldLastRows: `pot_covered`. The transfer must leave both token accounts with lamports; the old one asked that both have some before |
| `withdrawInsurance_solvent_targetStep` | wip-wdead/derive/OldLastRows: `pot_covered`. The transfer must leave both token accounts with lamports; the old one asked that both have some before |

### `Audit/ProgramInstancesMatchers.lean`

| old statement | derived in |
|---|---|
| `prop_binding_trace` | wip-w143/derive/PropAmmOwner: binding |
| `prop_cpi_binding_trace` | wip-w143/derive/PropAmmOwner: binding (`EntryStep` also has the calls by other programs) |
| `prop_genesis_nonempty` | wip-wdead/derive/OldLastRows: PropAmmOld `init_nv`; `prop_quote_nonempty`: `quote_nv`; `MatcherPromises`: `init_promise`, `update_promise`, `quote_promise`, `rejects` and their four `_nv` (wip-wrecord/derive) |
| `prop_quote_nonempty` | wip-wrecord/derive/PropAmmOld: `quote_nv`, `init_promise`, `update_promise`, `quote_promise` |

### `Core/Audit/AdminAndOracle.lean`

| old statement | derived in |
|---|---|
| `CloseAccountAuthAndRentReturn` | wip-wmain/derive/OldSimpleSpecs: Owner.closePortfolio_effect, Owner.closeMarket_effect; closePortfolio_empty, closePortfolio_places, closeMarket_empty, closeMarket_counts |
| `CloseAccountRejectsUnauthorizedOrNonEmpty` | wip-wmain/derive/OldRejectRows: `closePortfolio_rejects` (the market half: Op 26, `closeMarket_rejects`; anybody may close a resolved, completely empty market: accepted by the user, 2026-12-24) |
| `CreateMarketInitAndDexId` | wip-w143/derive/Op2Open: `initAndDexId` |
| `CreateMarketRejectsBadParams` | wip-wmain/derive/OldSimpleSpecs: createMarket_refused |
| `InitDexGenesisAndVault` | wip-w143/derive/InitDex: `old_success` |
| `InitDexRejectsAlreadyInitOrUnsigned` | wip-w143/derive/InitDex: `old_rejects` |
| `UpdateOracleAuthAndBudget` | wip-w143/derive/Cranks: `budget_old` |
| `UpdateOracleRejectsUnauthorizedOrSameSlot` | wip-wmain/derive/OldRejectRows: `updateOracle_rejects` |

### `Core/Audit/BufferAndIns.lean`

| old statement | derived in |
|---|---|
| `ClaimRewardBooksAndAuth` | wip-w143/derive/Payments: `claim_books` |
| `ClaimRewardRejectsUnauthorized` | wip-w143/derive/Payments: `claim_rejects` |

### `Core/Audit/Core.lean`

| old statement | derived in |
|---|---|
| `SetMatcherOwnerOnly` | wip-wmain/derive/OldRejectRows: weaker: `matcher_owner_only`; lost: the call with two accounts that cleared the matcher is gone (name nobody by giving the System program as third account); exactly three distinct accounts and one byte |
| `SetMatcherRejectsUnsigned` | wip-wmain/derive/OldRejectRows: `matcher_rejects_unsigned` |
| `StartWindDownPermissionless` | wip-w143/derive/Cranks: `windDownPermissionless` |
| `StartWindDownRejectsFresh` | wip-wmain/derive/OldRejectRows: `startWindDown_rejects` |

### `Core/Audit/Deposit.lean`

| old statement | derived in |
|---|---|
| `DepositWorks` | wip-w143/derive/Payments: `dep_works` |
| `GoalGetsIt` | wip-w143/derive/Payments: `dep_goalGetsIt` |
| `NothingElseChanges` | wip-w143/derive/Payments: `dep_nothingElse` |
| `OnlyWithPermission` | wip-w143/derive/Payments: `dep_onlyWithPermission` |
| `RefusalChangesNothing` | wip-wdead/derive/OldLastRows: `refused_changes_nothing`; with another number of accounts: `deposit_count`, `pot_count` |
| `TheDexCounts` | wip-w143/derive/Payments: `dep_goalGetsIt` |
| `TheMoneyIsThere` | wip-w143/derive/Payments: `dep_money` |
| `TokensArrive` | wip-w143/derive/Payments: `dep_tokensArrive` |
| `funded` | a word of the old sentences of this page, not a promise |
| `ok` | a word of the old sentences of this page, not a promise |

### `Core/Audit/InitPortfolio.lean`

| old statement | derived in |
|---|---|
| `ExactlyAnEmptyPortfolio` | wip-w143/derive/Cranks: `exactlyAnEmptyPortfolio` |
| `GenuineDex` | wip-w143/derive/Cranks: `genuineDex` |
| `InitWorks` | wip-w143/derive/Cranks: `initWorks` |
| `NeverOverwrites` | wip-w143/derive/Cranks: `neverOverwritesOwnerSigned` |
| `NothingElseChanges` | wip-wdead/derive/OldLastRows: `initPortfolio_nothing_else` |
| `OwnerSigned` | wip-w143/derive/Cranks: `neverOverwritesOwnerSigned` |
| `RefusalChangesNothing` | wip-wdead/derive/OldLastRows: `refused_changes_nothing`; with another number of accounts: `deposit_count`, `pot_count` |
| `funded` | a word of the old sentences of this page, not a promise |
| `ok` | a word of the old sentences of this page, not a promise |

### `Core/Audit/Ledger.lean`

| old statement | derived in |
|---|---|
| `CoreBucketVaultLedger` | wip-wmain/derive/OldHistoryRows: weaker: `vault_reached`, `vault_falls`; lost: no five sums in the DEX record; the list of the instructions that pay out is replaced by "tokens leave only to who signs"; only while no outsider signs for the vault |
| `PflMarginHeaderLedger` | wip-wmain/derive/OldHistoryRows: weaker: `sums_reached`; lost: said of chains reached from a chain without records of the program, not of every chain with the old invariant accepted: histories instead of any state, as everywhere |
| `WithdrawCollateralIMReachable` | wip-wmain/derive/OldWithdrawRows: `withdraw_leaves_initial_margin` |

### `Core/Audit/LiquidateDsl.lean`

| old statement | derived in |
|---|---|
| `LiquidateKeepsOtherLegs` | wip-wrip/derive/OldLiq: `otherStays`, `otherLocks`, `worthKept` |
| `LiquidateMode0BankruptcySafety` | wip-wrip/derive/OldLiq: `onlyBankrupt`, `waterfall`, `insuranceStays`, `sideCut`, `priceAge`, `closingMoney` |
| `LiquidateMode1TakeoverAndPartial` | wip-wrip/derive/OldLiq: `takerConsents`, `onlyTheTarget`, `unitsMoved`, `feeCapped`, `marketKept`, `takerCovered`, `moneyAndFrame` |
| `LiquidateRejectsHealthyOrStale` | wip-wrip/derive/OldLiq: `healthyRefused`, `fullLockStays`, `onlyActiveAndYoung` |
| `LiquidateRejectsInvalid` | wip-wrip/derive/OldLiq: `onlyActiveAndYoung`, `takerConsents` |

### `Core/Audit/Pots.lean`

| old statement | derived in |
|---|---|
| `NoTraderPays` | wip-w143/derive/Payments: `pot_noTraderPays` |
| `NothingElseChanges` | wip-w143/derive/Payments: `pot_nothingElse` |
| `OnlyTheNamedKey` | wip-w143/derive/Payments: `pot_key` |
| `OnlyThisPotPays` | wip-w143/derive/Payments: `pot_onlyThisPotPays` |
| `PayoutWorks` | wip-w143/derive/Payments: `pot_works` |
| `RefusalChangesNothing` | wip-wdead/derive/OldLastRows: `refused_changes_nothing`; with another number of accounts: `deposit_count`, `pot_count` |
| `TokensArrive` | wip-w143/derive/Payments: `pot_tokensArrive` |
| `funded` | a word of the old sentences of this page, not a promise |
| `ok` | a word of the old sentences of this page, not a promise |

### `Core/Audit/PotsExact.lean`

| old statement | derived in |
|---|---|
| `ExactPayout` | wip-w143/derive/Payments: `pot_works`, `pot_tokensArrive`, `pot_money` |

### `Core/Audit/TradeAndLiq.lean`

| old statement | derived in |
|---|---|
| `RefreshLegRejectsResolved` | wip-wmain/derive/OldOtherRows: `refresh_old` |
| `RefreshLegSafetyAndFrame` | wip-wmain/derive/OldOtherRows: weaker: `refresh_old`; lost: the refresh takes the whole portfolio, a resolved market no longer makes it refuse, the probe of a broke position is gone (one byte of data), no sums in the DEX record |
| `TradeAuthSolvencyAndFrame` | wip-wmain/derive/OldTradeRows: weaker: `op11_old`; lost: a call that trades nothing was refused (old `0 < qty`), now it succeeds and changes nothing (accepted); the DEX record keeps no sums (`dexBucketSum`, `dexSolvent`, `dexIdentFrozen`); the conditions for opening are chosen by what the trade does, not by the mode byte |
| `TradeRejectsUnsignedOrAliased` | wip-wmain/derive/OldRefusedRows: `op11_unsigned_refused`, `op11_price_refused` (weaker: a price above the maximum in a market with quantity 0 is ignored; a reached chain and a program id that is no token program) |
| `TradeWithMatcherAuthSolvencyAndFrame` | wip-wmain/derive/OldTradeRows: weaker: `op23_old`; lost: the matcher program's `executable` flag is not said; a call that trades nothing is allowed; no sums in the DEX record |
| `TradeWithMatcherRejectsUnsignedOrBadMatcher` | wip-wmain/derive/OldRefusedRows: `op23_refused` (weaker: `executable = false` is not a refusal) |

### `Core/Audit/WindDown.lean`

| old statement | derived in |
|---|---|
| `ClaimResolvedPayoutAndSolvency` | wip-wmain/derive/OldSimpleSpecs: End.op17_claimResolved; claim_last; claim_both, claim_keeps, claim_auth and claim_frame of the branch `wsteps-derive` |
| `ClaimResolvedRejectsNonResolved` | wip-wmain/derive/OldRejectRows: `claim_rejects` |
| `ClearDeadLegRejectsResolved` | wip-wmain/derive/OldRejectRows: `clear_rejects` |
| `ClearDeadLegSettlesAndClears` | wip-wmain/derive/OldOtherRows: weaker: `clear_old`; lost: the other positions are said to stay as a set, not to stay in their places; said in a `Sane` DEX only; no sums in the DEX record |
| `ResolveMarketRejectsInvalid` | wip-wmain/derive/OldRejectRows: `resolve_rejects` |
| `ResolveMarketTransitions` | wip-wmain/derive/OldSimpleSpecs: End.resolveMarket_effect; resolve_noGain, resolve_pots |

### `Core/Audit/Withdraw.lean`

| old statement | derived in |
|---|---|
| `WithdrawCollateralBooksAndOwner` | wip-w143/derive/Op7Open: `books` |
| `WithdrawCollateralIMAtCurrentMarks` | wip-w143/derive/Op7Open: `marks` |
| `WithdrawCollateralRejectsUnsigned` | wip-w143/derive/Op7Open: `unsigned` |

### `Insurance/Audit/Insurance.lean`

| old statement | derived in |
|---|---|
| `InitPoolCreatesBoundPool` | wip-w185/DeriveInitPool: `created` |
| `InitPoolRejectsBadSetup` | wip-w185/DeriveInitPool: `refused` |
| `InsurancePromises` | wip-w185/DeriveAudit: DeriveInitPool.created, CloseReceipt.Promises |

### `Insurance/Audit/InsuranceCpi.lean`

| old statement | derived in |
|---|---|
| `DelayedExitLive` | wip-w185/DeriveOldWithdraw: weaker: delayed_exit_live; the limit of the request is what `Request.IsQueued` says |
| `DispatchRejectsUnknownOpcode` | wip-wdead/derive/OldQueueRows: `unknown_refused` |
| `OwnerOnlyReceiptFrame` | wip-w185/DeriveAudit: any_instruction, receipt_over_history |
| `ShareLedgerGenesis` | wip-wdead/derive/OldKeptPages: `receipts_fit`, over every history; the step of each operation: wip-w185/DeriveAudit |
| `WithdrawCashOnlyAndBounds` | wip-w185/DeriveAudit: weaker: payouts above 0 only, decision 5: DeriveOldWithdraw.cash_only_and_bounds; 9 bytes are refused |
| `WithdrawLive` | wip-w185/DeriveOldWithdraw: weaker: live |
| `WithdrawRejectsInvalidCall` | wip-w185/DeriveAudit: DeriveOldWithdraw.rejects_invalid_call |

### `Insurance/CrossAudit.lean`

| old statement | derived in |
|---|---|
| `RealCoreDelayedExitLive` | wip-w185/DeriveAudit: weaker: payouts above 0 only, decision 5: request_then_withdraw, then settles |
| `RealCoreExitPromises` | wip-w185/DeriveAudit: weaker: payouts above 0 only, decision 5, as RealCoreWithdrawLive |
| `RealCoreSatisfiesWithdrawContract` | wip-w185/DeriveAudit: Percolator.Core.Audit.PotPayout.Promises, DeriveRealWithdraw.settles |
| `RealCoreWithdrawLive` | wip-w185/DeriveAudit: weaker: payouts above 0 only, decision 5: DeriveRealWithdraw.settles |

### `Matchers/Audit/LimitBook.lean`

| old statement | derived in |
|---|---|
| `AccountCounts` | wip-wwords/MatcherOldFromNew: `limitBook_kept` |
| `Effects` | wip-wwords/MatcherOldFromNew: `limitBook_kept` |
| `FillWorks` | wip-wwords/MatcherOldFromNew: `limitBook_kept` |
| `LimitAndSize` | wip-wwords/MatcherOldFromNew: `limitBook_kept` |
| `MarketOrderPrice` | wip-wwords/MatcherOldFromNew: `limitBook_kept` |
| `NeverBeyondSize` | wip-wwords/MatcherOldFromNew: `limitBook_kept` |
| `OnlyIf` | wip-wwords/MatcherOldFromNew: `limitBook_kept` |
| `SomeFill` | wip-wwords/MatcherOldFromNew: `limitBook_kept` |

### `Matchers/Audit/Matcher.lean`

| old statement | derived in |
|---|---|
| `MatcherInitPinsAuthorityAndFrame` | wip-wwords/MatcherOldFromNew: replaced by decision (PropAMM rewritten): `V.matcher_init_pins_authorities`. New form: 92 bytes; markets in eight places, those past the count are zero. |
| `MatcherPromises` | wip-wrecord/derive/PropAmmOld: `init_promise`, `update_promise`, `quote_promise` |
| `MatcherQuoteBoundsReturnAndFrame` | wip-wwords/MatcherOldFromNew: replaced by decision (new request and price rule): `V.matcher_match_return_header_and_bounds`. The old per-leg price rule `PropQuoteLegBound` is now `P.Quote.price`, with a half-spread discount for asks on both sides. |
| `MatcherRejectsBadAuthOrPausedOrUnknown` | wip-wwords/MatcherOldFromNew: `V.rejects` (with `V.refused_unchanged`). |
| `MatcherUpdateAuthAndImmutableAllowlist` | wip-wwords/MatcherOldFromNew: `V.matcher_config_requires_authority`, and `update_apart` (context is not the owner's account). |

### `Matchers/Audit/MatchersAll.lean`

| old statement | derived in |
|---|---|
| `LimitBookPromises` | wip-wwords/MatcherOldFromNew: replaced by decision: fills by CPI became quotes (`FillWorks` -> `QuoteWorks`, `SomeFill` -> `SomeQuote`, `QuoteGoodAnswer` added). The other sentences have the same names and wording, with `Quoting` for `Fill`, and are in today's bundle: `limitBook_kept`. Words under them did change: `CanAnswer` (reduce-only means ... |
| `MatchersAllPromises` | wip-wwords/MatcherOldFromNew: today's bundle of the same name, `Proofs.matchers_all_complete`. |

### `Matchers/Audit/PropAmmInit.lean`

| old statement | derived in |
|---|---|
| `Created` | wip-wrecord/derive/PropAmmOld: `init_promise` |
| `InitPromises` | wip-wwords/MatcherOldFromNew: replaced by decision: `V.matcher_init_pins_authorities`. |

### `Oracles/Audit/AdapterCrankProgram.lean`

| old statement | derived in |
|---|---|
| `Cranked` | wip-wmain/derive/OldAdapterSigner: `oracle_account_signs` |

### `Oracles/Audit/OracleAdapter.lean`

| old statement | derived in |
|---|---|
| `AdapterCrankGuardAndClamp` | wip-wmain/derive/OldAdapterCrank: cranked_bounds (with `AdapterCrankProgram.Cranked`, `AdapterCrank.PriceSource`, `Steps`) |
| `AdapterCrankRejectsStaleOrBadFeed` | wip-wmain/derive/OldAdapterCrank: cranked_good_base (and `AdapterCrankProgram.CrankUsesRecord`: a crank uses what a record stored; `bad_publication_is_not_good` of wip-wdead/derive/OldAdapter.lean: a bad publication leaves a side no crank may use) |
| `AdapterInitAuthAndPin` | wip-wsteps/derive/OldRows: `AdapterInit.OnlyIf`, `AdapterInit.Effect`; in Lean in `wip-wdead/derive/OldAdapter` (`init_pins_feed_and_market`, `init_rest`). One conclusion is dropped: that the market's status is not 3 (closed for good). No instruction of the new Core writes that status: closing a market empties its account (`CloseMkt.Effect`), ... |
| `AdapterInitRejectsBadAuthOrParams` | wip-wsteps/derive/OldRows: `init_rejects` below. A refused instruction commits nothing. |
| `AdapterUnknownOpRejects` | wip-wmain/derive/OldAdapterBundle: `old_unknown_op` below. Op 2 is `Record` now, so the refused bytes start at 3. |
| `OracleAdapterPromises` | wip-wmain/derive/OldAdapterBundle: `old_succeeds` |

### `Reward/Audit/InitReward.lean`

| old statement | derived in |
|---|---|
| `MarketPaysThisReward` | wip-wmain/derive/RewardCompanions: Percolator.Reward.Proofs.InitReward.marketPaysThisReward (the same sentence; only the names of the two Core records and of their markers changed) |
| `NothingLeftOut` | wip-wdead/derive/OldLastRows: `reward_nothing_left_out`; the page's sentence also refuses every other number of accounts |

### `Reward/Audit/Reward.lean`

| old statement | derived in |
|---|---|
| `ClaimQuotePayoutAndReceiptClose` | wip-wreward/DeriveAudit: old_ClaimQuotePayoutAndReceiptClose; replaced by decision: the claimed-so-far counts and the dust carried over are gone (percolator-lean#409) |
| `ClaimQuoteRejectsUnauthorizedOrUnsettled` | wip-wreward/DeriveAudit: old_ClaimQuoteRejectsUnauthorizedOrUnsettled |
| `RewardPromises` | wip-wreward/DeriveAudit: the bundle of all the names above |
| `SettleEpochClearingAndConservation` | wip-wreward/DeriveAudit: old_SettleEpochClearingAndConservation, old_settle_arithmetic_parts, old_settle_arithmetic_reserve |
| `SettleEpochRejectsEarlyOrSettled` | wip-wreward/DeriveAudit: old_SettleEpochRejectsEarlyOrSettled |
| `StartEpochConservesPotAndClearsTerminal` | wip-wreward/DeriveAudit: old_StartEpochConservesPotAndClearsTerminal (reserve bid of a small last |
| `StartEpochRejectsActiveEpoch` | wip-wreward/DeriveAudit: old_StartEpochRejectsActiveEpoch |

### `Reward/Audit/RewardInitBid.lean`

| old statement | derived in |
|---|---|
| `InitRewardBindsConfigAndPda` | wip-wreward/DeriveAudit: old_InitRewardBindsConfigAndPda |
| `InitRewardRejectsBadAuthPdaOrReinit` | wip-wreward/DeriveAudit: old_InitRewardRejectsBadAuthPdaOrReinit |
| `RewardInitBidPromises` | wip-wreward/DeriveAudit: the bundle of the two above and the two SubmitBid ones |
| `SubmitBidRejectsBadAuthClosedOrAliased` | wip-wreward/DeriveAudit: old_SubmitBidRejectsBadAuthClosedOrAliased |
| `SubmitBidTransfersEscrowAndCreditsReceipt` | wip-wreward/DeriveAudit: old_SubmitBidTransfersEscrowAndCreditsReceipt |

### `Reward/Audit/RewardLiveness.lean`

| old statement | derived in |
|---|---|
| `ClaimQuoteForwardLiveness` | wip-wreward/DeriveAudit: old_ClaimQuoteForwardLiveness |
| `ReachableClaimQuoteForwardLiveness` | wip-wmain/derive/OldClaimCovered: vault_holds_the_payment (with `History.ClaimNeverStuck`) |
| `RewardLedgerReachable` | wip-wreward/DeriveAudit: old_RewardLedgerReachable |
| `RewardLivenessPromises` | wip-wreward/DeriveAudit: the bundle of the four liveness and ledger names above |
| `SettleEpochForwardLiveness` | wip-wreward/DeriveAudit: old_SettleEpochForwardLiveness |

### `Reward/Audit/StartEpoch.lean`

| old statement | derived in |
|---|---|
| `Promises` | wip-wdead/derive/OldLastRows: `startEpoch_old` |

### `Reward/CrossAudit.lean`

| old statement | derived in |
|---|---|
| `FeeFundedStartEpochViaCore` | wip-wreward/DeriveAudit: old_FeeFundedStartEpochViaCore (Reward's part; the other is about Core alone) |
| `RewardCrossPromises` | wip-wreward/DeriveAudit: FeeFundedStartEpochViaCore (above) and two examples "A refused call changes nothing" is `Attempt.refused`. |

## Not promises to users (434)

### Steps of old proofs, used only by the statements above or by nothing (241)

- `AbstractSimpleSpecs`: `clock`, `via`, `accountEq`, `acctFit`, `slotDirty`, `fieldWithin`, `dataKeyDisj`, `wSpan_inSpan`, `resolveMarket_bounded`, `clock_foot`, `wspan_field`, `updateOracle_safe`, `updateOracle_bounded`, `byteArrayReadU64_and_ff`, `updateOracle_backward`, `oracle_writes`, `CloseCommit.dest`, `closeTail`, `closeAccount_bounded_aux`
- `PromiseCoreCranksFwd`: `wire`, `Post.ofCtx`, `Post.release`, `Post.exit`, `cap0_fwd`, `adl0_fwd`, `lockRebal_zero`, `wLive_wire`, `wDone_wire`, `wLive_fit`
- `PromiseCoreWindDownFwd`: `witPfl_flat`, `witMkt_drained`
- `PromiseCoreFlatWithdrawFwd`: `freshLoop_idle`, `cpi_at`, `wReady`
- `PromiseCoreBackwardSafety`: `nettedOpen_bothIm`, `nettedHandOff_im`, `settle_noop`
- `PromiseCoreCompiledBridge`: `absRel_refines_image`, `compiled_trace_lifts_inv`, `absSolvent_of_inv`, `coreTrace_of_typedChainTrace`, `coreStep_image_preserves_solvency`, `LedgerTrace.typed`, `witness_isDexAcct`
- `RefineWindDown`: `dispatch_route_slots`, `dispatch_route`, `windDown_verified_slots`, `windDown_verified`, `windDown_refines_slots`, `windDown_refines`
- `TypedAdlSafety`: `le_ceilDivN_mul`, `ceilDivN_le_of_le_mul`, `effQtyCeil_toNat`, `effQtyCeil_core_refines`
- `AbstractCensorshipBounds`: `D_pos`, `effMove_dt1`, `effMove_ge2`, `ratio_preserved_close`, `surv_arith`, `reach_climb`, `window_of_climb`, `effU64_toNat`, `ratio_preserved_open`
- `PromiseCoreLiqAndAdl`: `liqGuard_iff_not_healthy`, `marginReqN_mono`, `eff_le_raw`, `dust_leg_witness`
- `PromiseCoreWaveHandlersLiq`: `debit_dm`, `stepRoom`, `ctx_locks`, `legMove_trans`, `feeLock_le`, `mode_byte`, `liq_entry`, `liq_body`, `liq_mode1_body_pres`, `slot_stride`, `next_clean`, `dirty_up`, `liq_takeover`, `liquidate_both_and_auth`, `liquidate_both`, `nonVault_handlerBoth`, `opKept_oracle`, `opKept_bad`, `opKept_buf`, `core_dispatch_market_fields_kept`
- `AbstractTradeAndLiqSpecs`: `ifRun`, `nextIndex`, `findMktInArrLoop_pure`, `findMktInTrailLoop_readback`, `verifyLegMktFresh_spec`, `freshLoop_frame`, `requirePortfolioIm_header`, `resolveLegMkt_keeps_state`, `satAdd64_le`, `sumFundedPnlLoop_le`, `tradeTrailingCursor`, `requirePortfolioIm_keeps`, `sweepResolvedDust_preserves_pfl`, `realizeWinnerPnl_stack`, `conditionalRead`, `sumPortfolioMmLoop_pure`, `handleClaimResolved_spec`, `handleRefreshLeg_spec`, `bankruptProbe_readback`, `handleClearDeadLeg_spec`, `Pair.symm`, `Pair.hdr`, `im_after_check`, `im_after_free`, `tradeImOk_of_agree`, `ImOk.trade`, `tradeIm_after_check`, `tradeIm_after_tradeCheck`, `tradeIm_after_free`
- `PromiseCoreTradeFwd`: `allocAt`, `so64`, `so8`, `soSp`, `unpack_ok`, `handleTrade_wire`, `redLeg_facts`, `tradeCore_close_fwd`, `wFit`
- `PromiseCoreWaveHandlersTrade`: `fieldSum_move`, `fieldSum_congr`, `pflExact_move`, `pflExact_congr`, `legMove_of_fields`, `legMove_of_sync`, `free_tail`, `DM.refl`, `DM.mono`, `DM.trans`, `DM.ofRel`, `commit_quad_tail`, `hdr_keep`, `hdr_clean`, `mkt_rel`, `mkt_ok`, `not_sized`, `pfl_ok`, `TradeKey.portfolio`, `TradeKey.market`, `commit_slots`, `dmpStep`, `DmpEntry.finish`, `settle_dm`, `Keep.bufAuth`, `Keep.refl`, `Keep.trans`, `Keep.dm`, `sweep_keeps`, `dustSweepSpec_indep`, `dustSweepSpec_props`, `dustSweepSpec_buf`, `sweep_dust_spec`, `ClaimRel.refl`, `closeLong_rel`, `closeShort_rel`, `close_rel`
- `TypedChainComposition`: `route_cases`, `dispatch_eq_route`, `dispatch_empty_ix_err`, `dispatch_ok_exists_op`, `TypedChainGlobalInvAt.toInv`, `AuthFrozen.refl`, `concreteTypedWorld_vault_ne_dex`, `vaultPdaTargetSeedUnique`, `vaultKey_not_mem_signers`, `frozen_snoc`, `concreteTypedWorld_vaultSeedScope`, `ext_backtrack`, `CustodyFrame.of_external`, `CustodyFrame.external_v1`, `stepFacts_of_accts_eq`, `stepFacts_of_external`, `routeOK`, `typed_of_exec`, `VaultScopedStep.typed`, `TypedChainTrace.of_programAgaveTrace`, `typedChainTrace_facts`, `TypedWorld.inv_ledger`, `programAgaveTrace_preserves_globalInv`, `typedChainTrace_steps`, `typedChainTrace_forall_steps`, `typedChainTrace_ledger_telescopes`, `late_floor_arith`, `lateDepositorFloor_of_shape`, `kUpdate64_move_le`, `kSeq_drift`, `noSatLoss_arith`, `typedKRate_kDrift`, `allLegs_of_accts_eq`, `allLegs_of_external`
- `LedgerC13`: `sumActiveLegField_eq_legSum`, `pflTotalsExact_iff_mmMargin`, `coreChainLedgerInv_iff_custodyInv`, `auditLedgerFunds_iff_ledgerFunds`, `vaultLive_of_auditLedgerFunds`, `coreAuditReachable_ne22`, `coreAuditReachable_inv`
- `AbstractInsuranceSpecs`: `Kit.withdrawPost`, `Kit.cappedPayout`, `Kit.withdrawLayoutAfterWrites`, `Kit.signedWithdrawal`, `Kit.withdrawComputeEval_ok`, `Kit.withdrawKPeel`, `Kit.withdrawalRun`
- `PromiseInsBufWithdrawCpi`: `matching_of_pos_payout`, `distinct10_of_prefix`, `withdraw_cpi_writeback`, `InsExitStep.preserves_ledgerFunds`, `InsExitStep.slot_mono`, `InsExitTrace.preserves_ledgerFunds`, `InsExitTrace.slot_mono`
- `PromiseInsBufDelayedExitFwd`: `clock_at`, `cancel_verified`, `cancel_refines`, `packet_of`, `request_dispatch`, `request_verified`, `request_refines`, `request_forward`, `ins_buf_request_matures_after_delay`, `ins_buf_cancel_and_rerequest_exists`, `close_at`, `close_verified`, `close_same`, `close_commits`, `close_step_reaped`, `close_rent_reclaimed`, `close_step_ledger`, `withdraw_route`, `withdraw_zero_verified`, `patch_u32_disjoint`, `patch_pk_disjoint`
- `TypedRewardModuleSpecs`: `rewardModule_epoch_layout_valid`, `startEpochTail_terminal_succeeds`
- `TypedCertifiedCore`: `commit_step_facts`

### About things that no longer exist (63)

- `PromiseCoreWindDownFwd`: `fieldIn`
- `PromiseCoreFlatWithdrawFwd`: `fwd_freshLoop`
- `PromiseCoreCompiledBridge`: `absRel_total_unique`, `default_cpi_no_token2022_owner_escalation`, `absRel_witness`
- `AbstractCensorshipBounds`: `dp_eq_closed_form`
- `PromiseCoreWaveHandlersTrade`: `lockSum_move`, `lockSum_congr`, `dmpEntry`
- `LedgerC13`: `token2022CpiIsolated_iff`, `token2022CpiIsolated_default`
- `PromiseCrossProgram6`: `fin6_cases`, `step_guar`, `step_inv`, `rely_inv`, `percolator6_pairwise_compatible`, `globalSafe_iff`, `percolator6_global_safety`, `percolator6_compiled_safety`, `percolator6_compiled_safety_star`, `percolator6_no_identity_step`, `genesis_safe`, `percolator6_trace_witness`
- `AbstractInsuranceSpecs`: `insuranceModule_withdrawK_mismatched_marketId_zero_payout_no_cpi`
- `PromiseInsBufDelayedExitFwd`: `withdraw_reaped_zero`, `withdraw_zero_refines`, `withdraw_zero_enabled_iff`, `withdraw_zero_ledger`, `withdraw_zero_checked`, `reaped_market_burn_and_close`
- `TypedCertifiedOracleAdapter`: `entry_ok_iff`
- `TypedCertifiedCore`: `entry_ok_iff`
- `TypedCertifiedEvilMatcher`: `entry_ok_iff`, `certified_evilMatcher_refines_runEntry`, `certified_evilMatcher_unknown_attackMode_rejects`, `certified_evilMatcher_chain_txn_commit`, `certified_evilMatcher_full_replay_chain_commit`
- `PromiseToken2022Trace`: `tick_preserves`, `foreign_preserves`, `issuer_preserves`, `collateral_mint_custody_safe`, `collateral_mint_kyc_rejects_permanentDelegate`, `exactDelta_of_post`, `exactDeltaAndTlv_of_post`, `tokenTransferChecked_token2022_exact_delta_and_tlv`, `tokenTransferChecked_token2022_exact_delta`, `tokenTransferCheckedSigned_token2022_exact_delta_and_tlv`, `tokenTransferCheckedSigned_token2022_exact_delta`, `Token2022Trace.toAgave`, `token2022_step_preserves_globalInv`, `token2022_trace_preserves_globalInv`, `inv22_custody`, `token2022_trace_custody`, `witness_inv22`, `witness_trace`, `ata170UserAcct_is_ata170`, `ata170Mint_admitted_and_permDel_rejected`, `ata170_deposit_cpi_witness`, `ata170_withdraw_cpi_witness`, `ata170_cpiguard_and_memotransfer_reverts`
- `Audit/ExitStepInstances.lean`: `claimReward_exitStep_dyn2022`, `claimReward_splDyn2022_iff_of_exitStep`, `payout_exitStep_dyn2022`

### Examples: that old premises can hold (90)

- `Audit/CrossProgramCustody.lean`: `InsuranceWithdrawLinkedCoreCpiPreservesC13AndClaimNV`
- `Audit/ExitStepWitnesses.lean`: `insLive_funded`, `insLive_ready`, `insLive_requeue`, `insLive_setup`, `ins_requestWithdraw_live_witness`
- `Audit/ProgramInstancesMatchersCpiWitness.lean`: `prop_cpi_quote_trace`
- `Audit/ProgramInstancesMatchersWitness.lean`: `prop_outside_quote_trace`
- `Core/Audit/AdminAndOracle.lean`: `CloseAccountAuthAndRentReturnNV`, `CloseAccountRejectsUnauthorizedOrNonEmptyNV`, `CreateMarketInitAndDexIdNV`, `CreateMarketRejectsBadParamsNV`, `InitDexGenesisAndVaultNV`, `InitDexRejectsAlreadyInitOrUnsignedNV`, `UpdateOracleAuthAndBudgetNV`, `UpdateOracleRejectsUnauthorizedOrSameSlotNV`
- `Core/Audit/BufferAndIns.lean`: `ClaimRewardBooksAndAuthNV`, `ClaimRewardRejectsUnauthorizedNV`
- `Core/Audit/Core.lean`: `SetMatcherOwnerOnlyNV`, `SetMatcherRejectsUnsignedNV`, `StartWindDownPermissionlessNV`, `StartWindDownRejectsFreshNV`
- `Core/Audit/Deposit.lean`: `DepositPromisesNV`
- `Core/Audit/InitPortfolio.lean`: `InitPortfolioPromisesNV`
- `Core/Audit/Ledger.lean`: `CoreBucketVaultLedgerNV`, `PflMarginHeaderLedgerNV`, `WithdrawCollateralIMReachableNV`
- `Core/Audit/LiquidateDsl.lean`: `LiquidateKeepsOtherLegsNV`, `LiquidateMode0BankruptcySafetyNV`, `LiquidateMode1TakeoverAndPartialNV`, `LiquidateRejectsHealthyOrStaleNV`, `LiquidateRejectsInvalidNV`, `LiquidateZeroCreditSiblingPolicyNV`
- `Core/Audit/Pots.lean`: `PotsPromisesNV`
- `Core/Audit/PotsExact.lean`: `PotsExactNV`
- `Core/Audit/TradeAndLiq.lean`: `RefreshLegRejectsResolvedNV`, `RefreshLegSafetyAndFrameNV`, `TradeAuthSolvencyAndFrameNV`, `TradeRejectsUnsignedOrAliasedNV`, `TradeWithMatcherAuthSolvencyAndFrameNV`, `TradeWithMatcherRejectsUnsignedOrBadMatcherNV`
- `Core/Audit/WindDown.lean`: `ClaimResolvedPayoutAndSolvencyNV`, `ClaimResolvedRejectsNonResolvedNV`, `ClearDeadLegRejectsResolvedNV`, `ClearDeadLegSettlesAndClearsNV`, `ResolveMarketRejectsInvalidNV`, `ResolveMarketTransitionsNV`
- `Core/Audit/Withdraw.lean`: `WithdrawCollateralBooksAndOwnerNV`, `WithdrawCollateralIMAtCurrentMarksNV`, `WithdrawCollateralRejectsUnsignedNV`
- `Insurance/Audit/Insurance.lean`: `InitPoolCreatesBoundPoolNV`, `InitPoolRejectsBadSetupNV`
- `Insurance/Audit/InsuranceCpi.lean`: `DelayedExitLiveNV`, `DispatchRejectsUnknownOpcodeNV`, `InsOwnedTypedGenesisNV`, `OwnerOnlyReceiptFrameNV`, `ShareLedgerGenesisNV`, `WithdrawCashOnlyAndBoundsNV`, `WithdrawLiveNV`, `WithdrawRejectsInvalidCallNV`
- `Insurance/CrossAudit.lean`: `DelayedExitLiveRealCoreNV`
- `Matchers/Audit/Matcher.lean`: `MatcherInitPinsAuthorityAndFrameNV`, `MatcherQuoteBoundsReturnAndFrameNV`, `MatcherRejectsBadAuthOrPausedOrUnknownNV`, `MatcherUpdateAuthAndImmutableAllowlistNV`
- `Oracles/Audit/EwmaOracle.lean`: `EwmaCrankAfterHoursNV`, `EwmaCrankPythLoadedNV`, `EwmaCrankSettlingNV`
- `Oracles/Audit/OracleAdapter.lean`: `AdapterCrankGuardAndClampNV`, `AdapterCrankHybridNV`, `AdapterCrankPythLoadedNV`, `AdapterCrankRejectsStaleOrBadFeedNV`, `AdapterInitAuthAndPinNV`, `AdapterInitRejectsBadAuthOrParamsNV`, `AdapterUnknownOpRejectsNV`
- `Reward/Audit/Reward.lean`: `ClaimQuotePayoutAndReceiptCloseNV`, `ClaimQuoteRejectsUnauthorizedOrUnsettledNV`, `SettleEpochClearingAndConservationNV`, `SettleEpochRejectsEarlyOrSettledNV`, `StartEpochConservesPotAndClearsTerminalNV`, `StartEpochRejectsActiveEpochNV`
- `Reward/Audit/RewardInitBid.lean`: `InitRewardBindsConfigAndPdaNV`, `InitRewardRejectsBadAuthPdaOrReinitNV`, `SubmitBidRejectsBadAuthClosedOrAliasedNV`, `SubmitBidTransfersEscrowAndCreditsReceiptNV`
- `Reward/Audit/RewardLiveness.lean`: `ClaimQuoteForwardLivenessNV`, `RewardLedgerReachableNV`, `SettleEpochForwardLivenessNV`
- `Reward/CrossAudit.lean`: `FeeFundedLifecycleViaCoreNV`, `FeeFundedStartEpochViaCoreNV`

### Facts about the inside of the old code or its proofs (40)

- `Audit/ExitStepQueueChains.lean`: `CancelThen.of`, `insRequeue_readback`, `requeue_cap_growth`
- `Audit/ExitStepQueueInstances.lean`: `exitStep_of_queue`, `insCancel_eff`, `insCancel_eval`, `of_outcome`
- `Audit/ExitStepReadback.lean`: `ExitStepIff.ok_exit`, `commit_apply`, `commit_frame`, `insCancel_rec`, `insReq_inv`, `insReq_rec`
- `Audit/ProgramInstancesMatchers.lean`: `CtxOnly.frame`, `CtxPost.bound`, `acctOrEmpty_of_accts`, `accts_of_data`, `byte_ge_of_unassigned`, `calleeStep_inv`, `callee_trace`, `prop_post`
- `Core/Audit/AdminAndOracle.lean`: `AdminAndOraclePromises`
- `Core/Audit/BufferAndIns.lean`: `BufferAndInsPromises`
- `Core/Audit/Core.lean`: `AllPromises`
- `Core/Audit/Deposit.lean`: `DepositPromises`, `Genuine`
- `Core/Audit/InitPortfolio.lean`: `InitPortfolioPromises`
- `Core/Audit/LiquidateDsl.lean`: `LiquidateDslPromises`
- `Core/Audit/Pots.lean`: `PotsPromises`
- `Core/Audit/PotsExact.lean`: `PotsExact`
- `Core/Audit/Risk.lean`: `RiskGatedLegOp.mp_of_ok`, `RiskGatedLegOp.mpr_of_gate`, `RiskGatedLegOp.ofExitStepIff`, `RiskGatedLegOp.prefix_of_ok`, `RiskGatedLegOp.toExitStepIff`
- `Core/Audit/TradeAndLiq.lean`: `TradeAndLiqPromises`
- `Core/Audit/WindDown.lean`: `WindDownPromises`
- `Insurance/Audit/InsuranceCpi.lean`: `InsOwnedTypedGenesis`
- `Insurance/CrossAudit.lean`: `RealCoreInsOwnedTypedPreserved`, `RealCoreNoForgePid`

## Weaker points that stood only in the headers of the files

| old statement | what today's sentence says less, or asks more |
|---|---|
| `ReachableClaimQuoteForwardLiveness` | `ClaimNeverStuck` asks more: the Core of the reward is Percolator's, called programs keep the token rules, the addresses belong to the program, no account is frozen |
| `commitBasePublication_preserves_config` | recording a price also moves the word of the smoothed price, which the old handler wrote in another step; no loss |
| `AdapterCrankGuardAndClamp`, `oracleAdapter_crank_respects_pin_and_auth`, `OracleAdapterPromises` | account 2 of the call to Core is the adapter's address, or it signed the transaction itself |
| `certified_oracleAdapter_crank_sound` | the feed id is checked when the price is recorded, not by the crank |
| `AdapterInitAuthAndPin` | "the market's status is not 3" is not said; no instruction writes that status any more |
| `InitPoolCreatesBoundPool` | that the address of the pool did not sign is not said again; the instruction data changed |
| `StartEpochConservesPotAndClearsTerminal` | without the fields that the record no longer has |
| `refreshLeg_both`, `refreshLeg_auth_spec`, `clearDeadLeg_*`, `claimResolved_*`, `op13_*`, `op17_*` | ask for `Sane`, `VaultCovers` and `Limits`, which every reached chain has; no sums in the DEX record, no `cumBadDebtPaid`; that a market stays one is said of histories |
| `EwmaCrankGuardAndBounds`, `EwmaCrankRejectsTerminatedOrSpoofed`, `EwmaTriggerSettleMonotonicAndFrame`, `EwmaTriggerSettleRejectsAfterHoursOrPremature` | what is said of the scaled quote asks a confidence limit of at most 100%, which is all that Init accepts; a confidence above the price is only "wider", not the exact number; the oracle's address signs the call, or who signed the transaction itself |
| `LiquidateMode0BankruptcySafety`, `LiquidateMode1TakeoverAndPartial`, `LiquidateRejectsHealthyOrStale`, `healthy_position_immune_to_liquidation`, `compiled_liquidate_passes_guard`, `liquidate_summary` | replaced by the takeover (decided): closing a broke position pays nobody; a position under 3/5 of its margin can be taken though the portfolio is covered; unpaid gains protect only down to that floor; the healthy side of a hedge can be taken; a broke position in a market that winds down is closed at the last price; the fee is cash in the taker's portfolio |
| `core_compiled_trace_preserves_globalInv` | no equality of the DEX's sums, which are gone; said of histories, not of any state |
| `core_dispatch_nonbankrupt_preserves_buffer_21` | the buffer "does not fall if nobody is short there", no longer "is unchanged" |
| `keeper_rate_noSatLoss`, `typedChainTrace_noSatLoss_discharge` | under another condition than the old one |
| `LimitBookPromises` | no `paused` field; `CallerIs` reads one byte, no longer 20; extra accounts are refused |
| `insCapGrows`, `insCancelRequeue_compose`, `insRequeue_stage`, `ins_cancel_requeue_cap_growth` | the slot of the request is no longer stored; to request again is to cancel and to request |

## Pages that are still there

| old statement | where it is today |
|---|---|
| `EwmaCrankGuardAndBounds` | wip-wsteps/derive/OldEwma: `crank_accepted`; who signs: `SignsOnlyAsItself` (EwmaCrankProgram) |
| `EwmaCrankRejectsTerminatedOrSpoofed` | wip-wsteps/derive/OldEwma: `crank_rejects` |
| `EwmaTriggerSettleMonotonicAndFrame` | wip-wsteps/derive/OldEwma: `settle_accepted` |
| `EwmaTriggerSettleRejectsAfterHoursOrPremature` | wip-wsteps/derive/OldEwma: `settle_rejects` |
| `PythFreshness`, `CustomQuoted`, `ChainlinkQuoted`, `SwitchboardQuoted`, `PythQuoted` | one reader for both programs: `FeedQuoted`, `Quoted` (EwmaCrankProgram, EwmaSettle) with `Custom`, `Pyth`, `Chainlink`, `Switchboard` (AdapterRead) |
| `OneTargetPerProposal` | wip-wdead/derive/OldKeptPages: `one_target`, for any governance program, from `AddTarget.OnlyIf`, `AddTarget.Effect` and `TargetClosedOnlyByVeto`. The page's own sentence of this name is about Percolator's Governance only, and says more there |
| `TheVaultHoldsEveryStake`, `HistoryPromises` (Governance) | the same, with the SDK's `OnlyItSigns`; one sentence more (`TallyIsTheVotes`) |
| `EarningStartsNow` | wip-w272/derive/DeriveEarning: `earning_starts_now` |
| `FailedCallChangesNothing` | no sentence of a page: `Attempt.refused` in the SDK, for every program: a refused call changes nothing |
| `Deposit.Works`, `Request.Works`, `Cancel.Works`, `Forfeit.Works`, `CloseReceipt.Works` | examples of a success; today `SomeCallSucceeds` |
| `Call.newRate`, `SetsTheNextRate`, `LimitsOk`, `NumbersInRange`, `ConfigRecords`, `Ready` (Reward) | the same sentences; the lowest rate of the auction is a number of the config, at least 1, where it was 1000 for every config (weaker: a config can choose a lower floor) |
| `SettleEpoch.Call.Allowed`, `StartEpoch.Call.Allowed`, `OpensTheNextEpoch` (Reward) | the same without the fields that are gone (`burnMode`, `claimedQuote`, `claimedBids`); StartEpoch also says that the new epoch account signs |
| `EmptyVault` (Reward) | the same, and the account has lamports |
| `Says`, `Usable`, `ReadPromises` (AdapterRead) | the same outcomes in two parts, what the account says and how the adapter judges it (`Judged`, `Reads`) (weaker: a confidence above the price reads as "above the price", not as the exact number) |
| `RecordProgram`, `Cranked`, `CrankUsesRecord` (oracle programs) | the same, with the words of the shared reader and `callData` |
| `Init.record` (AdapterInit) | the same without the address of the signer, which the record no longer stores; it follows from the adapter's address |
| `RequestIsGone`, `FirstUse`, `ReceiptIsEmpty`, `IsQueued` (Insurance) | the same without `withdrawRequestSlot`, which is gone; `withdrawUnlockSlot` stays |
| `Deposit.Promises` (Insurance) | the same and `TheMoneyArrives` |
| `ReceiptFits` (Incentives) | the same with the new length of a receipt |
| `Fill.Allowed`, `Fill.Effect`, `Fill.FromPercolator`, `Eligible` | wip-wwords/MatcherOldFromNew: replaced by decision: fills by a call became quotes; words today: `Quoting`, `Answer`, `CanAnswer` |

## Files that were deleted before the table was made

| old statement | derived in |
|---|---|
| `PromiseCoreConservation`: `core_five_bucket_conservation`, `core_solvency_from_genesis` | wip-wdead/derive/OldCoreModel: `users_covered` (weaker: at most the vault, no exact sum) |
| `PromiseCoreConservation`: `core_vault_debits_restricted` | wip-wdead/derive/OldCoreModel: `only_signers_lower_the_vault` (weaker: who signed; the list of the operations that pay is in wip-w143/derive/Outflow) |
| `PromiseCoreConservation`: `core_vault_monotone_without_outflow` | wip-wdead/derive/OldCoreModel: `vault_never_falls` |
| `PromiseCoreConservation`: `core_rules_and_authorities_frozen` | wip-w143/derive/Histories: `market_stays`, `market_frozen` |
| `PromiseCoreConservation`: `genesis_deposit_trade_withdraw` | an example |
| `PromiseCoreCustodyNi`: `hostile_counterparty_cannot_unilaterally_modify_flat`, `other_users_cannot_reduce_flat_cash` | wip-wdead/derive/OldCoreModel: `flat_step`, `flat_ever` |
| `PromiseCoreCustodyNi`: `trade_requires_signature_or_opt_in` | wip-wdead/derive/OldCoreModel: `trade_needs_signature`, `matcher_trade_needs_consent` |
| `PromiseCoreCustodyNi`: `withdrawal_requires_owner_signature`, `third_party_cannot_withdraw` | wip-wdead/derive/OldCoreModel: `withdrawal_needs_owner` |
| `PromiseCoreCustodyNi`: `hostile_sibling_cannot_touch_locked_mm` | wip-wdead/derive/OldCoreModel: `other_market_keeps_lock` (weaker: by the owner's free money the lock of another market can grow, and it can shrink to the maintenance margin of today); to the last byte in a trade and a takeover: `trade_other_markets`, `takeover_other_markets` |
| `PromiseCoreMultiDex`: `multi_dex_disjoint_isolation`, `multi_dex_ledger_isolated`, `multi_dex_market_rules_isolated` | wip-wdead/derive/OldCoreModel: `apart`, `apart_ever` (weaker: for portfolios over one step, for the DEX and its markets over any history) |
| `PromiseCoreMultiDex`: `multi_dex_parallel_compose`, `two_dex_solvency_compose` | wip-wdead/derive/OldCoreModel: `both_covered` |
| `PromiseCoreMultiDex`: `frozen_upgrade_authority_preserved` | not a promise of these programs: a rule of Solana's loader. AUDIT.md names what is assumed |
| `PromiseCoreWorld` | the model of the two files above; its statements are theirs |
| `AdlDustBoundary`: `adlDust_jump_boundary` | wip-wdead/derive/OldCoreModel: `cut_side_margin` |
| `PromiseLinkedCoreCpi`: `linked_core_withdraw_allowed` | wip-wdead/derive/OldLinkedCore: `draw_is_allowed` |
| `PromiseLinkedCoreCpi`: `linked_core_cash`, `linked_core_cash_writeback`, `CashEffect.commit`, `linked_core_credit`, `debit_headers` | wip-wdead/derive/OldLinkedCore: `draw_arrives`, `payment_arrives` |
| `PromiseLinkedCoreCpi`: `linked_core_cpi_frame` | wip-wdead/derive/OldLinkedCore: `draw_frame` |
| `PromiseLinkedCoreCpi`: `Payout.collateral` | ended: the Vault is out (percolator-lean#409) |
| `PromiseCoreDebitFwd`: `dispatch_paid`, `linked_paid_exact`, `linked_core_debit_realizes_contract`, `coreDebitContract_enabled_iff_splTransfer`, `coreDebitContract_apply_effects` | wip-wdead/derive/OldLinkedCore: `pot_pays`; through a pool: `settles` in wip-w185/DeriveRealWithdraw |
| `PromiseCoreDebitFwd`: `collat_*`, `coreCollatContract_*` | the call by the Vault ended (percolator-lean#409); Op 7 itself: wip-w143/derive/Withdraw |
| `AbstractWorld`, `AbstractRelyGuarantee` | rules for composing steps, used by the files above; nothing about a program |
| `PromiseRewardAndOracles`: `core_dispatch_funding_cap` | wip-w143/derive/Cranks |
| `PromiseRewardAndOracles`: the bundles | lists of statements that have rows of their own. `ewmaOracle_init_pins_authorities` is defined nowhere in the old tree; the Init page of the EwmaOracle (`InitPromises`) says the same today as then |
| `Promise6ProgCompanionCpi`: `dispatch_coreRely_of_cases`, inner `parseIx_op_eq` | proof step of the five statements below |
| `Promise6ProgCompanionCpi`: `insurance_nonCpi_coreRely`, `reward_nonCpi_coreRely`, `governance_coreRely`, `incentives_nonCpi_coreRely`/`incentives_coreRely`, `companion_nonCpi_coreRely` | wip-wfull/DeriveIncentives: `core_rely` (any other program's step leaves Core's accounts, lamports only grow); the vault: `Never.VaultFallsOnlyForSigners` (weaker: the old theorems proved from the compiled companions that their runs keep Core's accounts; now it is Solana's owner rule, assumed of every other program (`EntryStep.other`). AUDIT.md part 5 says it for Incentives only, it holds for all companions) |
| `Promise6ProgLinkedCpi`: `typedWorld_inv_implies_c13` | proof step: joined the old invariant to the vault sentence; today `Headline.StaysSane` |
| `Promise6ProgLinkedCpi`: inner `byteArrayReadU8/U16/U32/Pubkey_patch_disjoint`, `patch_dex_preserves_c13`, `patch_mkt_preserves_mktGlobalInv`, `localModel_apply_other` | proof steps of `insurance_op2_linked_preserves_c13_and_claim` |
| `Promise6ProgLinkedCpi`: `insurance_op2_linked_preserves_c13_and_claim` | page InsuranceWithdraw: `SucceedsWithTheRealCore`, `PoolHasFewer`, `ReceiptHasFewer`, `ThePayoutArrives`; also wip-w185/DeriveRealWithdraw: `settles`. Vault: `Headline.StaysSane` (weaker: success assumes `CoreAnswers` (Solana runs a call that would succeed); the old one ran Core's code in the linked call. Vault without delegate and close authority only where `OnlyItSigns`) |
| `Promise6ProgLinkedCpi`: `linkedInsWithdraw_preserves_inv_and_buckets` | `ThePayoutArrives` (the market falls by the payout); invariants: `Headline.StaysSane` and wip-wmain/derive/OldHistoryRows: `sums_reached`. The dex has no totals any more (approved, see header of DeriveRealWithdraw) (weaker: no theorem says that the insurance instruction with its call of Core is a step of Core's history; lean-svm writes a call tree as consecutive entries (doc of `EntryStep`)) |
| `Promise6ProgLinkedWitness`: inner `runInsLinked_eq_exec`, `insLinkedOk_exists`, `zeroFront_*` (6); `linked_multiProg_debit_step`, `insurance_linked_multiProg_witness` | witness that the linked theorem was not empty; today page `Withdraw.SomeCallSucceeds` (last part: with the real Core) |
| `PromiseInsBufWithdrawFwd`: `fit`, `stage_forward` | proof steps of `PromiseInsBufWithdrawCpi` (rows already in the table) |
| `Simd0460DslSafety`: `startWindDown_*`, `clearMatcher_*`, `bindMatcher_*`, `updateOracle_*`, `initPortfolio_*`, `initDexCheck_*`, `initDexWrite_*`, `createMarketValidate_*`, `createMarketInit_*` (`_simd0460_read_safe`, `_strictDataReadSafe`, inner `_wf`, `_read_bounded`), `sat_fits`, `sat_keyFits` | about old code only: the old handlers of Core ops 0, 2, 4, 5, 14, 22. no successor: nothing says today's handlers never read past an account's data |
| `Simd0460Safety`: `growthReserve_poison_invariant` and the 15 `*_growthReserve_invariant` (Core 6-9, 16, 17, 19, 21, 24, 25; Governance 5, 9; Insurance 2-4) | about old code only (old handlers). no successor: nothing says today's handlers do not depend on bytes past an account's data |
| `Simd0460Safety`: `strictSizeGeWord_safe`, `core_op19_closeAccount_strictDataReadSafe`, `reward_op2_submitBid_targetEscrow_strictDataReadSafe`, `insurance_pool_strictDataReadSafe` | about models only: hand-written copies of the guards, not the programs |
| `Simd0460Safety`: `simd0460_unguarded_faults_guarded_safe` | example about lean-svm's strict model, no Percolator program |
| `TypedMatcherSpecs`: `matcher_config_requires_authority`, `matcher_init_pins_authorities`, `matcher_match_return_header_and_bounds` | wip-wdead/derive/OldPropAmm: the theorems of the same names (replaced by decision (PropAMM rewritten, new request and price rule; see wip-wwords/MatcherOldFromNew)) |
| `TypedMatcherSpecs`: `scanFits`, `exactQuoteLoop`, inner `offerIsBuying_leg`, `copyAllowedFrame`, `notionalHighStep`, `scanHigh`, `minGt`, `subOrOne`, `allowedLoop` | proof steps of the three above (old hand-written matcher) |
| `CoreGenesisLedgerTrace`: `coreGenesisInit_establishes` | `Headline.StaysSane` (every DEX of every history, InitDex included) |
| `CoreGenesisLedgerTrace`: `CorePostGenesisTrace.coreDispatchRollback`, `.coreDispatch`, `.toLedgerTrace` | proof steps about the old trace type |
| `CoreGenesisLedgerTrace`: `CorePostGenesisTrace.safety`, `.safety_nonNative`, `coreGenesisTrace_safety` | `Headline.StaysSane`; wip-w143/derive/Histories: `solvent`, `surplus_stays`, `market_stays`, `market_frozen`; wip-wmain/derive/OldHistoryRows: `sums_reached`; wip-wrip/derive/OldHistory: `staysInOrder` (condition: vault only where `OnlyItSigns`; Token-2022 and wrapped SOL ended by decision (percolator-lean#409)) |
| `CoreGenesisTraceWitness`: `coreGenesisTrace_5step_witness`, `corePostGenesisTrace_active_leg_witness`, inner `gw_step2_initPortfolio`, `gw_step3_deposit`, `coreGenesisTrace_safety_proj`, `postGenesis_safety_nonNative_proj`, `mkCoreWithdrawStep`, `openPfl_leg0_im`, `active_leg_trace_of_facts` | witnesses that the old trace theorems were not empty; today's histories are in Core/Proofs/Story* and NeverWitness |
| `CoreGenesisTraceExtraWitness`: `coreGenesisTrace_externalNonSpl_witness`, `corePostGenesisTrace_op12_liquidate_witness`, inner `postGenesis_safety_proj`, `genesis_safety_proj`, `creditAcct_external_step`, `runCore_slot`, `extStep_of_gen`, `liqChainA_*`, `liqPflA_exact` | the same |
| `CoreGenesisTraceExtraWitness`: `corePostGenesisTrace_token2022_witness`, inner `t22Trace_*` | ended by decision: Token-2022 (percolator-lean#409) |
| `CoreGenesisTraceOp23Witness`: `twmStub_policy_and_zeroExit`, `corePostGenesisTrace_op23_matcher_witness`, inner `postGenesis_safety_proj`, `u64_or_eq_zero`, `pk_eq_of_fields`, `twmTrace_*` | the same |
| `LedgerTraceOpAccounting`: `liquidate_accounting`, `tradeWithMatcher_accounting`, `coreLiveOp_nativeAccounting`, `ledgerTrace_handler_extended`, `tokenOp_slot6_valid`, inner `mem_ne_zero_of_readU32_eq_mret` | proof steps: they discharged `NativeAccounting` for `CorePostGenesisTrace.safety` |
| `LedgerTraceOpAccounting`: `postGen_tok22_accounting`, `token2022_vaultOps_accounting` | ended by decision: Token-2022 (percolator-lean#409) |
| `PromiseCoreKernelFwd`: `bilateralReduceCore_full_close_fwd` | wip-wpin/derive/OldKernel: `full_close`, each side by itself |
| `PromiseCoreKernelFwd`: `bilateralReduceCore_full_close_sweeps_zero_cap`, `witness_236_adl_full_close` | wip-wpin/derive/OldKernel: `remainder_stays`, `remainder_clears` (weaker: units that are worth no contract went in the same trade; now they stay until somebody calls ClearPosition, which anybody can) |
| `PromiseCoreKernelFwd`: all others | proof steps: runs of old functions |
| `AbstractKernelSpecs`: `settleFirewallLoss_spec`, `writeOffShortfall_spec` | wip-w143/derive/Losses: `own_money_first`, `buffer_pays` |
| `AbstractKernelSpecs`: `realizeFrontedPnl_spec`, `realizeWinnerPnl_spec` | the page itself: `GainsPaidOrKept`, `MarketMoney` (Core/Audit/Portfolio) |
| `AbstractKernelSpecs`: `syncLegMargins_frame`; `AbstractKernelSpecsCtx`: `legSlotFrame` | wip-wdead/derive/OldCoreModel: `trade_other_markets`, `takeover_other_markets`; wip-wrip/derive/OldLiq: `otherStays` |
| `AbstractKernelSpecs`: `syncLegMargins_sums` | `Sane` after every call: `Headline.StaysSane` |
| `AbstractKernelSpecsCtx`: `creditMarketFromLoser_spec`, `postAdlRawAddU64_err_wipedOut` | wip-wpin/derive/OldKernel: `loser_pays_in`, `none_opens` |
| `AbstractKernelSpecsCtx`: `postAdlRawAddU64_err_overfull` | `Sane` excludes the state (`Limits`) |
| `AbstractKernelSpecs`, `AbstractKernelSpecsCtx`: all others | proof steps |
| `TypedTradeDslBridge` | proof steps: they carried `handleTrade_spec`, which has a row, to the deployed text |
| `PromiseCoreWaveHandlersSimple`: `core_dispatch_funding_cap` | wip-w143/derive/Cranks: `fundingCap` |
| `PromiseCoreWaveHandlersSimple`: `startWindDown_both`, `initPortfolio_both`, `setPortfolioMatcher_both`, `closeAccount_both`, `updateOracle_both`, `createMarket_both`, `initDex_both` | wip-wrepro/derive/OldSimpleBoth: `startWindDown_both`, `initPortfolio_both`, `setPortfolioMatcher_both`, `closePortfolio_both`, `closeMarket_both`, `updateOracle_both`, `createMarket_both`, `initDex_both` (by decision: no dex totals; the counter of bad debt paid is gone (both by decision). A market is closed by its own operation now) |
| `PromiseCoreWaveHandlersSimple`: `resolveMarket_both` | wip-wrepro/derive/OldSimpleBoth: `resolveMarket_both` (by decision: no dex totals; assumes `Limits` of the market, which `Sane` gives) |
| `PromiseCoreWaveHandlersSimple`: `simple_auth_spec` | wip-wrepro/derive/OldSimpleBoth: `initDex_auth`, `createMarket_auth`, `updateOracle_auth`, `initPortfolio_auth`, `startWindDown_auth`, `resolveMarket_auth`, `closePortfolio_auth`, `closeMarket_auth`, `setPortfolioMatcher_auth` (by decision: closing a market asks for no signature now (anybody; the rent goes to the account the market names). Resolve takes no DEX account, so nothing is said of one) |
| `PromiseCoreWaveHandlersSimple`: `sweep_frame` | proof step (`WindDown.claimResolved_tail_step`) |
| `PromiseCoreWaveHandlersSimple`: `cpiFree_log64`, `cpiFree_query_ite`, `pubkeyCopy_written`, `tradeSplit` | proof steps (no CPI in a loop; unused helpers) |
| `AbstractVaultSpecsCollateral`: `handleDepositCollateral_spec`, `handleDepositCollateral_complete`, `handleDepositCollateral_complete_noWrap` | wip-w143/derive/Payments: `dep_onlyWithPermission`, `dep_tokensArrive`, `dep_goalGetsIt`, `dep_nothingElse` (by decision: no dex totals; classic SPL token only (Token-2022 ended by decision)) |
| `AbstractVaultSpecsCollateral`: `handleDepositInsurance_gen_noWrap`, `handleDepositBuffer_gen_noWrap`, `handleDepositBuffer_gen` | wip-w143/derive/Payments: the same `dep_*`, goals insurance and buffer (by decision: no dex totals; classic SPL only) |
| `AbstractVaultSpecsCollateral`: `handleWithdrawInsurance_gen`, `handleWithdrawBuffer_gen` | wip-w143/derive/Payments: `pot_key`, `pot_tokensArrive`, `pot_onlyThisPotPays`, `pot_nothingElse` (by decision: no dex totals (the old bound by the vault total is now the token balance going down by exactly the amount); classic SPL only) |
| `AbstractVaultSpecsCollateral`: `handleClaimReward_complete` | wip-w143/derive/Payments: `claim_books`, `claim_flow` (by decision: no dex totals; classic SPL only) |
| `AbstractVaultSpecsCollateral`: `handleWithdrawCollateral_spec`, `handleWithdrawCollateral_complete` | wip-w143/derive/Op7Open: `books`; the freshness of the other positions: wip-wrepro/derive/OldKernelClaims: `withdraw_needs_settled_positions` (by decision: no dex totals, classic SPL only; weaker: the old call asked every open position to be refreshed in this slot; now it must be settled (its market has not moved) with a young price and a full lock) |
| `AbstractVaultSpecsCollateral`: `marketTransfers`, `marketTransfers_insurance`, `marketTransfers_buffer`, `marketTransfers_reward` | the bundle of the four lines above |
| `AbstractVaultSpecsCollateral`: `deposit_unified` | proof step (generic helper, used by nothing) |
| `PromiseCoreWaveHandlersSimple`, `AbstractVaultSpecsCollateral`: all others | proof steps about old code |
