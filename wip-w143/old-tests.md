# The old runner tests: what becomes of each

109 tests in boring_tests.rs on core-landing. Nothing is deleted before the push of the switch.

How this list was made: from the description at the top of each test, the names of its checks and the names of the promises.
The 38 tests of the first table have since been read against their lines, and the nine tests of core_market_tests.rs came out of it. The other tables have not been read line by line: before a test there is deleted, compare it.

Found by that reading: item 10 of #56 is back in the new Core (test 72). See the story a_broke_side_without_the_other.

"Trade 4" is sentence 4 of the text of Ops 11 and 23 (v10), "Portfolio 4" one of Core/Audit/Portfolio.lean.

| | tests |
|---|---|
| Go: a promise covers what they check | 38 |
| Something real stays: becomes a story or a spot check | 4 |
| Go when the takeover stories run (Op 12, mode 1) | 7 |
| Behaviour is different on purpose | 1 |
| Insurance: a few spot checks stay, the rest goes when the new program is in | 10 |
| Reward: the same | 5 |
| EWMA oracle: the owner is wrepro | 3 |
| Limit orders: the owner is wrecord | 2 |
| PropAmm | 2 |
| Stay as they are, in a file of their own | 7 |
| Old oracle adapter: go with it | 3 |
| Load the Vault or the Oracle AMM: wait for the user | 27 |

## Go: a promise covers what they check

| test | covered by, or what stays |
|---|---|
| boring_01_deposit_withdraw_roundtrip | Deposit.Works, WithdrawCollateral.Works, ClosePfl.Effect; story money_in_and_out |
| boring_02_simple_long_short_pnl | Trade 3 ExactCost; stories one_market_two_owners, fees_handovers_and_a_flip |
| boring_03_scale_in_and_partial_closes | Trade 2 PositionsMove, 3 ExactCost |
| boring_04_position_flip_long_to_short | Trade 1 OnlyWhatFits, 2 PositionsMove; story fees_handovers_and_a_flip |
| boring_05_exec_price_bid_ask_spread | Trade Fits (the band); story a_way_out_inside_the_band |
| boring_06_funding_rate_both_directions | Price.Allowed, Price.Effect; story funding_goes_both_ways |
| boring_07_exit_orders_permutations | Trade 3 ExactCost, 6 BothGainsOrNone; Portfolio 5 GainsPaidOrKept; stories fees_handovers_and_a_flip, a_shortfall_is_shared |
| boring_10_cross_margin_offset_and_profit_reuse | Portfolio 3 BooksOnlyTheResults; stories a_hedge_over_two_markets, an_unpaid_gain_opens_a_position |
| boring_11_withdraw_margin_checks_and_freshness | WithdrawCollateral.OnlyIf; withdraw_tests; story a_price_in_the_same_slot |
| boring_14_market_winddown_exit_and_tombstone | Resolve.*, ClaimCall.*, ClearPosition.*; story a_dead_price_ends_the_market |
| boring_funded_sibling_gain_trade_credit_342 | Trade 4 MoreNeedsAll; story an_unpaid_gain_opens_a_position |
| boring_16_audited_security_regressions | InitDex.Money (freeze authority), Portfolio 0 (refresh has no flag any more), Trade 5, 13. Parts (d) and (g) belong to the insurance pool, part (b) to the PropAmm stories of Op 23 |
| boring_17_ins_fronting_lp_nav_sweep_and_freeze_flag | CreateMarket.Sound, Headline LentInsuranceComesBack, PotPayout.Works, Resolve.Effect; story insurance_lends_to_a_winner. The pool part: Insurance.FairPrice |
| boring_18_mode4_netting_flip_and_adversarial_edge_cases | Trade Fits, BothSigned (two different portfolios), PositionsMove; there are no modes any more; story fees_handovers_and_a_flip |
| boring_20_pr8_bankrupt_settlement_blocked_regression | Portfolio 11 BrokeIsRefused, Trade 5 NoHiddenLoss; the takeover on the first slot: takeover stories |
| boring_22_issue110_self_made_market_overflow_dos_blocked | CreateMarket.Sound, Price.Allowed (size limit), Portfolio 12, 16 (several broke positions in one call) |
| boring_23_pr9_mode1_qty_bounded_by_leg_cap | Trade Fits ("only reduce"), 10 OthersKeepTheirs |
| boring_25_network_outage_reprice_exit_snap_and_zero_ins_drain | WindDown.Allowed counts slots, CreateMarket.MarginCoversFiveMoves; story out_at_the_real_price (exit far from the mark, then the empty market takes any price). The same exit through a limit order is a story of Op 23; the adapter part goes with the old adapter |
| boring_30_user_pov_adversarial_counterexamples | ClaimCall.PaidOnce, PoolCoversEveryPay, Trade 4, 5; story a_shortfall_is_shared. Part 4 (linked orders) belongs to LimitBook (wrecord), part 8 to the insurance pool |
| boring_36_issue122_unlatched_deficit_self_handoff_force_haircut_blocked | Portfolio 5 GainsPaidOrKept, 11 BrokeIsRefused; story a_shortfall_is_shared (nobody is paid before the end) |
| boring_37_issue124_funding_dt_gt_decay_slots_wash_negative_ev | Price.Allowed (cap at ten times eight hours, and what the price move leaves), Price.Effect; story funding_goes_both_ways |
| boring_38_issue126_mode1_spread_im_strip_blocked | Trade 4 MoreNeedsAll; story a_far_price_moves_no_margin |
| boring_45_s10_winddown_nonexact_adl_terminates | ClearPosition.OthersKeepTheirs, ItWorks; Resolve.Works |
| boring_46_s10_clear_dead_leg_cap_zero_sweep | ClearPosition.OnlyDeadOrWindingDown, ItWorks; story a_side_without_the_other |
| boring_48_change2_buffer_empty_triggers_winddown_and_counters | Portfolio 14 OthersInTheMarket; story a_bad_market_stays_alone |
| boring_49_change2_buffer_charge_repays_front_and_orphan_sweep | Portfolio 8 MarketMoney, PotPayout, Resolve.Effect, CloseMkt.Allowed; stories insurance_lends_to_a_winner, an_empty_market_ends |
| boring_50_change4_cross_market_default_blocked_by_keeper_refresh | Portfolio 3, 8, Headline BufferPaysOnlyPriceRisk; story two_losses_and_one_purse. BETTER than before: without a keeper the old Core let the buffer pay $46 here, the new one nothing |
| boring_51_change4_keeper_refresh_window_4_5_vs_6_7_moves | CreateMarket.MarginCoversFiveMoves, Headline MarginCoversMoves; story five_moves_without_a_keeper |
| boring_52_change3_k_scale_eliminates_reduced_side_bleed | Portfolio 3 BooksOnlyTheResults (rounding below 0.000001 per position) |
| boring_53_issue20_k200_spread_decoupling | Trade Fits (the band is im - mm, not the step) |
| boring_55_issue24_resolve_market_zeroes_ins_fronted_with_nonzero_pos_pnl | Resolve.Effect; lending: story insurance_lends_to_a_winner |
| boring_57_issue25_clear_dead_leg_blocks_selective_bankruptcy | ClearPosition 1: only a settled position is closed, it never writes off. Op 12 settles all markets of the portfolio in one call. A gain that its losers have not paid does not count: the open question of one_side_of_a_hedge_before_the_loser_pays |
| boring_62_post_adl_margin_accuracy_and_bleed_bound | Portfolio 14 (CutTooFar), 3 BooksOnlyTheResults |
| boring_72_lane_a_core_56_fixes | (A) WithdrawCollateral.Allowed (`Settled` compares both margins). (B) NOT COVERED, item 10 of #56 is back: sentence 14 of Portfolio allows it; story a_broke_side_without_the_other. (C) Trade 14 (what the matcher is told), stories of Op 23 |
| boring_80_two_bankrupt_legs_winddown_exit | Portfolio 12, 16 (several broke positions, also in a market that winds down) |
| boring_95_op17_resolved_exit_game_contention | ClaimCall.Works, PaidOnce, KeepsCovered; story a_shortfall_is_shared |
| boring_96_issue192_cap0_dust_clear_at_max_oi | ClearPosition.OnlyDeadOrWindingDown, ItWorks |
| boring_97_issue236_adl_counterparty_dust_full_close | Trade 10 OthersKeepTheirs, 11; ClearPosition.ItWorks. CHANGED: a dead position is cleared by Op 13, not inside the trade |

## Something real stays: becomes a story or a spot check

| test | covered by, or what stays |
|---|---|
| boring_12_matcher_amm_single_signer_fills | Op 23 with the real PropAmm: story a_prop_amm_fills_at_its_price |
| boring_15_security_revival_and_dirty_init_regressions | real bug on mainnet: close, refund and use again in one transaction. ClosePfl.Effect speaks of one instruction. WRITTEN: closed_and_used_again_in_one_transaction |
| boring_44_pdd_s4_s5_s6_s8_s9_issue16_regressions | InitDex.AtCanonical, InitPool. SOL sent to the vault address before InitDex is a case of the real runtime. WRITTEN: sol_waits_at_the_address_of_the_vault |
| boring_99_issue235_short_account_guards | accounts of length 0, 1, 7, 8 and one byte too short, on the real runtime: one spot check for the Core operations. WRITTEN: accounts_of_a_wrong_length |

## Go when the takeover stories run (Op 12, mode 1)

| test | covered by, or what stays |
|---|---|
| boring_08_partial_and_full_liquidation | the takeover text; story a_takeover_in_two_parts |
| boring_09_liquidation_takeover_vault_style | the takeover text; story a_takeover_in_two_parts |
| boring_21_issue107_partial_liq_post_fee_solvency | the takeover text: what is left is healthy |
| boring_24_issue113_windowed_ins_draw_and_5slot_censorship | CreateMarket.MarginCoversFiveMoves, Headline Outlasts; the takeover part: the takeover text |
| boring_101_issue265_cross_portfolio_liquidation_health | real bug #265: tests 4 and 5 of tests-at-the-switch.md |
| boring_102_issue336_near_bankrupt_leg_is_taken_over_in_time | real bug #336: a position with too little of its own is taken over in time |
| boring_103_issue338_rejects_healthy_hedge_takeover | real bug #338: the healthy side of a hedge is not taken over |

## Behaviour is different on purpose

| test | covered by, or what stays |
|---|---|
| boring_stale_sibling_gain_not_credited_342 | the old Core counts no gain of a market with an old price, the new text (credit) counts it on purpose |

## Insurance: a few spot checks stay, the rest goes when the new program is in

| test | covered by, or what stays |
|---|---|
| boring_13_insurance_lp_deposit_yield_withdraw | FairPrice, WaitingTimeRestarts, CloseReceipt; PotPayout.OnlyThisPotPays |
| boring_32_issue117_active_oi_insurance_withdraw_liveness | PotPayout.Works asks nothing about positions; Insurance.WithdrawLive |
| boring_59_issue35_late_depositor_guard | Deposit.OnlyWithPermission, InsuranceDeposit.Refused |
| boring_60_issue36_init_pool_cooldown_bound | InitPool: the address holds the waiting time |
| boring_61_issue36_fresh_receipt_requires_signer | InsuranceDeposit.ReceiptIsTheOwners |
| boring_68_ins_min_shares_and_withdraw_timer | FairPrice, InsuranceRequest, InsuranceCancel, DelayedExitLive |
| boring_75_issue54_f3_reincarnated_market_blocked | CreateMarket.NumbersNeverRepeat, InsuranceDeposit.RightMarket |
| boring_94_ins_withdraw_min_payout | the least payout: Insurance.WithdrawCashOnlyAndBounds |
| boring_98_issue238_saturated_ins_nav_overflow | Insurance.WithdrawLive, InsuranceRequest.Works |
| boring_100_issue266_ins_withdraw_padded_min_payout | Insurance.WithdrawCashOnlyAndBounds (data with bytes after it) |

## Reward: the same

| test | covered by, or what stays |
|---|---|
| boring_67_grok_round6_ewma_token2022_regressions | Reward SetUpOnce.MintsAreUsable; Token-2022 is refused now; EWMA part: EwmaSettle |
| boring_71_lane_b_pdd_53_56 | StartEpoch, SettleEpoch; EWMA part: EwmaCrank; adapter part goes with the old adapter |
| boring_70_reward_excess_rollover_and_ewma_age_cap | StartEpoch.PotIsConserved; EwmaInit |
| boring_91_reward_issue98_regressions | StartEpoch.PotIsConserved, ClaimQuote.ClosesTheReceipt |
| boring_77_issue58_start_epoch_min_batch_above_max_pot | StartEpoch.PotIsConserved |

## EWMA oracle: the owner is wrepro

| test | covered by, or what stays |
|---|---|
| boring_41_ewma_oracle_after_hours_and_terminal_resolution | EwmaInit, EwmaCrank, EwmaSettle (wrepro) |
| boring_89_ewma_oracle_after_hours_band | EwmaCrank (wrepro) |
| boring_76_after_hours_premium_and_empty_quote_guard | EwmaCrank (wrepro) |

## Limit orders: the owner is wrecord

| test | covered by, or what stays |
|---|---|
| boring_19_flash_arb_crossing_limit_order_matchers | LimitBook promises (wrecord); one limit fill and one expiry through the real Core become stories |
| boring_88_stop_limit_latch_after_partial_fill | the latch of a stop order: LimitBook (wrecord) |

## PropAmm

| test | covered by, or what stays |
|---|---|
| companion_matcher_notional_weighted_discount | discount of the PropAmm: MatcherPromises, to be checked by its owner |
| boring_73_matcher_limit_56_fixes | PropAmmInit.Created, LimitBook |

## Stay as they are, in a file of their own

| test | covered by, or what stays |
|---|---|
| boring_78_genesis_deadlock_fix | Governance and Incentives, new programs, no Core call |
| boring_83_incentives_cross_pool_isolation | Incentives; its pool needs the new Insurance and the new Core |
| boring_84_incentives_zero_cap_and_rounding | Incentives; its pool needs the new Insurance and the new Core |
| boring_85_create_proposal_requires_prop_signer | Governance |
| boring_86_incentives_submit_watermark_protection | Incentives |
| boring_86b_incentives_queued_shares_earn_nothing | Incentives |
| boring_79_governance_veto_pending_activation | Governance and Incentives |

## Old oracle adapter: go with it

| test | covered by, or what stays |
|---|---|
| boring_27_builtin_percolator_funding_and_wash_attack_immunity | funding: Price.Allowed; the rest goes with the old adapter |
| boring_56_issue25_oracle_adapter_funding_gate_and_clamp | goes with the old adapter |
| companion_oracle_adapter_hybrid_horizon | goes with the old adapter |

## Load the Vault or the Oracle AMM: wait for the user

| test | covered by, or what stays |
|---|---|
| boring_26_percolator_product_ux_outage_matrix | - |
| boring_28_critical_exploit_kill_suite_and_positive_pnl_principal_exit | - |
| boring_29_same_slot_staleness_kill_and_always_on_oracle_amm_vault | its Core part: story a_price_in_the_same_slot, Resolve.Effect |
| boring_31_oracle_amm_lof_hardening | - |
| boring_33_issue121_pv_symmetric_nav_no_newcomer_loss | - |
| boring_34_btc_eth_multi_market_oracle_amm_vault_and_bounty_invariants | - |
| boring_35_ev_plus_glft_cross_beta_vpin_and_quad_impact | - |
| boring_39_bounty5_dumb_operator_isolation | - |
| boring_40_issue13_and_full_audit_regressions | - |
| boring_42_issue14_oracle_amm_non_reducing_clamp_fail_closed | - |
| boring_43_clean_room_defensive_audit_regressions | its Core part: Trade 10 OthersKeepTheirs |
| boring_47_change2_buffer_absorbs_bad_debt_and_keeps_trading | its Core part: Portfolio 8, 14; story the_buffer_pays |
| boring_54_amm_open_cap_decoupled_and_unbanded_reduce_only | - |
| boring_58_issue30_oracle_amm_rejects_attacker_portfolio_op22 | - |
| companion_vault_fresh_receipt_signer | - |
| boring_63_overnight_audit_pdd_regressions | - |
| boring_64_companion_pdd_regressions | - |
| boring_66_companion_grok_f3_f6_f7_f8_regressions | - |
| boring_69_vault_amm_cooldown_and_reward_counters | - |
| boring_96_vault_dust_pending_permissionless_settle_reopens_amm | - |
| boring_97_vault_top_up_and_requeue_cannot_pin_amm_exit | - |
| boring_104_issue378_armed_snapshot_cannot_shrink_to_dust | - |
| boring_74_vault_amm_52_56_fixes | - |
| test_92_issue113_vault_withdraw_spot_safety | - |
| boring_87_instant_vault_ramp_deposit_blocked | - |
| boring_90_vault_ins_issue98_regressions | its pool part: InsuranceDeposit, InsuranceClose |
| boring_93_token2022_kyc_stable_collateral | Token-2022 is refused by the new programs |

## The story in main() (17 suites, about 4,000 lines)

| suite | becomes |
|---|---|
| 1 InitDex | InitDex.Works; the spot check with SOL at the address (test 44) |
| 2 markets | CreateMarket.Works; create_market_tests |
| 3, 4 cross margin | stories a_hedge_over_two_markets, a_bad_market_stays_alone |
| 5 attacks | Price.Allowed; story one_wrong_account. A token program that does nothing (noop.so): WRITTEN, a_token_program_that_does_nothing |
| 6 wind-down | story a_dead_price_ends_the_market; ClosePfl, CloseMkt |
| 7 composability | Trade Fits, marginFor (least margin), PotPayout |
| 8 random steps | open: a random walk over the new World, checked with World::check after each step, would be worth keeping |
| 9 Vault, adapter, reward through CPI | waits for the user (Vault); Reward keeps its spot checks |
| 10 liquidation | takeover stories |
| 11 eight positions, compute units, bytes | story eight_markets_in_one_portfolio prints both; the takeover with eight on both sides comes with Op 12 |
| 12 list of the boring tests | goes |
| 13 reward with eight markets | Reward spot checks |
| 14 PropAmm, evil_matcher.so | stories of Op 23; Trade 15 OnlyGoodAnswers. evil_matcher.so stays as it is |
| 15 flip, Vault | Trade 2; the Vault part waits for the user |
| 16 red team | Portfolio, Trade; to be compared case by case |
| 17 repeated accounts, random steps over all programs | repeated accounts: d.Distinct in every Allowed. WRITTEN: one_wrong_account puts each account in each other place |

## Also

price_age_tests.rs (3): covered by create_market_tests (the longest silence, one slot more) and by story an_empty_market_ends (one slot before and after).
