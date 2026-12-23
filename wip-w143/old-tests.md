# The old runner tests: what becomes of each

109 tests in boring_tests.rs on core-landing. Nothing is deleted before the push of the switch.

How this list was made: from the description at the top of each test, the names of its checks and the names of the promises.
Compared with the tests since then: the 75 that go and do not load the Vault or the Oracle AMM. Of boring_27, boring_41 and companion_oracle_adapter_hybrid_horizon only the checks and the comments were read, not the setup between them. The 7 that stay as they are were only looked through. The 27 that load the Vault or the Oracle AMM were read when those two programs left main (#409).

Found by that reading: item 10 of #56 was back in the new Core (test 72). Repaired by w185 (`staysActive`, in core-landing). The story a_broke_side_without_the_other demands ACTIVE since a8207303.

Promises are named by their Lean names, from Core/Audit: "Portfolio.X" is in Portfolio.lean, "Withdraw.X" in WithdrawCollateral.lean,
"PayIn.X" and "PotPayout.X" in the files of that name, "Price.X" and "WindDown.X" in Cranks.lean, "ClosePfl.X" and "CloseMkt.X" in
OwnerOps.lean, "Resolve.X" and "ClaimCall.X" in Resolve.lean. "Trade.X" is the text v10 of Ops 11 and 23 (branch core-386-wmain-text); it is not proved on a row yet. "PropAmm.X" and "LimitBook.X" are the texts on branch propamm (wrecord), "Adapter*.X" and "Ewma*.X" those in Oracles/Audit;
"EwmaInit.WhoCan" and "EwmaInit.Limits" are on branch ewma-init (wrepro).

| | tests |
|---|---|
| Go: a promise covers what they check | 39 |
| Something real stays: becomes a story or a spot check | 4 |
| Go when the takeover stories run (Op 15) | 7 |
| Insurance: a few spot checks stay, the rest goes when the new program is in | 10 |
| Reward: the same | 5 |
| EWMA oracle: the owner is wrepro | 3 |
| Limit orders: the owner is wrecord | 2 |
| PropAmm | 2 |
| Stay as they are, in a file of their own | 7 |
| Old oracle adapter: go with it | 3 |
| Vault and Oracle AMM: 15 tests left main with the programs (#409) | 15 |
| Loaded the Vault or the Oracle AMM for a part only: that part is gone, the rest stays until the switch | 12 |

## Go: a promise covers what they check

| test | covered by, or what stays |
|---|---|
| boring_01_deposit_withdraw_roundtrip | PayIn.Works, Withdraw.Works, ClosePfl.Effect; story money_in_and_out |
| boring_02_simple_long_short_pnl | Trade.ExactCost; stories one_market_two_owners, fees_handovers_and_a_flip |
| boring_03_scale_in_and_partial_closes | Trade.PositionsMove, Trade.ExactCost |
| boring_04_position_flip_long_to_short | Trade.OnlyWhatFits, Trade.PositionsMove; story fees_handovers_and_a_flip |
| boring_05_exec_price_bid_ask_spread | Trade.OnlyWhatFits (the band); story a_way_out_inside_the_band |
| boring_06_funding_rate_both_directions | Price.Allowed, Price.Effect; story funding_goes_both_ways |
| boring_07_exit_orders_permutations | Trade.ExactCost, Trade.BothGainsOrNone; Portfolio.GainsPaidOrKept; stories fees_handovers_and_a_flip, a_shortfall_is_shared |
| boring_10_cross_margin_offset_and_profit_reuse | Portfolio.BooksOnlyTheResults; stories a_hedge_over_two_markets, an_unpaid_gain_opens_a_position |
| boring_11_withdraw_margin_checks_and_freshness | Withdraw.OnlyIf; withdraw_tests; story a_price_in_the_same_slot |
| boring_14_market_winddown_exit_and_tombstone | Resolve.*, ClaimCall.*, ClearPosition.*; story a_dead_price_ends_the_market |
| boring_stale_sibling_gain_not_credited_342 | The user accepted the change: a gain that is booked counts for opening at an old price too. Trade.MoreNeedsAll |
| boring_funded_sibling_gain_trade_credit_342 | Trade.MoreNeedsAll; story an_unpaid_gain_opens_a_position |
| boring_16_audited_security_regressions | InitDex.Money (freeze authority), Portfolio.OnlyTheseCalls (refresh has no flag any more), Trade.NoHiddenLoss, Trade.TakerSignedMakerChose. Parts (d) and (g) belong to the insurance pool, part (b) to the PropAmm stories of Op 23 |
| boring_17_ins_fronting_lp_nav_sweep_and_freeze_flag | CreateMarket.Sound, Headline.LentInsuranceComesBack, PotPayout.Works, Resolve.Effect; story insurance_lends_to_a_winner. The pool part: Insurance.FairPrice |
| boring_18_mode4_netting_flip_and_adversarial_edge_cases | Trade.OnlyWhatFits, BothSigned (two different portfolios), PositionsMove; there are no modes any more; story fees_handovers_and_a_flip |
| boring_20_pr8_bankrupt_settlement_blocked_regression | Portfolio.BrokeIsRefused, Trade.NoHiddenLoss; the takeover on the first slot: takeover stories |
| boring_22_issue110_self_made_market_overflow_dos_blocked | CreateMarket.Sound, Price.Allowed (size limit), Portfolio.ClosesExactlyTheBroke, Portfolio.OneOfThemWorks (several broke positions in one call) |
| boring_23_pr9_mode1_qty_bounded_by_leg_cap | Trade.OnlyWhatFits ("only reduce"), Trade.OthersKeepTheirs |
| boring_25_network_outage_reprice_exit_snap_and_zero_ins_drain | WindDown.Allowed counts slots, CreateMarket.MarginCoversFiveMoves; story out_at_the_real_price (exit far from the mark, then the empty market takes any price). Through a limit order: CHANGED, see "Still needed", Op 23; the adapter part goes with the old adapter |
| boring_30_user_pov_adversarial_counterexamples | ClaimCall.PaidOnce, PoolCoversEveryPay, Trade.MoreNeedsAll, Trade.NoHiddenLoss; story a_shortfall_is_shared. Part 4 (linked orders) belongs to LimitBook (wrecord), part 8 to the insurance pool |
| boring_36_issue122_unlatched_deficit_self_handoff_force_haircut_blocked | Portfolio.GainsPaidOrKept, Portfolio.BrokeIsRefused; story a_shortfall_is_shared (nobody is paid before the end) |
| boring_37_issue124_funding_dt_gt_decay_slots_wash_negative_ev | Price.Allowed (cap at ten times eight hours, and what the price move leaves), Price.Effect; story funding_goes_both_ways |
| boring_38_issue126_mode1_spread_im_strip_blocked | Trade.MoreNeedsAll; story a_far_price_moves_no_margin |
| boring_45_s10_winddown_nonexact_adl_terminates | ClearPosition.OthersKeepTheirs, ItWorks; Resolve.Works |
| boring_46_s10_clear_dead_leg_cap_zero_sweep | ClearPosition.OnlyDeadOrWindingDown, ItWorks; story a_side_without_the_other |
| boring_48_change2_buffer_empty_triggers_winddown_and_counters | Portfolio.OthersInTheMarket; story a_bad_market_stays_alone |
| boring_49_change2_buffer_charge_repays_front_and_orphan_sweep | Portfolio.MarketMoney, PotPayout, Resolve.Effect, CloseMkt.Allowed; stories insurance_lends_to_a_winner, an_empty_market_ends |
| boring_50_change4_cross_market_default_blocked_by_keeper_refresh | Portfolio.BooksOnlyTheResults, Portfolio.MarketMoney, Headline.BufferPaysOnlyPriceRisk; story two_losses_and_one_purse. BETTER than before: without a keeper the old Core let the buffer pay $46 here, the new one nothing |
| boring_51_change4_keeper_refresh_window_4_5_vs_6_7_moves | CreateMarket.MarginCoversFiveMoves, Headline.MarginCoversMoves; story five_moves_without_a_keeper |
| boring_52_change3_k_scale_eliminates_reduced_side_bleed | Portfolio.BooksOnlyTheResults (rounding below 0.000001 per position) |
| boring_53_issue20_k200_spread_decoupling | Trade.OnlyWhatFits (the band is im - mm, not the step) |
| boring_55_issue24_resolve_market_zeroes_ins_fronted_with_nonzero_pos_pnl | Resolve.Effect; lending: story insurance_lends_to_a_winner |
| boring_57_issue25_clear_dead_leg_blocks_selective_bankruptcy | ClearPosition.OnlyDeadOrWindingDown: only a settled position is closed, it never writes off. Op 12 settles all markets of the portfolio in one call. A gain that its losers have not paid does not count: the open question of one_side_of_a_hedge_before_the_loser_pays |
| boring_62_post_adl_margin_accuracy_and_bleed_bound | Portfolio.OthersInTheMarket (CutTooFar), Portfolio.BooksOnlyTheResults |
| boring_72_lane_a_core_56_fixes | (A) Withdraw.Allowed (`Settled` compares both margins). (B) repaired in core-landing; story a_broke_side_without_the_other. (C) Trade.AskedOnce, story what_the_matcher_is_told |
| boring_80_two_bankrupt_legs_winddown_exit | Portfolio.ClosesExactlyTheBroke, Portfolio.OneOfThemWorks (several broke positions, also in a market that winds down); story two_broke_positions_in_one_call |
| boring_95_op17_resolved_exit_game_contention | ClaimCall.Works, PaidOnce, KeepsCovered; story a_shortfall_is_shared |
| boring_96_issue192_cap0_dust_clear_at_max_oi | ClearPosition.OnlyDeadOrWindingDown, ItWorks |
| boring_97_issue236_adl_counterparty_dust_full_close | Trade.OthersKeepTheirs, Trade.NothingElseChanges; ClearPosition.ItWorks. CHANGED: a dead position is cleared by Op 13, not inside the trade |

## Tests written after a real bug: what fails if it comes back

"Sentence" means that the proof would not go through. The numbers are those in the old tests.

| bug | what went wrong | what fails now |
|---|---|---|
| mainnet (test 15) | a closed portfolio was used again in the same transaction | story closed_and_used_again_in_one_transaction |
| #235 | an account that is too short crashed the program | stories wrong_length_op_*, accounts_of_a_wrong_length (reward, insurance) (it already found the spike of Op 11 taking a DEX of 81 bytes). The Vault part waits |
| #265 | one side of a healthy hedge was taken over | stories the_losing_side_of_a_hedge and a_gain_holds_it_off_while_its_price_is_young (its second half: a gain at an old price does not hold a takeover off) |
| #336 | others paid for a loss that the owner's gains cover | story one_side_of_a_hedge. If the losers have not paid yet, it still happens: record one_side_of_a_hedge_before_the_loser_pays, the user decides. "Taken over in time": story taken_over_in_time |
| #338 | the healthy side of a hedge was taken over | story the_losing_side_of_a_hedge: the healthy side is refused and the losing side is taken |
| #342 | a gain that the losers have paid in did not count for opening | story an_unpaid_gain_opens_a_position; Trade.MoreNeedsAll. With an old price it counts too: the user accepted that |
| #366 | a bad market took margin of an honest one | story a_bad_market_stays_alone; Portfolio.LocksAreSeparate, Portfolio.HealthyKeepsItsLock |
| #56, item 9 | money was withdrawn against an initial margin that was too low | sentence Withdraw.OnlyIf (`Settled` compares both margins); no story |
| #56, item 10 | closing a dead position ended a healthy market | repaired in core-landing (`staysActive`); story a_broke_side_without_the_other demands ACTIVE |
| #56, item 8 | the matcher was not told that a price is old | sentence Trade.AskedOnce; story what_the_matcher_is_told |
| #192 | a position worth nothing could not be closed in a full market | sentence ClearPosition.ItWorks; story a_side_without_the_other (not at the size limit) |
| #236, #237 | dust of the other trader blocked a full close | sentence Trade.ReducingAtTheMarkWorks; story dust_keeps_its_margin |
| #107 | the fee of a partial takeover left the rest unhealthy | stories a_part_and_then_the_rest (the lock is full) and the_fee_of_a_piece |
| 566fe379 (new Core only) | a cleared position that waits for its gain stopped its owner from trading (11, 23, 15) | stories a_cleared_position_that_waits_for_its_gain, random_steps |
| PR 8 | a broke trader left through a trade or a refresh | sentences Portfolio.BrokeIsRefused, Trade.NoHiddenLoss; story a_bad_market_stays_alone (the refresh) |
| PR 9, #100 | a trade closed more than the trader had | sentence Trade.OnlyWhatFits |
| #110, #109 | two broke positions, or numbers too large, blocked the closing | sentence Portfolio.OneOfThemWorks; story two_broke_positions_in_one_call |
| #113 | many small broke positions drained the insurance | sentence Headline.InsuranceFallsOnlyByItsKey; story five_moves_without_a_keeper (the margin) |
| #122 | a winner was paid before the shortfall was shared | sentence Portfolio.GainsPaidOrKept; story a_shortfall_is_shared |
| #124 | a late price took funding for too many slots | sentence Price.Works; story funding_goes_both_ways |
| #126 | a far price took margin out | sentence Trade.MoreNeedsAll; story a_far_price_moves_no_margin |
| #20 | the band for prices depended on the price step | sentence Trade.OnlyWhatFits; story a_way_out_inside_the_band |
| #24 | a resolved market still counted lent insurance | sentence Resolve.ResolveCall.Effect; no story |
| #25.2 | a loss was written off while a gain elsewhere was not booked | sentence ClearPosition.ClosesOnePosition (Op 13 never writes off); for Op 12 see #336 |
| #56, items 8b, 14b, 18 | a context or book could be set up without its signature; a trailing order followed an old price; its step was rounded to 0 | sentences PropAmm.InitExactlyWhenAllowed, LimitBook.OnlyIf, LimitBook.Effects |
| #56, items 4, 5b, 6, 7, 12, 14a; #53 | the reward accepted accounts that block it later; rounding in the adapter | sentences InitReward.MintsAreUsable, InitReward.VaultsAreEmpty, SettleEpoch.Works, AdapterCrank.Steps |
| #35, #252 | a late depositor got a share of insurance that was lent | sentences Deposit.RightMarket, Deposit.OnlyRoundingIsLost |
| #36 | the pool did not bind the waiting time; a receipt was taken without its signature | sentences InitPoolCreatesBoundPool, Deposit.ReceiptIsTheOwners |
| #54 | a new market at an old address was taken for the old one | sentences CreateMarket.NumbersNeverRepeat, Deposit.RightMarket |
| #117 | insurance could not be withdrawn while positions were open | sentences WithdrawLive, PotPayout.Works |
| #238 | a very rich pool could not pay any more | sentences WithdrawLive, Request.OwnerCanRequest |
| #266 | bytes after the data switched the least payout off | sentence WithdrawCashOnlyAndBounds |
| #58 | an epoch could never start | sentences InitReward.NumbersInRange, StartEpoch.Works |
| #98, #223 | the last small amount of a market was stuck | sentences StartEpoch.Works, ClaimQuote.OwesLess |
| #50 | a settlement took a price from before the expiry | sentence EwmaSettle.Settled |
| #25.1 | the adapter sent funding to a market without it, and the Core refused the price | sentence AdapterCrank.Steps |
| mainnet, second half (test 15) | the same with a market, and with old bytes in the account | stories a_closed_market_is_not_used_again, a_new_record_starts_clean |

## Still needed

Everything that waits, by what it waits for. An old test goes only when all its lines here are done.

### Takeover (Op 15)

Nothing to write. The old tests named here go when Op 15 is a row of core-landing and the stories pass there.

Written, in core_takeover_tests.rs; they pass on a trial Core with the Op 15 of wrepro (123b6651), not certified:

| story | old tests and bugs |
|---|---|
| a_part_and_then_the_rest. CHANGED: after everybody left, 7 millionths of a dollar (rounded losses) stay in the market until it ends; then its creator gets them and the vault is empty | boring_08, #107 |
| the_whole_position | boring_09, 26 |
| the_fee_of_a_piece | boring_21, #107 |
| after_five_moves_without_a_keeper | boring_24, 20 |
| a_gain_holds_it_off_while_its_price_is_young, the_losing_side_of_a_hedge | boring_101, 103, 29 (1B), #265, #338 |
| taken_over_in_time | boring_102, #336 |
| after_a_loss_in_another_market | suite 16 (A) of main() |
| a_broke_position_is_not_taken | boring_28 (1), 47 (1) |
| fifteen_markets_in_a_takeover | suite 11 of main() |
| core_walk_tests.rs, random_steps (54 takeovers) | suites 8 and 17 of main() |
| core_takeover_more_tests.rs (wrecord), six more cases | - |
| who_may_take_over | accounts, signatures and lengths |
| all of them | suite 10 of main() |

### Trade with a matcher (Op 23)

Nothing to write. The old tests named here go when Op 23 is a row of core-landing and the stories pass there.

CHANGED, accepted by the user, on percolator-lean#409: in boring_25 a resting order took a trader out 17% from the mark. Core tells the matcher
the band `im - mm` for every trade now, also for one that only closes, and the limit book refuses a price outside. So
far, both have to sign (Op 11, story out_at_the_real_price); inside the band the order works (story
out_through_a_resting_order).

Written, in core_matcher_tests.rs; they pass on a trial Core with Op 23 of 8bae60f0 and the PropAmm and limit book of propamm,
none certified: a_prop_amm_fills_at_its_price (boring_12, 16 b), what_the_matcher_is_told (boring_28 (2), 47 (3b),
54 (1), 72 (C), #56 item 8), the_taker_and_the_maker_are_asked, eight_markets_with_one_signature,
fifteen_markets_with_a_matcher, accounts_of_a_wrong_length_with_a_matcher, wrong_answers_are_refused (suite 14 of
main(), with Percolator/TestMatcher.lean), pay_in_buy_sell_and_take_out_at_once (boring_19), out_through_a_resting_order
(boring_25).

### Other programs

| part | old tests | waits for |
|---|---|---|
| pay into the pool, request, wait, take out, paid by the pool's address, for both kinds of pool | boring_13, 32, 68 | the insurance program on the new records (w272) |
| the parts about the insurance pool and the reward program | boring_16 (d, g), 17, 30 (part 8), 44 | those programs on the new Core |
| a sentence that an allowed InitPool succeeds (only "creates" and "refuses" exist) | boring_60 | w272 |
| linked orders | boring_30 (part 4), 44 | the new limit book (wrecord) |
| the premium of one trade moves the funding only for the slots it is remembered | boring_37 | the new oracle adapter |
| a terminal market from its first price to the paid winner, through the real EWMA oracle | boring_41 | wrepro, after the takeover |

### Proofs

All sentences of Trade, named for boring_02 to 07, 10, 16, 18, 20, 23, 30, 38, 53 and others: they wait for the proofs of
text v10 on the real row.

The three tests in insurance_runtime_tests.rs run on the old Core, because the insurance program still reads the old records. They move to the new Core together with insurance_deposit_tests.rs.

## Something real stays: becomes a story or a spot check

| test | covered by, or what stays |
|---|---|
| boring_12_matcher_amm_single_signer_fills | WRITTEN: Op 23 with the real PropAmm, story a_prop_amm_fills_at_its_price (both directions, only the taker signs, the maker withdraws the gain) |
| boring_15_security_revival_and_dirty_init_regressions | WRITTEN: closed_and_used_again_in_one_transaction, a_closed_market_is_not_used_again, a_new_record_starts_clean (old bytes do not matter: NewPfl.Effect), wrong_length_op_* (one byte too many). A receipt in one transaction: WRITTEN, a_closed_receipt_is_not_used_again. Dirty receipts: Deposit.ReceiptIsTheOwners. More shares than the pool has: WithdrawRejectsInvalidCall |
| boring_44_pdd_s4_s5_s6_s8_s9_issue16_regressions | WRITTEN: sol_waits_at_the_address_of_the_vault. Wind-down after a shortfall: Portfolio.OthersInTheMarket; funding: Price.Works; SOL at the address of a pool: WRITTEN, sol_waits_at_the_address_of_the_pool; reward address: InitReward.MarketPaysThisReward; linked orders: LimitBook.LinksAreMutual, Place.Allowed |
| boring_99_issue235_short_account_guards | WRITTEN: one test for each Core operation (wrong_length_op_*), the reward (core_reward_tests.rs) and the insurance (insurance_runtime_tests.rs); the Vault part waits |

## Go when the takeover stories run (Op 15)

Read line by line. The takeover has no row and no approved text on main yet, so no promise is named for that part; the
stories are written (see "Still needed"). The other parts are covered.

| test | what the takeover stories must show | covered already |
|---|---|---|
| boring_08_partial_and_full_liquidation | half is taken, the lock is full again, a second call is refused; after another fall the rest goes; the short gets its whole gain and the vault is empty at the end | who can pay is not closed by mode 0: Portfolio.ClosesExactlyTheBroke |
| boring_09_liquidation_takeover_vault_style | a whole position changes hands: contracts and units of the market stay, the taker gets the fee and wins when the price comes back | - |
| boring_21_issue107_partial_liq_post_fee_solvency | the fee of a part never takes more of the lock than the part's share. CHANGED: a small piece is allowed now, where the old Core refused it | the fee may not be above the maintenance margin: CreateMarket.Sound. Insurance does not pay: Headline.InsuranceFallsOnlyByItsKey |
| boring_24_issue113_windowed_ins_draw_and_5slot_censorship | after the moves without a keeper the position can be taken over, and no pot pays | half a step in the next slot: Price.Allowed (budget). The moves: CreateMarket.MarginCoversFiveMoves, story five_moves_without_a_keeper. Ten small broke pairs: Headline.InsuranceFallsOnlyByItsKey |
| boring_101_issue265_cross_portfolio_liquidation_health | refused with 116 if the whole portfolio covers its margins; a gain at an old price does not hold it off; allowed if the whole does not cover them (tests 4, 5 of tests-at-the-switch.md) | - |
| boring_102_issue336_near_bankrupt_leg_is_taken_over_in_time | taken in time: the buffer pays nothing and the lock of the other position stays. CHANGED: the limit is three fifths of the margin, it was half | nobody came in time, the buffer pays only what is missing: Portfolio.MarketMoney, Portfolio.HealthyKeepsItsLock |
| boring_103_issue338_rejects_healthy_hedge_takeover | the healthy side is refused with 116, the losing side is taken | - |

## Insurance: a few spot checks stay, the rest goes when the new program is in

| test | covered by, or what stays |
|---|---|
| boring_13_insurance_lp_deposit_yield_withdraw | Deposit.FairPrice, Deposit.WaitingTimeRestarts, CloseReceipt.OnlyAndAlwaysIfAllowed, WithdrawCashOnlyAndBounds; PotPayout.OnlyThisPotPays. The whole chain stays: see "Still needed" |
| boring_32_issue117_active_oi_insurance_withdraw_liveness | WithdrawLive, PotPayout.Works (neither asks about positions); too early: WithdrawRejectsInvalidCall |
| boring_59_issue35_late_depositor_guard | Deposit.RightMarket, Deposit.Refused, Deposit.OnlyRoundingIsLost; only a share of the cash: WithdrawCashOnlyAndBounds |
| boring_60_issue36_init_pool_cooldown_bound | InitPoolCreatesBoundPool, InitPoolRejectsBadSetup |
| boring_61_issue36_fresh_receipt_requires_signer | Deposit.ReceiptIsTheOwners |
| boring_68_ins_min_shares_and_withdraw_timer | Deposit.FairPrice, Deposit.WaitingTimeRestarts, Request.OneRequestAtATime, Request.RequestIsQueued, Cancel.*, DelayedExitLive, WithdrawCashOnlyAndBounds |
| boring_75_issue54_f3_reincarnated_market_blocked | CreateMarket.NumbersNeverRepeat, Deposit.RightMarket, Request.OnlyTheOwner, Forfeit.OnlyWorthless, Forfeit.OwnerCanForfeit, WithdrawCashOnlyAndBounds |
| boring_94_ins_withdraw_min_payout | WithdrawCashOnlyAndBounds, WithdrawRejectsInvalidCall |
| boring_98_issue238_saturated_ins_nav_overflow | Request.RequestIsQueued, Request.OwnerCanRequest, Deposit.RightMarket, WithdrawLive |
| boring_100_issue266_ins_withdraw_padded_min_payout | WithdrawCashOnlyAndBounds (the least payout counts also with bytes after it), WithdrawRejectsInvalidCall |

## Reward: the same

| test | covered by, or what stays |
|---|---|
| boring_67_grok_round6_ewma_token2022_regressions | Token-2022 is refused: InitReward.MintsAreUsable; old publications: EwmaSettle.SettleWorks and Settled (`fresh`, `marketActive`), EwmaLatch.SettlePriceIsFinal |
| boring_71_lane_b_pdd_53_56 | InitReward.MintsAreUsable, InitReward.VaultsAreEmpty, StartEpoch.OnlyIf, SettleEpoch.Works, SettleEpoch.SettlesTheEpoch; empty market with a dead feed: EwmaCrank.FeedDownNeverRepeatsThePrice; rounding of the adapter: AdapterCrank.Steps, AdapterRecord.* |
| boring_70_reward_excess_rollover_and_ewma_age_cap | StartEpoch.PotIsConserved, StartEpoch.OpensTheNextEpoch; EwmaInit.Ages |
| boring_91_reward_issue98_regressions | StartEpoch.OnlyIf, Works, ClaimsWhatAccrued, OpensTheNextEpoch (`dust`, `over`, `live`); ClaimQuote.OwesLess, ClaimQuote.ClosesTheReceipt |
| boring_77_issue58_start_epoch_min_batch_above_max_pot | InitReward.NumbersInRange, StartEpoch.Works, StartEpoch.PotIsConserved |

## EWMA oracle: the owner is wrepro

| test | covered by, or what stays |
|---|---|
| boring_41_ewma_oracle_after_hours_and_terminal_resolution | EwmaInit.WhoCan (its iff holds Band and FeeBudget; that a signed stranger is refused as authority follows from it too, the authority is the canonical address); EwmaOracle.EwmaUnknownOpRejects; EwmaCrank.UsableQuoteStepsToFeed, FeedDownDriftsWithPremium, SettlingStepsToSettledPrice; EwmaCrankProgram.CrankProgram (only a live or a settling oracle is cranked); EwmaSettle.Allowed, EwmaLatch.SettlePriceIsFinal. The chain to the paid winner: see "Still needed" |
| boring_89_ewma_oracle_after_hours_band | EwmaInit.WhoCan (Band); at the edge the crank is refused: EwmaCrank.FeedDownNeverRepeatsThePrice; the price in the band: FeedDownDriftsWithPremium; the feed is back: UsableQuoteStepsToFeed |
| boring_76_after_hours_premium_and_empty_quote_guard | EwmaCrank.FeedDownNeverRepeatsThePrice, FeedDownDriftsWithPremium, UsableQuoteStepsToFeed; the premium fades: Price.Effect; a trade moves it, a closing trade does not: Trade.PremiumMoves |

## Limit orders: the owner is wrecord

| test | covered by, or what stays |
|---|---|
| boring_19_flash_arb_crossing_limit_order_matchers | LimitBook.OnlyIf, Effects, Works, QuoteWorks (kinds, flags, expiry, slices, links are in LimitBookTerms), MarketOrderPrice, LinksAreMutual, NeverBeyondSize. Paying in, two fills and taking out in one transaction: story pay_in_buy_sell_and_take_out_at_once |
| boring_88_stop_limit_latch_after_partial_fill | LimitBook.Effects and QuoteWorks (`Triggered`, `filled`: the first fill marks the order), Place.Effect (a forged mark is dropped), NeverGrows |

## PropAmm

| test | covered by, or what stays |
|---|---|
| companion_matcher_notional_weighted_discount | PropAmm.QuoteEffect gives the exact price (`Quote.half`). The text on main says only "within the band": the test stays until branch propamm is in |
| boring_73_matcher_limit_56_fixes | PropAmm.InitExactlyWhenAllowed (the context signs), PropAmm.QuoteExactlyWhenAllowed (`oldPrice`); LimitBook.OnlyIf (Init signs, Crank needs a fresh price), LimitBookTerms.Triggered (the step is rounded up) |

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
| boring_27_builtin_percolator_funding_and_wash_attack_immunity | CreateMarket.Sound, Price.Allowed (the limit of the funding), AdapterCrank.Steps, AdapterCrank.Age, OracleAdapter.AdapterUnknownOpRejects |
| boring_56_issue25_oracle_adapter_funding_gate_and_clamp | AdapterCrank.Steps (`funding`: nothing without a funding setting, otherwise the least of three limits) |
| companion_oracle_adapter_hybrid_horizon | AdapterInit.OnlyIf (`pinned`), AdapterCrank.NotBeforeFirstPublication, AdapterCrank.PriceSource (`Base`: the horizon), AdapterRecord.MovesOnce, OlderChangesNothing; WindDown.Allowed |

## Left main with the Vault and the Oracle AMM (#409)

Only about those two programs; the tests are on the branch vault-oracleamm-archive: boring_31, 33, 34, 35, 42, 54, 58, 69, 74, 87, 96, 97, 104,
companion_vault_fresh_receipt_signer, test_92. Two of them touched something else: 34 (7d) a pool exit with open positions, still in boring_32;
54 (1) that Core tells the matcher `im - mm` as the open cap: Trade.AskedOnce, story what_the_matcher_is_told.

## Used the Vault or the Oracle AMM for a part: the rest is on main until the switch

| test | what is left in it | covered by, or what waits |
|---|---|---|
| boring_26 | five cells: a hedge through an outage, a broken side, a price that stays away | stories five_moves_without_a_keeper, a_dead_price_ends_the_market, the_buffer_pays |
| boring_28 | (1) no takeover of a broke position, an empty buffer ends the market without the insurance; (2) a matcher quotes on after a price step; (4) one broke side of a hedge; (5) reward after a closed market; (6) principal out before the end | (1) Portfolio.MarketMoney, OthersInTheMarket, story a_shortfall_is_shared, the refused takeover WAITS for the takeover stories; (2) story what_the_matcher_is_told; (4) Portfolio.ClosesExactlyTheBroke, stories one_side_of_a_hedge and one_side_of_a_hedge_before_the_loser_pays; (5) read: StartEpoch.OnlyIf (`live`, `pot`: an empty pot is refused) and Works; (6) WithdrawCollateral.Works, Resolve.Effect |
| boring_29 | (1A) withdraw, (1B) take over one side of a hedge, (1C) a look before the price, all in the slot of a new price | (1A) WithdrawCollateral.OnlyIf (settled in every market), story a_price_in_the_same_slot; (1B) WAITS for the takeover stories; (1C) that call is gone: Portfolio.OnlyTheseCalls |
| boring_39 | removed ops, a new adapter and a new reward need their account's signature, hostile Token-2022 mints | read: AdapterUnknownOpRejects, Program.OnlyListed; AdapterInit.OnlyIf (`signed`); InitReward.SetUpOnce, MintsAreUsable and VaultsAreEmpty (no Token-2022 at all, so the harmless one of the test is refused too) |
| boring_40 | the step of the adapter's average is bounded; a new bid receipt must sign, a used one not | read: AdapterCrank.AverageRule (`capped`), SubmitBid.OnlyIf and Works (`OwnReceipt`) |
| boring_43 | (1) a position worth no contract keeps its margin; (2) trades do not dilute a cut side; (2b) nobody pays into a resolved market; (3) the reward's RATE at most doubles, and one atom does not hold it up; (4) a limit book of somebody else | read: (1) `marginNeeded` (at least `minMm` while there are units), WRITTEN: story dust_keeps_its_margin. New: such a rest is allowed, and anybody can clear it (ClearPosition); the old Core refused the trade; (2) Trade.OthersKeepTheirs; (2b) Deposit.GoalGetsIt (`Genuine`); (3) SettleEpoch.SetsTheNextRate; (4) LimitBook.OnlyIf (`FromPercolator`) |
| boring_47 | (1) no takeover of a broke position; (2) the buffer pays and the market goes on; (3a, 3b) opening on a cut side, also with a matcher; (4) insurance is lent in a cut market | (1) WAITS for the takeover stories; (2, 3a) story the_buffer_pays: Dan buys from Bob, whose side is cut; (3b) story what_the_matcher_is_told; (4) Portfolio.MarketMoney (says nothing of a cut), story insurance_lends_to_a_winner (uncut) |
| boring_63 | the pool's cooldown to the slot, a zero feed id | read: Deposit.WaitingTimeRestarts, WithdrawCashOnlyAndBounds, WithdrawRejectsInvalidCall and WithdrawLive (`depositSlot + cooldown ≤ slot`, both ways); AdapterInit.OnlyIf (`pinned`) |
| boring_64 | a dead feed does not renew the oracle's age | EwmaCrank.FeedDownNeverRepeatsThePrice |
| boring_66 | trailing orders need an active market, the feed's age is capped, a large pot is capped | read: LimitBook.OnlyIf (`Crank.Allowed`), AdapterInit.OnlyIf (`age`, 9000), StartEpoch.PotIsConserved and OpensTheNextEpoch (`pot`, `virtBids`; the rest rolls over) |
| boring_90 | the pool's rent, short data of a deposit, a market that was closed and made again at the same address | read: InitPoolCreatesBoundPool and InitPoolRejectsBadSetup (rent), Deposit.NothingLeftOut (17 bytes), Deposit.RightMarket, Request.RequestIsQueued (worth more than 0), WithdrawLive with payout 0 and WithdrawCashOnlyAndBounds (then no other account changes), Forfeit.OwnerCanForfeit, CloseReceipt. The number: CreateMarket.NumbersNeverRepeat |
| boring_93 | a whole life with a KYC Token-2022 coin | goes at the switch: the new programs take classic SPL only |

"Read" means: the test was read in full against the sentence, on 2026-12-23. Error numbers are not compared: they may change.

Core checks that ran only with the Vault or the Oracle AMM, and what checks them on main until the switch:

- 26, cell with a takeover: boring_08, 09 and 24 take positions over with a signed portfolio.
- 47 (3c, 3d), the vault as the one who takes over or trades beside the buffer: boring_47 to 49 without it, takeover in 08, 09.
- 54 (1), Core gives the matcher `im - mm` as the open cap: boring_53 checks the cap in Core. What the matcher is told: story what_the_matcher_is_told.

## The story in main() (17 suites, about 4,000 lines)

| suite | becomes |
|---|---|
| 1 InitDex | InitDex.Works; the spot check with SOL at the address (test 44) |
| 2 markets | CreateMarket.Works; create_market_tests |
| 3, 4 cross margin | stories a_hedge_over_two_markets, a_bad_market_stays_alone |
| 5 attacks | Price.Allowed; story one_wrong_account. A token program that does nothing (noop.so): WRITTEN, a_token_program_that_does_nothing |
| 6 wind-down | story a_dead_price_ends_the_market; ClosePfl, CloseMkt |
| 7 composability | Trade.OnlyWhatFits, marginFor (least margin), PotPayout |
| 8 and 17 random steps | WRITTEN: core_walk_tests.rs, random_steps, with World::check after each step. The old walk never had one liquidation (liqs=0). The new one asks for a least number of every kind of step: trades, takeovers, broke positions, dust, ends of markets, records that wait for a gain. It finds the bug of 566fe379 by itself |
| 9 adapter, reward through CPI | Reward keeps its spot checks |
| 10 liquidation | takeover stories |
| 11 eight positions, compute units, bytes | story eight_markets_in_one_portfolio prints both; the takeover with eight on both sides: story fifteen_markets_in_a_takeover |
| 12 list of the boring tests | goes |
| 13 reward with eight markets | Reward spot checks |
| 14 PropAmm, evil_matcher.so | core_matcher_tests.rs; Trade.OnlyGoodAnswers. evil_matcher.so and TypedCertifiedEvilMatcher.lean leave at the switch; story wrong_answers_are_refused with test_matcher.so |
| 15 flip | Trade.PositionsMove |
| 16 red team | Compared line by line. (A) a loss in one market leaves the lock of another alone: Portfolio.LocksAreSeparate, story a_bad_market_stays_alone; the takeover of the other position afterwards: story after_a_loss_in_another_market. (B) PropAmm refuses a market that is not in its list: PropAmm.QuoteExactlyWhenAllowed. (C) the vault: gone (#409). (D) who takes a position over in a trade pays the fee, and the insurance gets none of it: story fees_handovers_and_a_flip. (E) a hedge through a fall, and its free margin opens a third market: story a_hedge_over_two_markets |
| 17 repeated accounts, random steps over all programs | the fuzzer trades with a maker behind PropAmm since #409. Repeated accounts: d.Distinct in every Allowed. WRITTEN: one_wrong_account puts each account in each other place |

## Also

price_age_tests.rs (3): covered by create_market_tests (the longest silence, one slot more) and by story an_empty_market_ends (one slot before and after).
