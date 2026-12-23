/- Each bundle exposes the original statements. Handler guarantees are conditional on success. -/
import Percolator.Verify.PromiseCoreWaveHandlersSimple
import Percolator.Verify.TypedRewardModuleSpecs
import Percolator.Verify.TypedCompanionFixes
import Percolator.Verify.TypedOracleAdapterSpecs
import Percolator.Verify.TypedEwmaAndOcoSpecs
import Percolator.Verify.TypedMatcherSpecs
import Percolator.Verify.TypedOracleAmmSpecs
import Percolator.Verify.AbstractCompanionSuite
import Percolator.Verify.PromiseLimitBook
import Percolator.Verify.AbstractGovernanceSpecs
import Percolator.Verify.PromiseCompanionFootprints

namespace Percolator.Verify.PromiseRewardAndOracles

open Percolator Percolator.Verify.TypedRewardModuleSpecs Percolator.Verify.TypedCompanionFixes
open Percolator.Verify.TypedOracleAdapterSpecs Percolator.Verify.TypedEwmaAndOcoSpecs
open Percolator.Verify.TypedMatcherSpecs Percolator.Verify.TypedOracleAmmSpecs
open Percolator.Verify.AbstractCompanionSuite Percolator.Verify.PromiseLimitBook
open Percolator.Verify.PromiseCoreWaveHandlersSimple (core_dispatch_funding_cap)

/-! ## 1. RewardModule -/

/-- Bid caps, claim authorization, mint filtering and payout arithmetic.
    Bid and claim checks follow the parsed account list. Payout identities describe formulas
    before settlement. The extension filter permits a plain transfer-fee configuration. -/
story_theorem reward_module_user_promises := rewardModule_init_pins_authorities ∧
  rewardModule_virtBids_rejects_overcap ∧ rewardModule_deposit_claim_conserved ∧
  rewardModule_token2022_rejects_unsafe_extensions ∧ rewardModule_startEpoch_excess_rollover_conserved ∧
  rewardModule_maxEpochPot_at_maxRate ∧ rewardModule_startEpoch_never_belowMinBatch_at_maxRate ∧
  rewardModule_epoch_layout_valid

/-! ## 2. OracleAdapter and EwmaOracle -/

/-- Core checks the pinned oracle and the mark clamp. On a serialized dispatch, the
    mark distance and funding share one budget. The separate rate cap uses the old market configuration.
    Adapter claims cover feed selection, age and the after-hours horizon. -/
story_theorem oracle_adapter_clamp_promises := core_op4_oracle_auth_and_clamp ∧
  oracleAdapter_crank_respects_pin_and_auth ∧ oracleAdapter_init_pins_feed_and_market ∧
  oracleAdapter_init_pythV2_rejects_zero_feedId ∧ oracleAdapter_init_maxFeedAge_capped ∧
  oracleAdapter_maxOracleStaleness_rejects_extremes ∧ oracleAdapter_hybrid_ah_horizon_bounded ∧
  oracleAdapter_carry_preserves_base_clock ∧ core_dispatch_funding_cap

/-- EWMA price clamp, settlement guards and after-hours band.
    Init checks pre-state pins. A settle price is final over every history. -/
story_theorem ewma_oracle_clamp_promises := ewmaOracle_crank_price_clamp_and_horizon ∧
  ewmaOracle_init_pins_authorities ∧ ewmaOracle_terminal_monotonic ∧
  ewmaOracle_triggerSettle_requires_active_and_fresh_pyth ∧ clampAfterHoursBandU64_within_band ∧
  clampAfterHoursBandU64_step_le ∧ clampAfterHoursBandU64_edge_stalls

/-- **Oracle clamp and authority, both programs.** -/
story_theorem oracle_clamp_and_ewma_promises := oracle_adapter_clamp_promises ∧ ewma_oracle_clamp_promises

/-! ## 3. Matcher, LimitMatcher and OracleAmmMatcher -/

/-- The pinned authority controls configuration. Quotes obey size and price limits.
    The discount lemmas give the exact floor and half-spread bound. -/
story_theorem matcher_user_promises := matcher_init_pins_authorities ∧ matcher_config_requires_authority ∧
  matcher_match_return_header_and_bounds ∧ matcher_notional_weighted_discount_bound ∧ matcher_one_atom_opposite ∧
  matcher_searchDiscount_exact

/-- Owner checks, trigger direction, trailing cranks and linked fills, restated from the sentences of the Limit
    book (`Percolator.Verify.PromiseLimitBook`). -/
story_theorem limit_matcher_user_promises := limitMatcher_place_requires_owner_signer ∧
  limitMatcher_match_checks_lpPfl_and_caller ∧ limitMatcher_trigger_price_sound ∧
  limitMatcher_stop_trigger_direction ∧ limitMatcher_trailing_trigger_direction ∧
  tryFillOrderSlot_untriggered_stop_requires_trigger ∧ limitMatcher_oco_cancel_clears_slot ∧
  limitMatcher_oco_fill_cancels_sibling ∧ limitMatcher_cancelAll_requires_owner_signer ∧
  limitMatcher_crankTrailing_requires_active ∧ limitMatcher_oco_fill_decrement

/-- AMM initialization, feed, quote and risk bounds. This program has no configuration opcode.
    Init uses parsed accounts and instruction values. Copies refer to intermediate states.
    The quote header needs a valid context span. Feed states are existential and the lookup
    lemma alone does not identify the slot used by the quote. -/
story_theorem oracle_amm_user_promises := oracleAmm_init_pins_lpPfl_and_authorities ∧
  ammMarketSlot ∧ oracleAmm_match_bounds_and_return_header ∧ ammImEntryCap ∧
  quotedFill_le_maxQty ∧ parseOracleFeed_pins_feed ∧ oracleAmm_nonReducing_clamp_exact ∧
  oracleAmm_reducing_clamp_exact_from

/-- **Matcher suite.** The three matchers together. Only `Matcher` has a reconfiguration promise
    (`matcher_config_requires_authority`). `OracleAmmMatcher` has no config opcode, see above. -/
story_theorem matcher_suite_user_promises := matcher_user_promises ∧ limit_matcher_user_promises ∧
  oracle_amm_user_promises

/-! ## 4. Non-vacuous witness -/

/-- Concrete values of the pure kernels the promises bound.
    - Reward epoch with pool 100, real bids 10 and 20, virtual bids 10: the bidders receive 25 and 50, the epoch
      pays 75 and rolls over 25, so nothing is lost and nothing is over-paid.
    - Settle step from mark 1000 toward 2000 with `maxAllowed = 50` moves exactly 50, and toward 1020 stops at
      1020. On an empty market it jumps to the target.
    - After-hours band of 5% around a last live price of 1_000_000: a candidate of 1_200_000 is cut to the band
      edge 1_050_000.
    - Matcher discount with half-spread parameter 100: 3 of 10 matched earns 15, the full side earns 50. -/
theorem companion_kernels_witness :
    RewardModule.batchPayoutNat 100 10 30 10 = 25 ∧ RewardModule.batchPayoutNat 100 20 30 10 = 50 ∧
    RewardModule.epochQuotePaidNat 100 30 10 = 75 ∧ RewardModule.epochRolloverNat 100 30 10 = 25 ∧
    EwmaOracle.computeSettleStepU64 1000 2000 50 false = 1050 ∧
    EwmaOracle.computeSettleStepU64 1000 1020 50 false = 1020 ∧
    EwmaOracle.computeSettleStepU64 1000 2000 50 true = 2000 ∧
    EwmaOracle.clampToBand 1_000_000 1_200_000 1_000_000 50_000 true = 1_050_000 ∧
    Matcher.notionalDiscountNat 100 3 10 = 15 ∧ Matcher.notionalDiscountNat 100 10 10 = 50 := by
  decide

#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.PromiseRewardAndOracles."

end Percolator.Verify.PromiseRewardAndOracles
