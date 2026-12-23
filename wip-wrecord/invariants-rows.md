# Every row of INVARIANTS.md and where it goes at the switch (working text for wfull; remove before landing)

Read on core-landing 21d5ac25. By reading names and sentences, no build, nothing derived here.
State: P = sentence with a theorem, W = written, not (fully) proved, S = lands with the switch (trade, takeover),
page = stays on the program's AUDIT.md (whether its theorem survives the switch is point 1 of switch-conditions).
H = Percolator.Core.Audit.Headline, N = ...Audit.Never, T = trade text, G = AUDIT.md (the guide) section 3.

## 1.1 Adversaries
| Row | New sentence | State |
|---|---|---|
| Any signer or program | N.VaultFallsOnlyForSigners (W), N.RulesNeverChange (P), H.StaysSane (P), Program.OnlyListed | W |
| Market creator / oracle authority | Cranks.Price.Allowed, Price.Effect; H.MarginCoversMoves (P) | P for moves |
| Censoring block leader | H.MarginCoversMoves | P |
| Hostile counterparty / matcher | T.BothSigned, TakerSignedMakerChose, OnlyGoodAnswers; N.OnlyMeTakesOutAndNamesAMatcher; Matchers page | S, W |
| Hostile sibling market | H.LockStaysWithUnits, Portfolio.LocksAreSeparate | W (H), P (sentence 4) |
| Insurance LP | Insurance page (InsuranceDeposit.RightMarket, InsuranceRequest.*, InsuranceClose.*) | page |
| Third party during an outage | Exit.NobodyStuck; WithdrawCollateral.OnlyIf (owner signs) | P per Exit's page, check wfull |
| Other program's step | N.DexesAreApart (W); "what a transaction may commit" is lean-svm's model, G | W |

## 1.2 TCB, 1.3 assumptions, 1.4 certification, 1.5
| Row | New place | State |
|---|---|---|
| Lean kernel, three axioms | G | said |
| lean-svm pin | README (pin), G | said |
| --certify, sizes and digests table | README "Certification & TCB Boundary"; TypedCertifiedIndex | said; the table itself is dropped, the Lean index is the source |
| TypedWorld assumptions | G: OnlyItSigns, vault below 2^64-1, Agave limits | said |
| Named hypotheses (RefinesStep, CoreRely, CPI contracts, ...) | end with the old proof stack; certifier premises in README | ended with the old proofs (user: protected files go once derived) |
| Abstract models | ended with the old proofs; histories are now `Reached` | same |
| SPL quote mint, allowFreeze | InitDex page WARNING, InitDex.Money | said |
| Upgrade authority | G "nobody can upgrade" | said |
| 1.3 transactions reach a block | G | said |
| 1.5 records survive the transaction | Deposit.funded, InitPortfolio.funded; AccountSpec for the others | Core said; see list item 6 |

## 2. Catalog
| Row | New sentence | State |
|---|---|---|
| 1, 1c five-bucket custody | H.StaysSane (VaultCovers), N.RecordsFollowTheVault | P |
| 2, 2c no unauthorized outflow | N.VaultFallsOnlyForSigners | W |
| 2s outflows need their signature, liquidation permissionless | Pots.OnlyTheNamedKey, ClaimReward.OnlyIf, WithdrawCollateral.OnlyIf; takeover text | P; takeover S |
| 3 frozen rules and keys | N.RulesNeverChange (P), N.AMarketStaysUntilItHasEnded (W), N.ADexStays, N.NumbersAreNew (P) | P/W |
| 4 owner-scoped custody | N.OnlyMeTakesOutAndNamesAMatcher, H.Untouched | W |
| 5 withdrawal needs the owner | WithdrawCollateral.OnlyIf | P |
| 6 flat-cash exit, also in outage | WithdrawCollateral.WorksWithoutPositions | P |
| 7 oracle authority and clamp | Cranks.Price.Allowed, Price.Effect | P per branch, check |
| 8 censorship survival | H.MarginCoversMoves (the K+1 tightness is not kept) | P |
| 9 five-move firewall | CreateMarket.MarginCoversFiveMoves, H.MarginCoversMoves (a) | P |
| 10 ADL rounding, ADL_MIN | ADL is replaced: Positions.CutTooFar, Portfolio.OthersInTheMarket | old not derived, see list |
| 11 waterfall | Portfolio.MarketMoney, H.BufferPaysOnlyPriceRisk | P (8), W (H) |
| 12 liquidation | Portfolio.ClosesExactlyTheBroke, HealthyKeepsItsLock, ClosedAtAYoungPrice; takeover text | P; takeover S |
| 13 trade | T.BothSigned, TakerSignedMakerChose, OnlyGoodAnswers, MoreNeedsAll, NoHiddenLoss, CreditIsThere | S |
| 14 reduce-only never adds risk | T.MoreNeedsAll, OpenInterest, ReducingAtTheMarkWorks | S |
| 15 sibling lockedMm isolation | H.LockStaysWithUnits, Portfolio.LocksAreSeparate | W/P |
| 16 wind-down exit game | Cranks.WindDown.Works, Exit.NobodyStuck(Ever), Resolve.ClaimCall.Works, Resolve.PoolCoversEveryPay | P per page, check |
| 17 multi-DEX isolation | N.DexesAreApart | W |
| 18 insurance and buffer share value | Core side H.InsuranceFallsOnlyByItsKey (W); per call Insurance page | see list |
| 19 insurance guards | Insurance page (RightMarket, request and cancel sentences) | page |
| 20-23 Vault | with the Vault (percolator-lean#409) | with the Vault |
| 24 six-program global safety | Core: H.StaysSane over every history includes other programs' calls; each program's page | see list |
| 25 Token-2022 collateral | ended by the user's decision; InitDex.Money takes classic SPL only | ended |

## 3. Companion programs
| Row | New place | State |
|---|---|---|
| OracleAdapter, EwmaOracle, hybrid horizon note | Oracles page | page |
| Matcher (PropAmm) | Matchers page; "no caller check" is not on it, see list | page |
| LimitMatcher, OCO note | Matchers page (L3 and note 4) | page |
| OracleAmmMatcher, PercolatorVault, vault NAV note | with the Vault (both left main) | with the Vault |
| InsuranceModule | Insurance page | page |
| RewardModule, conservation note | Reward page | page |
| Re-created market needs a fresh RewardCfg | not on the Reward page, see list | missing |
| GovernanceModule, exit liveness note | Governance page (UnlockCoins.Effect, Works) | page |
| IncentivesModule, issuance note | Incentives page | page |

## 4. Non-guarantees and gaps
| Row | New place | State |
|---|---|---|
| Oracle honesty, ordering, MEV, maker price quality, fee fairness, counterparty, token value | G (line added) | said |
| G1, G2, G4, G5, G10, G11 (old proof stack, models, Token-2022) | ended with the old proofs; G2/G4 vault parts with the Vault; G11 by the Token-2022 decision | ended |
| G3 forward existence on compiled code | the Works sentences (Deposit, Pots, ClaimReward, WithdrawCollateral, Portfolio.OneOfThemWorks, Exit, T.TradingWorks) | P; trade S |
| G6 no concrete CheckedArtifact | README certification | said |
| G7, G8 | discharged, nothing to say | - |
| G9 deployed bytes, upgrade authority | G | said |
| #200 backward facts, write frames (21 opcodes), insurance tx specs | proof facts of deleted code; what users see is in sections 2 sentences above | ended |
| Companion handlers with no spec theorem | each program's page must list its own; Vault and OracleAmm ones with the Vault | page |
| Undischarged HandlerInsDeposit, HandlerKRate | ended with TypedChainComposition | ended |
| Not proved: market PnL solvency, full payout at any snapshot, general unwind without liquidity | H.StaysSane, Resolve.PoolCoversEveryPay cover part; the rest is still not promised | said nowhere else, one line in G if wanted |
| Partial-ADL dust legs | gone with ADL; #56 item 10 in switch-conditions | tracked |
| SIMD-0460 strict data_len read safety (#235) | no Core sentence | see list |
| Tests paragraph | README Quickstart | said |

## Rows without a full new place (to team-lead as possible losses)
1. Row 18: that insurance and buffer SHARE VALUE never falls over a history has no sentence (protected-files no. 4; w272).
2. Row 24: the cross-program promise that a depositor's claim survives Insurance withdraw -> Core has no sentence
   (joined "tokens arrive through the real Core" is MISSING in protected-files no. 3); same for Reward conservation
   under interleaving.
3. Row 10: a cut side keeping its minimum is not derived (w271).
4. Re-created market: a fresh RewardCfg must be named, else fees of the new market cannot be claimed. Not on the
   Reward page (wreward or w272 to add).
5. Old `Matcher` has no caller check: the warning is not on the Matchers page (mine; goes with the propamm page).
6. InsuranceModule's first Deposit receipt misses the lamports check: only issue #392 (open) says it after the switch.
7. SIMD-0460 read safety (#235): no sentence; a proof property about old code. Needs a decision or a lean-svm check.
