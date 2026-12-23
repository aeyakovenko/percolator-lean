# Every row of INVARIANTS.md and where it goes at the switch (working text for wfull; remove before landing)

Read on core-landing 21d5ac25. By reading names and sentences, no build, nothing derived here.
State: P = sentence with a theorem, W = written, not (fully) proved, S = lands with the switch (trade, takeover),
page = stays on the program's AUDIT.md (whether its theorem survives the switch is point 1 of switch-conditions).
P/W are a first reading only: where custody-exit-promises.md, protected-files.md or switch-conditions point 7 (no
theorem, or a premise open) say otherwise, they win.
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
| Lean kernel, three axioms | G; which command checks it: see list | said, check see list |
| lean-svm pin | README (pin), G | README section is rewritten with (b) |
| --certify, sizes and digests table | README "Certification & TCB Boundary"; TypedCertifiedIndex | placed when (b) is written (section still links PROOFS 5.1 and names 12 targets with Vault and OracleAmm) |
| TypedWorld assumptions | G: OnlyItSigns, vault below 2^64-1, Agave limits | said |
| Named hypotheses (RefinesStep, CoreRely, CPI contracts, ...) | end with the old proof stack; certifier premises in README | ended with the old proofs (user: protected files go once derived) |
| Abstract models | ended with the old proofs; histories are now `Reached` | same |
| SPL quote mint, allowFreeze | InitDex page WARNING, InitDex.Money | said |
| Upgrade authority | G "nobody can upgrade" | said |
| 1.3 transactions reach a block | G | said |
| 1.5 Core dex, market, portfolio | AccountSpec; Deposit.funded, InitPortfolio.funded | said |
| 1.5 Vault rows, OracleAmm row | with the Vault | with the Vault |
| 1.5 InsuranceModule pool / first receipt | pool: none needed; receipt: issue #392 (open) | tracked |
| 1.5 Reward, Governance, Incentives, OracleAdapter, EwmaOracle, Matcher, LimitMatcher | enforced by AccountSpec or the named checks in the code; not restated | code |
| 1.5 standing rule "whoever adds a record adds a row" | issue #392 (title states the rule) | tracked |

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
| Matcher (PropAmm) | Matchers page ("Op 2 Caller-Auth Model" says it is permissionless) | page |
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
| #200: opening margin after a netted trade | T.MoreNeedsAll | S |
| #200: a second liquidation of a healthy leg is refused | Portfolio.ClosesExactlyTheBroke (refused if none is broke) | P |
| #200: exact resolved payout | Resolve.ClaimCall.Effect, PaidOnce | P |
| #200: insurance and buffer minPayout | Insurance page, WithdrawCashOnlyAndBounds | page |
| #200: vault payout bound, vault owner signatures | with the Vault | with the Vault |
| Write frames: oracle fields, cumBadDebtPaid, buffer change only in named opcodes | each operation's Effect / NothingElseChanges (Cranks.Price.Effect, Portfolio.MarketMoney, T.NothingElseChanges); no single sentence over all operations; cumBadDebtPaid no longer stored (accepted) | P/S |
| Insurance specs on a serialized transaction (#201) | proof premises, no user promise | ended |
| Companion handlers with no spec theorem | SettleEpoch, InitBook, CancelAll now have promises on their pages; InitWithGenesisTargets no longer exists; SetVaultMatcher, vault and OracleAmm ones with the Vault | page |
| Undischarged HandlerInsDeposit, HandlerKRate | ended with TypedChainComposition | ended |
| Not proved: market PnL solvency, full payout at any snapshot, general unwind without liquidity | H.StaysSane, Resolve.PoolCoversEveryPay cover part; the rest is still not promised | said nowhere else, one line in G if wanted |
| Partial-ADL dust legs | gone with ADL; #56 item 10 in switch-conditions | tracked |
| SIMD-0460 strict data_len read safety (#235) | no Core sentence | see list |
| Tests paragraph | README Quickstart | said |

## Rows without a full new place (to team-lead)
Already tracked:
1. Row 18: share value of insurance and buffer pools over a history (protected-files no. 4; w272).
2. Row 24: joins of two programs, custody-exit A1, A2 (tokens through the real Core), A3, A4, A5, A6 (A6 is wrecord's).
3. Row 10 (and row 9's "reduced side within 1000:1"): a cut side keeps its minimum (w271).
4. InsuranceModule first receipt without lamports check (#392).
New:
5. Re-created market needs a fresh RewardCfg, else its fees cannot be claimed: not on the Reward page.
6. SIMD-0460 strict read safety (#235): no sentence; a property of old code.
7. Row 8: that the windows are tight (K+1 fails) is not kept. Nothing about money.
8. Not proved, "market PnL solvency, full payout at any snapshot, unwind without liquidity": no page says these are
   not promised (the guide's section 3 now says nobody promises a counterparty, not the first two).
9. Axiom check: TypedHygieneCheck audits `Percolator.Verify.` and the kernel specs only; 41 of 218 files under
   Core/Proofs run their own audit. The guide says "these axioms and no others": one check over the new proofs is
   needed, and README must name it.
