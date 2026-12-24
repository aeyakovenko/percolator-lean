# Sentences and the example that meets their premises (#426)

Read by w185 on 2026-12-24, against main at 39f3986f. The list of sentences comes from a script run on 5eb93865; newer
sentences are not in it. "Named" means the theorem's statement or proof was matched to the premises by reading. It was
not checked by applying the sentence, except in `Incentives/Proofs/ExampleClaimDue.lean`.

## Exceptions

| sentence | what no example meets |
| --- | --- |
| `LimitBook.LinksAreMutual` | no linked pair of orders in any reached book |
| `LimitBook.MarketOrderPrice` | no market order (limit 0) with `CanAnswer` |
| `LimitBook.NeverGrows`, the `FIRED` part | no fired order in a reached book |
| `Headline.BufferPaysOnlyPriceRisk`, the resolved part | no call on a resolved market that has a buffer key |
| `PortfolioText.OthersInTheMarket`, the two short parts | no broke short position |
| `ClaimReward.StaysSane`, `PotPayout.StaysSane`, `Resolve.ClaimCall.KeepsSane` | a successful call and `Sane` of its own dex: only met for a dex that holds nothing |
| two-vault form of `TheMoneyIsThere` (4 pages) | w140 |
| `PortfolioText.SecondRefreshDoesNothing` | w140 |
| `Incentives.NoApplyTwice` | wmain (the sentence is being replaced) |

## Governance (`Governance/Proofs/`)

| sentences | example |
| --- | --- |
| TheVaultHoldsEveryStake | ExamplePremises `stakes` |
| VotedCoinsStay | ExamplePremises `votedCoins` |
| EveryCoinCountsOnce, KindsAreKnown, VotesAtTheirAddress | ExamplePremises `openVote` |
| OnlyTheOwnerChangesAnEscrow | ExamplePremises `escrowStep` |
| WhatPassedStays | ExamplePremises `passedAndLater` |
| AVetoHitsItsTarget | ExampleVeto `vetoHits_premises` |
| NoDoubleVote | ExampleVeto `noDoubleVote_premises` |
| TallyIsTheVotes | ExampleVeto `tallyOfTwo` |
| UnlockCoins.Works | Audit `unlock_ok` |
| EveryCallIsDescribed | Example `given` and every step of the history |
| OneProposalPerNumber | obvious: `c' = c`, `k' = k`, any proposal |

## Incentives (`Incentives/Proofs/`)

| sentences | example |
| --- | --- |
| ClaimNeverShort, UnclaimedScoresFit, IncWaitClaimLiveness | ExampleClaimDue |
| ClaimsWithinPool, ClaimsWithinSchedule | ExampleLong `twoPeople`, last part |
| NoSlotTwice, SameShares, NoClaimTwice, NoSubmitAfterClaim | ExampleLong `twoPeople` (two calls, or a refused second) |
| OneTargetPerProposal | ExampleLong `targetOnce`, ExampleJoined `oneHistory` |
| PastEpochAtItsRate, EpochWithinSchedule, RunningEpochAtItsRate, ScheduleFixed, PoolsKept, PoolNotEarly, PoolWithinCap | ExamplePast `pastEpoch` |
| OnlyClaimCallsToken, Claim sentences with `d.ok` | Example `claimDue` |
| Init, AddFirst, OpenCheckpoint, OpenPool `OnlyIf`, OneOpPerKind | Example `afterInit`, `afterAdd`, `afterChk`, `afterPool` |
| VetoAdd.OnlyIf | ExampleLong `targetOnce` (a successful `VetoAdd` inside) |
| RecordsAtTheirAddress, RatesWithinWhole, ReserveHeld, TargetsWithinMax, WeightsWithinWhole | obvious: the records of `someClaim`'s reached chain, `rateOnce` for the marker |
| TargetClosedOnlyByVeto | obvious: an empty history has no veto |
| PercolatorGovernanceKeeps | Governance ExampleVeto `votes` |
| UnknownRefused | obvious: any bounded call with empty data |

## Insurance, LimitBook, PropAmm (`*/Proofs/`)

| sentences | example |
| --- | --- |
| Deposit.OnlyAndAlwaysIfAllowed, NobodyEarnsEarlier | DepositExamples `allowed`, `accepts` |
| InitPoolCall.OnlyAndAlwaysIfAllowed | InitPoolPromises `example_` |
| SharesAreCovered, MyReceiptStaysMine, PoolRulesStay | HistoryExample `someHistory` (history may be empty) |
| ShareValue (6) | ShareStoryEnd `shown1` to `shown6` |
| Withdraw.ARequestLeadsOut | WithdrawAfterRequest `example_` |
| Withdraw.NobodyIsStuck, ReceiptHasFewer, SucceedsWithTheRealCore, ThePayoutArrives, OnlyAndAlwaysIfAllowed | the page's `SomeCallSucceeds` |
| Program.OnlyListed | obvious: any successful run |
| LimitBook Cancel, CancelAll, Crank | LimitExampleCancel |
| LimitBook Effects, OnlyIf, Works (Init, Place, Quote), NeverBeyondSize, OwnerStays, NeverGrows | LimitExample `someQuote` |
| PropAmm.OwnerStays | PropAmmExample `ownerStaysPremises` |

## Oracles (`Oracles/Proofs/`)

| sentences | example |
| --- | --- |
| AdapterInit (3) | the page's `Example` |
| AdapterCrank.LiveIsNewest | AdapterExample `liveSide` |
| AdapterRecord.StaysSound, NeverBack | obvious: `Sound empty` is part of the sentence, `Priced` holds of an unusable reading |
| AdapterCrankProgram, AdapterHistory run sentences | AdapterExample `record_ran`, `crank_ran`, `premises` |
| AdapterCrankProgram.SucceedsWithTheRealCore | the page's `RealExample` |
| AdapterHistory: SettingsFixed, SidesComeFromTheFeed, AverageComesFromTheFeed, LivePriceWasRecorded | obvious: the adapter on `crank_ran`'s chain, with an empty history |
| EwmaCrank (4), EwmaCrankProgram, EwmaSettle, EwmaUnknownOp | EwmaCrankExample |
| EwmaLatch (2) | EwmaExample `madeOracle`, `latched` |

## Reward (`Reward/Proofs/`)

All history examples assume that Core's vault is no address of the program (true unless SHA-256 collides).

| sentences | example |
| --- | --- |
| History sentences on a settled or unsettled epoch and its receipts | HistoryWitnessClaim `premisesTogether` |
| EscrowNeverHanded | HistoryWitnessBid (the `StartEpoch` call) |
| StartEpoch.ClaimArrives, ClaimEmptiesTheMarket, SucceedsWithTheRealCore | ClaimArrivesWitness |
| Program.OnlyListed | obvious: any successful run |

## Core (`Core/Proofs/`)

| sentences | example |
| --- | --- |
| Headline: StaysSane | StoryShown `shown0` |
| Headline: the other call sentences | StoryShown `shown1a`, `shown2a`, `shown2b`, `shown4a` to `shown4f` |
| Never (all but the ones below) | StoryNever `shown1` to `shown8`, `shown2a_never`, `shown2c` |
| Never.DexesAreApart | StoryNever `shown4` |
| Never.EveryRecordNamesARealDex | StoryShown `shown0` |
| Exit (2) | StoryNever `shown_exit` |
| PortfolioText (the rest) | PortfolioExamples `examples` |
| PortfolioText.OnlyTheStateDecides, MoneyIsThere | obvious: `s = r`; any key that is not passed |
| TakeoverText (all) | TakeoverExamplePieces, TakeoverExampleFloor |
| TradeOp11, TradeOp23, TradeText | TradeOp11Example, TradeOp23Example |
| ClearPosition | ClearPositionExamples `examples` |
| TheMoneyIsThere, one vault (PayIn, Withdraw, PotPayout, ClaimReward), PayIn.GoalGetsIt | PayInExample, WithdrawExample, PotPayoutExample, ClaimRewardExample |
| Withdraw.LeavesTheInitialMargin | StoryRest or StoryTokens `withdrawCall`, on a reached chain |
| KeepsSane of PayIn, Withdraw, NewPfl, Price, WindDown, ResolveCall | the story's calls, each on a `Sane` state (`sane_at`) |
| KeepsSane of InitDex, CreateMarket | obvious: a dex that nothing names is `Sane`, as right after `InitDex` |
| InitDex.Works, VaultIsLocked | InitDex (the example at the end of the proof file) |
| Resolve.ClaimCall.KeepsCovered | ResolveExamples `claim_covered` |
| Resolve.PoolCoversEveryPay | obvious: a statement about numbers, take `gain = 0` |
| Program.OnlyListed | obvious: any successful run |
