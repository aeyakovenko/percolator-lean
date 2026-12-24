# The protected files: what each promises, and what says it afterwards

## 0. The user's decision, 2026-12-23 (passed on by the team lead)

1. **Yes, the protected files may change or go.** Each old proof goes only once its promise is proved for the new code: derived, not only read.
2. **Yes, the Token-2022 collateral promise (INVARIANTS row 25) ends for now.**

Accepted losses:
- Limit: a book can no longer be paused.
- Limit leaf: the cancel sentence speaks of real transactions, not of any memory state. The same change is accepted in the other leaves.
- Incentives a: after a proposal is applied, the config or target record may no longer show the previous epoch's value during the first half of the new epoch. No tokens depend on it, because a pool stores its own values. In return a passed proposal is no longer refused in that half.
- Incentives b: a withdrawal request no longer stops the whole receipt from earning. Only the queued shares stop, the rest goes on.
- Incentives g: operations call the System program to create their records (old: "apply calls nothing"). A closed record is emptied and given to the System program instead of being marked as dead.
- Core: the counter of bad debt paid so far (`cumBadDebtPaid`) is no longer stored.
- Core Op 19 `CloseAccount`: the rent goes only to the owner, no other recipient can be named.

Any NEW loss goes to the user before the landing.

The four points that were not accepted are all proved on main (24d7cf01): c (a veto checks the target, `VetoAdd.Allowed`), d (one proposal adds one target, `OneTargetPerProposal`), e (`TargetsWithinMax`), f (`ReserveHeld`).

**Accepted by the user on the evening of 2026-12-23 (passed on by the team lead): these leave now and are tracked in percolator-lean#409, section "Features taken out for the port". Only these:**
- Strict reads (SIMD-0460): `StrictDataReadSafe` for Core 0, 2, 4, 5, 14, 22 may be replaced by `Handler.behind_ignored`. What is lost and when the old files may go: row A10 of `custody-exit-promises.md`. Nothing else is covered.
- The Vault and the OracleAmm leave main now, not at the switch (w143). Last main with their code: 252c3b49. Their promises go with them. Names of all 902 public theorems that go: `w143-notes/cut-deleted-promises.txt` (wfull read the 103 from files that stay: all are about the two programs or helpers only they used). Protected files that go whole: PromiseVaultPayFwd, PromiseVaultDelayedExitFwd, TypedCertifiedPercolatorVault, TypedCertifiedOracleAmmMatcher, TypedOracleAmmSpecs. On main since 6d428d8e. Protected files that stay, with what left each: `w143-notes/cut-protected.txt`. One statement there changed: `AbstractIncentivesSpecs.incentives_receipt_layout_parity` names `Incentives/VaultReceipt` instead of the Vault's own layout, same offsets, size 152 and marker.
- Reward: the rounding dust of claims no longer rolls over (wreward can remove `claimedQuote` and `claimedBids`); bid tokens can no longer go to another account (burn mode 1).
- EwmaOracle Init no longer checks that the core account is executable.
- Governance, all four differences of 252c3b49: the rent of a closed vote record goes only to the voter; a vote record left from an older proposal at the same address must be closed before voting there; a vote calls the System program to make its record; that a record is at its address is a promise over the history, no check of CloseVoteRecord.
- Trade: a booked gain of a closed position counts for opening also at an old price. Main counts it as 0 (`creditedLegPnl_stale`). The test `boring_stale_sibling_gain_not_credited_342` may go at the switch.
- #336, a hedge while the losers have not paid: no rule, only a WARNING at sentence 12.
- Core: a position worth less than one contract may be closed by anybody, also in an active market (`dust_leg_keeps_exposure_and_deletion_inflates` in PromiseCoreLiqAndAdl). The others' units become worth slightly more by it.
- Core: when a side is cut, the margin of a position there can rise by a millionth of a dollar per started 2 coins. The old sentence said it only falls.
- Limit order book: the price band has no exemption for a trade in which both sides only close.

Told to the user, no answer so far (not a yes): a market needs an insurance key or a reward recipient (Core Op 2).

The other Reward point, that `TokensAreBurned` assumed lamports in the mint, is closed on main (f8233e19).

**Accepted 2026-12-23 (passed on by the team lead):** a new DEX may refuse wrapped SOL as its money. To be lifted later in one definition (`Money` in `InitDexNew.lean`).

**Decided by the user 2026-12-23 (passed on by the team lead): an unpaid gain counts for opening, up to what its market can pay now.** For every active market `gain * min(funds, owed) / owed`, funds = the losers' payments in the pool + insurance that may still be lent. Sentence 4 of `trade_promises_v7` ("Unpaid gains do not count") would have been a loss against main (#342); Core test 6 found it, this decision repairs it. The trade text changes, the test stays. Recommended to the user, still open: insurance counts too, the traded market's own gain counts too, maintenance margin only from paid money. Numbers: `wfull-sim/`.

**Settled with the user 2026-12-23: the takeover rule stays as written, 3/5 floor included.** An unpaid gain counts in full against a takeover until the position has less than 3/5 of its own margin (`Takeover.allowed`, core-landing b6aa66eb). Main counts it too, with 1/2. Numbers: `wfull-sim/taken.txt`.

**Can wait until after the port:** https://github.com/aeyakovenko/percolator-lean/issues/409. e and f are there. A lost promise about money or votes, or a real bug, still holds a landing.

As of 2026-12-23, percolator-lean main de94c8cc. 35 files (39,025 lines) and 12 `TypedCertified` leaves. None was changed or deleted.

How this was made: by reading the sentences, no build. I looked whether a theorem with the sentence's name stands in the proofs folder of the branch, and that there is no `sorry`. I did NOT derive the old sentences from the new ones. For earlier replacements, reading alone missed losses, so before a file is deleted its owner should do that derivation (it exists for the six Core payments: `OldFromNew.lean`, four small differences in `HANDOVER-six-payments.md`).

States: **main** = proved on main. **branch** = proved on a branch, not landed. **written** = the sentence exists, no complete proof. **MISSING** = nobody has written the sentence.
For Core, "branch" means: proved for the new operation alone. That `Core.dispatch` calls it is proved at the switch.
"Stops compiling" comes from the import graph of main: the file stands, directly or not, on a file that goes with that switch. It is an upper bound; sometimes moving one definition is enough.
Lines are from the inventory (909de490). A file with several promises has the state of each.

## 1. Incentives: landed (24d7cf01)

| File | Lines | It promises | Speaks of | Stops compiling when these switch | New sentence | State | Old derived from new |
|---|---:|---|---|---|---|---|---|
| AbstractIncentivesSpecs | 1,467 | Rates and weights follow the timelock, an epoch is paid once and within its schedule, a claim is exact, vetoes work | Incentives | Vault, Insurance, Incentives, Governance, Oracles, Matchers | The 15 history sentences (ScheduleFixed, NoClaimTwice, ClaimsWithinPool, ClaimNeverShort, ...) and OnlyIf / Works / Effect of the 14 operations | main (24d7cf01), green in the full round 20b68f11 (24 Dec) | **yes**, in Lean: `wfull-derive/DeriveIncentives.lean` (by wwords), compiled against 24d7cf01, no sorry, three allowed axioms. Lost and accepted: a, b, g. No new loss |

- The file keeps 41 names. All removed promises are derived, the registry, `claim_epoch`, resubmission and `AllocRecord` included. The sentences about the grace window went with that rule.
- Two extra premises, with the team lead: a claim is sure to succeed if mint and destination are not executable; and in the six-program theorem (INVARIANTS row 24) all 14 Incentives operations are covered instead of two, but on the condition that the program ids are different (`ProgramIds`) and called programs behave as Solana's (`CpiPolicyNested`). Before, the veto (op 8) needed no such condition.
- "A rate is never above 10,000, in any history" is on main (`RatesWithinWhole`). It was the one sentence that was missing.
- One rule changed: the grace window is replaced by "a pool stores its cap when it opens" (`PoolsKept`).

## 2. What was MISSING on 2026-12-23 at 15:50 (no. 1 is written since then)

| # | Missing sentence | Protected files that say it today | Broken by | What exists instead | Owner |
|---|---|---|---|---|---|
| 1 | Creating a DEX: who may, which token is refused, the vault is new and empty, the DEX starts sane | AbstractSimpleSpecs, PromiseCoreCompiledBridge (start of every history) | Core | Text written on 2026-12-23 (`InitDexNew.lean`: who may, exactly this dex, an empty locked vault, stays sane), not proved | wmain |
| 2 | Token-2022 collateral: dangerous extensions refused, exact amounts arrive (INVARIANTS row 25) | PromiseToken2022Trace, parts of AbstractSimpleSpecs and TypedCompanionFixes (reward) | Core | ENDS for now (section 0). Its replacement "a DEX takes only classic SPL Token" is part of the text of no. 1 (`Money`). For the reward it exists: `InitReward.MintsAreUsable` accepts only SPL Token (main) | ends (user); "only SPL Token" goes into 1 |
| 3 | The LP's tokens really arrive in the wallet, through the real Core, when leaving a vault or a pool | PromiseVaultPayFwd, PromiseVaultDelayedExitFwd, PromiseInsBufWithdrawCpi, PromiseInsBufDelayedExitFwd | Vault, Insurance, and already Core | Both halves: the vault or pool asks Core for exactly the payout (written), Core pays exactly that (branch). Nobody has written the joined sentence | w272 (insurance). The vault half is GONE from main with 6d428d8e (user, percolator-lean#409) |
| 4 | Core's insurance and buffer fall only by their key or by bad debt, and so the LP share value never falls, in any history (row 18) | PromiseCoreMktInsLaw | Core, Insurance | `Headline.InsuranceFallsOnlyByItsKey` (4e, core-headline 756504c9): written, proved for every Core operation finished so far. It leaves out markets without an insurance key, and lent money that is written off when a market resolves. Buffer: `BufferPaysOnlyPriceRisk`, written. STILL MISSING: the LP share value over a history that joins the Insurance program and Core | w272 (LP share value over a history, with w271's 4e as the Core half), w271 (rest) |
| 5 | How many censored price updates a position survives at small move limits: 71 / 89 / 149 / 224 slots (row 8) | AbstractCensorshipBounds | Core | **PROVED** on core-headline (13d1212d): `Headline.MarginCoversMoves` (4d), in slots, half a move in the next slot, rounding and fee on a real quantity. The four old windows and the four slots for every move limit up to 200 are derived from it in Lean (`wfull-derive/DeriveCensorship.lean`, no sorry). That one slot more fails (`_tight`) is said since 2bc83c62 on core-landing (`CoversExactly`, wrecord); the derivation file has to take `.1` of (c) there and was not run again | done (w271) |
| 6 | (The Oracle AMM half is GONE from main with 6d428d8e (user, percolator-lean#409)) The Oracle AMM and the PropAMM quote only within their bounds, only in listed markets (Oracle AMM: only for its portfolio) | TypedOracleAmmSpecs, parts of AbstractCompanionSuite and TypedCompanionFixes | OracleAmm, PropAmm | `OracleAmmQuoteAuthRiskReturnAndFrame` and `MatcherQuoteBoundsReturnAndFrame` (main) say it about today's handlers. For the new handlers only the setup and settings have a text, not the quote. These programs do not switch now, but TypedOracleAmmSpecs, AbstractCompanionSuite and the leaves OracleAmmMatcher and Matcher import old Core files, so they stop compiling at the Core switch: re-prove them on the new Core pieces or decide then | wrecord (PropAmm), wrepro (OracleAmm), with the Core push |

**All six matter before the Core switch.** It stops 28 of the 35 files and 6 of the 12 leaves from compiling (see the table), also files about other programs, because they import old Core files. 1, 2, 4 and 5 need a sentence or a decision. 3 and 6 need a decision: either they wait, and their files go or are repaired with the Core switch, or the sentence comes first.

## 3. The files, those with something MISSING first

**Core rows: this wins over "no" in the last column (2026-12-23, 21:30).** Derived in Lean, by operation, each on the branch its author used, NOT yet run together on core-landing, and not run by wfull:

| Operations | By | Where |
|---|---|---|
| 0 InitDex | w185 | backup folder `w185-derive/Derive.lean` |
| 2, 7 flat, 10, 13, 16, 17, 19, 22; the vault pays only in the paying operations | wwords | branch wwords-core-derive, `wip-wwords/OldFromNew*.lean`; verdict per old theorem in `TABLE.md` there |
| 2, 7 also with open positions | wpin | backup folder `wpin-cert/Op2OldNow.lean`, `Op7OldNow.lean` |
| 4, 5, 14 | wrip | branch wrip-cranks, `wip-wrip/OldFromNew.lean` |
| 6, 8, 9, 21, 24, 25 | wmain's branch | `OldFromNew.lean`, four differences in `HANDOVER-six-payments.md` |
| 11, 23 | wwords | `OldFromNewTrade.lean`: against the trade text, which is not fully proved |

All derivations of w143 and wrip check together on one tree (w143-derive 35c2ee96: wrip-takeover-run 8f4093cb with core-386-wmain dcab57bb; `wip-w143/derive/run.sh`). They take the new pages' sentences as hypotheses, so a promise counts only once its page is proved: trades and takeover are not proved for the program yet, and the histories need all 23 rows.


| File | Lines | It promises | Speaks of | Stops compiling when these switch | New sentence | State | Old derived from new |
|---|---:|---|---|---|---|---|---|
| AbstractSimpleSpecs | 3,515 | Create a DEX or a market, price key, start and end of a wind-down, close an account, name a matcher | Core | Core | DEX: `InitDexNew.lean`. Market: `CreateMarket.*`. Price: `Cranks.Price.*`. Wind-down: `Cranks.WindDown.*`, `Resolve.*`. Close and matcher: `OwnerOps.*` | DEX: written. Market: written, first part proved (core-op2). Price: written. Rest: branch | yes (w143-derive 3eb21b32, common tree, `wip-w143/derive/`: `InitDex`, `Create`, `Op2Open`, `Cranks`, `End`, `Owner`). Not derived, ends by decision: Token-2022 as money. Accepted: rent only to the owner |
| PromiseToken2022Trace | 557 | Token-2022 collateral is kept and moved exactly | Core | Core | None, see no. 2 | **MISSING**, ends by decision | does not follow, ends by decision |
| PromiseCoreCompiledBridge | 839 | From the first DEX on every history stays solvent; who has to sign for each operation | Core | Core, Vault, Insurance, Governance, Oracles, Matchers | `Headline.StaysSane`, `Never.VaultFallsOnlyForSigners`, `RulesNeverChange` | written; the start of a DEX: written | yes (w143-derive 3eb21b32, common tree, `wip-w143/derive/`: `InitDex.old_genesis`, `Histories`, `History`, `Outflow`, `Payments`, `Op7Open`; with wrip's `OldHistory`, `OldLiq`). Token-2022 part ends by decision |
| PromiseCoreMktInsLaw | 435 | Insurance and buffer fall only by their key or bad debt; LP share value kept | Core, Insurance | Core, Insurance, Governance | Partly `Headline.PaysOnlyItsOwn`, `BufferPaysOnlyPriceRisk`, `LentInsuranceComesBack` | insurance: written, proved for the finished operations. Buffer: written. LP share value over a history **MISSING** | no. Does not follow: the LP share value. The exception in `LentInsuranceComesBack` (a loss above 2^64 - 1 between two settlings, `ReachedWithLossesInFull`) is no loss: no old promise says that lent money comes back, only that insurance and lent money together do not fall in a step of a live market (`MktInsStepLaw`) (wfull, by search) |
| AbstractCensorshipBounds | 299 | A margin survives K censored slots; a cut side keeps its minimum | Core | Core, Oracles | `Headline.MarginCoversMoves`; `Positions.CutTooFar`; the move limit itself: `AdminAndOracle.UpdateOracleAuthAndBudget` | branch core-headline | windows: yes (`wfull-derive/DeriveCensorship.lean`, 13d1212d); `_tight`: yes (w143-derive `wip-w143/derive/Censorship.lean`). Cut side keeps its minimum: yes, from `Headline.StaysSane` (`CutSide.lean` there, ae76bbad); `StaysSane` is proved with rows 11, 15 and 23 (`Never.staysSane`, w143-all-pages a2e6326b) and applied there; the old file goes only together with that commit or later. After a trade or a takeover, in any market, also one that winds down: a side's contracts per unit do not fall and nobody else's position shrinks: yes (`Shares.lean` there, 3eb21b32, from `TradeDone.Done` and `TakeoverDone.Done`; a takeover needs an active market) |
| PromiseVaultPayFwd | 10,247 | A vault LP gets exactly their part, also with open positions; the last burn returns the rent | Vault, Core, OracleAmm, Adapter | Core, Vault, Insurance, Oracles, Matchers | `Payout.PaysExactly`, `Works`; draft `Withdraw.PaysThroughCore`, `ReceiptCloses` | sums: main. New handler: written. Joined with Core **MISSING** | no. Does not follow: tokens arrive through the real Core . **GONE from main with 6d428d8e (user, percolator-lean#409)** |
| PromiseVaultDelayedExitFwd | 1,550 | A vault LP can ask, wait, cancel and leave | Vault, Core | Core, Vault, Oracles, Matchers | `Queue.RequestWorks`, `CancelWorks`, `Reopen.ReopenAlwaysWorks` | ask, cancel, reopen: main. Tokens arrive **MISSING** | no. Does not follow: tokens arrive through the real Core . **GONE from main with 6d428d8e (user, percolator-lean#409)** |
| PromiseInsBufWithdrawCpi | 2,855 | An insurance or buffer LP receives exactly the tokens, through Core | Insurance, Core | Core, Vault, Insurance, Governance, Oracles, Matchers | Draft `Withdraw.PaysThePayout`, `OthersDoNotLose` (w272) | written; joined with Core **MISSING** | no. Does not follow: tokens arrive through the real Core |
| PromiseInsBufDelayedExitFwd | 980 | An insurance LP can ask, cancel, wait, leave and close, also when the market is gone | Insurance, Core | Core, Insurance | Request, Cancel, Forfeit, `CloseReceipt.*`; draft `Withdraw.NobodyIsStuck` | request, cancel, forfeit, close: main (9d8b5c19). Leave: written; joined with Core **MISSING** | no for this file. For close (w272: `DeriveClose.lean`) and for deposit, request, cancel and forfeit the old Audit sentences are derived: `wfull-derive/insurance/`, by w272, run by wfull on the full build 0f07fd4f, no `sorry`, three axioms. Not derived: the old `Deposit.Works`, which said more only about its own example (lead: no lost promise). Does not follow: tokens arrive through the real Core |
| TypedOracleAmmSpecs | 307 | The Oracle AMM fixes its settings at the start and quotes within bounds | OracleAmm, Adapter | Core, Vault, Oracles, Matchers | `OracleAmmAdd.*`, `OracleAmmParams` for the setup | setup rules: main. Quote **MISSING** | no. Does not follow: the quote . **GONE from main with 6d428d8e (user, percolator-lean#409)** |
| AbstractCompanionSuite | 1,289 | Limit orders need their owner; Oracle AMM caps; vault deposit and withdrawal limits; Core's payments need their key | Core, Vault, Limit, OracleAmm, Adapter | Core, Vault, Oracles, Matchers | Limit: `NeverGrows`, `LimitAndSize`. Core: OnlyIf of the payments. Vault: `Payout.*`, draft Deposit | Limit: main. Core: branch. Vault: sums main, deposit written. Oracle AMM **MISSING** | Limit: yes, restated from the new promises in Lean on limit-277, lost: a book can no longer be paused. Core 6, 8, 9, 21, 24, 25: the old Audit sentences are derived (`OldFromNew.lean`, four differences in `HANDOVER-six-payments.md`). Rest: no. Does not follow: the Oracle AMM quote |
| TypedCompanionFixes | 314 | After-hours limits, a new vault receipt signs, a cap on reward bids, settling only from a fresh Pyth price, trailing orders only in an active market | Adapter, Vault, Reward, PropAmm, Limit | Core, Vault, Reward, Oracles, Matchers | `EwmaSettle`, `AdapterCrank.Age`, draft `Deposit.Fresh`, `Reward SettleEpoch.SetsTheNextRate` | Ewma, reward, adapter crank: main. Vault: written. PropAMM quote **MISSING** | Limit: yes, nothing lost. Rest: no. Does not follow: the PropAMM quote |
| AbstractTradeAndLiqSpecs | 1,475 | Trades need the right signatures, valid quotes and margin; effect of takeover, claim and clear | Core | Core | `trade_promises_v7` (18 sentences; 4 changes: a gain counts up to what its market can pay), `takeover_text`, `Resolve.ClaimCall`, `ClearPosition` | claim, clear: branch. Trade, takeover: written | liquidation half: nothing left but lemmas about the old handler; its promises in wip-wrip/derive/OldLiq.lean (wrip-takeover-run) |
| PromiseCoreTradeFwd | 537 | Two traders who reduce can always do it | Core | Core | `ReducingAtTheMarkWorks` (trade_promises_v5, 16) | written | no |
| PromiseCoreBackwardSafety | 877 | Turning a position around needs both initial margins; a covered trader is not taken over again; a claim pays exactly | Core | Core, Oracles | `MoreNeedsAll`, `NeverMoreThanNeeded`, `ClaimCall.Effect` | claim: branch. Rest: written | yes (w143-derive 3eb21b32, common tree, `wip-w143/derive/`: `BackwardSafety`), nothing lost. Op 12 may still close OTHER broke positions of the trader (ruled no loss in `OldLiq`) |
| PromiseCoreLiqAndAdl | 307 | A covered trader cannot be taken over; order of losses; reducing never adds risk | Core | Core, Oracles | `Headline.NobodyTakesWhatIsCovered`, `WhoCanBeTaken`, `Portfolio.*` | losses: branch. Rest: written | yes, wip-wrip/derive/OldLiq.lean; gaps in derivation-review.md; no fee for closing a broke position: ends by decision of the user, 2026-12-23; 3/5 floor accepted |
| TypedAdlSafety | 228 | A margin covers five moves, also on a cut side | Core | Core | `Headline.MarginCoversMoves`, `CreateMarket.MarginCoversFiveMoves`, `Positions.CutTooFar` | rates: branch. Cut side: derived | yes (w143-derive `wip-w143/derive/CutSide.lean`, ae76bbad), nothing lost; the new margin also covers the takeover fee there |
| PromiseCoreWaveHandlersLiq | 1,542 | Every Core operation keeps the DEX solvent and takes nothing without a signature (takeover part) | Core | Core, Governance | `Headline.StaysSane`, `Never.VaultFallsOnlyForSigners` | written; most operations already "keep Sane" on branches, trade and takeover not | takeover part: OldLiq.lean (who signs, money stays); all-operation frames wait for the full table |
| PromiseCoreWaveHandlersTrade | 1,519 | The same for trades | Core | Core | same, and `MoneyIsThere` of the trade text | written | no |
| TypedChainComposition | 853 | The same over all histories | Core | Core | same | written | yes (no totals: #409; keeper bound: 4f), wip-wrip/derive/OldHistory.lean and OldHistoryEver.lean (wrip-takeover-run); closes with the full table |
| PromiseCoreCranksFwd | 815 | Anybody can refresh, clear a dead position and trigger a claim | Core | Core | `Portfolio.OneOfThemWorks`, `ClearPosition.ItWorks`, `Resolve.ClaimCall.Works` | branch core-headline | yes (w143-derive 3eb21b32, common tree, `wip-w143/derive/`: `Refresh`, `Clear`, `End`, `Cranks`) |
| PromiseCoreWindDownFwd | 764 | Anybody can wind down a stale market and resolve it; an owner can close an empty account | Core | Core | `WindDown.Works`, `ResolveCall.Works`, `ClosePfl.Works` | branches wrip-cranks, core-headline, wrip-ops-on-core | yes (w143-derive 3eb21b32, common tree, `wip-w143/derive/`: `Cranks`, `End`, `Owner.op19_closeAccount`) |
| RefineWindDown | 140 | Anybody can start the wind-down of a stale market | Core | Core | `WindDown.Works` | branch wrip-cranks | yes (w143-derive 3eb21b32, common tree, `wip-w143/derive/`: `Cranks.windDownPermissionless`) |
| PromiseCoreFlatWithdrawFwd | 687 | Without positions I can always take out all my money | Core | Core | `WithdrawCollateral.WorksWithoutPositions`, `TokensArrive` | branch core-op7 | yes (w143-derive 3eb21b32, common tree, `wip-w143/derive/`: `Withdraw`) |
| TypedOracleAdapterSpecs | 505 | The adapter uses only its feed and market; Core limits each price move | Adapter, Core | Core, Oracles | `AdapterCrank.*`, `AdapterInitCall.*`; Core: `Cranks.Price.Allowed` | crank: main. Init (in work on port-oracles-ewma) and Core's limit: written | no |
| TypedEwmaAndOcoSpecs | 210 | A settle price is final, the mark moves in steps; a cancelled or used order is never filled again | Adapter (Ewma), Limit | Oracles, Matchers | `EwmaLatch.SettlePriceIsFinal`, `EwmaCrank.*`; `LimitBook.OnlyIf`, `Effects` (a dead order answers nothing), `LinksAreMutual` | Ewma: main. Limit: main | Limit: yes, nothing lost. Ewma Init and the settings over any history: yes (`wfull-derive/EwmaOldFromNew.lean`, by wrepro, run by wfull on the full build 0f07fd4f). Ewma crank and settle: compared by reading 2026-12-24, not derived; one gap, the signer of the call (derivation-review.md) |
| PromiseCompBackwardSafety | 436 | An insurance LP gets at least the named minimum; a vault LP at most their part; the owner signs, also in the limit book | Insurance, Vault, Limit | Core, Vault, Insurance, Oracles, Matchers | Draft `Withdraw.OnlyAndAlwaysIfAllowed`; `Payout.AtLeastWhatYouNamed`, `StayersKeep`; `LimitBook.NeverGrows` | Vault: main. Limit: main. Insurance: written | Limit: yes, nothing lost. Insurance, Vault: no |
| AbstractInsuranceSpecs | 1,053 | The pool pays the exact part after the waiting time, share value never falls | Insurance | Core, Insurance | Drafts `Withdraw.*`, `InitPool.*`; Deposit, Request | deposit, request: main. Withdraw, init: written | no |
| PromiseInsuranceTxSpecs | 277 | The same on whole transactions | Insurance | Core, Insurance | same | same | no |
| TypedRewardModuleSpecs | 910 | Reward money is conserved; an epoch starts only for the vault's owner; a replaced market drains | Reward | Reward | `StartEpoch.PotIsConserved`, `Allowed`, `ClaimQuote.*`, `SettleEpoch.*` | main (new handlers of all five operations, not deployed until wreward switches reward_module.so). **Open history sentences:** the vault can pay EVERY open receipt (the old file has the arithmetic: all shares together are at most what is owed; the new text says it is to be proved); an epoch that is over can always be settled (`SettleEpoch.Allowed.room` asks for three sums below 2^64 and `TokensReady` for the bids in the escrow; neither is proved to hold always) | no |
| PromiseRewardClaimFwd | 448 | A bidder can always claim, and gets exactly their share; the last claim moves the rounding dust to the rollover | Reward | Reward | `ClaimQuote.Works`, `PaysTheShare`, `TokensArrive`, `OwesLess`, `ClosesTheReceipt` | main (2d0703e2), not deployed | no. Does not follow: the dust. Accepted by the user on 2026-12-23 (section 0, percolator-lean#409): the new claim leaves the dust in `pendingClaims` and in the quote vault for good, at most one atom per receipt |
| AbstractGovernanceSpecs | 315 | No double vote, no minting, a voter keeps their coins, strict majority | Governance | Governance | `History.NoDoubleVote`, `VotedCoinsStay`, `TheVaultHoldsEveryStake`; `Finalize.WhoCan` | majority: main. Double vote, voted coins, `TheVaultHoldsEveryStake`: main (252c3b49), green in the full round 20b68f11 (24 Dec) | yes, in Lean from the new sentences (w143: `wfull-derive/governance/Derive.lean`; w143 ran it on 252c3b49: no `sorry`, only the three standard axioms; not run by me). Two differences, accepted (see section 0): the rent of a closed vote record goes to the voter, the old program let them name another account. Also: a record left from an older proposal at the same address must be closed before voting there |
| AbstractGovernanceSpecsCore | 372 | Arithmetic of an escrow model | none | Governance | Not needed: it spoke of no program. Deleted in 252c3b49 | - | not needed |
| PromiseGovIncRewardFwd | 101 | A voter can take their coins out | Governance | Governance | Stands already on `UnlockCoins.Works` / `Effect` | main | not needed, it stands on the new sentences |

## 4. The 12 `TypedCertified` leaves: they stay as names

All except EvilMatcher contain the size and digest of the deployed program, so they need new pins whenever their program changes. "New content" means that their theorems speak of the old handlers.

| Leaf | Lines | Stops compiling when these switch | New content after the switch? |
|---|---:|---|---|
| Core | 196 | Core, Governance | YES. Nine theorems on the old handlers and on PromiseCoreWaveHandlersLiq |
| PercolatorVault | 42 | Core, Vault, Oracles, Matchers | YES. Deposit and withdrawal, from AbstractCompanionSuite . **GONE from main with 6d428d8e (user, percolator-lean#409)** |
| InsuranceModule | 40 | Core, Insurance | YES. Withdrawal, from AbstractInsuranceSpecs (9d8b5c19 changed its rows for CloseReceipt) |
| RewardModule | 69 | Reward | YES. Init, start, bid, claim, from TypedRewardModuleSpecs |
| IncentivesModule | 37 | Vault, Insurance, Incentives, Governance, Oracles, Matchers | Done on main (24d7cf01) |
| GovernanceModule | 87 | Governance | Done on main (252c3b49) |
| LimitMatcher | 39 | Oracles, Matchers | YES. Done, on main (48694c17). WEAKER: `certified_limitMatcher_cancel_clears_slot` now speaks of cancel calls in real transactions, not of any memory state. In return it also says that nothing else changes |
| OracleAdapter | 52 | Core, Oracles | YES. Init and crank, from TypedOracleAdapterSpecs |
| EwmaOracle | 51 | Oracles, Matchers | YES. Init and crank, from TypedEwmaAndOcoSpecs. The branches port-oracles-ewma and ewma-scale change only the pins so far |
| Matcher (PropAmm) | 150 | Core, Matchers | YES, later. Settings and quote |
| OracleAmmMatcher | 108 | Core, Vault, Oracles, Matchers | YES, later. Settings and quote . **GONE from main with 6d428d8e (user, percolator-lean#409)** |
| EvilMatcher | 132 | none | Program goes, tests replaced by the stub (lead, 2026-12-23): `EvilMatcher.lean`, `evil_matcher.so` and this file leave with the old Core at the switch, not before. Its theorems speak only of this test program. New: `Percolator/TestMatcher.lean`, `build/test_matcher.so`, on branch w143-runner (not there yet). The lead tells the user first: open |

Several leaves import a protected file. So the leaf has to change in the same commit as that file.

How the Limit rows were checked: the old names are proved in Lean from the new promises, in the protected files themselves and `Verify/PromiseLimitBook.lean`, now on main (48694c17). That each new statement says what the old one said was compared by reading (wrecord; list in `wrecord/limit-277-protected.txt`), because the old ones speak of memory of deleted code. The full round on main has not run yet.

Derived again by wrecord from the sentences as they landed (branch wfull-notes 414e041c, folder `wip-wfull/limit/`; wrecord reports both check without `sorry`, I have not run them):
- `LimitProtected.lean`: the protected rows in their old wording, from `OnlyIf` and `Effects`. Checks on plain main.
- `LimitOldAudit.lean`: the six old Audit promises (`Audit/LimitMatcher.lean`, deleted in 48694c17) and their six examples. Its header says which old files to restore to check it.

Not carried over: `paused` (accepted), facts about a deleted helper's memory, and that the compiled code reaches the outcome, which is the leaf's part. Calls with extra accounts were accepted and are refused now. That an old memory read is the same field of the new record was compared by reading. `Derive.lean` and `Draft.lean` beside them are the older version, from the draft.

## 5. Branches that already change protected files

Counted against main 0c6c67f6. Only size and digest in a leaf needs no answer.

| Branch | Protected files that it changes | State |
|---|---|---|
| incentives-swap | AbstractIncentivesSpecs, leaf IncentivesModule | **landed** as 24d7cf01, derived |
| limit-277 (on main, 48694c17); propamm (open) | AbstractCompanionSuite, PromiseCompBackwardSafety, TypedCompanionFixes, TypedEwmaAndOcoSpecs, leaf LimitMatcher | allowed (section 0), lands after its derivation |
| w143-gov-vote (on main, 252c3b49) | AbstractGovernanceSpecs, AbstractGovernanceSpecsCore (deleted), leaf GovernanceModule | landed; derivation in `wfull-derive/governance/` |
| w272-close (on main, 9d8b5c19), w272-pool (open) | PromiseInsBufDelayedExitFwd, PromiseInsBufWithdrawCpi, leaf InsuranceModule | allowed (section 0), lands after its derivation |
| port-oracles-ewma | TypedEwmaAndOcoSpecs: `CrankStepBounded` gets the extra condition "the market has a price" (commit 5d4e2384). The leaf: size and digest | held; wrepro closes the lost case |
| wrip-ops-on-core (origin/core-landing-wrip) | TypedChainComposition: closing a market (26) becomes a live operation, 19 and 22 point to the new handlers (commit d40a4021) | wrip takes the file back to main's state |
| ewma-scale | leaf EwmaOracle, size and digest | landed, 0c6c67f6 |

## Insurance withdraw: old promise by old promise (w185, percolator w185-insall)

"derived" = in Lean from the new promises, three allowed axioms, in the new pages' words (wissues compares with the old
statements: derivation-review.md). `wip-w272/derive/` is on w272-pool-scratch 219b9719.

| File | Old promise | New theorem | Derived |
|---|---|---|---|
| PromiseInsBufWithdrawCpi | `withdraw_cpi_settled`, `instant_`, `withdraw_checked_settled`: it succeeds with the real Core, payout arrives, pool and receipt burn, market falls, third owners untouched | `wip-w185/DeriveRealWithdraw.settles` (from 1b) | yes; pinned-ELF clause restated at the switch (wrepro); dex totals gone (approved) |
| PromiseInsBufWithdrawCpi | `cancel_request_withdraw_close_trace` | `wip-w185/DeriveExitTrace.all_succeed` (example: `Insurance.Proofs.ExitRow.concrete_row`) | yes |
| PromiseInsBufWithdrawCpi | `delayed_settlement_of_ledger` | `DeriveExitTrace.request_then_withdraw`, then `DeriveRealWithdraw.settles` | yes |
| PromiseInsBufWithdrawCpi | `InsExit*.toLedgerTrace` | `DeriveExitOps.covered_in_every_history` (Core's `Headline.StaysSane`) | yes; rests on lean-svm writing a call as entries of a history |
| PromiseInsBufWithdrawCpi, PromiseInsBufDelayedExitFwd | withdrawals that pay nothing (`withdraw_zero_*`, reaped market) | Forfeit, then CloseReceipt (all shares, worth 0) | gone by decision 5 (user, 2026-12-24) |
| PromiseInsBufDelayedExitFwd | request, cancel, close and their liveness | `wip-w185/DeriveExitOps.lean` header | yes |
| AbstractInsuranceSpecs, PromiseInsuranceTxSpecs, PromiseCompBackwardSafety | the withdraw claims: bounds, timers, consumed request, market's id, minimum, what Core is asked | w272's `DeriveWithdraw.cash_only_and_bounds`, `asks_for_the_payout`, `is_a_pool_step` | yes |
| AbstractInsuranceSpecs | InitPool rent floor | `InitPoolCall.PayerPaysTheRent` | yes, changed shape (rent from the sysvar) |
| AbstractInsuranceSpecs | `insPoolTrace_res_implies_f_zero`, `core_mktInsStepLaw_refines_insPoolTrace` (LP share value over a history) | `DeriveShareValue.no_loan_when_resolved`, `core_refines` | yes, lands with w272-share-example |

## Rows of wrip for three files that had none

| file | what says it afterwards |
|---|---|
| Core/Proofs/LedgerC13 | yes, `wip-wrip/derive/OldHistory.lean` and `OldHistoryEver.lean` (branch wrip-takeover-run); small difference for #409: no totals on chain (team lead); closes with the full table |
| Core/Proofs/LedgerC14 | yes, `wip-wrip/derive/OldHistory.lean` (branch wrip-takeover-run); closes with the full table |
| Verify/PromiseCrossProgram6 | goes: not one of the 47, a hand-written model that says nothing about code (team lead) |
| Verify/PromiseCoreWaveHandlersTradeCore, ...TradeMatcher | yes, `wip-wrip/derive/OldTrade.lean` (branch wrip-takeover-run 832bdabf), from the two trade pages; "matcher is executable" is not said |
| Verify/PromiseCoreOutageWindDown (row 16, a model) | yes, header lines in `wip-wrip/derive/OldExit.lean` (branch wrip-takeover-run), successor `Core/Audit/Exit` (`NobodyStuck`, `OwnExit`, `KeepsTheirMoney`), proved. Weaker: up to 2 + 3*holders calls instead of own legs + 2 (own position: 3); floor takes off losses in every market of the holder; gain only if no gain is cut; no fee bound; no example yet. Not derived: the censorship window |

## Op 23, differences from the old promises, asked and DECIDED by the user 2026-12-24, see below
1. Old: at least one market is traded. New: a call whose quantities are all 0 can succeed; it trades nothing, the matcher is called once. Recommended: accept.
2. Old: the matcher program's account is marked executable. New: not checked and not promised; Solana decides what can be called. Recommended: accept, one plain line on the page.


## Op 10, difference from the old promise, asked and DECIDED by the user 2026-12-24, see below
3. Old: an accepted refresh is of a market that is not resolved. New: a refresh takes the whole portfolio, a resolved market in it is passed over unchanged. Recommended: accept. Condition: "the resolved market's record stays unchanged" is derived.
Ops 13, 17 (account 0 is a DEX of this program): not a loss if derived over a history: the market that both name was created with a real DEX, which is never closed.

## Decided by the user, 2026-12-24: "yes to all 3"
Accepted: 1 (Op 23: a call that trades nothing may succeed), 2 (Op 23: matcher program marked executable; one plain line on the page instead), 3 (Op 10: a resolved market in the portfolio is skipped, not refused). 3 holds only if it is derived that the skipped market's record, the position in it and the owner's cash stay unchanged; if not, back to the user.

## Core Op 26 (close a market), asked and DECIDED by the user 2026-12-24, see below
4. Old: the market's authority must sign. New: anybody may close a market that is resolved and completely empty; its SOL goes to the account named when the market was created. Recommended: accept.

## Insurance: a withdrawal that would pay nothing, asked and DECIDED by the user 2026-12-24, see below
5. Old: a withdrawal paying 0 burned the shares; the receipt could then be closed. New: refused while the shares are still worth something. Only case in a live market: all insurance is lent out. The owner keeps the shares and waits for repayment or the resolve; giving them up (Forfeit) works only when they are worth less than one unit. Recommended: accept. "Approved" in the tables above was the lead's reading, not a decision of the user. DECIDED by the user 2026-12-24: accepted (end of this file).

## Must be derived before the switch: the old Insurance proofs that left core-landing (w272, 2026-12-24)

Removed there in 2e9683bc (about 70 files, list: `w272/removed-on-core-landing.txt`). They still are on main and, for
building an old statement again, at core-landing e5372d76. The files over several programs went too, because their
proofs use the old Insurance proofs. "w185" and "w143" below: their derive files, on their branches, not read again by me.

| Old promise (file at e5372d76) | What says it now | Open before the switch | Who |
|---|---|---|---|
| The real Core accepts an allowed withdrawal: `RealCoreWithdrawLive`, `RealCoreDelayedExitLive` (Insurance/CrossAudit), `withdraw_cpi_settled` and its `instant_`, `_checked` forms (PromiseInsBufWithdrawCpi) | Withdraw 1b and `DeriveRealWithdraw.settles` (w185-insall) | 1b is approved and lands; payout 0 is question 5 above | w185 |
| Several instructions: `cancel_request_withdraw_close_trace`, `delayed_settlement_of_ledger` (PromiseInsBufWithdrawCpi) | `DeriveExitTrace.all_succeed`, `request_then_withdraw`, `DeriveExitRow.concrete_row` | rerun on the landed files | w185 |
| Accounts of third parties stay, `LedgerFunds` | Withdraw 6 and 8, `DeriveRealWithdraw.settles`; over a history `DeriveExitOps.covered_in_every_history` | | w185 |
| **Value of a share over a history:** `ins_lp_share_conservation*`, `buf_lp_share_conservation_noBadDebt_core` (PromiseInsuranceLp, PromiseCoreMktInsLaw), `insPoolTrace_res_implies_f_zero`, `core_mktInsStepLaw_refines_insPoolTrace` (AbstractInsuranceSpecs) | `Audit/ShareValue.lean` on branch w272-share-example (795b6d79): all six sentences proved, and one history on which their premises hold; derived in `w272/derive/DeriveShareValue.lean`: `conserved`, `receipts_claims`, `core_refines`, `no_loan_when_resolved`, `buffer_conserved` | nothing for these names. "No bad debt was paid" (a counter that is gone) is now "no position of the calls lost more than its own money". `core_refines` asks that the DEX is there | wdead and w272, done; lands with the branch |
| Pool arithmetic on plain numbers, generated: InsPoolNav, InsPoolRuns, InsMinShares, InsFirstDeposit, with their helpers InsFormulas and Ripsolve (all still on main) | derived in `w272/derive/DeriveShareValue.lean` (`conserved`) and `w272/derive/DerivePoolRows.lean`: `payout_never_shrinks`, `buffer_payout_never_shrinks`, `min_shares`, `first_deposit` | nothing. A deposit is refused while insurance is lent, so the case with half lent has the better bound | w272, done; the deletion is on branch w272-old-pool-rows, waits for the lead |
| How each Core opcode may change a market's insurance and buffer: `core_op_mktInsStepLaw`, `core_op_mktBufStepLaw` (PromiseCoreMktInsLaw) | Core's sentences 4a, 4e, `insuranceStays_ever`; `OldFromNewHistories` (w143) | w185 calls it weaker: only markets with a key, nothing on the bad debt that was paid. The insurance part, for a key that does not sign, is derived as steps of the old ledger: `DeriveShareValue.core_refines` (w272). Not derived: the exact buffer law with the counter of paid bad debt (the counter is gone), and that a call which lends adds nothing else to the insurance | insurance: w272, done as said; buffer: open |
| **All receipts of a pool together hold at most its shares:** `ShareLedgerGenesis` (Insurance/Audit/InsuranceCpi); requests together never more than the shares: `Insurance.history` (Promise6ProgCompiledRefinement) | `SharesAreCovered` (Audit/InsuranceHistory), derived in `w272/derive/DeriveHistory.lean`: `ledger`, `genesis` | nothing. For chains that the program can be in; the old one also spoke of chains it never reaches | w272, done |
| **Without my signature my receipt stays:** `OwnerOnlyReceiptFrame` (same page) | `MyReceiptStaysMine` (Audit/InsuranceHistory), derived in `w272/derive/DeriveHistory.lean`: `owner_only` | nothing, same remark | w272, done |
| The LP exit in one sentence with Core's books: `InsuranceWithdrawLinkedCoreCpiPreservesC13AndClaim` (Audit/CrossProgramCustody, PromiseCrossProgramAudit) | Withdraw 1, 1b, 3, 4 and 8, derived in `DeriveRealWithdraw.settles` (w185-insall) | run again by w272 on w272-withdraw cfb68246, clean; lands with the pin a22c551 | w185, done |
| After a cancel ask again, with a limit that is not lower if the pool gained: `insCancelRequeue_compose`, `ins_cancel_requeue_cap_growth` (Audit/ExitStepQueueChains) | Cancel 2, Request 1 and 2, derived in `w272/derive/DeriveRequeue.lean`: `requeue`, `limit_grows` | nothing | w272, done |
| A deposit earns from now on: `EarningStartsNow` (Insurance/Audit/InsuranceStart) | `NobodyEarnsEarlier`, derived in `w272/derive/DeriveEarning.lean`, with fewer premises | nothing | w272, done |
| Every record of the program is well typed from the start on: `InsOwnedTypedGenesis`, `RealCoreInsOwnedTypedPreserved` | was a premise of the old promises; the new pages check each record at its use | nothing: the history sentences are proved without it, from the first chain on. That every account of the program has one of its marks is not said any more: nobody uses it | w272, done |
| An unknown opcode is refused: `DispatchRejectsUnknownOpcode` | `Audit.Program.OnlyListed` (w185-insall) | lands with w185 | w185 |
| Any mix of the programs keeps Core's books: Promise6ProgCompiledRefinement, -CompanionCpi, -CompanionSteps, -LinkedCpi, -LinkedWitness, `percolator6_multiProg_*` (PromiseCrossProgramAudit) | Core's history sentences, `custody-exit-promises.md` section B | what is open there | the owners of the rows there |
| One queued exit through a transaction: Audit/ExitStep{QueueInstances,Readback,Witnesses} | Request, Cancel, CloseReceipt pages, `DeriveExitOps` | rerun on the landed files | w185 |

`withdrawRequestSlot` of a receipt (the slot of the request) ends in the next commit: "ends with the field". Old clauses
that speak of it: Request ("the request slot is now"), Cancel, Forfeit and Withdraw ("the request slot is 0 again"), and
Deposit ("an unused receipt has it 0"). No program and no other promise read it; the date of the end of the waiting time
stays.

## Rewards: only with the real Core, asked and DECIDED by the user 2026-12-24, see below
6. Old: StartEpoch measured what arrived in the reward's vault, so the money promises held whatever program the reward named as Core. New: it books the amount that it asked Core for; the promises hold only for a reward that names the real Percolator Core. A bidder must check that. Recommended: accept, with a WARNING on the page.

## Decided by the user, 2026-12-24: "yes to both"
Accepted: 4 (anybody may close a resolved, completely empty market; its SOL goes to the account named at creation) and 5 (an insurance withdrawal that would pay nothing is refused; shares are kept until repayment or resolve). NOT covered: 6 (Rewards only with the real Core), still with the user.

6, 2026-12-24: the user answered with "its obvios from the immutable state that its wired up via introspection?". Checked: yes, the core program, dex and market are stored in the reward and never change (InitReward page, RewardFixed). Read by the lead as acceptance of the simple form with the warning, and told to the user so; not an explicit yes.
6 is now DECIDED: the user said "accept it" (2026-12-24). Rewards' money promises hold for a reward that names the real Core; the program does not measure what arrives.

## Told to the user without objection (not an explicit yes)
- Core stores no exchange-wide totals on chain any more (old: totalCapital, bucket sums in the DEX record). In their place: the vault covers everything that is recorded, over every history.
- Core refuses to create a market that names neither an insurance key nor a reward recipient.
- The fee of a takeover is credited to the taker's portfolio as cash (old: paid out as tokens from the vault). Told 2026-12-24.
- Hedge gap (#338, taking over the healthy side of a hedge): decided 2026-12-23 in the user's answer to the eight open questions, "WARNING only"; on #409 for after the port.
- Op 11 (signed trade) with all quantities 0 may succeed too and changes nothing, like Op 23 (decided for 23). Told 2026-12-24.
- The refresh with data byte 2, which only marked a broke position, is gone: Op 12 closes broke positions in one call. Told 2026-12-24.
- Trades refuse a portfolio that is not up to date in ANOTHER market, also when it only reduces: follows from the user's rule that a portfolio is always updated as a whole; a refresh, by anybody, removes it. Settled.
- Reducing away from the mark in an active market needs a young price; at the mark or better it always works: the closing rule settled with the user. Settled.
- Op 23: every traded market needs a limit price (old: 0 meant no limit). Told 2026-12-24.
- Incentives: a passed rate or weight proposal is refused if one with a higher number was applied before it (NeverOlder); the old page promised nothing about it. Told 2026-12-24.

## Land first, derive after: DECIDED by the user 2026-12-24
The user said yes: the old proof files may be deleted before all of their promises are proved again. The programs, their pages and the proofs we have land first. "Must be derived before the switch" now means "after the switch, in small pushes". The open old promises stay on a public list with old statement and commit until each one is settled. A real loss still goes to the user.
