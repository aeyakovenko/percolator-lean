/-!
The 59 statements of the old `Core/Audit` pages that go at the switch, and where each one stands.

`R` = `OldRejectRows.lean`, `O` = `OldOtherRows.lean` here, `H` = `OldHistoryRows.lean` (not compiled). `T` = `OldTradeRows.lean` here (NOT compiled yet: its imports do not build on
core-386-wwalk-table 7bc6af9b). `w143/X` = `wip-w143/derive/X.lean` on origin/w143-derive 35c2ee96, `L` =
`wip-wrip/derive/OldLiq.lean`; these compiled on 7bc6af9b and take the new pages' sentences as premises, which the
page proofs give. `open` = no theorem yet.

AdminAndOraclePromises: bundle of its sentences
CloseAccountAuthAndRentReturn: weaker: w143/Owner `closePortfolio_effect`, `op19_closeAccount`, `closeMarket_effect`;
  the rent goes to the owner (accepted) or to the account the market names, not to a chosen account
CloseAccountRejectsUnauthorizedOrNonEmpty: R `closePortfolio_rejects`, `closeMarket_rejects`
CreateMarketInitAndDexId: weaker: w143/Op2Open `initAndDexId`; no cut factors (decided) and no sums in the DEX record
CreateMarketRejectsBadParams: w143/Op2Open `rejectsBadParams`
UpdateOracleRejectsUnauthorizedOrSameSlot: R `updateOracle_rejects`
BufferAndInsPromises: w143/Payments `claim_books`, `claim_rejects`
AllPromises: bundle of its sentences
SetMatcherOwnerOnly: weaker: R `matcher_owner_only`; no two-account call that clears the matcher
SetMatcherRejectsUnsigned: R `matcher_rejects_unsigned`
StartWindDownRejectsFresh: R `startWindDown_rejects`
DepositPromises: bundle of its sentences
DepositWorks: weaker: w143/Payments `dep_works`; exactly seven accounts
Genuine: frame: a word of the other sentences, said by w143/Payments `dep_goalGetsIt`
OnlyWithPermission: w143/Payments `dep_onlyWithPermission`
TheDexCounts: weaker: w143/Payments `dep_goalGetsIt`; the DEX record holds no sums any more, so nothing counts there
TheMoneyIsThere: w143/Payments `dep_money`
ExactlyAnEmptyPortfolio: weaker: w143/Cranks `exactlyAnEmptyPortfolio` with `NewPfl.Effect` (all 8 places empty); the
  bytes that no field covers (4 to 7 of the header, 2 to 7 of a place) are not said to be zero
GenuineDex: w143/Cranks `genuineDex`
InitPortfolioPromises: bundle of its sentences
InitWorks: weaker: w143/Cranks `initWorks`; the portfolio account signs too; exactly three accounts and one byte
NeverOverwrites: w143/Cranks `neverOverwritesOwnerSigned`
OwnerSigned: w143/Cranks `neverOverwritesOwnerSigned`
CoreBucketVaultLedger: weaker: H `vault_reached`, `vault_falls` (NOT compiled); no five sums in the DEX record
PflMarginHeaderLedger: weaker: H `sums_reached` (NOT compiled); reached chains only
WithdrawCollateralIMReachable: H `sums_reached` (NOT compiled) with w143/Op7Open `marks`
LiquidateDslPromises: bundle of its sentences
LiquidateKeepsOtherLegs: weaker: L `onlyTheTarget`, `otherLocks`; Op 12 settles the whole portfolio
LiquidateMode0BankruptcySafety: weaker: L `onlyBankrupt`, `waterfall`, `sideCut`, `closingMoney`; no fee to anybody
LiquidateMode1TakeoverAndPartial: weaker: L `takerConsents`, `takerCovered`, `onlyTheTarget`, `marketKept`,
  `moneyAndFrame`; the fee is not a token payment (see L's header)
LiquidateRejectsHealthyOrStale: weaker: L `healthyRefused`, `fullLockStays`, `onlyActiveAndYoung`; three fifths instead
  of half, and no rule against taking the healthy side of a hedge
LiquidateRejectsInvalid: weaker: L `takerConsents`, `onlyActiveAndYoung`; a broke position of a winding-down market is
  closed; there is no fee account that could be the vault
OnlyTheNamedKey: w143/Payments `pot_key`
OnlyThisPotPays: weaker: w143/Payments `pot_onlyThisPotPays`; no sums in the DEX record
PotsPromises: bundle of its sentences
ExactPayout: weaker: w143/Payments `pot_works`, `pot_tokensArrive`, `pot_money`; classic SPL Token only (Token-2022 is
  left for later, decided), no sums in the DEX record
PotsExact: as ExactPayout
RiskGatedLegOp.mp_of_ok: frame: a lemma about the definition `RiskGatedLegOp`, which goes; says nothing of the program
RiskGatedLegOp.mpr_of_gate: frame: the same
RiskGatedLegOp.ofExitStepIff: frame: the same
RiskGatedLegOp.prefix_of_ok: frame: the same
RiskGatedLegOp.toExitStepIff: frame: the same
RefreshLegRejectsResolved: weaker: no theorem; a resolved market no longer makes a refresh refuse (other data bytes are still
  refused: O `refresh_old` gives the one byte)
RefreshLegSafetyAndFrame: weaker: O `refresh_old`
TradeAndLiqPromises: bundle of its sentences
TradeAuthSolvencyAndFrame: weaker: T `op11_old`
TradeRejectsUnsignedOrAliased: weaker: T `op11_refused`
TradeWithMatcherAuthSolvencyAndFrame: weaker: T `op23_old`
TradeWithMatcherRejectsUnsignedOrBadMatcher: weaker: T `op23_refused`
ClaimResolvedPayoutAndSolvency: weaker: w143/BackwardSafety `claim_exact`, `claim_once`; no sums in the DEX record
ClaimResolvedRejectsNonResolved: R `claim_rejects`
ClearDeadLegRejectsResolved: R `clear_rejects`
ClearDeadLegSettlesAndClears: weaker: O `clear_old`; said in a `Sane` DEX
ResolveMarketRejectsInvalid: R `resolve_rejects`
ResolveMarketTransitions: weaker: w143/End `resolveMarket_effect`, w143/Owner `sweep_same`; no sums in the DEX record
WindDownPromises: bundle of its sentences
WithdrawCollateralBooksAndOwner: weaker: w143/Op7Open `books`; no sums in the DEX record
WithdrawCollateralIMAtCurrentMarks: w143/Op7Open `marks`
WithdrawCollateralRejectsUnsigned: w143/Op7Open `unsigned`
-/
