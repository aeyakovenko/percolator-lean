/-!
The 59 statements of the old `Core/Audit` pages that go at the switch, and where each one stands.

`F` = `OldRefusedRows.lean`, `refresh_reached` = `OldReachedRows.lean`, `H` = `OldHistoryRows.lean`, `W` =
`OldWithdrawRows.lean`, `R` = `OldRejectRows.lean`, `O` = `OldOtherRows.lean`, `T` = `OldTradeRows.lean` (all compiled
on core-386-wwalk-table 32d3a3e7). `w143/X` = `wip-w143/derive/X.lean` on origin/w143-derive 35c2ee96, `L` =
`wip-wrip/derive/OldLiq.lean`; these two compiled on 7bc6af9b and take the new pages' sentences as premises, which the
page proofs give. `open` = no theorem yet, or with the user.

Written down as accepted in protected-files.md: a signed trade with all quantities 0 succeeds; the refresh with data
byte 2 (the probe) is gone.

In place of the old `dexSolvent` and DEX sums (no exchange-wide totals on chain any more): `VaultCovers` on every
history, `Audit.Headline.StaysSane`, proved as `Proofs.Never.staysSane` (`H` `vault_reached`), where no outsider signs
for the vault.

AdminAndOraclePromises: frame: a bundle of rows of this list, stands or falls with them: InitDex (derived by w185),
  UpdateOracle,
  CreateMarket, CloseAccount
CloseAccountAuthAndRentReturn: weaker: w143/Owner `closePortfolio_effect`, `op19_closeAccount`, `closeMarket_effect`;
  the rent goes to the owner (accepted) or to the account the market names; no signature of an authority to close a
  market (Op 26, accepted 2026-12-24)
CloseAccountRejectsUnauthorizedOrNonEmpty: replaced by decision: anybody may close a resolved, completely empty market
  (Op 26, accepted 2026-12-24); the rest is R `closePortfolio_rejects`, `closeMarket_rejects`
CreateMarketInitAndDexId: weaker: w143/Op2Open `initAndDexId`; no cut factors (decided) and no sums in the DEX record
CreateMarketRejectsBadParams: w143/Op2Open `rejectsBadParams`
UpdateOracleRejectsUnauthorizedOrSameSlot: R `updateOracle_rejects`
BufferAndInsPromises: frame: a bundle of the reward and buffer sentences: w143/Payments
  `claim_books`, `claim_rejects`, `claim_flow`, `claim_works`
AllPromises: frame: a bundle of rows of this list, stands or falls with them: the Core rows
SetMatcherOwnerOnly: weaker: R `matcher_owner_only`; no two-account call that clears the matcher
SetMatcherRejectsUnsigned: R `matcher_rejects_unsigned`
StartWindDownRejectsFresh: R `startWindDown_rejects`
DepositPromises: frame: a bundle of rows of this list, stands or falls with them: the Deposit rows
DepositWorks: weaker: w143/Payments `dep_works`; exactly seven accounts
  accepted (team-lead): extra accounts are refused; accounts, data and layouts may change and there is no backward
  compatibility
Genuine: frame: a word of the other sentences, said by w143/Payments `dep_goalGetsIt`
OnlyWithPermission: w143/Payments `dep_onlyWithPermission`
TheDexCounts: weaker: w143/Payments `dep_goalGetsIt`; the DEX record holds no sums any more, so nothing counts there
  accepted (team-lead): the DEX stores no totals
TheMoneyIsThere: w143/Payments `dep_money`
ExactlyAnEmptyPortfolio: weaker: w143/Cranks `exactlyAnEmptyPortfolio` with `NewPfl.Effect`: every field is zero (all 8
  places empty); only the unused bytes (4 to 7 of the header, 2 to 7 of a place) are not spoken of
  accepted (team-lead): unused bytes are nobody's promise
GenuineDex: w143/Cranks `genuineDex`
InitPortfolioPromises: frame: a bundle of rows of this list, stands or falls with them: the InitPortfolio rows
InitWorks: weaker: w143/Cranks `initWorks`; the portfolio account signs too; exactly three accounts and one byte
  accepted (team-lead): the portfolio's key signs when it is set up, which also keeps others from taking the account;
  accounts, data and layouts may change and there is no backward compatibility
NeverOverwrites: w143/Cranks `neverOverwritesOwnerSigned`
OwnerSigned: w143/Cranks `neverOverwritesOwnerSigned`
CoreBucketVaultLedger: weaker: H `vault_reached`, `vault_falls`; no five sums in the DEX record
PflMarginHeaderLedger: weaker: H `sums_reached`; reached chains only
  accepted (team-lead): histories instead of any state, as everywhere
WithdrawCollateralIMReachable: W `withdraw_leaves_initial_margin` (premise: a reached chain)
LiquidateDslPromises: frame: a bundle of rows of this list, stands or falls with them: the Liquidate rows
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
  accepted (team-lead): the DEX stores no totals
PotsPromises: frame: a bundle of rows of this list, stands or falls with them: the Pots rows
ExactPayout: weaker: w143/Payments `pot_works`, `pot_tokensArrive`, `pot_money`; classic SPL Token only (Token-2022 is
  left for later, decided), no sums in the DEX record
  accepted (team-lead): the DEX stores no totals; classic SPL Token only for now
PotsExact: frame: a bundle, stands or falls with ExactPayout
RiskGatedLegOp.mp_of_ok: frame: a lemma about the definition `RiskGatedLegOp`, which goes; says nothing of the program
RiskGatedLegOp.mpr_of_gate: frame: the same
RiskGatedLegOp.ofExitStepIff: frame: the same
RiskGatedLegOp.prefix_of_ok: frame: the same
RiskGatedLegOp.toExitStepIff: frame: the same
RefreshLegRejectsResolved: weaker: no theorem; a resolved market no longer makes a refresh refuse
  (other data bytes are still refused: O `refresh_old` gives the one byte)
RefreshLegSafetyAndFrame: weaker: O `refresh_old` with `refresh_reached`
TradeAndLiqPromises: frame: a bundle of rows of this list, stands or falls with them: the Trade and Refresh rows
TradeAuthSolvencyAndFrame: weaker: T `op11_old`, premise from F `op11_reached`
TradeRejectsUnsignedOrAliased: weaker: F `op11_unsigned_refused` (every chain), `op11_price_refused` (reached chains);
  a price above the maximum in a market with quantity 0 is ignored
TradeWithMatcherAuthSolvencyAndFrame: weaker: T `op23_old`, premise from F `op23_reached`
  accepted (team-lead): the user's yes to all 3: an executable matcher is not promised
TradeWithMatcherRejectsUnsignedOrBadMatcher: weaker: F `op23_refused` (every chain); `executable = false` is no
  refusal
  accepted (team-lead): the user's yes to all 3: an executable matcher is not promised
ClaimResolvedPayoutAndSolvency: weaker: w143/BackwardSafety `claim_exact`, `claim_once`; no sums in the DEX record
ClaimResolvedRejectsNonResolved: R `claim_rejects`
ClearDeadLegRejectsResolved: R `clear_rejects`
ClearDeadLegSettlesAndClears: weaker: O `clear_old`, premise from O `clear_reached` (reached chains)
  accepted (team-lead): refresh first in the same transaction, the page says so
ResolveMarketRejectsInvalid: R `resolve_rejects`
ResolveMarketTransitions: weaker: w143/End `resolveMarket_effect`, w143/Owner `sweep_same`; no sums in the DEX record
WindDownPromises: frame: a bundle of rows of this list, stands or falls with them: the WindDown rows
WithdrawCollateralBooksAndOwner: weaker: w143/Op7Open `books`; no sums in the DEX record
  accepted (team-lead): the DEX stores no totals
WithdrawCollateralIMAtCurrentMarks: w143/Op7Open `marks`
WithdrawCollateralRejectsUnsigned: w143/Op7Open `unsigned`
-/
