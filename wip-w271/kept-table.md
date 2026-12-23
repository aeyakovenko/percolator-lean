# Core operations against `Kept` (Percolator/Core/Proofs/Kept.lean), 2026-12-23

`Kept` carries Never 2a, 2b, 2c, 4 and Headline 4e into the history step. An operation is done here when its lemma is in
`Proofs/NeverStep.lean`. Remove this folder before landing.

| Op | Name | Handler with text and proofs | Lemma for `Kept` |
|---|---|---|---|
| 0 | create a DEX | waits (draft InitDexNew.lean, wmain) | waits |
| 2 | create a market | in work, branch core-op2 (first part proved) | waits |
| 4 | price update | text on wrip-cranks, no handler yet | waits |
| 5 | open a portfolio | core-landing (`InitPortfolio`); wrip-cranks has a second one (`NewPfl`) | proved for `InitPortfolio`; ask which one is wired |
| 6, 8, 24 | pay in: money, insurance, buffer | core-landing (`Deposit`); wmain's `PayIn` on core-386-wmain | proved for `Deposit`; again if `PayIn` replaces it |
| 7 | withdraw money | branch core-op7 (finishing) | missing when core-op7 is on the base |
| 9, 25 | pay out insurance, buffer | core-landing (`Pots`); wmain's `PotPayout` | proved for `Pots`; again if `PotPayout` replaces it |
| 10 | refresh | core-landing | proved (`portfolio_kept`, funded accounts) |
| 11 | trade | calculation only | waits |
| 12 mode 0 | close broke positions | core-landing | proved (`portfolio_kept`) |
| 12 mode 1 | takeover | calculation only (`Impl/Takeover.lean`) | waits |
| 13 | clear a dead position | core-landing (`ClearPosition`, own entry) | HANDLER READY, lemma missing: next |
| 14 | start the wind-down | wrip-cranks (`WindDown`, not wired) | ready, lemma missing |
| 16 | resolve | core-landing | proved |
| 17 | claim | core-landing | proved |
| 19 | close a portfolio | core-landing-wrip (`ClosePfl`) | ready, lemma missing; `Kept` needs a case "closed, was empty" |
| 21 | claim the reward | wmain's `ClaimReward` on core-386-wmain | ready, lemma missing |
| 22 | name a matcher | core-landing-wrip (`Matcher`) | ready, lemma missing |
| 23 | trade with a matcher | old handler only | waits |
| 26 | close a market | core-landing-wrip (`CloseMkt`) | ready, lemma missing; same new case; needs "resolved means lent = 0" |

1, 3, 15, 18, 20 are retired numbers. "Funded accounts": `Kept` lemmas may ask that the accounts of the call hold SOL.
