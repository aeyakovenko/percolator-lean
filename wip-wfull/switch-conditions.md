# Conditions for the switch to the new Core (kept by wfull)

The switch lands only when all of these hold. All open on 2026-12-23.

1. **Old promises:** every row of `custody-exit-promises.md` and `protected-files.md` is on main and derived, or its loss is accepted by the user.
2. **No read of old Core records:** every row of `core-reads-outside-core.md` (w185) is done, and `Percolator/Layout.lean` no longer declares `MktOff`, `DexOff`, `PflOff`, `LegOff`, `Market`, `Dex`, `PortfolioHeader`, `Leg`. A program that reads old offsets builds and certifies and is wrong; without the names it does not compile. Core's own new pages have two checks from wrip (`scripts/check_new_core_imports.py`, `check_new_core_words.py`, branch wrip-table); both must report 0.
3. **Offsets written as plain numbers:** neither the compiler nor that list finds them. Each owner checks their own programs, the runner tests and the scripts, and says so here. `scripts/check_new_core_words.py` with the old-size rule (branch wrip-words 06fd4fa3) is merged and green. On 2026-12-23 it is red on 1433 lines in 95 files (Insurance, Reward, matchers, oracles; the Vault leaves); the count has to fall to 0.
4. **Tests:** those of `wfull-sim/tests-at-the-switch.md` are in, the callers of Op 2 use wpin's `new_market.rs` (last section there, branch wpin-never e4acdc0d; about 173 places), and the runner and cargo tests are green with all programs against the new Core.
5. **`Incentives/Proofs/CoreRely.lean` and `Verify/HandlerExternal`** go only when Core's history sentences of core-headline are on main (wwords).
6. **Full build green** on the commit of the switch, with all programs certified.
7. **No sentence without a theorem:** every sentence of `Core/Audit/Headline.lean` and `Never.lean` has a theorem, and that theorem has no premise left open; a sentence that cannot be proved is taken out. Taking one out is a loss if an old promise rests on it, and then the user decides first (point 1). Open on 2026-12-23, from wrecord (w271 has the same list; not checked by me):
   - no theorem: `NobodyTakesWhatIsCovered`, `Untouched`, `PaysOnlyItsOwn`, `BufferPaysOnlyPriceRisk`, `LentInsuranceComesBack`, `LockStaysWithUnits`, `VaultFallsOnlyForSigners`, `DexesAreApart`;
   - a premise not discharged: `AMarketStaysUntilItHasEnded`, `InsuranceFallsOnlyByItsKey`, `OnlyMeTakesOutAndNamesAMatcher`.
   - none of the eleven can simply be taken out. Rows of `protected-files.md` or `custody-exit-promises.md` rest on `NobodyTakesWhatIsCovered`, `PaysOnlyItsOwn`, `BufferPaysOnlyPriceRisk`, `LentInsuranceComesBack`, `VaultFallsOnlyForSigners`, `InsuranceFallsOnlyByItsKey`; rows of INVARIANTS have their new place in `OnlyMeTakesOutAndNamesAMatcher` and `Untouched` (4), `AMarketStaysUntilItHasEnded` (3), `LockStaysWithUnits` (15), `DexesAreApart` (17), see `wip-wrecord/invariants-rows.md` on branch propamm.
8. **Axioms:** one check reads every declaration of every `Percolator` module after the build and finds only `propext`, `Classical.choice`, `Quot.sound` (`scripts/AxiomAudit.lean`, on main since 2af7f078, run by `build-and-test.sh`; on de71b8a9 it found nothing else). `TypedHygieneCheck` reads only `Percolator.Verify` and the kernel specs.
9. **The three old texts:** ARCHITECTURE, PROOFS and INVARIANTS go in the switch commit (the lead's yes); wrecord writes the lines that stay and repairs `check_docs` and `check_certified_artifacts`. Tell wrecord when the switch commit is being prepared.
10. **Bytes past an account's end:** `Verify/IgnoresBehind` lists Core 0, 2, 4, 5, 14 and 22 for the new Core (w140). Only then may `Simd0460Safety` and `Simd0460DslSafety` go (user, 2026-12-23).

Point 4 is w143's (branch w143-runner). The tests that still wait are in the section "Still needed" of `old-tests.md` (91aff563), sorted by what they wait for: takeover, Op 23, other programs, proofs. An old test goes only when all its lines there are done. The stories of Op 23 need `build/propamm.so` (`Percolator.PropAmm.entry`, branch propamm): `build-and-test.sh` has to build it at the switch. The same for `build/test_matcher.so` (`Percolator/TestMatcher.lean`, w143), which replaces `evil_matcher.so`: that program leaves with the old Core at the switch, not before, and the lead tells the user first. It is named in `Percolator.lean`, `PromiseCertifiedForward`, `TypedCertifiedIndex`, `build-and-test.sh`, `check_docs.py`, `svm-runner/src/main.rs`, README and OPS.md. What becomes of each of the 109 old tests: `w143-notes/old-tests.md`; each line is compared with its test before the test goes. The new stories stand on `svm-runner/src/world.rs`. 15 of them pass on a trial build with wsteps' trade, without `--certify`; they have to pass again on the certified program with the real trade row. Still missing there: tests 1, 4 and 5 (takeover) and 7 (Op 23).
In that list, before the switch: the section "Still needed" is empty, and no line of the table of real bugs says "NOT YET" or "IT IS BACK". Open there on 2026-12-23:
- #56 item 10 is back in the new Core: closing a dead position ends a healthy market. w185 changes the rule and sentence 14 (`Portfolio.OthersInTheMarket`); w143's story then demands that the market stays open.
- Not covered until Op 12 mode 1 has its row: #265, #338, #107 and the "in time" half of #336.
- Stories of Op 23 and of a full close against dust: #56 item 8, #236, #237.

Old Core files that leave with the switch, from wrecord on 2026-12-23, by reading, nothing derived:
- `Core/Audit/Money` (`Backed`, `Balanced`): `Accounts.VaultCovers`, `MoneyBooked`.
- `Core/Audit/Withdraw` (seven vault operations: books, signer, frame, token transfer, refusals, exact totals, initial margin of Op 7): `PayIn`, `WithdrawCollateral`, `PotPayout`, `ClaimReward`, `Accounts.SumsExact`; the Token-2022 half ends (user).
- `Core/Abi/Core.lean`: only `#guard` runs of Ops 14 and 22 on the old entry point; tests, no promise.
- `Verify/AdlDustBoundary`: one rounding example of the old deleveraging, no promise; goes with its imports in `Percolator.lean` and `TypedHygieneCheck`, and then `Core/Audit/Vocabulary` too.
- `AbstractCensorshipBounds`, the four `_tight` theorems: `Headline.MarginCoversMoves` (c) says since 2bc83c62 (core-landing) that the four windows are exact (`CoversExactly`).
The root does not build at core-landing 058730d8: `Insurance/Impl/{Deposit,Forfeit,Request}Dsl` import `Percolator.Core.Records`, which is not there. On w185-insall `DepositDsl` already imports `Percolator.Records`; the merge of that branch has to clear all three.

## Not a condition

- #336, a hedge while the losers have not paid yet: others pay for a loss that the owner's gains cover. Main does the same. Decided by the user on 2026-12-23: only a WARNING at sentence 12, a rule later if at all (percolator-lean#409).
- Vault and OracleAmm: gone from main since 6d428d8e (w143), so their rows in the other lists fall away.
