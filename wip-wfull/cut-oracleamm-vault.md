# If OracleAmm and Vault are absent from main for a while

As of percolator-lean main 0f7781aa. From the import graph and by reading, no build. Nothing was changed. Lines are Lean lines unless a file is named.

| | OracleAmm | Vault |
|---|---|---|
| Own files | 29 files, 13,580 lines | 68 files, 47,439 lines |
| of these planned to go anyway | 12,351 | 28,523 |
| of these protected | 307 (TypedOracleAmmSpecs) | 11,797 (PromiseVaultPayFwd, PromiseVaultDelayedExitFwd) |
| of these new or shared, saved on a branch | 922 | 7,119 |
| Other programs whose code needs it | Vault only | none by import |
| Operations that need no port before the switch | 4 | 10 |

**Order:** OracleAmm cannot leave before Vault. PercolatorVault.lean and four more Vault files import it directly.

## 1. Outside of OracleAmm
- **Vault:** the old program, and new parts: Pause, Reopen, SetVaultMatcher (2,448 lines in 11 files) read the context of the Oracle AMM or call its operations 3 and 4. If OracleAmm goes for good, a vault needs another market maker that can be told to stop, or these three operations are designed again.
- **PropAmm and Limit:** only the shared file Matchers/Impl/Common.lean and the lists of all matchers name it (also on limit-277 and propamm). Remove its section.
- **Old proof files that import it directly:** MatcherCalleeContract (948), PromiseCompanionFootprints (701), PromiseRewardAndOracles (340), ProgramInstancesMatchersCpiWitness (104). Two lists: TypedCertifiedIndex, TypedHygieneCheck.
- **Protected, partly:** AbstractCompanionSuite, TypedCompanionFixes (feed age of an AMM slot in a vault).

## 2. Outside of Vault
- **Incentives (new program):** imports nothing of Vault. It decodes the bytes of a vault receipt itself (target kind 0). Without Vault this kind has no receipts; the program does not have to change. Its proof file does: AbstractIncentivesSpecs imports PercolatorVault to prove that both sides agree on the layout of a receipt. Keep that layout in a small file, or this sentence waits for the return of Vault. Kinds 1 and 2 (insurance, buffer) stay.
- **Reward, Insurance, Governance, oracles, Core:** no dependency found. Core's takeover still works, any trader can take over.
- **Old proof files that import it directly:** Promise6ProgCompiledRefinement (1,343), Simd0460Safety (655), Promise6ProgCompanionSteps (574), ExitStepReadback (431), ExitStepQueueInstances (294), TypedVaultCpiForward (241), ExitStepWitnesses (143), VaultAmmExitTrigger (44), VaultRedemptions (43). The first and Simd0460Safety also speak of other programs. Lists: PromiseMasterIndex, TypedCertifiedIndex.
- **Protected, partly:** AbstractCompanionSuite, AbstractIncentivesSpecs (also on incentives-swap: it proves that the program reads a vault receipt where Vault stores it, lines 140 to 153), PromiseCompBackwardSafety, TypedCompanionFixes.
- **Promises that are absent from main meanwhile:** INVARIANTS rows 20 (vault shares never lose value), 21 (10% / 20% margin limits), 22 (who may take over for a vault), 23 (a queued LP gets out). Of the new sentences: Queue, Payout, Pause, Reopen, Requests, SetVaultMatcher, all proved and on main today. Keep them on a branch.

## Runner tests (rough, by names in the text of each test)
- boring_tests.rs has 22,357 lines. Functions that name only the Oracle AMM: 1,963. Only Vault: 1,684. Both: 7,662.
- This is NOT what can go. Many of these tests check Core and use the AMM or a vault only as the other side of a trade (examples: test_28 kill suite, test_43, test_57). They need another matcher, or Core loses tests.
- main.rs has one function `main` of about 4,000 lines that runs both programs in between everything else.
- build-and-test.sh builds and passes both programs; ops_table.py, check_docs.py, OPS.md, README, ARCHITECTURE name them.

## 3. What gets earlier
Falls away before the switch:
- no. 3: the vault half (tokens arrive through the real Core).
- no. 6: the OracleAmm part. The PropAmm part stays.
- Written, not proved: the new texts for InitVault, deposit, withdrawal and takeover of a vault.

Stays, and decides the date: no. 1 (InitDex), no. 4, no. 5, the insurance half of no. 3, and Core's own trade (11, 23), takeover (12), price update (4). So the cut removes 14 operations, but it does not shorten Core's own list.
