# Percolator Core Formal Audit Guide (`Percolator.Core`)

This audit guide documents the formally verified promises for **`Percolator.Core`** — the core cross-margin perpetuals exchange program (`21` live opcodes + dead-opcode rejection) — stated directly over the **real compiled `Percolator.Core.dispatch`** and **`Percolator.Core.entrypoint`**.

- **Declarative DSL Handlers (`handler = model`, READ THIS — 21/21 ALL Live Core Ops!):**
  - [`Percolator/Core/Impl/Core.lean`](Impl/Core.lean) — Op 14 (`startWindDownHandler`) and Op 22 (`clearMatcherHandler`, `bindMatcherHandler`) on `VerifiedHandlerEv` (`DeclEvent.silent`, zero `sol_log_64` overhead)
  - [`Percolator/Core/Impl/SimpleOpsDsl.lean`](Impl/SimpleOpsDsl.lean) — Ops 5, 16, 19 (`initPortfolioHandler`, `resolveMarketHandler`, `closeAccountHandler`) on `VerifiedHandlerEv` / `VerifiedHandlerNEv 2` / `VerifiedCloseHandlerSilent` (zero `sol_log_64` overhead)
  - [`Percolator/Core/Impl/AdminOpsDsl.lean`](Impl/AdminOpsDsl.lean) — Ops 4, 13, 17 (`updateOracleHandler`, `clearDeadLegHeaderQuery` + `clearDeadLegOpenQuery` + `clearDeadLegCloseHandler`, `claimPayoutHandler`) on `VerifiedHandlerEv` / `VerifiedHandlerNEv 2` / `VerifiedHandlerNEv 3` (`DeclEvent.silent`, `DslArith`, `DslBranch`, `DslMultiWrite`)
  - [`Percolator/Core/Impl/InitOpsDsl.lean`](Impl/InitOpsDsl.lean) — Ops 0, 2 (`initDexCheckHandler`, `initDexWriteHandler`, `createMarketValidateHandler`, `createMarketInitHandler`, `createMarketCopyAuthHandler`) on `VerifiedHandlerEv` (`DeclEvent.silent`)
  - [`Percolator/Core/Impl/Cash.lean`](Impl/Cash.lean) — Ops 6, 8, 24 (`depositCollateralHandler`, `depositInsuranceHandler`, `depositBufferHandler`) on shared `Query.CpiUpdate2` + `SplTransferCall` + `DslArith.pubkeyEq4`
  - [`Percolator/Core/Impl/VaultPayoutsDsl.lean`](Impl/VaultPayoutsDsl.lean) — Ops 9, 25, 21 (`withdrawInsuranceHandler`, `withdrawBufferHandler`, `claimRewardHandler`) on shared `Query.CpiUpdate2` `payoutHandler` + PDA `SplTransferCall` + `DslArith.pubkeyEq4`
  - [`Percolator/Core/Impl/Withdraw.lean`](Impl/Withdraw.lean) — Op 7 (`withdrawCollateralHandler`) on `VerifiedCpiHandler2` + `SplTransferCall`
  - [`Percolator/Core/Impl/TradeDsl.lean`](Impl/TradeDsl.lean) — Op 10 (`handleRefreshLegDsl`) and Op 11 (`handleTradeDsl`) on `DslGenericEntry` + `DslLoop.SlotTable` + `DslArith` + `DslBranch` + `DslTrailAndMatcher` (`dup_of` role 5→3)
  - [`Percolator/Core/Impl/TradeMatcherDsl.lean`](Impl/TradeMatcherDsl.lean) — Op 23 (`tradeWithMatcherEntry`) on `DslTrailAndMatcher` + `tradeMatcherHeaderQuery` + matcher CPI
  - [`Percolator/Core/Impl/LiquidateDsl.lean`](Impl/LiquidateDsl.lean) — Op 12 (`handleLiquidateDsl`) wiring live DSL prefix/check/CPI helpers (`unpackLiq7Flat`, `checkLiqStateDsl`, `checkLiqCustodyDsl`, `checkLiqMode1Dsl`, `runLiqFeeCpi`)
- **Compiled Program Wiring & Shared Kernels (0 imperative top-level ops remaining):**
  - [`Percolator/Core/Dispatch.lean`](Dispatch.lean), [`Percolator/Core/SimpleOps.lean`](SimpleOps.lean), [`Percolator/Core/VaultOps.lean`](VaultOps.lean), [`Percolator/Core/TradeAndLiqOps.lean`](TradeAndLiqOps.lean), [`Percolator/Core/Kernels.lean`](Kernels.lean)
- **Audit Promises & Paired Non-Vacuity Witnesses (READ THIS — 40/40 promises, 21/21 live Core ops + C13/C14 ledgers):**
  - [`Percolator/Core/Audit/Core.lean`](Audit/Core.lean) — Ops 14, 22 (`RefinesEv` direct refinement to `Impl` + permissionlessness/owner-auth) + master `AllPromises` bundle
  - [`Percolator/Core/Audit/Vocabulary.lean`](Audit/Vocabulary.lean) — the shared words of the promises: transaction inputs, legs, DEX money, margin formulas, matcher rules, account records
  - [`Percolator/Core/Audit/Withdraw.lean`](Audit/Withdraw.lean) — Shared vault audit combinators (`VaultTransferPromise`, `VaultRejectPromise`, `VaultBookNV`, `VaultRejectNV`, `RefinesEv`) + Op 7 (`WithdrawCollateral`)
  - [`Percolator/Core/Audit/Deposit.lean`](Audit/Deposit.lean) — Ops 6, 8, 24 (`DepositCollateral`, `DepositInsurance`, `DepositBuffer`): eight sentences about one call, the same for all three
  - [`Percolator/Core/Audit/BufferAndIns.lean`](Audit/BufferAndIns.lean) — Op 21 (`ClaimReward`)
  - [`Percolator/Core/Audit/AdminAndOracle.lean`](Audit/AdminAndOracle.lean) — Ops 0, 2, 4, 19 (`InitDex`, `CreateMarket`, `UpdateOracle`, `CloseAccount`)
  - [`Percolator/Core/Audit/InitPortfolio.lean`](Audit/InitPortfolio.lean) — Op 5 (`InitPortfolio`): seven sentences about one call
  - [`Percolator/Core/Audit/Pots.lean`](Audit/Pots.lean) — Ops 9, 25 (`WithdrawInsurance`, `WithdrawBuffer`): seven sentences about one call, the same for both pots
  - [`Percolator/Core/Audit/PotsExact.lean`](Audit/PotsExact.lean) — Ops 9, 25: the exact payment statement, also for Token-2022
  - [`Percolator/Core/Audit/WindDown.lean`](Audit/WindDown.lean) — Ops 13, 16, 17 (`ClearDeadLeg`, `ResolveMarket`, `ClaimResolved`)
  - [`Percolator/Core/Audit/TradeAndLiq.lean`](Audit/TradeAndLiq.lean) — Ops 10, 11, 23 (`RefreshLeg`, `Trade`, `TradeWithMatcher` — 6 promises + 6 `*NV` in `TradeAndLiqPromises`)
  - [`Percolator/Core/Audit/LiquidateDsl.lean`](Audit/LiquidateDsl.lean) — Op 12 (`Liquidate`: `LiquidateMode0BankruptcySafety`, `LiquidateMode1TakeoverAndPartial`, `LiquidateRejectsInvalid`, `LiquidateRejectsHealthyOrStale` + 4 paired `*NV` witnesses)
  - [`Percolator/Core/Audit/Money.lean`](Audit/Money.lean) — the money that a DEX owes is in its vault (`Backed`), and what an instruction promises for it (`Balanced`)
  - [`Percolator/Core/Audit/Ledger.lean`](Audit/Ledger.lean) — Audit reachable-state inductive (`CoreAuditReachable`, carried `auditLedgerFunds` with zero per-step `VaultLive`), cross-op ledger promises C13 (`CoreBucketVaultLedger`, classic-SPL scope, `runCoreWithCpi` + `CpiPolicyAgave` + `token2022CpiIsolated` covering all 21 ops including Op 23 matcher CPIs), C14 (`PflMarginHeaderLedger`), and unconditional P6 on reachable states (`WithdrawCollateralIMReachable`, composing C14 directly into Op 7 with zero `pflTotalsExact` or `VaultLive` premise); multi-step Genesis-to-trace safety and concrete witnesses (5-step Genesis, active-leg, `.externalNonSpl`, Op 12 `Liquidate`, non-vacuous Op 23 `TradeWithMatcher`, and Token-2022 170B ATA) in [`CoreGenesisLedgerTrace.lean`](../Verify/CoreGenesisLedgerTrace.lean), [`CoreGenesisTraceWitness.lean`](../Verify/CoreGenesisTraceWitness.lean), and [`CoreGenesisTraceExtraWitness.lean`](../Verify/CoreGenesisTraceExtraWitness.lean), [`CoreGenesisTraceOp23Witness.lean`](../Verify/CoreGenesisTraceOp23Witness.lean)
- **Executable ABI Tests (real `Percolator.Core.entrypoint` `#guard`s):**
  - [`Percolator/Core/Abi/`](Abi/) (`Core.lean`, `BufferAndIns.lean`, `AdminAndOracle.lean`, `WindDown.lean`, `TradeAndLiq.lean`, `Fixtures.lean`)
- **Audit Surface Gate & Hygiene Check:** [`Percolator/Core/Check.lean`](Check.lean)
- **Kernel-Checked Proofs (machine-verified, no human read needed):** [`Percolator/Core/Proofs/`](Proofs/) and [`Percolator/Verify/`](../Verify/)

---

## Reading Lean as a Rust Engineer (2-Minute Primer)

You do **not** need to read `Proofs/*.lean` to audit what `Percolator.Core` guarantees. Human audit covers only `Impl/*.lean`, `Audit/*.lean`, the remaining imperative handlers (`SimpleOps.lean`, `VaultOps.lean`, `TradeAndLiqOps.lean`), and the named trust assumptions below:

| Lean syntax | Rust mental model |
|---|---|
| `def MyPromise : Prop := ...` | A formal specification / security property (a type whose inhabitants are proofs). |
| `theorem my_proof : MyPromise := ...` | A kernel-checked compile-time proof that `MyPromise` holds for **all** inputs. |
| `∀ x, P x` / `∃ x, P x` | Exhaustive over all 2⁶⁴ inputs (`∀`) / concrete satisfying fixture (`∃`). |
| `coreOk c pid ms sg ix = true` | Transaction succeeded under the real `Percolator.Core.dispatch` with `defaultCpiHandler`. |
| `runCore c pid ms sg ix` | Committed post-transaction `Chain` (equals `c` on error, committed writebacks on `.ok`). |
| `RefinesEv h idx ms sg ix` | Exact `Contract.Outcome` equivalence between real `Percolator.Core.dispatch` and the declarative `VerifiedHandlerEv` model `h` (success commit and error rollback; exact numeric error codes are outside `Outcome`). |
| `*NV` (Non-Vacuity Witness) | A proved integration test (`∃ c ..., ...`) showing every promise's preconditions are satisfiable on a real concrete transaction (prevents `False → anything` vacuous proofs). |
| `#core_audit_check Percolator.Core` | Compile-time checker enforcing import isolation, SDK reach whitelist, 1-to-1 promise/NV pairing, and exact LOC accounting (plus informational `DEAD IMPL`/`DEAD PROOFS` reporting). |
| Reproduce locally | `lake build --wfail Percolator.Core.Check` |

---

## Trade-only sibling-gain credit (`#342`)

Ops 11 and 23 may cover an initial-margin shortfall with the funded share
`floor(min(posPnl, P+) * min(R, P+) / P+)` of each gain on a market other than the traded one
(`P+ = totalPosPnl`, `R = realizedPool`), zero when the market is stale, in wind-down or resolved
([`Kernels.requireTradeIm`](Kernels.lean)). Every open leg still needs `lockedMm >= cachedMm` from realized capital.
Op 7 (withdraw) and Op 12 (liquidate) do not call it. The audit statements conclude only the looser
`pflTradeImOk` (`totalIm <= capital + totalLockedMm + pending posPnl`). The funded and freshness bounds are the
kernel theorems `fundedLegPnl_le`, `fundedLegPnl_le_pool` and `creditedLegPnl_stale` in
[`AbstractTradeAndLiqSpecs`](../Verify/AbstractTradeAndLiqSpecs.lean).

Deployment note: this changes the certified bytes, so it ships under new program IDs like any Core change.

---

## Audit Surface Metrics (`#core_audit_check Percolator.Core`)

Measured by [`Percolator/Core/Check.lean`](Check.lean) on `lean-svm@3908d6de`:

| Metric | Before (`461d829e`) | After (21/21 DSL) | Delta | Notes |
|---|---:|---:|---:|---|
| `Impl` (DSL specs) | `377` | `1,650` | `+1,273L` | All 21/21 Core ops now in `Impl/` (`Core`, `SimpleOpsDsl`, `AdminOpsDsl` `272L`, `InitOpsDsl` `262L`, `Cash`, `VaultPayoutsDsl`, `Withdraw`, `TradeDsl`, `TradeMatcherDsl`, `LiquidateDsl`) |
| `ProgImpl` (compiled ops + kernels) | `2,149` | **`1,505`** | **`-644L`** | Deleted all hand-written top-level handlers across `SimpleOps.lean`, `VaultOps.lean`, and `TradeAndLiqOps.lean`; includes `#265` portfolio-health Op 12 guard in `Kernels.lean` |
| `Audit` (statements + `*NV`) | `1,254` | `2,401` | `+1,147L` | Full 21/21 live Core ops + Op 12 `#259`/`#265` + `#34` self-authority SPL v1 / Token-2022 170B ATA `iff` + C13/C14 Audit-reachable ledgers (`40/40` promises + paired `*NV`). It grows for now: the new plain promises are in, and the old helpers go away with the last vault operation |
| `Audit / (Impl + ProgImpl)` | `0.50x` | **`0.76x`** | `+0.26x` | `(Impl + ProgImpl + Audit) / (Impl + ProgImpl) = 1.76x` |
| `SvmAud` (reached SDK) | `2,471` | `3,431` | `+960L` | Reached `DslEvent`, `DslCloseSilent`, `DslCpiEffect`, `DslSplForward`, `Token2022Cpi`, `DslGenericEntry`, `DslLoop`, `DslBranch`, `DslMultiWrite`, `DslLifecycle`, `DslTrailAndMatcher` |
| `Proofs` | `14,924` | `48,176` | `+33,252L` | Full DSL proofs & `*NV` witnesses (`5,892` Proofs + `103` Audit theorems) |
| `Abi` (`#guard` suite) | `627` | `656` | `+29L` | All real `Core.entrypoint` ABI tests passing |
| `promises` | `41/41` | **`40/40`** | **`-1`** | **21/21 live Core ops + Op 12 `#259`/`#265` + C13/C14 ledgers** with 1-to-1 outer-`∃` `*NV` witnesses |

---

## Certified sBPF Artifact & Per-Op CU Benchmark

Compiled and certified with `lake build --wfail Percolator.Core.Dispatch && lake exe lean-svm build Percolator.Core.Dispatch Percolator.Core.entrypoint -o build/percolator.so --certify`:

- **Binary:** `build/percolator.so` — **`136,128` bytes** (`16,974` sBPF v3 instructions, `92` helpers, `.rodata = 0 B`, `stack frame = 808 B`, `664` spills, **`heap alloc = 0 B` zero-allocation**).
- **FIPS 180-4 SHA-256:** `f0b7160b98aea0e598254f374ea9b62375172c23a7319c5be549d8c50f800451` (pinned in [`TypedCertifiedCore.lean`](../Verify/TypedCertifiedCore.lean) and [`TypedCertifiedIndex.lean`](../Verify/TypedCertifiedIndex.lean)).
- **4/4 `--certify` Stages:** ELF verify PASSED, `validateLowerProgramABICursorScratch = true`, `certifyLoweredProg = true`, `validateOptProgram = true` (`395` verified pass steps), `validateProgramRefinement = true` (`0` unverified peephole rewrites).
- **LiteSVM Execution Evidence:** `136/136` `cargo test --release` + all `17/17` `svm-runner` suites (including 1,000-step + 5,000-step stateful fuzzers) PASS.

### Per-Op LiteSVM CU Benchmark (21/21 Live DSL Ops, `136,128 B`)

The rows for ops 6/8/24, 7, 9/25/21, 14 and 22 were measured before lean-svm 1023dc3, which added the token
program check to declared transfers. The row for op 19 is from lean-svm 3908d6d. The other rows with numbers are from
1023dc3.

| Op | Instruction | DSL Implementation | LiteSVM CU (`21/21` ELF) |
|---:|---|---|---:|
| **0** | `InitDex` (Suite 1 real PDA vault CPI) | `Impl/InitOpsDsl.lean`: `initDexCheckHandler` + 4 CPIs + `initDexWriteHandler` | `5,329 CU` |
| **2** | `CreateMarket` (Suite 2) | `Impl/InitOpsDsl.lean`: `createMarketValidateHandler` + `createMarketInitHandler` | `931 CU` |
| **4** | `UpdateOracle` (Suite 3 / 8x batch) | `Impl/AdminOpsDsl.lean`: `updateOracleHandler` (`VerifiedHandlerEv`, `DeclEvent.silent`) | `663 CU` (`5,584 CU` 8x) |
| **5** | `InitPortfolio` | `Impl/SimpleOpsDsl.lean`: `initPortfolioHandler` (`VerifiedHandlerEv`, `DeclEvent.silent`) | Suite 2 / 12 PASS |
| **6, 8, 24** | `Deposit{Collateral,Insurance,Buffer}` | `Impl/Cash.lean`: shared `Query.CpiUpdate2` `depositHandler` + SPL CPI | `1,755 / 1,765 / 1,778 CU` |
| **7** | `WithdrawCollateral` (0-leg) | `Impl/Withdraw.lean`: `withdrawCollateralHandler` + PDA SPL CPI | `2,212 CU` |
| **9, 25, 21** | `Withdraw{Insurance,Buffer}` / `ClaimReward` | `Impl/VaultPayoutsDsl.lean`: shared `Query.CpiUpdate2` `payoutHandler` + PDA SPL CPI | `1,860 / 1,873 / 1,872 CU` |
| **10** | `RefreshLeg` (Suite 3) | `Impl/TradeDsl.lean`: `handleRefreshLegDsl` (`DslGenericEntry` + `SlotTable`) | `1,327 CU` |
| **11** | `Trade` (Suite 3 mode=0 / Suite 15 mode=4) | `Impl/TradeDsl.lean`: `handleTradeDsl` (`DslGenericEntry` + `dup_of` 5→3) | `4,105 / 6,716 CU` |
| **12** | `Liquidate` (Suite 4 / 16-leg m1) | `Impl/LiquidateDsl.lean`: `handleLiquidateDsl` (`unpackLiq7Flat` + `checkLiqStateDsl`/`CustodyDsl`) | `4,223 / 32,416 CU` |
| **13** | `ClearDeadLeg` (Suite 6 post-ADL) | `Impl/AdminOpsDsl.lean`: `clearDeadLegHeaderQuery` (`Query`) + `clearDeadLegCloseHandler` (`VerifiedHandlerNEv 2`, `DeclEvent.silent`) | `1,387 CU` |
| **14** | `StartWindDown` | `Impl/Core.lean`: `startWindDownHandler` (`VerifiedHandlerEv`, `dsl_entry`) | `319 CU` |
| **16** | `ResolveMarket` (Suite 11) | `Impl/SimpleOpsDsl.lean`: `resolveMarketHandler` (`VerifiedHandlerNEv 2`, `DeclEvent.silent`) | `474 CU` |
| **17** | `ClaimResolved` | `Impl/AdminOpsDsl.lean`: `claimPayoutHandler` (`VerifiedHandlerNEv 3`, `DeclEvent.silent`) | Suite 4 / 12 PASS |
| **19** | `SimpleOps.handleCloseAccount` | `Impl/ClosePortfolio.lean` (`closePortfolio`) | `Audit/OwnerOps.lean`: `ClosePfl.OnlyIf`, `.Works`, `.Effect`, `.TheMoneyIsThere` | The owner closes an empty portfolio and gets its rent. |
| **22** | `SimpleOps.handleSetPortfolioMatcher` | `Impl/SetMatcher.lean` (`setMatcher`) | `Audit/OwnerOps.lean`: `Matcher.OnlyIf`, `.Works`, `.Effect` | The owner names the matcher that may trade for a portfolio. The zero key names nobody. |
| **23** | `TradeWithMatcher` (Suite 9 open / close) | `Impl/TradeMatcherDsl.lean`: `tradeWithMatcherEntry` | `6,157 / 4,941 CU` |

---

## Implementation Checklist (All 21/21 Live Core Opcodes + Dead Opcodes)

### All 21 Live DSL `handler = model` Opcodes

| Op | Handler | DSL Spec (`Impl/`) | Audit File & Promises (`*NV` 1-to-1) | Security Summary |
|---:|---|---|---|---|
| **0** | `SimpleOps.handleInitDex` | `Impl/InitOpsDsl.lean` (`initDexCheckHandler`, `initDexWriteHandler`) | `Audit/AdminAndOracle.lean`: `InitDexGenesisAndVault`, `InitDexRejectsAlreadyInitOrUnsigned` | On-chain PDA vault creation & Token-2022 mint guard (`allowFreeze`), canonical SPL/Token-2022 + System program checks, and 17-word genesis `Dex` initialization. |
| **2** | `SimpleOps.handleCreateMarket` | `Impl/InitOpsDsl.lean` (`createMarketValidateHandler`, `createMarketInitHandler`) | `Audit/AdminAndOracle.lean`: `CreateMarketInitAndDexId`, `CreateMarketRejectsBadParams` | Monotonic `nextMarketId` increment, `K+1=5` compounded solvency envelope + `maxFrontBps ≤ BPS_DEN` + funding config guard, and 58-word `Market` initialization. |
| **4** | `SimpleOps.handleUpdateOracle` | `Impl/AdminOpsDsl.lean` (`updateOracleHandler`) | `Audit/AdminAndOracle.lean`: `UpdateOracleAuthAndBudget`, `UpdateOracleRejectsUnauthorizedOrSameSlot` | Oracle-signed price/funding step with per-slot rate limit, `K=4` clamp + funding cap, max-notional check, net side-pay, and `premiumEwma` decay. |
| **5** | `SimpleOps.handleInitPortfolio` | `Impl/SimpleOpsDsl.lean` (`initPortfolioHandler`) | `Audit/InitPortfolio.lean`: `InitPortfolioPromises` | Only an unused account becomes a portfolio, it is empty and belongs to the signer, nothing else changes. The call always works when the dex and the portfolio account hold lamports. |
| **6** | `VaultOps.handleDepositCollateral` | `Impl/Cash.lean` (`depositCollateralHandler`) | `Audit/Deposit.lean`: `DepositPromises` | Exactly the amount named leaves the paying account, arrives in the vault and counts for the portfolio. Only somebody who may spend from the paying account can pay. Nothing else changes, you can always pay in, and the money that the DEX owes stays in its vault. |
| **7** | `VaultOps.handleWithdrawCollateral` | `Impl/Withdraw.lean` (`withdrawCollateralHandler`) | `Audit/Withdraw.lean`: `WithdrawCollateralBooksAndOwner`, `WithdrawCollateralIMAtCurrentMarks`, `WithdrawCollateralRejectsUnsigned` | Owner-signed PDA SPL payout enforcing `amt ≤ capital`, IM at current marks across all active open legs (`checkAllLegsFreshLoop`, wired directly to C14 `pflTotalsExact`), custody guard, 4-account frame, and unsigned/zero rejection. |
| **8** | `VaultOps.handleDepositInsurance` | `Impl/Cash.lean` (`depositInsuranceHandler`) | `Audit/Deposit.lean`: `DepositPromises` | The same eight sentences as Op 6, for the insurance of a market that is active or winding down. |
| **9** | `VaultOps.handleWithdrawInsurance` | `Impl/VaultPayoutsDsl.lean` (`withdrawInsuranceHandler`) | `Audit/Pots.lean`: `PotsPromises`, `Audit/PotsExact.lean`: `PotsExact` | Only the key that the market names, with its signature, takes exactly the amount asked for. This one pot pays, no trader does, nothing else changes, and the holder is paid whenever the amount is there. |
| **10** | `Impl.handleRefreshLegDsl` | `Impl/TradeDsl.lean` (`refreshHeaderQuery`) | `Audit/TradeAndLiq.lean`: `RefreshLegSafetyAndFrame`, `RefreshLegRejectsResolved` | Permissionless leg refresh (`optFlag == 2` bankruptcy probe vs `optFlag == 0` settle/refresh) with frame and resolved-market rejection. |
| **11** | `Impl.handleTradeDsl` | `Impl/TradeDsl.lean` (`tradeHeaderQuery`) | `Audit/TradeAndLiq.lean`: `TradeAuthSolvencyAndFrame`, `TradeRejectsUnsignedOrAliased` | Bilateral signed trade with IM/MM firewalls (opening margin `pflTradeImOk`, `#342`), solvency preservation, and unsigned/aliased rejection. |
| **12** | `TradeAndLiqOps.handleLiquidate` | `Impl/LiquidateDsl.lean` (`handleLiquidateDsl`) | `Audit/LiquidateDsl.lean`: `LiquidateRejectsInvalid`, `LiquidateMode0BankruptcySafety`, `LiquidateMode1TakeoverAndPartial` | Mode 0 bankruptcy safety, Mode 1 full & `#107` partial takeover + fee cap + positive-fee `*NV`, and `AgaveTxBounds` invalid-liquidation rejection. |
| **13** | `TradeAndLiqOps.handleClearDeadLeg` | `Impl/AdminOpsDsl.lean` (`clearDeadLegHeaderQuery`, `clearDeadLegCloseHandler`) | `Audit/WindDown.lean`: `ClearDeadLegSettlesAndClears`, `ClearDeadLegRejectsResolved` | Permissionless dead-leg clearing (`cap == 0` dust sweep + wind-down/zero-OI side clearing), preserving 5-bucket solvency and portfolio margin invariants. |
| **14** | `SimpleOps.handleStartWindDown` | `Impl/Core.lean` (`startWindDownHandler`, `dsl_entry`) | `Audit/Core.lean`: `StartWindDownPermissionless`, `StartWindDownRejectsFresh` | Exact `RefinesEv` refinement to `startWindDownHandler`: permissionless stale-oracle transition `ACTIVE → WINDDOWN` and strict rejection while oracle is fresh. |
| **16** | `SimpleOps.handleResolveMarket` | `Impl/SimpleOpsDsl.lean` (`resolveMarketHandler`) | `Audit/WindDown.lean`: `ResolveMarketTransitions`, `ResolveMarketRejectsInvalid` | Permissionless transition from flat wind-down market to `STATUS_RESOLVED` with orphan dust sweep. |
| **17** | `TradeAndLiqOps.handleClaimResolved` | `Impl/AdminOpsDsl.lean` (`claimPayoutHandler`) | `Audit/WindDown.lean`: `ClaimResolvedPayoutAndSolvency`, `ClaimResolvedRejectsNonResolved` | Permissionless resolved-market pro-rata claim payout from `realizedPool` to `PortfolioHeader.capital` + `Dex.totalCapital` with zeroing of claimed leg `posPnl`. |
| **19** | `SimpleOps.handleCloseAccount` | `Impl/ClosePortfolio.lean` (`closePortfolio`) | `Audit/OwnerOps.lean`: `ClosePfl.OnlyIf`, `.Works`, `.Effect`, `.TheMoneyIsThere` | The owner closes an empty portfolio and gets its rent. |
| **21** | `VaultOps.handleClaimReward` | `Impl/VaultPayoutsDsl.lean` (`claimRewardHandler`) | `Audit/BufferAndIns.lean`: `ClaimRewardBooksAndAuth`, `ClaimRewardRejectsUnauthorized` | `Market.rewardRecipient`-signed PDA SPL payout (`reqAmt = 0` claims full `rewardAccrued`) debiting `Market.rewardAccrued` + `Dex.{totalRewards,vaultBalance}` with nonzero-auth check, 4-account frame, solvency preservation, and unauthorized rejection. |
| **22** | `SimpleOps.handleSetPortfolioMatcher` | `Impl/SetMatcher.lean` (`setMatcher`) | `Audit/OwnerOps.lean`: `Matcher.OnlyIf`, `.Works`, `.Effect` | The owner names the matcher that may trade for a portfolio. The zero key names nobody. |
| **23** | `Impl.tradeWithMatcherEntry` | `Impl/TradeMatcherDsl.lean` (`tradeMatcherHeaderQuery`, `tradeWithMatcherBody`) | `Audit/TradeAndLiq.lean`: `TradeWithMatcherAuthSolvencyAndFrame`, `TradeWithMatcherRejectsUnsignedOrBadMatcher` | External matcher CPI auth/bounds/header checks, bilateral trade & IM/MM firewalls (opening margin `pflTradeImOk`, `#342`), and solvency preservation. |
| **24** | `VaultOps.handleDepositBuffer` | `Impl/Cash.lean` (`depositBufferHandler`) | `Audit/Deposit.lean`: `DepositPromises` | The same eight sentences as Op 6, for the buffer of a market that is active or winding down. |
| **25** | `VaultOps.handleWithdrawBuffer` | `Impl/VaultPayoutsDsl.lean` (`withdrawBufferHandler`) | `Audit/Pots.lean`: `PotsPromises`, `Audit/PotsExact.lean`: `PotsExact` | The same seven sentences as Op 9, for the buffer of the market. |

### Group B — 12 Remaining Live Opcodes + Dead Opcodes (Audited over Real `Core.dispatch`)

| Ops | Audit File | Promises (`*NV` 1-to-1) | Coverage |
|---|---|---|---|
| **0, 2, 4, 19** (`InitDex`, `CreateMarket`, `UpdateOracle`, `CloseAccount`) | [`Audit/AdminAndOracle.lean`](Audit/AdminAndOracle.lean) | 8 promises + 8 `*NV` | On-chain PDA vault init & Token-2022 guard, market creation & insolvency envelope, oracle auth + per-slot price/funding clamp, zero-state account close + rent reclaim. |
| **5** (`InitPortfolio`) | [`Audit/InitPortfolio.lean`](Audit/InitPortfolio.lean) | `InitPortfolioPromises` (7 sentences) + 1 `*NV` | Never overwrites, exactly an empty portfolio, owner signed, genuine dex, nothing else changes, a refusal changes nothing, always works when both accounts hold lamports. |
| **13, 16, 17** (`ClearDeadLeg`, `ResolveMarket`, `ClaimResolved`) | [`Audit/WindDown.lean`](Audit/WindDown.lean) | 6 promises + 6 `*NV` | Dead-leg clearing (including cap=0 dust sweep), wind-down resolution (`STATUS_RESOLVED`), and resolved pro-rata claim payout. |
| **10, 11, 23** (`RefreshLeg`, `Trade`, `TradeWithMatcher`) | [`Audit/TradeAndLiq.lean`](Audit/TradeAndLiq.lean) | 6 promises + 6 `*NV` | Permissionless leg refresh, bilateral trade & IM/MM firewalls, external matcher CPI auth/bounds/header checks. |
| **12** (`Liquidate`) | [`Audit/LiquidateDsl.lean`](Audit/LiquidateDsl.lean) | 5 promises + 5 `*NV` (`LiquidateKeepsOtherLegs`, `LiquidateMode0BankruptcySafety`, `LiquidateMode1TakeoverAndPartial`, `LiquidateRejectsInvalid`, `LiquidateRejectsHealthyOrStale`) | **21/21 live Core ops covered (`#259` closed):** Only below MM at a fresh mark (`c.slot - lastOracleSlot ≤ maxStaleness`, `liqLegsFreshAt c.slot`; universal `LiquidateRejectsHealthyOrStale` proves `coreOk = false ∧ accts' = c.accts` on stale oracle, stale other leg, or healthy victim, while `LiquidateRejectsHealthyOrStaleNV` witnesses exact runtime error codes `106` `PErr.oracleStale`, `122` `PErr.stalePortfolioLeg`, `116` `PErr.positionHealthy`); Mode 0 (`0 < sfNat`, victim leg closed `rawBasis = 0 ∧ active = 0 ∧ side = SIDE_FLAT ∧ capital = 0`, `fee = 0 ≤ liqMaxFeeNat`, `m1.buffer = m0.buffer - min(sfNat, m0.buffer)`, unconditional `m0.insurance ≤ m1.insurance` and `m0.insFronted = 0 → m1.insurance = m0.insurance`, `m1.status = STATUS_ACTIVE → 0 < m1.oiLong ∧ 0 < m1.oiShort → ADL_MIN ≤ m1.adlLong ∧ ADL_MIN ≤ m1.adlShort`, `oi ≤ rawBasis`, frozen rules, `DslLedger` solvency, exact SPL `vault → liqTok` custody flow, victim other-leg & 5-account frames, proportional-ADL + F-04 wind-down + multi-leg `*NV`); Mode 1 (health gate: either the portfolio-wide settled equity `liqSettledEquityMinNat m0 p0 l0 + liqOtherLockSumNat + liqOtherCredPnlSumNat < liqLegMmNat m0 l0.side l0.rawBasis + liqOtherMmSumNat`, or `#366` near bankruptcy of the target leg alone, `liqNearBankrupt eq mm := eq < mm / 2` + `#338` under-MM-sibling guard (a leg covering its own margin cannot be taken while another open leg is under margin: `liqHasUnderMmSibling`) + post-state portfolio-equity bound, full & `#107` partial remainder closeability/backing, victim debit & taker credit, capped fee `min(liqMaxFeeNat, postAvail + fee)`, exact SPL `vault → liqTok` custody flow, taker IM, `DslLedger` solvency, victim/taker other-leg & 6-account frames, multi-leg + partial + fee-cap + taker-IM-equality `*NV`); `AgaveTxBounds` invalid-liquidation rejection. `#337`: sibling gains on stale, `WINDDOWN` or `RESOLVED` markets are credited `0` toward health (deliberate and conservative; `LiquidateZeroCreditSiblingPolicyNV`, nested in `LiquidateRejectsHealthyOrStaleNV`, is predicate-level and covers the stale and `WINDDOWN` cases). |
| **Cross-op C13 / C14 / P6** | [`Audit/Ledger.lean`](Audit/Ledger.lean) + [`Audit/Withdraw.lean`](Audit/Withdraw.lean) | `CoreAuditReachable` + C13/C14 + `WithdrawCollateralIMReachable` (Verify: [`CoreGenesisLedgerTrace.lean`](../Verify/CoreGenesisLedgerTrace.lean), [`CoreGenesisTraceWitness.lean`](../Verify/CoreGenesisTraceWitness.lean), [`CoreGenesisTraceExtraWitness.lean`](../Verify/CoreGenesisTraceExtraWitness.lean), [`CoreGenesisTraceOp23Witness.lean`](../Verify/CoreGenesisTraceOp23Witness.lean)) | `CoreBucketVaultLedger` (C13) & `PflMarginHeaderLedger` (C14) over single steps AND multi-step `CoreAuditReachable` chains from Genesis (carried `auditLedgerFunds`, zero per-step `VaultLive`); `WithdrawCollateralIMReachable` composes C14 into Op 7 unconditionally on reachable states. Witnesses cover 5-step Genesis, active-leg, `.externalNonSpl`, Op 12, non-vacuous Op 23, and Token-2022 170B ATA. |
| **26** | — | `Impl/CloseMarket.lean` (`closeMarket`) | `Audit/OwnerOps.lean`: `CloseMkt.OnlyIf`, `.Works`, `.Effect`, `.TheMoneyIsThere` | Anybody closes a resolved, empty market and takes its rent. |
| **Dead (`1, 3, 15, 18, 20, ≥27`)** | `Dispatch.lean` + `TypedCertifiedCore.lean` | `dispatch_invalid_opcodes_err`, `certified_core_unknown_opcode_rejects` | Immediate abort with `PErr.invalidInstruction` (`123`). |

---

## Trusted Base, Axioms & Hygiene

- **Pure-Kernel Axioms Only:** Every theorem in `Percolator.Core.Audit.` (`103` theorems) and `Percolator.Core.Proofs.` (`5,892` theorems) is verified by `LeanSVM.Verify.Hygiene.auditNamespace` in [`Percolator/Core/Check.lean`](Check.lean) to depend **strictly** on `[propext, Classical.choice, Quot.sound]`, with **0** `sorry`, **0** `admit`, **0** `native_decide`, **0** `bv_decide`, and **0** unconstrained existentials. Two Op 12 proof files raise the `maxHeartbeats` budget, which affects elaboration time only, not soundness.
- **Named Runtime / Chain Assumptions:**
  - `AgaveTxBounds` — Agave transaction wire layout & non-wrap bounds (`LocalTxSetup`).
  - `VaultLive` / `auditLedgerFunds` / `CpiPolicyAgave` / `defaultCpiHandler` — Classic SPL Token v1 transfer semantics (`auditLedgerFunds` is assumed once at Genesis and carried inductively by `CoreAuditReachable` with zero per-step `VaultLive` re-assumption; Token-2022 accounting is proven separately in `AbstractToken2022VaultCpi` + `PromiseToken2022Trace` under `CpiPolicyAgaveToken2022` and `Token2022NoOwnerEscalation`).
  - **Op 23 (`TradeWithMatcher`) CPI disjunction (`MatcherCtxZeroAtExit` Agave caveat):** Both `CoreAuditReachable.coreStep` and `CorePostGenesisTrace.core` accept Op 23 whenever **either** (1) pre-state `matcherCtx` (slot 5) has at least one nonzero data byte — under the `CpiPolicyAgave` model alone, with zero extra CPI hypothesis — **or** (2) `MatcherCtxZeroAtExit` (`matcherCtxZeroAtExit`) holds for an all-zero pre-state `matcherCtx`. **Model note:** the first disjunct holds under the pinned `CpiPolicyAgave` model (`ChainExt.lean:684` checks `memAllZero` against CPI-entry memory), whereas real Agave checks zeroed data at `assign` time after deserialization (a callee could zero the data, then `assign`), so it is a model-level guarantee, not an unconditional real-Agave runtime rule. **Agave note:** Real Agave also does **not** guarantee zero data at CPI exit if a callee reassigns a zeroed account and then CPIs the new owner to write nonzero bytes before returning. Hence `MatcherCtxZeroAtExit` is explicitly an extra non-Agave matcher-CPI assumption beyond `CpiPolicyAgave`, needed only when pre-state `matcherCtx` is all-zero.
  - **External SPL steps (`TransferChecked` only):** `CorePostGenesisTrace.externalSplTransfer` covers non-native owner-signed classic SPL **`TransferChecked` only** (`splIsNative = 0`, discharged via `SplTokenSpecs`). Raw SPL `Transfer`, wrapped-SOL native SPL transfers, and arbitrary non-`TransferChecked` external SPL instructions are not discharged by `externalSplTransfer` and remain explicitly on raw `LedgerTrace.external` with its `token` survival premise.
  - `ExtendedSignerOk` — Agave CPI signer privilege propagation.
  - `CheckedArtifact` & `CheckedCursorRuntimeObligations` — Per-input compiler-to-ELF admissibility obligations for lifting source theorems to the certified sBPF ELF (see [`AUDIT_CORE.md`](../../AUDIT_CORE.md#certification--tcb-boundary) and [`PROOFS.md`](../../PROOFS.md)).
  - Standard TCB: Lean 4 kernel (`v4.36.0`), Solana Agave sBPF v3 VM, and SPL Token / Token-2022 on-chain programs.

---

## Honest Known Gaps

1. **All 21/21 live Core ops are live in `#128` DSL (`ProgImpl = 1,505L` shared kernels + dispatcher wiring; `40/40` promises & paired `*NV`):** `Impl/LiquidateDsl.lean` has **0 `DEAD IMPL`** (`-161L` dead spec cleanup); for Op 23 (`Impl/TradeMatcherDsl.lean`), the file holds the live handler. The definitions that only `Audit/` statements use are in `Audit/Vocabulary.lean`. The old imperative text of Op 10 and Op 11 is in `Proofs/LegacyTrade.lean`; it is not deployed and only a reference for proofs. All 29 declarations in `AdminOpsDsl.lean` + `InitOpsDsl.lean` have `0` dead impls.
2. **Op 22 `dsl_entry` elaboration budget:** Op 14 (`handleStartWindDown`) compiles directly via `dsl_entry`; Op 22 (`handleSetPortfolioMatcher`) stays on `unroll_handler` over `VerifiedHandlerEv` (`DeclEvent.silent`) because `dsl_entry` over 3-account `bindMatcherHandler` exceeds Lean's default 200k `whnf` heartbeat budget. Both get the full `-106 CU` win and exact `RefinesEv` refinement.
3. **`Percolator/AuditChecker.lean` retirement:** `Core/Check.lean` uses repo-local `#core_audit_check` while `ProgImpl > 0`; retiring it onto upstream `LeanSVM.Svm.Checker` (`#audit_check`) awaits porting the remaining imperative ops.
4. **Protocol-level gaps (`G1–G11`):** Full cross-opcode chain-level gaps (such as `Token2022HandlerPres` **G11**, `CheckedArtifact` external discharge **G6**, and abstract `CoreStep` refinement **G2**) remain tracked verbatim in [`PROOFS.md`](../../PROOFS.md) and [`AUDIT_CORE.md`](../../AUDIT_CORE.md).
