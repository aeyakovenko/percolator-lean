# Percolator Core Formal Audit Guide (`Percolator.Core`)

This audit guide documents the formally verified promises for **`Percolator.Core`** — the core cross-margin perpetuals exchange program (`21` live opcodes + dead-opcode rejection) — stated directly over the **real compiled `Percolator.Core.dispatch`** and **`Percolator.Core.entrypoint`**.

- **Declarative DSL Handlers (`handler = model`, READ THIS — 12 Live DSL Ops):**
  - [`Percolator/Core/Impl/Core.lean`](Impl/Core.lean) — Op 14 (`startWindDownHandler`) and Op 22 (`clearMatcherHandler`, `bindMatcherHandler`) on `VerifiedHandlerEv` (`DeclEvent.silent`, zero `sol_log_64` overhead)
  - [`Percolator/Core/Impl/Cash.lean`](Impl/Cash.lean) — Ops 6, 8, 24 (`depositCollateralHandler`, `depositInsuranceHandler`, `depositBufferHandler`) on shared `Query.CpiUpdate2` + `SplTransferCall` + `DslArith.pubkeyEq4`
  - [`Percolator/Core/Impl/VaultPayoutsDsl.lean`](Impl/VaultPayoutsDsl.lean) — Ops 9, 25, 21 (`withdrawInsuranceHandler`, `withdrawBufferHandler`, `claimRewardHandler`) on shared `Query.CpiUpdate2` `payoutHandler` + PDA `SplTransferCall` + `DslArith.pubkeyEq4`
  - [`Percolator/Core/Impl/Withdraw.lean`](Impl/Withdraw.lean) — Op 7 (`withdrawCollateralHandler`) on `VerifiedCpiHandler2` + `SplTransferCall` + pure margin/solvency specs
  - [`Percolator/Core/Impl/TradeDsl.lean`](Impl/TradeDsl.lean) — Op 10 (`handleRefreshLegDsl`) and Op 11 (`handleTradeDsl`) on `DslGenericEntry` + `DslLoop.SlotTable` + `DslArith` + `DslBranch` + `DslTrailAndMatcher` (`dup_of` role 5→3)
  - [`Percolator/Core/Impl/LiquidateDsl.lean`](Impl/LiquidateDsl.lean) — Op 12 (`handleLiquidateDsl`) wiring live DSL prefix/check/CPI helpers (`unpackLiq7Flat`, `checkLiqStateDsl`, `checkLiqCustodyDsl`, `runLiqFeeCpi`); 18 pure spec/plan helpers (`computeLiqPlan`, `computeMode0Market`, `liqPflLegsTable`, `liqFeeSplCall`, `liquidateDslEntry`, etc.) remain informational `DEAD IMPL` specs not yet lowered through `LowerTrace`
- **Compiled Program Modules (remaining 9 live ops + dispatcher):**
  - [`Percolator/Core/Dispatch.lean`](Dispatch.lean), [`Percolator/Core/SimpleOps.lean`](SimpleOps.lean), [`Percolator/Core/VaultOps.lean`](VaultOps.lean), [`Percolator/Core/TradeAndLiqOps.lean`](TradeAndLiqOps.lean), [`Percolator/Core/Kernels.lean`](Kernels.lean)
- **Audit Promises & Paired Non-Vacuity Witnesses (READ THIS — 44/44 promises, 21/21 live Core ops):**
  - [`Percolator/Core/Audit/Core.lean`](Audit/Core.lean) — Ops 14, 22 (`RefinesEv` direct refinement to `Impl` + permissionlessness/owner-auth) + master `AllPromises` bundle
  - [`Percolator/Core/Audit/Withdraw.lean`](Audit/Withdraw.lean) — Shared vault audit combinators (`VaultTransferPromise`, `VaultRejectPromise`, `VaultBookNV`, `VaultRejectNV`, `RefinesEv`) + Op 7 (`WithdrawCollateral`)
  - [`Percolator/Core/Audit/Cash.lean`](Audit/Cash.lean) — Ops 6, 8 (`DepositCollateral`, `DepositInsurance`)
  - [`Percolator/Core/Audit/BufferAndIns.lean`](Audit/BufferAndIns.lean) — Ops 9, 21, 24, 25 (`WithdrawInsurance`, `ClaimReward`, `DepositBuffer`, `WithdrawBuffer`)
  - [`Percolator/Core/Audit/AdminAndOracle.lean`](Audit/AdminAndOracle.lean) — Ops 0, 2, 4, 5, 19 (`InitDex`, `CreateMarket`, `UpdateOracle`, `InitPortfolio`, `CloseAccount`)
  - [`Percolator/Core/Audit/WindDown.lean`](Audit/WindDown.lean) — Ops 13, 16, 17 (`ClearDeadLeg`, `ResolveMarket`, `ClaimResolved`)
  - [`Percolator/Core/Audit/TradeAndLiq.lean`](Audit/TradeAndLiq.lean) — Ops 10, 11, 23 (`RefreshLeg`, `Trade`, `TradeWithMatcher`)
  - [`Percolator/Core/Audit/LiquidateDsl.lean`](Audit/LiquidateDsl.lean) — Op 12 (`Liquidate`: `LiquidateRejectsInvalid`, `LiquidateMode0BankruptcySafety`, `LiquidateMode1TakeoverAndPartial` + 3 paired `*NV` witnesses)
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

## Audit Surface Metrics (`#core_audit_check Percolator.Core`)

Measured by [`Percolator/Core/Check.lean`](Check.lean) on `lean-svm@66fe2cb7`:

| Metric | Before (`461d829e`) | After (`core-dsl-op12`) | Delta | Notes |
|---|---:|---:|---:|---|
| `Impl` (DSL specs) | `377` | `1,011` | `+634L` | Added `VaultPayoutsDsl` (Ops 9/25/21), `TradeDsl` (Ops 10/11), and `LiquidateDsl` (Op 12) |
| `ProgImpl` (compiled ops) | `2,149` | `1,822` | **`-327L`** | Deleted hand-written Ops 9, 21, 25, and Op 12 `handleLiquidate` (`-195L`) |
| `Audit` (statements + `*NV`) | `1,254` | `1,438` | `+184L` | Added `Audit/LiquidateDsl.lean` (`207L`, 3 promises + 3 `*NV`: Mode 0 safety, Mode 1 full/partial `#107` takeover + fee cap + positive-fee `*NV`, `AgaveTxBounds` unsigned/aliased reject) |
| `Audit / (Impl + ProgImpl)` | `0.50x` | **`0.51x`** | `+0.01x` | `(Impl + Audit) / Impl = 1.51x` |
| `SvmAud` (reached SDK) | `2,471` | `2,573` | `+102L` | Reached `DslGenericEntry`, `DslLoop`, `DslBranch`, `DslTrailAndMatcher` |
| `Proofs` | `14,924` | `28,645` | `+13,721L` | Added full Op 10/11/12 DSL proofs & `*NV` witnesses (`3,450` Proofs + `33` Audit theorems) |
| `Abi` (`#guard` suite) | `627` | `627` | `0L` | All real `Core.entrypoint` ABI tests passing |
| `promises` | `41/41` | **`44/44`** | **`+3`** | **21/21 live Core ops** covered with 1-to-1 outer-`∃` `*NV` witnesses |

---

## Certified sBPF Artifact & Per-Op CU Benchmark

Compiled and certified with `lake build --wfail Percolator.Core.Dispatch && lake exe lean-svm build Percolator.Core.Dispatch Percolator.Core.entrypoint -o build/percolator.so --certify`:

- **Binary:** `build/percolator.so` — **`122,544` bytes** (`15,276` sBPF v3 instructions, `84` helpers, `.rodata = 0 B`, `stack frame = 808 B`, `579` spills, **`heap alloc = 0 B` zero-allocation**).
- **FIPS 180-4 SHA-256:** `b5c0edf90719227fdc01d758502a7222eb3fbd16dc0662d45b7be25ec5e5403a` (pinned in [`TypedCertifiedCore.lean`](../Verify/TypedCertifiedCore.lean) and [`TypedCertifiedIndex.lean`](../Verify/TypedCertifiedIndex.lean)).
- **4/4 `--certify` Stages:** ELF verify PASSED, `validateLowerProgramABICursorScratch = true`, `certifyLoweredProg = true`, `validateOptProgram = true` (`349` verified pass steps), `validateProgramRefinement = true` (`0` unverified peephole rewrites).
- **LiteSVM Execution Evidence:** `100/100` `cargo test --release` + all `17/17` `svm-runner` suites (including 1,000-step + 5,000-step stateful fuzzers) PASS.

### Exact Per-Op CU Benchmark (12 Live DSL Ops, LiteSVM)

Measured on identical clean LiteSVM transactions comparing pre-DSL vs `core-dsl-op12` (`118,344 B`, `a505c801...`):

| Op | Instruction | DSL Implementation | Before | After (`core-dsl-op12`) | Delta |
|---:|---|---|---:|---:|---:|
| **12** | `Liquidate` (Suite 4) | `Impl/LiquidateDsl.lean` (`unpackLiq7Flat` + `checkLiqStateDsl`/`CustodyDsl`) | `4,077 CU` | **`4,224 CU`** | `+147 CU` (`+3.6%`) |
| **12** | `Liquidate` 16-leg m1 (Keeper) | `Impl/LiquidateDsl.lean` (`unpackLiq7Flat` + `checkLiqStateDsl`/`CustodyDsl`) | `31,359 CU` | **`31,894 CU`** | `+535 CU` (`+1.7%`) |
| **10** | `RefreshLeg` (Suite 3) | `Impl/TradeDsl.lean` (`DslGenericEntry` + `SlotTable`) | `1,263 CU` | **`1,320 CU`** | `+57 CU` (`+4.5%`) |
| **11** | `Trade` mode=0 (Suite 3) | `Impl/TradeDsl.lean` (`DslGenericEntry` + `dup_of` 5→3) | `4,071 CU` | **`4,088 CU`** | **`+17 CU`** (`+0.4%`) |
| **11** | `Trade` mode=4 flip (Suite 15) | `Impl/TradeDsl.lean` (`DslGenericEntry` + `dup_of` 5→3) | `6,682 CU` | **`6,699 CU`** | **`+17 CU`** (`+0.25%`) |
| **9** | `WithdrawInsurance` | Shared `Query.CpiUpdate2` `payoutHandler` + PDA SPL CPI | `1,929 CU` | **`1,860 CU`** | **`-69 CU`** (`-3.6%`) |
| **25** | `WithdrawBuffer` | Shared `Query.CpiUpdate2` `payoutHandler` + PDA SPL CPI | `1,942 CU` | **`1,873 CU`** | **`-69 CU`** (`-3.6%`) |
| **21** | `ClaimReward` (partial) | Shared `Query.CpiUpdate2` `payoutHandler` + PDA SPL CPI | `1,941 CU` | **`1,872 CU`** | **`-69 CU`** (`-3.6%`) |
| **21** | `ClaimReward` (full, `reqAmt=0`) | Shared `Query.CpiUpdate2` `payoutHandler` + PDA SPL CPI | `1,940 CU` | **`1,871 CU`** | **`-69 CU`** (`-3.6%`) |
| **14** | `StartWindDown` | `VerifiedHandlerEv` (`DeclEvent.silent`) + `dsl_entry` | `319 CU` | `319 CU` | `0 CU` |
| **22** | `SetPortfolioMatcher` (clear / bind) | `VerifiedHandlerEv` (`DeclEvent.silent`) + `unroll_handler` | `186 / 218 CU` | `186 / 218 CU` | `0 CU` |
| **6, 8, 24** | `Deposit{Collateral,Insurance,Buffer}` | Shared `Query.CpiUpdate2` `depositHandler` + SPL CPI | `1,755 / 1,765 / 1,778 CU` | `1,755 / 1,765 / 1,778 CU` | `0 CU` |
| **7** | `WithdrawCollateral` (0-leg) | `VerifiedCpiHandler2` + PDA SPL CPI | `2,212 CU` | `2,212 CU` | `0 CU` |

Porting Ops 9, 25, and 21 onto the shared `Query.CpiUpdate2` `payoutHandler` eliminates redundant key/non-dup re-checks and `pubkeyIsZero` loads via `DslArith.pubkeyEq4` and pre-staging reads, saving **`-69 CU`** across all three authority-gated PDA vault payouts (and `-9` register spills across `percolator.so`).

---

## Implementation Checklist (All 21 Live Core Opcodes + Dead Opcodes)

### Group A — 9 Live DSL `handler = model` Opcodes

| Op | Handler | DSL Spec (`Impl/`) | Audit File & Promises (`*NV` 1-to-1) | Security Summary |
|---:|---|---|---|---|
| **6** | `VaultOps.handleDepositCollateral` | `Impl/Cash.lean` (`depositCollateralHandler`) | `Audit/Cash.lean`: `DepositCollateralBooksAndOwner`, `DepositCollateralRejectsUnsigned` | Owner-free depositor-signed credit to `PortfolioHeader.capital` + `Dex.{totalCapital,vaultBalance}` with custody guard, 4-account frame, exact SPL flow, and unsigned/zero rejection. |
| **7** | `VaultOps.handleWithdrawCollateral` | `Impl/Withdraw.lean` (`withdrawCollateralHandler`) | `Audit/Withdraw.lean`: `WithdrawCollateralBooksAndOwner`, `WithdrawCollateralIMAtCurrentMarks`, `WithdrawCollateralRejectsUnsigned` | Owner-signed PDA SPL payout enforcing `amt ≤ capital`, IM at current marks across all active open legs (`checkAllLegsFreshLoop`), custody guard, 4-account frame, and unsigned/zero rejection. |
| **8** | `VaultOps.handleDepositInsurance` | `Impl/Cash.lean` (`depositInsuranceHandler`) | `Audit/Cash.lean`: `DepositInsuranceBooksAndSolvency`, `DepositInsuranceRejectsUnsigned` | Permissionless depositor-signed credit to `Market.insurance` + `Dex.{totalInsurance,vaultBalance}` in `ACTIVE`/`WINDDOWN`, preserving 5-bucket solvency and SPL custody. |
| **9** | `VaultOps.handleWithdrawInsurance` | `Impl/VaultPayoutsDsl.lean` (`withdrawInsuranceHandler`) | `Audit/BufferAndIns.lean`: `WithdrawInsuranceBooksAndAuth`, `WithdrawInsuranceRejectsUnauthorized` | `Market.insuranceAuth`-signed PDA SPL payout debiting `Market.insurance` + `Dex.{totalInsurance,vaultBalance}` with nonzero-auth check, 4-account frame, solvency preservation, and unsigned/unauthorized/overdraft rejection. |
| **14** | `SimpleOps.handleStartWindDown` | `Impl/Core.lean` (`startWindDownHandler`, `dsl_entry`) | `Audit/Core.lean`: `StartWindDownPermissionless`, `StartWindDownRejectsFresh` | Exact `RefinesEv` refinement to `startWindDownHandler`: permissionless stale-oracle transition `ACTIVE → WINDDOWN` (also `WindDown.permissionless` byte-level commit in `PromiseWindDown.lean`) and strict rejection while oracle is fresh. |
| **21** | `VaultOps.handleClaimReward` | `Impl/VaultPayoutsDsl.lean` (`claimRewardHandler`) | `Audit/BufferAndIns.lean`: `ClaimRewardBooksAndAuth`, `ClaimRewardRejectsUnauthorized` | `Market.rewardRecipient`-signed PDA SPL payout (`reqAmt = 0` claims full `rewardAccrued`) debiting `Market.rewardAccrued` + `Dex.{totalRewards,vaultBalance}` with nonzero-auth check, 4-account frame, solvency preservation, and unauthorized rejection. |
| **22** | `SimpleOps.handleSetPortfolioMatcher` | `Impl/Core.lean` (`clearMatcherHandler`, `bindMatcherHandler`) | `Audit/Core.lean`: `SetMatcherOwnerOnly`, `SetMatcherRejectsUnsigned` | Exact `RefinesEv` refinement to `bindMatcherHandler` (3 accounts) and `clearMatcherHandler` (2 accounts): owner-only matcher binding/clearing with strict rejection of non-owner or unsigned callers. |
| **24** | `VaultOps.handleDepositBuffer` | `Impl/Cash.lean` (`depositBufferHandler`) | `Audit/BufferAndIns.lean`: `DepositBufferBooksAndSolvency`, `DepositBufferRejectsUnsigned` | Permissionless depositor-signed credit to `Market.buffer` + `Dex.{totalBuffer,vaultBalance}` in `ACTIVE`/`WINDDOWN`, preserving solvency and SPL custody. |
| **25** | `VaultOps.handleWithdrawBuffer` | `Impl/VaultPayoutsDsl.lean` (`withdrawBufferHandler`) | `Audit/BufferAndIns.lean`: `WithdrawBufferBooksAndAuth`, `WithdrawBufferRejectsUnauthorized` | `Market.bufferAuth`-signed PDA SPL payout debiting `Market.buffer` + `Dex.{totalBuffer,vaultBalance}` with nonzero-auth check, 4-account frame, solvency preservation, and unsigned/unauthorized/overdraft rejection. |

### Group B — 12 Remaining Live Opcodes + Dead Opcodes (Audited over Real `Core.dispatch`)

| Ops | Audit File | Promises (`*NV` 1-to-1) | Coverage |
|---|---|---|---|
| **0, 2, 4, 5, 19** (`InitDex`, `CreateMarket`, `UpdateOracle`, `InitPortfolio`, `CloseAccount`) | [`Audit/AdminAndOracle.lean`](Audit/AdminAndOracle.lean) | 10 promises + 10 `*NV` | On-chain PDA vault init & Token-2022 guard, market creation & insolvency envelope, oracle auth + per-slot price/funding clamp, portfolio init, zero-state account close + rent reclaim. |
| **13, 16, 17** (`ClearDeadLeg`, `ResolveMarket`, `ClaimResolved`) | [`Audit/WindDown.lean`](Audit/WindDown.lean) | 6 promises + 6 `*NV` | Dead-leg clearing (including cap=0 dust sweep), wind-down resolution (`STATUS_RESOLVED`), and resolved pro-rata claim payout. |
| **10, 11, 23** (`RefreshLeg`, `Trade`, `TradeWithMatcher`) | [`Audit/TradeAndLiq.lean`](Audit/TradeAndLiq.lean) | 6 promises + 6 `*NV` | Permissionless leg refresh, bilateral trade & IM/MM firewalls, external matcher CPI auth/bounds/header checks. |
| **12** (`Liquidate`) | [`Audit/LiquidateDsl.lean`](Audit/LiquidateDsl.lean) | 3 promises + 3 `*NV` (`LiquidateRejectsInvalid`, `LiquidateMode0BankruptcySafety`, `LiquidateMode1TakeoverAndPartial`) | **21/21 live Core ops covered:** Mode 0 (`ACTIVE`/`WINDDOWN` status, `oi ≤ rawBasis`, frozen rules, `DslLedger` solvency, non-increasing `vaultBalance`, 5-account frame), Mode 1 (full & `#107` partial remainder closeability/backing, victim debit & taker raw-basis credit, capped fee `min(liqMaxFeeNat, postAvail + fee)`, positive-fee `*NV`, taker IM, `DslLedger` solvency, 6-account frame), and `AgaveTxBounds` invalid-liquidation rejection (bad mode, non-active market, `liqTok = vault` alias, unsigned Mode 1 + unsigned/aliased `*NV`). |
| **Dead (`1, 3, 15, 18, 20, ≥26`)** | `Dispatch.lean` + `TypedCertifiedCore.lean` | `dispatch_invalid_opcodes_err`, `certified_core_unknown_opcode_rejects` | Immediate abort with `PErr.invalidInstruction` (`123`). |

---

## Trusted Base, Axioms & Hygiene

- **Pure-Kernel Axioms Only:** Every theorem in `Percolator.Core.Audit.` (`33` theorems) and `Percolator.Core.Proofs.` (`3,450` theorems) is verified by `LeanSVM.Verify.Hygiene.auditNamespace` in [`Percolator/Core/Check.lean`](Check.lean) to depend **strictly** on `[propext, Classical.choice, Quot.sound]`, with **0** `sorry`, **0** `admit`, **0** `native_decide`, **0** `bv_decide`, **0** `maxHeartbeats`, and **0** unconstrained existentials.
- **Named Runtime / Chain Assumptions:**
  - `AgaveTxBounds` — Agave transaction wire layout & non-wrap bounds (`LocalTxSetup`).
  - `VaultLive` / `CpiPolicyAgave` / `defaultCpiHandler` — Classic SPL Token v1 transfer semantics (with Token-2022 accounting proven separately in `AbstractToken2022VaultCpi` + `PromiseToken2022Trace` under `CpiPolicyAgaveToken2022` and `Token2022NoOwnerEscalation`).
  - `ExtendedSignerOk` — Agave CPI signer privilege propagation.
  - `CheckedArtifact` & `CheckedCursorRuntimeObligations` — Per-input compiler-to-ELF admissibility obligations for lifting source theorems to the certified sBPF ELF (see [`AUDIT_CORE.md`](../../AUDIT_CORE.md#certification--tcb-boundary) and [`PROOFS.md`](../../PROOFS.md)).
  - Standard TCB: Lean 4 kernel (`v4.36.0`), Solana Agave sBPF v3 VM, and SPL Token / Token-2022 on-chain programs.

---

## Honest Known Gaps

1. **9 of 21 Core ops are still imperative (`ProgImpl = 1,822L`); `21/21` live Core ops are promised (`44/44` promises & paired `*NV`):** Ops `0, 2, 4, 5, 13, 16, 17, 19, 23` have full `Audit/` promises + `*NV` witnesses over real `Core.dispatch` (`21/21` live Core ops covered), while all 7 `VaultOps.lean` ops (`6, 7, 8, 9, 21, 24, 25`), `SimpleOps` Ops `14, 22`, and `TradeDsl`/`LiquidateDsl` Ops `10, 11, 12` live in `Impl/`. For Op 12 (`Impl/LiquidateDsl.lean`), the live handler `handleLiquidateDsl` wires the DSL entry/check/CPI helpers (`unpackLiq7Flat`, `checkLiqStateDsl`, `checkLiqCustodyDsl`, `runLiqFeeCpi`), whereas the 18 pure spec/plan definitions (`computeLiqPlan`, `computeMode0Market`, `liqPflLegsTable`, `liqFeeSplCall`, `liquidateDslEntry`, etc.) remain informational `DEAD IMPL` specs not yet lowered through `LowerTrace`.
2. **Op 22 `dsl_entry` elaboration budget:** Op 14 (`handleStartWindDown`) compiles directly via `dsl_entry`; Op 22 (`handleSetPortfolioMatcher`) stays on `unroll_handler` over `VerifiedHandlerEv` (`DeclEvent.silent`) because `dsl_entry` over 3-account `bindMatcherHandler` exceeds Lean's default 200k `whnf` heartbeat budget. Both get the full `-106 CU` win and exact `RefinesEv` refinement.
3. **`Percolator/AuditChecker.lean` retirement:** `Core/Check.lean` uses repo-local `#core_audit_check` while `ProgImpl > 0`; retiring it onto upstream `LeanSVM.Svm.Checker` (`#audit_check`) awaits porting the remaining imperative ops.
4. **Protocol-level gaps (`G1–G11`):** Full cross-opcode chain-level gaps (such as `Token2022HandlerPres` **G11**, `CheckedArtifact` external discharge **G6**, and abstract `CoreStep` refinement **G2**) remain tracked verbatim in [`PROOFS.md`](../../PROOFS.md) and [`AUDIT_CORE.md`](../../AUDIT_CORE.md).
