# Percolator Core Formal Audit Guide (`Percolator.Core`)

This audit guide documents the formally verified promises for **`Percolator.Core`** — the core cross-margin perpetuals exchange program (`21` live opcodes + dead-opcode rejection) — stated directly over the **real compiled `Percolator.Core.dispatch`** and **`Percolator.Core.entrypoint`**.

- **Declarative DSL Handlers (`handler = model`, READ THIS):**
  - [`Percolator/Core/Impl/Core.lean`](Impl/Core.lean) — Op 14 (`startWindDownHandler`) and Op 22 (`clearMatcherHandler`, `bindMatcherHandler`) on `VerifiedHandlerEv` (`DeclEvent.silent`, zero `sol_log_64` overhead)
  - [`Percolator/Core/Impl/Cash.lean`](Impl/Cash.lean) — Ops 6, 8, 24 (`depositCollateralHandler`, `depositInsuranceHandler`, `depositBufferHandler`) on shared `Query.CpiUpdate2` + `SplTransferCall` + `DslArith.pubkeyEq4`
  - [`Percolator/Core/Impl/Withdraw.lean`](Impl/Withdraw.lean) — Op 7 (`withdrawCollateralHandler`) on `VerifiedCpiHandler2` + `SplTransferCall` + pure margin/solvency specs
- **Compiled Program Modules (remaining 15 live ops + dispatcher):**
  - [`Percolator/Core/Dispatch.lean`](Dispatch.lean), [`Percolator/Core/SimpleOps.lean`](SimpleOps.lean), [`Percolator/Core/VaultOps.lean`](VaultOps.lean), [`Percolator/Core/TradeAndLiqOps.lean`](TradeAndLiqOps.lean), [`Percolator/Core/Kernels.lean`](Kernels.lean)
- **Audit Promises & Paired Non-Vacuity Witnesses (READ THIS — 41/41 promises):**
  - [`Percolator/Core/Audit/Core.lean`](Audit/Core.lean) — Ops 14, 22 (`RefinesEv` direct refinement to `Impl` + permissionlessness/owner-auth) + master `AllPromises` bundle
  - [`Percolator/Core/Audit/Withdraw.lean`](Audit/Withdraw.lean) — Shared vault audit combinators (`VaultTransferPromise`, `VaultRejectPromise`, `VaultBookNV`, `VaultRejectNV`, `RefinesEv`) + Op 7 (`WithdrawCollateral`)
  - [`Percolator/Core/Audit/Cash.lean`](Audit/Cash.lean) — Ops 6, 8 (`DepositCollateral`, `DepositInsurance`)
  - [`Percolator/Core/Audit/BufferAndIns.lean`](Audit/BufferAndIns.lean) — Ops 9, 21, 24, 25 (`WithdrawInsurance`, `ClaimReward`, `DepositBuffer`, `WithdrawBuffer`)
  - [`Percolator/Core/Audit/AdminAndOracle.lean`](Audit/AdminAndOracle.lean) — Ops 0, 2, 4, 5, 19 (`InitDex`, `CreateMarket`, `UpdateOracle`, `InitPortfolio`, `CloseAccount`)
  - [`Percolator/Core/Audit/WindDown.lean`](Audit/WindDown.lean) — Ops 10, 13, 16, 17 (`RefreshLeg`, `ClearDeadLeg`, `ResolveMarket`, `ClaimResolved`)
  - [`Percolator/Core/Audit/TradeAndLiq.lean`](Audit/TradeAndLiq.lean) — Ops 11, 12, 23 (`Trade`, `Liquidate`, `TradeWithMatcher`)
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

| Metric | Before (`a759fa0c`) | After (`core-audit-slim`) | Delta | Notes |
|---|---:|---:|---:|---|
| `Impl` (DSL specs) | `382` | `377` | `-5L` | Removed dead `clearMatcherMetas` (`-4L`) + replaced local `pubkeyEq` with `DslArith.pubkeyEq4` (`-1L`) |
| `ProgImpl` (compiled ops) | `2,149` | `2,149` | `0L` | Op 14 switched to `dsl_entry`; Op 22 uses `unroll_handler` over `VerifiedHandlerEv` (`DeclEvent.silent`) |
| `Audit` (statements + `*NV`) | `1,738` | `1,254` | **`-484L`** | DSL ops expressed over `RefinesEv` + shared `VaultTransferPromise`/`VaultRejectPromise`/`VaultBookNV`/`VaultRejectNV` combinators |
| `Audit / (Impl + ProgImpl)` | `0.69x` | **`0.50x`** | **`-0.19x`** | `(Impl + Audit) / Impl = 1.50x` |
| `SvmAud` (reached SDK) | `2,455` | `2,471` | `+16L` | Honest accounting of `DslEvent`, `DslGenericEntry`, `DslArith.pubkeyEq4`, `QueryDecode.inputs` |
| `Proofs` | `15,010` | `14,924` | `-86L` | Cleaned dead helper lemmas + simplified `Core`/`Cash`/`BufferAndIns` proofs |
| `Abi` (`#guard` suite) | `627` | `627` | `0L` | All real `Core.entrypoint` ABI tests passing |
| `promises` | `41/41` | **`41/41`** | `0` | 100% of promises + 1-to-1 outer-`∃` `*NV` witnesses preserved (Ops 6/7/8/14/22 strengthened) |
| `DEAD IMPL` | `1` (`clearMatcherMetas`) | **`0`** | `-1` | Every `Impl/` declaration is live in `Audit/` or `Dispatch` |

---

## Certified sBPF Artifact & Per-Op CU Benchmark

Compiled and certified with `lake exe lean-svm build Percolator.Core.Dispatch Percolator.Core.entrypoint -o build/percolator.so --certify`:

- **Binary:** `build/percolator.so` — **`115,136` bytes** (`-144 B` vs `115,280 B` at `a759fa0c`), `14,350` sBPF v3 instructions (`81` helpers), `.rodata = 0 B`, `stack frame = 800 B`, **`heap alloc = 0 B` (zero-allocation)**.
- **FIPS 180-4 SHA-256:** `7175df5dd6436c3b4810246ec3f484912692b76baa5775c0b3e9b0a27116a3bf` (pinned in [`TypedCertifiedCore.lean`](../Verify/TypedCertifiedCore.lean) and [`TypedCertifiedIndex.lean`](../Verify/TypedCertifiedIndex.lean)).
- **4/4 `--certify` Stages:** ELF verify PASSED, `validateLowerProgramABICursorScratch = true`, `certifyLoweredProg = true`, `validateOptProgram = true` (`327` verified pass steps), `validateProgramRefinement = true` (`0` unverified peephole rewrites).
- **LiteSVM Execution Evidence:** `100/100` `cargo test --release` + all `17/17` `svm-runner` suites (including 1,000-step + 5,000-step stateful fuzzers) PASS.

### Exact Per-Op CU Benchmark (6 Live DSL Ops, LiteSVM)

Measured on identical clean LiteSVM transactions comparing `a759fa0c` (`115,280 B`, `e6438d27...`) vs `core-audit-slim` (`115,136 B`, `7175df5d...`):

| Op | Instruction | DSL Implementation | Before (`a759fa0c`) | After (`core-audit-slim`) | Delta |
|---:|---|---|---:|---:|---:|
| **14** | `StartWindDown` | `VerifiedHandlerEv` (`DeclEvent.silent`) + `dsl_entry` | `425 CU` | **`319 CU`** | **`-106 CU`** (`-24.9%`) |
| **22** | `SetPortfolioMatcher` (clear) | `VerifiedHandlerEv` (`DeclEvent.silent`) + `unroll_handler` | `292 CU` | **`186 CU`** | **`-106 CU`** (`-36.3%`) |
| **22** | `SetPortfolioMatcher` (bind) | `VerifiedHandlerEv` (`DeclEvent.silent`) + `unroll_handler` | `324 CU` | **`218 CU`** | **`-106 CU`** (`-32.7%`) |
| **6** | `DepositCollateral` | Shared `Query.CpiUpdate2` + `DslArith.pubkeyEq4` + SPL CPI | `1,755 CU` | `1,755 CU` | `0 CU` |
| **8** | `DepositInsurance` | Shared `Query.CpiUpdate2` + `DslArith.pubkeyEq4` + SPL CPI | `1,765 CU` | `1,765 CU` | `0 CU` |
| **24** | `DepositBuffer` | Shared `Query.CpiUpdate2` + `DslArith.pubkeyEq4` + SPL CPI | `1,778 CU` | `1,778 CU` | `0 CU` |
| **7** | `WithdrawCollateral` (0-leg) | `VerifiedCpiHandler2` + PDA SPL CPI | `2,212 CU` | `2,212 CU` | `0 CU` |

Switching Ops 14 and 22 from `VerifiedHandler` (which emitted a trailing `sol_log_64(0,0,0,0,0)`) to `VerifiedHandlerEv` with `DeclEvent.silent` eliminates the syscall and its 5 register-setup instructions (`-106 CU` on executions reaching the removed trailing event, `-144 B` ELF size).

---

## Implementation Checklist (All 21 Live Core Opcodes + Dead Opcodes)

### Group A — 6 Live DSL `handler = model` Opcodes

| Op | Handler | DSL Spec (`Impl/`) | Audit File & Promises (`*NV` 1-to-1) | Security Summary |
|---:|---|---|---|---|
| **6** | `VaultOps.handleDepositCollateral` | `Impl/Cash.lean` (`depositCollateralHandler`) | `Audit/Cash.lean`: `DepositCollateralBooksAndOwner`, `DepositCollateralRejectsUnsigned` | Owner-free depositor-signed credit to `PortfolioHeader.capital` + `Dex.{totalCapital,vaultBalance}` with custody guard, 4-account frame, exact SPL flow, and unsigned/zero rejection. |
| **7** | `VaultOps.handleWithdrawCollateral` | `Impl/Withdraw.lean` (`withdrawCollateralHandler`) | `Audit/Withdraw.lean`: `WithdrawCollateralBooksAndOwner`, `WithdrawCollateralIMAtCurrentMarks`, `WithdrawCollateralRejectsUnsigned` | Owner-signed PDA SPL payout enforcing `amt ≤ capital`, IM at current marks across all active open legs (`checkAllLegsFreshLoop`), custody guard, 4-account frame, and unsigned/zero rejection. |
| **8** | `VaultOps.handleDepositInsurance` | `Impl/Cash.lean` (`depositInsuranceHandler`) | `Audit/Cash.lean`: `DepositInsuranceBooksAndSolvency`, `DepositInsuranceRejectsUnsigned` | Permissionless depositor-signed credit to `Market.insurance` + `Dex.{totalInsurance,vaultBalance}` in `ACTIVE`/`WINDDOWN`, preserving 5-bucket solvency and SPL custody. |
| **14** | `SimpleOps.handleStartWindDown` | `Impl/Core.lean` (`startWindDownHandler`, `dsl_entry`) | `Audit/Core.lean`: `StartWindDownPermissionless`, `StartWindDownRejectsFresh` | Exact `RefinesEv` refinement to `startWindDownHandler`: permissionless stale-oracle transition `ACTIVE → WINDDOWN` (also `WindDown.permissionless` byte-level commit in `PromiseWindDown.lean`) and strict rejection while oracle is fresh. |
| **22** | `SimpleOps.handleSetPortfolioMatcher` | `Impl/Core.lean` (`clearMatcherHandler`, `bindMatcherHandler`) | `Audit/Core.lean`: `SetMatcherOwnerOnly`, `SetMatcherRejectsUnsigned` | Exact `RefinesEv` refinement to `bindMatcherHandler` (3 accounts) and `clearMatcherHandler` (2 accounts): owner-only matcher binding/clearing with strict rejection of non-owner or unsigned callers. |
| **24** | `VaultOps.handleDepositBuffer` | `Impl/Cash.lean` (`depositBufferHandler`) | `Audit/BufferAndIns.lean`: `DepositBufferBooksAndSolvency`, `DepositBufferRejectsUnsigned` | Permissionless depositor-signed credit to `Market.buffer` + `Dex.{totalBuffer,vaultBalance}` in `ACTIVE`/`WINDDOWN`, preserving solvency and SPL custody. |

### Group B — 15 Remaining Live Opcodes + Dead Opcodes (Audited over Real `Core.dispatch`)

| Ops | Audit File | Promises (`*NV` 1-to-1) | Coverage |
|---|---|---|---|
| **9, 25, 21** (`WithdrawInsurance`, `WithdrawBuffer`, `ClaimReward`) | [`Audit/BufferAndIns.lean`](Audit/BufferAndIns.lean) | 6 promises + 6 `*NV` | Authority-gated PDA SPL payouts (`insuranceAuth`, `bufferAuth`, `rewardAuth`), solvency preservation, 4-account frame, unsigned/unauthorized rejection. |
| **0, 2, 4, 5, 19** (`InitDex`, `CreateMarket`, `UpdateOracle`, `InitPortfolio`, `CloseAccount`) | [`Audit/AdminAndOracle.lean`](Audit/AdminAndOracle.lean) | 10 promises + 10 `*NV` | On-chain PDA vault init & Token-2022 guard, market creation & insolvency envelope, oracle auth + per-slot price/funding clamp, portfolio init, zero-state account close + rent reclaim. |
| **13, 16, 17** (`ClearDeadLeg`, `ResolveMarket`, `ClaimResolved`) | [`Audit/WindDown.lean`](Audit/WindDown.lean) | 6 promises + 6 `*NV` | Dead-leg clearing (including cap=0 dust sweep), wind-down resolution (`STATUS_RESOLVED`), and resolved pro-rata claim payout. |
| **10, 11, 23** (`RefreshLeg`, `Trade`, `TradeWithMatcher`) | [`Audit/TradeAndLiq.lean`](Audit/TradeAndLiq.lean) | 7 promises + 7 `*NV` | Permissionless leg refresh, bilateral trade & IM/MM firewalls, external matcher CPI auth/bounds/header checks. |
| **12** (`Liquidate`) | *Pending (`Core-DSL-Op12`)* | — | Pending migration onto `#128` DSL + `Audit/` promises (20/21 live Core ops currently covered in `AllPromises`). |
| **Dead (`1, 3, 15, 18, 20, ≥26`)** | `Dispatch.lean` + `TypedCertifiedCore.lean` | `dispatch_invalid_opcodes_err`, `certified_core_unknown_opcode_rejects` | Immediate abort with `PErr.invalidInstruction` (`123`). |

---

## Trusted Base, Axioms & Hygiene

- **Pure-Kernel Axioms Only:** Every theorem in `Percolator.Core.Audit.` (`32` theorems) and `Percolator.Core.Proofs.` (`1,836` theorems) is verified by `LeanSVM.Verify.Hygiene.auditNamespace` in [`Percolator/Core/Check.lean`](Check.lean) to depend **strictly** on `[propext, Classical.choice, Quot.sound]`, with **0** `sorry`, **0** `admit`, **0** `native_decide`, **0** `bv_decide`, **0** `maxHeartbeats`, and **0** unconstrained existentials.
- **Named Runtime / Chain Assumptions:**
  - `AgaveTxBounds` — Agave transaction wire layout & non-wrap bounds (`LocalTxSetup`).
  - `VaultLive` / `CpiPolicyAgave` / `defaultCpiHandler` — Classic SPL Token v1 transfer semantics (with Token-2022 accounting proven separately in `AbstractToken2022VaultCpi` + `PromiseToken2022Trace` under `CpiPolicyAgaveToken2022` and `Token2022NoOwnerEscalation`).
  - `ExtendedSignerOk` — Agave CPI signer privilege propagation.
  - `CheckedArtifact` & `CheckedCursorRuntimeObligations` — Per-input compiler-to-ELF admissibility obligations for lifting source theorems to the certified sBPF ELF (see [`AUDIT_CORE.md`](../../AUDIT_CORE.md#certification--tcb-boundary) and [`PROOFS.md`](../../PROOFS.md)).
  - Standard TCB: Lean 4 kernel (`v4.36.0`), Solana Agave sBPF v3 VM, and SPL Token / Token-2022 on-chain programs.

---

## Honest Known Gaps

1. **15 of 21 Core ops are still imperative (`ProgImpl = 2,149L`) and Op 12 (`Liquidate`) awaits `Audit/` wiring:** Ops `0, 2, 4, 5, 9, 10, 11, 13, 16, 17, 19, 21, 23, 25` have full `Audit/` promises + `*NV` witnesses over real `Core.dispatch` (`20/21` live Core ops promised; Op 12 `Liquidate` is tracked in `Core-DSL-Op12`), but have not yet been migrated onto declarative `Impl/` DSL handlers.
2. **Op 22 `dsl_entry` elaboration budget:** Op 14 (`handleStartWindDown`) compiles directly via `dsl_entry`; Op 22 (`handleSetPortfolioMatcher`) stays on `unroll_handler` over `VerifiedHandlerEv` (`DeclEvent.silent`) because `dsl_entry` over 3-account `bindMatcherHandler` exceeds Lean's default 200k `whnf` heartbeat budget. Both get the full `-106 CU` win and exact `RefinesEv` refinement.
3. **`Percolator/AuditChecker.lean` retirement:** `Core/Check.lean` uses repo-local `#core_audit_check` while `ProgImpl > 0`; retiring it onto upstream `LeanSVM.Svm.Checker` (`#audit_check`) awaits porting the remaining imperative ops.
4. **Protocol-level gaps (`G1–G11`):** Full cross-opcode chain-level gaps (such as `Token2022HandlerPres` **G11**, `CheckedArtifact` external discharge **G6**, and abstract `CoreStep` refinement **G2**) remain tracked verbatim in [`PROOFS.md`](../../PROOFS.md) and [`AUDIT_CORE.md`](../../AUDIT_CORE.md).
