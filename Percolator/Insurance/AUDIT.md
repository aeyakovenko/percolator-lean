# Percolator Insurance Module (`Percolator.InsuranceModule`) — Audit Guide

This directory contains the standalone, human-auditable formal specification, real-entrypoint ABI checks, cross-program real-Core bridge audit, and kernel-checked Lean 4 proofs for **`Percolator.InsuranceModule`** (the companion insurance / buffer LP pool program for Percolator).

**Scope:** All 7 live handlers (`Op 0 InitPool`, `Op 1 Deposit`, `Op 2 Withdraw`, `Op 3 CloseReceipt`, `Op 4 RequestWithdraw`, `Op 5 CancelWithdraw`, `Op 6 Forfeit`), unknown-opcode rejection (`op ≥ 7` / empty ix), conditional paying LP exit liveness with destination SPL token settlement (`WithdrawLive` + 2-tx `DelayedExitLive`), Genesis-to-inductive pool/receipt typing (`InsOwnedTypedGenesis`, deriving `CoreDistinctFromPid` across Ops `0..6` via incompatible market magic), global share-sum ledger (`ShareLedgerGenesis`), and cross-op owner-only receipt framing (`OwnerOnlyReceiptFrame`) are specified directly over real compiled entrypoints in standalone `Audit/` and come with concrete outer-`∃` non-vacuity witnesses (`*NV`), one for each promise, except that `Deposit.Works` and `Deposit.Refused` serve the Deposit promises and `FailedCallChangesNothing`. Separately, [`CrossAudit.lean`](./CrossAudit.lean) specifies 5 cross-program universal promises over **real compiled `Percolator.Core.dispatch`** (`RealCoreSatisfiesWithdrawContract`, `RealCoreNoForgePid`, `RealCoreInsOwnedTypedPreserved`, `RealCoreWithdrawLive`, `RealCoreDelayedExitLive`) plus 1 concrete real-Core delayed-exit NV (`DelayedExitLiveRealCoreNV`).

- **Certified ELF:** `build/insurance_module.so` (`32,296` B, `3,995` sBPF instructions, zero-allocation, SHA-256 `efd08690941d5004fc127eb96fd9619bd955611036a7cc36455b863cdc8ea434`)
- **LiteSVM Integration Suite:** `140/140` tests passing (`cargo test --manifest-path svm-runner/Cargo.toml --release`)
- **Zero Cross-Program Core Leak in Standalone `Audit/`:** `Percolator/Insurance/Audit/` imports no Core code: of `Percolator.Core` only `Core.Records`, which says where the fields of a market lie (and zero `Verify/` / `Proofs/` / `CPI` / `QueryByte` modules). The slim cross-program real-Core Audit bridge lives separately in [`CrossAudit.lean`](./CrossAudit.lean) (`105` code LOC) and is proved by `Proofs/RealCoreNoForge.lean`, `Proofs/RealCorePidSlot.lean`, `Proofs/RealCoreLinkedBridge.lean`, `Proofs/RealCoreOp0.lean`, `Proofs/RealCoreStage.lean`, `Proofs/DepositLinked.lean`, `Proofs/RealCoreTyped.lean`, and `Proofs/RealCoreExit.lean` (alongside the concrete Op 8 / Op 9 settlement witnesses in `Proofs/InsuranceCpiNVCore.lean` and `Proofs/InsuranceCpiNVWdr.lean`).

---

**Before you deposit:** `InitPool` accepts any program as Core. Read `percolatorProg` in the pool and check that it is the Core you mean.

## Audit Surface vs. Implementation LOC

Standalone `Audit < Impl` holds strictly on both code LOC (excluding blank lines and comments) and raw LOC:

| Layer | File(s) | Code LOC | Raw LOC | Imports `Percolator.Core`? | Human-Audited? |
| --- | --- | ---: | ---: | :---: | :---: |
| **Implementation** | [`../InsuranceModule.lean`](../InsuranceModule.lean), [`Impl/`](./Impl/) | **955** | 1,289 | No | Reference impl |
| **Audit Spec (Half 1)** | [`Audit/Insurance.lean`](./Audit/Insurance.lean) | **157** | 236 | **No** | **YES** |
| **Audit Spec (Half 2)** | [`Audit/InsuranceCpi.lean`](./Audit/InsuranceCpi.lean) | **388** | 476 | **No** | **YES** |
| **Audit Spec (Deposit)** | [`Audit/InsuranceDeposit.lean`](./Audit/InsuranceDeposit.lean) | **81** | 141 | `Core.Records` | **YES** |
| **Audit Spec (CloseReceipt)** | [`Audit/InsuranceClose.lean`](./Audit/InsuranceClose.lean) | **21** | 37 | **No** | **YES** |
| **Audit Spec (Request, Cancel, Forfeit)** | [`InsuranceRequest.lean`](./Audit/InsuranceRequest.lean), [`InsuranceCancel.lean`](./Audit/InsuranceCancel.lean), [`InsuranceForfeit.lean`](./Audit/InsuranceForfeit.lean) | **107** | 193 | `Core.Records` | **YES** |
| **Audit Spec (since when shares earn)** | [`Audit/InsuranceStart.lean`](./Audit/InsuranceStart.lean) | **24** | 43 | **No** | **YES** |
| **Audit Spec (the list of all, failed calls)** | [`Audit/InsuranceAll.lean`](./Audit/InsuranceAll.lean) | **17** | 25 | **No** | **YES** |
| **Total Standalone Audit** | `Percolator/Insurance/Audit/*.lean` | **795** | 1,151 | `Core.Records` | **YES (`795 < 955`)** |
| **Cross-Program Real-Core Bridge** | [`CrossAudit.lean`](./CrossAudit.lean) | **106** | 146 | `Core.Dispatch` directly | **YES** (`#263` bridge) |
| **ABI `#guard`s** | [`Abi/Insurance.lean`](./Abi/Insurance.lean), [`Abi/InsuranceCpi.lean`](./Abi/InsuranceCpi.lean) | — | 610 | No | **YES** (32 `#guard`s) |
| **Proofs** | `Percolator/Insurance/Proofs/*.lean` | — | — | Direct: `InsuranceCpiNVCore` only; transitive (31 modules, e.g., via `Verify/AbstractInsuranceSpecs` → `AbstractKernelSpecsCtx` → `Core.Kernels` or `CrossAudit`): `Insurance`, `DepositLinked`, `InsuranceCpiNVWdr`, `RealCore*`, etc. | **No** (Lean kernel) |

---

## By-Hand Handler Checklist

Every handler in `Percolator.InsuranceModule.dispatch` (all 7 live opcodes + unknown-opcode fallback + cross-op global invariants + real-Core cross-program bridge) is accounted for below:

| Handler / Property | Safety / Liveness Promise (`∀`) | Negative / Rejection Promise (`∀`) | Paired `*NV` Witness (`∃`) | Exact Premise Alignment |
| --- | --- | --- | --- | --- |
| **Op 0 (`InitPool`)** | `InitPoolCreatesBoundPool` (PDA binding, `totalShares = 0`, frame outside `pool`/`payer`) | `InitPoolRejectsBadSetup` (missing payer sig, pool sig, non-zero owner/size, low rent, cooldown overflow) | `InitPoolCreatesBoundPoolNV`, `InitPoolRejectsBadSetupNV` | `insOk` / `runIns` |
| **Op 1 (`Deposit`)** | Seven short promises in `namespace Deposit` ([`InsuranceDeposit.lean`](./Audit/InsuranceDeposit.lean)): `OnlyAndAlwaysIfAllowed`, `AsksCoreForPayment`, `PoolHasMore`, `ReceiptHasMore`, `OnlyRoundingIsLost`, `NothingElseOfOurs`, `Works` | `Allowed` is one list of conditions: a deposit succeeds only when they all hold. `FailedCallChangesNothing` says what a failure leaves, for all opcodes | `Works` (an ordinary deposit, and a first deposit with an unused receipt into a buffer pool) | `Attempt`: any chain, signers and data, and any called program that obeys the runtime rules (`CpiPolicyNested`), also one that itself calls other programs. When a deposit is allowed and Core accepts it, it succeeds. The witness runs against a stub Core that accepts every call and moves no tokens. The promises speak about the requested `amount`; that the money arrives is Core's promise, and no general theorem here proves it. `depCore_settled` shows it for one concrete deposit made by calling the real Core directly, not through this program. |
| **Op 2 (`Withdraw`) — Safety & Books** | `WithdrawCashOnlyAndBounds` (`ix.size = 9 ∨ 17 ≤ ix.size`, slippage guard `17 ≤ ix.size → minPayout ≤ payout` including padded ix per `#266`, cash-only `payout ≤ cash` where `cash := insWithdrawCash` is `mkt.insurance` for `kind = 0` or `mkt.buffer` for `kind = 1` when `insMktMatchesPool`, and `0` otherwise; staying-LP ratio monotonicity, **unconditional** `withdrawnPool`/`withdrawnReceipt` on BOTH `payout = 0` and `payout > 0` for any `cpi`, works while `insFronted > 0`) | `WithdrawRejectsInvalidCall` (unsigned, wrong owner, truncated length `ix.size ≠ 9 ∧ ix.size < 17`, unmet slippage `17 ≤ ix.size ∧ payout < minPayout`, `burn = 0`, `burn > shares`, `shares > totalShares`, active cooldown, missing/immature queue) | `WithdrawCashOnlyAndBoundsNV`, `WithdrawRejectsInvalidCallNV` (incl. 18B padded `#266` reject witness) | `insCpiOk` + `withdrawCoreCheckCpi` (matches `∀` premise directly). The witness runs against a stub Core that checks the call and returns success but moves no tokens. For `payout > 0` the promise speaks about the requested payout; `RealCoreWithdrawLive` (`CrossAudit.lean`) proves the real payment with the real Core and the classic token program, under the preconditions that it lists. |
| **Op 2 (`Withdraw`) — Paying Exit Liveness (`WdLive`)** | `WithdrawLive` (instant `delay = 0` & matured delayed `delay > 0`, `kind = 0/1`, paying `payout > 0` & `payout = 0`, even while `insFronted > 0`, under conditional `CoreAccepts`, concluding `WithdrawSettled`: unconditional pool/receipt bookkeeping, plus when `0 < payout` exact external settlement `dest.splAmount = old + payout`, `vault - payout`, `mkt - payout`, `dex.tot - payout`, `dex.vaultBalance - payout`) | *(covered by `WithdrawRejectsInvalidCall`)* | `WithdrawLiveNV` (`delay = 0`, `insFronted > 0`, `burn > 0`, `payout > 0`, `WithdrawSettled`) | `insCpiOkL` + conditional `CoreAccepts` |
| **Op 4 → Tick → Op 2 (`Exit`)** | `DelayedExitLive` (shares that are worth something, 2-tx queued exit: `Op 4 RequestWithdraw` → slot tick `slot2 ≥ slot + delay` → paying `Op 2 Withdraw` under conditional `CoreAccepts`, concluding `WithdrawSettled` crediting `dest.splAmount` by `+payout`) | *(covered by the first Request sentence + `WithdrawRejectsInvalidCall`)* | `DelayedExitLiveNV` (`delay > 0`, `pending = 0`, `slot2 ≥ slot + delay`, `payout > 0`, `WithdrawSettled`) | `insOk` → `insCpiOkL` + conditional `CoreAccepts` |
| **Op 3 (`CloseReceipt`)** | Three short promises in `namespace CloseReceipt` ([`InsuranceClose.lean`](./Audit/InsuranceClose.lean)): `OnlyAndAlwaysIfAllowed`, `ReceiptIsGone`, `Works` | `OnlyAndAlwaysIfAllowed` says exactly when a close succeeds, so every other call is refused | `Works` | `Attempt`: any chain, signers, data and called program |
| **Op 4 (`RequestWithdraw`)** | Four short promises in `namespace Request` ([`InsuranceRequest.lean`](./Audit/InsuranceRequest.lean)): `OnlyAndAlwaysIfAllowed`, `IsQueued`, `NothingElse`, `Works` | `OnlyAndAlwaysIfAllowed` says exactly when a request succeeds, so every other call is refused | `Works` (an insurance pool with money lent out, and a buffer pool) | `Attempt`: any chain, signers, data and called program |
| **Op 5 (`CancelWithdraw`)** | Four short promises in `namespace Cancel` ([`InsuranceCancel.lean`](./Audit/InsuranceCancel.lean)): `OnlyAndAlwaysIfAllowed`, `RequestIsGone`, `NothingElse`, `Works` | As for Op 4 | `Works` | As for Op 4 |
| **Op 6 (`Forfeit`)** | Seven short promises in `namespace Forfeit` ([`InsuranceForfeit.lean`](./Audit/InsuranceForfeit.lean)): `OnlyAndAlwaysIfAllowed`, `ReceiptIsEmpty`, `PoolHasFewer`, `NothingElse`, `Works`, `RequestOrForfeit`, `LentIsNotLost` | As for Op 4 | `Works` (a market that is gone, and one with no insurance left), `LentIsNotLost` | As for Op 4 |
| **Op ≥ 7 / Empty** | — | `DispatchRejectsUnknownOpcode` (`ix.size = 0 ∨ 7 ≤ op` rejects for any `cpi`) | `DispatchRejectsUnknownOpcodeNV` | `insCpiOk` (any `cpi`) |
| **Every successful call** | — | `Program.OnlyListed` ([`InsuranceProgram.lean`](./Audit/InsuranceProgram.lean)): a successful call has instruction data and its first byte is 0 to 8, so there is no hidden operation | — | `Program.OnlyListed` |
| **Op 0 / Op 7 (`InitPool`)**, payer | — | `InitPoolCall.TakesNothingFromData` ([`InsuranceInitPool.lean`](./Audit/InsuranceInitPool.lean)): `InitPool` takes nothing from a payer that holds data, so never from a receipt or a pool | — | `InitPoolCall` (`svm_call`) |
| **Op 1 (`Deposit`)**, real Core | — | `Deposit.TheMoneyArrives` ([`InsuranceDeposit.lean`](./Audit/InsuranceDeposit.lean)): with the real Core, exactly the amount leaves the depositor's token account, arrives in the vault and in this market's insurance or buffer, and the rest of the market stays | `Works` (both kinds, real Core) | `Deposit` (`svm_call`) |
| **Genesis `CoreDistinctFromPid` (`InsOwnedTypedGenesis`)** | `InsOwnedTypedGenesis` (establishes `InsOwnedTyped` — every `pid`-owned `InsPool` has `pool.core ≠ pid` and valid size, every `pid`-owned `InsReceipt` has `magic = 0 ∨ magic = MAGIC_INS_RECPT` and valid size — at empty Genesis and preserves it across ALL Ops `0..6` under standalone `runInsCpi` using `defaultCpiHandler` on Op 0 and real-Core-compatible `CpiNoForgePid` on non-Op-0 ops; derives `CoreDistinctFromPid` from `InsOwnedTyped` + incompatible market magic `MAGIC_INS_POOL/RECPT/0 ≠ MAGIC_MARKET`) | — | `InsOwnedTypedGenesisNV` (Op 0 Genesis witness establishing `insOk ∧ InsOwnedTyped ∧ CoreDistinctFromPid`) | `insOk` (Op 0) / `insCpiOk` (Op 0 `defaultCpiHandler` & Op `≥ 1` `CpiNoForgePid`) |
| **Cross-Op Share Ledger (`Genesis` + All Ops)** | `ShareLedgerGenesis` (Op 0 Genesis establishes `Σ live receipts ≤ totalShares = 0` given no pre-existing receipts for the new pool; ALL ops `0..6` + `≥ 7` preserve `∃ keys', ShareLedgerInv` for any `TargetPoolLive`, using `defaultCpiHandler` on Op 0 and real-Core-compatible `CpiNoForgePid` on non-Op-0 ops under `CoreDistinctFromPid`) | — | `ShareLedgerGenesisNV` (3-part: Op 0 Genesis with no pre-existing receipts + Op 0 preservation with `defaultCpiHandler` & `TargetPoolLive` + Op 2 Withdraw preservation under `CpiNoForgePid` & `TargetPoolLive`) | `insOk` (Op 0) / `insCpiOk` (Op 0 `defaultCpiHandler` & Op `≥ 1` `CpiNoForgePid`). These runs do not include account changes made by programs that Core calls. No version of this promise with the real Core exists yet. |
| **Cross-Op Owner-Only Receipt Frame** | `OwnerOnlyReceiptFrame` (across ALL ops `0..6` + `≥ 7`, using `defaultCpiHandler` on Op 0 and arbitrary `cpi` on Op `≥ 1`, any live `pid`-owned `InsReceipt` whose owner did not sign keeps `owner = pid` and exact `data` bytes) | — | `OwnerOnlyReceiptFrameNV` (matches `OwnerOnlyReceiptFrame` including Op 0 `defaultCpiHandler` restriction) | `insOk` (Op 0) / `insCpiOk` (`Op ≥ 1`, any `cpi`) |
| **Since when shares earn, all Ops** | `EarningStartsNow` (after any instruction, a receipt either starts at the current slot, or it was there before with the same start and at least as many earning shares; its pool never changes; same premises as `ShareLedgerGenesis`). `IncentivesModule` relies on it | — | `EarningStartsNowNV` (a withdrawal that keeps the start) | `runInsCpi` |
| **Cross-Program Real Core (`CrossAudit.lean`)** | `RealCoreSatisfiesWithdrawContract` (REAL compiled `Percolator.Core.dispatch` satisfies conditional `CoreAccepts` on Ops 9 / 25!), `RealCoreNoForgePid` (REAL Core satisfies `CpiNoForgePid` on Ops 8/9/24/25!), `RealCoreInsOwnedTypedPreserved` (linked `runInsCpiL` preserves `InsOwnedTyped` across ALL Ops `0..6` with REAL Core!), `RealCoreWithdrawLive`, `RealCoreDelayedExitLive` | — | `DelayedExitLiveRealCoreNV` (1 concrete real-Core witness: 2-tx `Op 4 -> tick -> Op 2` executing REAL `Percolator.Core.dispatch` with `insFronted = 2,000 > 0` and crediting `dest.splAmount` by exact `+2,500`) | `insOk` → `insCpiOkL` over `realCoreCpi` (`Percolator.Core.dispatch`) |

---

## Reading Lean as a Rust Engineer

If you read Rust (`solana-program` / Anchor / Pinocchio) and have never read Lean 4, you only need six correspondences to audit `Percolator/Insurance/Audit/` and `Percolator/Insurance/CrossAudit.lean`:

| Lean 4 syntax | Rust mental model |
| --- | --- |
| `Prop` / `def MyPromise : Prop := ...` | A specification / contract invariant (a statement to be proved, not runtime code). |
| `theorem foo : MyPromise := ...` | A compiler-checked proof that `MyPromise` holds for **all** inputs, not just sampled test cases. |
| `∀ x y, P x y → Q x y` | "For every `x`, `y`, if `P(x, y)` holds then `Q(x, y)` holds" (universal `assert!` over every possible account layout and chain state). |
| `∃ x, P x ∧ Q x` | "There exists at least one concrete `x` such that `P(x) && Q(x)`" (used in `*NV` witnesses and post-state existence). |
| `∧` / `∨` / `¬` / `→` | Logical `&&` / `\|\|` / `!` / `if ... then ...`. |
| `dispatch input s0 = .ok () post` | Rust `Result::Ok(post)` from executing the real program entrypoint on serialized SVM memory `s0`. `.err code _` is `Result::Err(code)`. |

### Two Key Audit Principles

1. **You do NOT need to read `Proofs/*.lean`.**
   Audit only [`Audit/Insurance.lean`](./Audit/Insurance.lean), [`Audit/InsuranceCpi.lean`](./Audit/InsuranceCpi.lean), [`Audit/InsuranceDeposit.lean`](./Audit/InsuranceDeposit.lean), [`Audit/InsuranceRequest.lean`](./Audit/InsuranceRequest.lean), [`Audit/InsuranceCancel.lean`](./Audit/InsuranceCancel.lean), [`Audit/InsuranceForfeit.lean`](./Audit/InsuranceForfeit.lean), [`Audit/InsuranceClose.lean`](./Audit/InsuranceClose.lean), [`Audit/InsuranceStart.lean`](./Audit/InsuranceStart.lean), [`Audit/InsuranceAll.lean`](./Audit/InsuranceAll.lean), [`CrossAudit.lean`](./CrossAudit.lean), [`Abi/Insurance.lean`](./Abi/Insurance.lean), and [`Abi/InsuranceCpi.lean`](./Abi/InsuranceCpi.lean). Lean's kernel mechanically verifies `Proofs/Insurance.lean` (`insurance_complete : InsurancePromises`, 5 conjuncts), `Proofs/InsuranceCpiComplete.lean` (`insurance_cpi_complete : InsuranceCpiPromises`, 23 conjuncts, the first four of which are the lists of seven Deposit, four Request, four Cancel and seven Forfeit promises), and `Proofs/RealCoreExit.lean` (`real_core_exit_complete : RealCoreExitPromises`, 6 conjuncts) using strictly `[propext, Classical.choice, Quot.sound]` with zero `sorry`, zero `admit`, zero `native_decide`, and zero `bv_decide`.
2. **`*NV` witnesses (`∃`) show that the promises are not empty.**
   In `Audit/Insurance.lean` and `Audit/InsuranceCpi.lean` each universal promise has its own witness. `Deposit.Works` shows two deposits. They run with a stub Core; no witness makes a Deposit through this program into the real Core. Separately, `CrossAudit.lean` exports 5 cross-program universal promises (`RealCoreSatisfiesWithdrawContract`, `RealCoreNoForgePid`, `RealCoreInsOwnedTypedPreserved`, `RealCoreWithdrawLive`, `RealCoreDelayedExitLive`) and 1 concrete real-Core delayed-exit NV (`DelayedExitLiveRealCoreNV`), executing REAL `Percolator.Core.dispatch` through `DelayedExitLive` and paying exact `+2,500` to an LP while `insFronted = 2,000 > 0`.

### Local Verification Command

To verify the entire Insurance Audit + Cross-Program Real-Core Bridge + ABI + Proofs bundle without building unrelated Core/Verify targets:

```bash
lake build --wfail \
  Percolator.Insurance.Abi.Insurance \
  Percolator.Insurance.Abi.InsuranceCpi \
  Percolator.Insurance.Proofs.Insurance \
  Percolator.Insurance.Proofs.InsuranceCpiNVCore \
  Percolator.Insurance.Proofs.InsuranceCpiComplete \
  Percolator.Insurance.Proofs.RealCoreExit
```

A zero exit code confirms that all 34 conjuncts (`5` in `InsurancePromises`, the last of which is the list of CloseReceipt promises, + `23` in `InsuranceCpiPromises`, the first four of which are the lists of Deposit, Request, Cancel and Forfeit promises, + `6` in `RealCoreExitPromises`), both standalone Core settlement witnesses (`depCore_settled`, `withdraw_core_settled`), all 32 real-entrypoint `#guard`s, and `LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Insurance.Proofs."` pass with zero warnings (`--wfail`).

---

## Not Proved

- That the pool's total always equals the locked shares plus the shares of all existing receipts is neither stated nor proved: `ShareLedgerGenesis` proves only `≤`, for single calls, and equality needs a model of one whole transaction (lean-svm#185).
- That a successful deposit moves exactly `amount` into the vault and raises the market's cash by it is not proved with the real Core.
- That Core never changes which pool a market names (`insuranceAuth`, `bufferAuth`) while the market exists was read in the code, not proved. It holds only for a pool that names the real Core: `InitPool` accepts any program.
- That the real Core accepts every allowed deposit is not proved: `Deposit.OnlyAndAlwaysIfAllowed` takes its acceptance as a condition.
- `Withdraw.SucceedsWithTheRealCore` (1b) assumes about Solana that a call of the real Core that would succeed does succeed (`CoreAnswers`, that is `AnswersIfRuns` of lean-svm; the compute budget and the depth of calls are taken to suffice). No other sentence assumes it.

---

## Issue `#252` Resolution (`insFronted` LP Deposit Dilution)

- **Root Cause:** Previously, `handleDeposit` priced `kind = 0` insurance LP shares at `I + F` (`mkt.insurance + mkt.insFronted`) while `handleWithdraw` / `cashOut` redeemed strictly against liquid cash `I`. An LP depositing while `F > 0` received fewer shares and risked immediate dilution on `F` write-offs; pricing deposits at `I` while `F > 0` would let incoming LPs front-run pending `insFronted` repayments at existing LPs' expense.
- **Fix (Option b in `Percolator/InsuranceModule.lean`):**
  `depositRead` rejects `kind == 0` deposits whenever `mkt.insFronted > 0` (`PErr.nonzeroState = 119`).
  - Protects incoming LPs from instant dilution on fronted-insurance write-offs and existing LPs from front-running of fronted-insurance repayments.
  - Leaves `Op 2 Withdraw` enabled while `mkt.insFronted > 0` (existing LPs can withdraw against liquid `I` whenever cooldown, delay, and Core payout CPI preconditions hold).
- **Proved Properties:**
  - `Deposit.OnlyAndAlwaysIfAllowed`: a successful deposit into an insurance pool had `mkt.insFronted = 0`. A first deposit mints `amount - 1_000` and locks the rest; a later one mints `floor(amount * totalShares / cash)`.
  - `Deposit.AsksCoreForPayment`: the pool's Core was called once with exactly this deposit and accepted. That the money arrives is Core's promise.
  - If it arrives, the other holders are not diluted: the new shares' part of the cash is at most `amount` (`Deposit.OnlyRoundingIsLost`).
  - `WithdrawCashOnlyAndBounds`, `WithdrawLive`, `DelayedExitLive`, `RealCoreWithdrawLive`, `RealCoreDelayedExitLive`, standalone paying-stub NV witnesses (`WithdrawLiveNV`, `DelayedExitLiveNV` in `Proofs/InsuranceExitNV.lean` via `withdrawCorePayCpi`), and the genuine real-Core cross-program NV witness (`DelayedExitLiveRealCoreNV` in `Proofs/RealCoreExit.lean` executing `Percolator.Core.dispatch`): Withdrawals redeem strictly against liquid `I` and succeed — crediting `dest.splAmount` by exact `+payout` through REAL `Percolator.Core.dispatch` — even while `mkt.insFronted = 2,000 > 0`.

---

## Known Gaps & Trust Boundaries

Auditors and integrators must explicitly note the following scope boundaries and external dependencies:

1. **Standalone vs. Cross-Program Core Boundary (`CoreAccepts`, `CpiNoForgePid`, `InsOwnedTypedGenesis` vs. `RealCoreInsOwnedTypedPreserved`):**
   To keep standalone `Percolator/Insurance/Audit/` decoupled from Core's code (`795 < 955` code LOC, only `Core.Records` imported), `Audit/InsuranceCpi.lean` states conditional `CoreAccepts` (requiring `CoreWithdrawPre` + Agave-valid 7-account Core Op 9 / Op 25 CPI preconditions and concluding exact 4-account settlement: `dest.splAmount + payout`, `vault - payout`, `mkt - payout`, `dex.tot - payout`, `dex.vaultBalance - payout`) and real-Core-compatible `CpiNoForgePid` (scoped to 9-byte Core liquidity CPIs `Ops 8/9/24/25` under `CpiInfosClean` + `cpiPrivilegesValid`). In [`CrossAudit.lean`](./CrossAudit.lean), both callee contracts are **discharged against REAL compiled `Percolator.Core.dispatch`** (`real_core_satisfies_withdraw_contract` in `Proofs/RealCoreExit.lean` and `real_core_no_forge_pid` in `Proofs/RealCoreNoForge.lean`), instantiating universal `RealCoreWithdrawLive`, `RealCoreDelayedExitLive`, and concrete `DelayedExitLiveRealCoreNV`. `CoreDistinctFromPid` (`pool.core ≠ pid`) is derived inductively from `InsOwnedTyped` account typing (every `pid`-owned account is either a `MAGIC_INS_POOL` pool or a `MAGIC_INS_RECPT` / fresh `magic = 0` receipt, never `MAGIC_MARKET`) combined with `Op 0 InitPool` validating `mkt.owner = core` and `mkt.magic = MAGIC_MARKET` (`MAGIC_INS_POOL / MAGIC_INS_RECPT / 0 ≠ MAGIC_MARKET`) — not an `Op 0` premise or explicit runtime check. Standalone `InsOwnedTypedGenesis` (`Proofs/InsuranceCoreDistinct.lean`) proves preservation under `runInsCpi` (`linkedCalleeProgs = []`), while `RealCoreInsOwnedTypedPreserved` (`Proofs/RealCoreTyped.lean`) proves preservation under linked `runInsCpiL` (`linkedCalleeProgs = [pubkeyToBytes core]`) with `realCoreCpi`.
2. **Classic SPL Token v1 Only (`#250` Token-2022 Extensions):**
   The formal SPL Token CPI settlement proofs cover **classic SPL Token v1** (zero transfer fee, no transfer hook, no permanent delegate). Token-2022 mints with non-zero transfer fees, hooks, or permanent delegates are outside the verified token transfer model.
3. **Price / Market Solvency Risk:**
   Severe oracle or mark-price moves can cause trader liquidation shortfalls that draw down liquid `mkt.insurance` (`I`) or increase `mkt.insFronted` (`F`), potentially reducing `I` to `0` (`payout = 0`). Formal proofs guarantee exact pro-rata share accounting and, provided that a deposit's `amount` arrives in the market's cash, non-dilution of staying LPs. They do not guarantee principal against market bad debt.
4. **Keeper & Clock Liveness:**
   Reopening `Op 1 Deposit` on `kind = 0` pools after `mkt.insFronted > 0` requires permissionless keeper/crank settlement (`RefreshLeg` / Core repayment) to return `insFronted` to `0`. Delayed exits (`DelayedExitLive`) rely on Solana slot progression (`c.slot` via `Sysvar::Clock`) reaching `slot + delay`.
5. **First-Deposit Dead Shares & Floor Rounding:**
   The initial deposit on an empty pool (`totalShares = 0`) locks `DEAD_INS_SHARES = 1_000` shares and one more for each unit of cash that was already there (`minted = amount - 1_000`, new total `cash + amount`). The deposit credits them to no receipt. That no receipt holds them needs a share ledger that was right before (`ShareLedgerGenesis`), and that they stay locked over all later transactions is not proved (see Not Proved). `Deposit.OnlyRoundingIsLost` bounds what the new shares are worth at once, for both kinds of pool: never more than `amount`; on the first deposit exactly `amount - 1_000`; on a later one less than one unit plus the cash per share is lost, so at most one unit while cash does not exceed the new total.
6. **Runtime & Compiler Trust Boundary:**
   Proofs hold over `LeanSVM`'s formal sBPF/Agave model (`serializeTx`, `commitTx`, `defaultCpiHandler` for SystemProgram & classic SPL Token v1, `Sysvar::Clock`, and kernel SHA-256 / Ed25519 off-curve PDA checks). sBPF ELF code generation (certified by `lean-svm --certify` on `build/insurance_module.so`), Solana validator consensus, RPC transport, and off-chain transaction construction lie outside the Lean kernel proof boundary.
