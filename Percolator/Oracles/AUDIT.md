# Companion Oracles Formal Audit Guide (`OracleAdapter` & `EwmaOracle`)

This audit guide documents the formally verified security promises for both Percolator companion oracle programs — **`Percolator.OracleAdapter`** and **`Percolator.EwmaOracle`** — stated directly over their **real compiled `dispatch` and `entrypoint`** functions with **ZERO transitive import of `Percolator.Core` / `PercolatorCore`** in `Audit/`.

- **Audit Statements (READ THIS — 803L total vs 1,465L Impl = `0.55x`):**
  - [`Percolator/Oracles/Audit/OracleAdapter.lean`](Audit/OracleAdapter.lean) (320L vs 872L Impl = `0.37x`) — 5 universal promises + 5 paired 1-to-1 `*NV` witnesses
  - [`Percolator/Oracles/Audit/EwmaOracle.lean`](Audit/EwmaOracle.lean) (465L vs 593L Impl = `0.78x`) — 7 universal promises + 7 paired 1-to-1 `*NV` witnesses
  - [`Percolator/Oracles/Audit/OraclesAll.lean`](Audit/OraclesAll.lean) (18L) — Combined master bundle (`OraclesAllPromises`)
- **Executable Real-Entrypoint ABI Suites (28 `#guard`s):**
  - [`Percolator/Oracles/Abi/OracleAdapter.lean`](Abi/OracleAdapter.lean) (203L) — 12 real `OracleAdapter.entrypoint` `#guard`s (real off-curve SHA-256 PDA, bump `252`)
  - [`Percolator/Oracles/Abi/EwmaOracle.lean`](Abi/EwmaOracle.lean) (240L) — 16 real `EwmaOracle.entrypoint` `#guard`s (real off-curve SHA-256 PDA, bump `254`)
- **Kernel-Checked Proofs (machine-verified, no human read needed):**
  - [`Percolator/Oracles/Proofs/OracleAdapterCommon.lean`](Proofs/OracleAdapterCommon.lean) (666L) — Shared SVM/frame/clock/PDA helpers for `OracleAdapter`
  - [`Percolator/Oracles/Proofs/OracleAdapterInit.lean`](Proofs/OracleAdapterInit.lean) (1,165L) — Universal Op 0 proofs (`AdapterInitAuthAndPin`, `AdapterInitRejectsBadAuthOrParams`)
  - [`Percolator/Oracles/Proofs/OracleAdapterCrank.lean`](Proofs/OracleAdapterCrank.lean) (849L) — Universal Op 1 & unknown-op proofs (`AdapterCrankGuardAndClamp`, `AdapterCrankRejectsStaleOrBadFeed`, `AdapterUnknownOpRejects`)
  - [`Percolator/Oracles/Proofs/OracleAdapterNV.lean`](Proofs/OracleAdapterNV.lean) (163L) — All 5 `OracleAdapter` `*NV` witnesses + `oracleAdapter_complete`
  - [`Percolator/Oracles/Proofs/EwmaOracleInitHelper.lean`](Proofs/EwmaOracleInitHelper.lean) (806L) — Shared PDA/Clock/frame helpers for `EwmaOracle`
  - [`Percolator/Oracles/Proofs/EwmaOracleInit.lean`](Proofs/EwmaOracleInit.lean) (936L) — Universal Op 0 proofs (`EwmaInitAuthAndBudget`, `EwmaInitRejectsBadAuthOrBudget`)
  - [`Percolator/Oracles/Proofs/EwmaOracleCrank.lean`](Proofs/EwmaOracleCrank.lean) (638L) — Universal Op 1 & unknown-op proofs (`EwmaCrankGuardAndBounds`, `EwmaCrankRejectsTerminatedOrSpoofed`, `EwmaUnknownOpRejects`)
  - [`Percolator/Oracles/Proofs/EwmaOracleSettle.lean`](Proofs/EwmaOracleSettle.lean) (1,145L) — Universal Op 2 proofs (`EwmaTriggerSettleMonotonicAndFrame`, `EwmaTriggerSettleRejectsAfterHoursOrPremature`)
  - [`Percolator/Oracles/Proofs/EwmaOracleNV.lean`](Proofs/EwmaOracleNV.lean) (249L) — All 7 `EwmaOracle` `*NV` witnesses + `ewmaOracle_complete` + `oracles_all_complete` + full `Percolator.Oracles.` namespace hygiene audit

---

## Reading Lean as a Rust Engineer (2-Minute Primer)

You do **not** need to know Lean to audit what these oracle programs guarantee. Only `Audit/*.lean` (803L of concise universal promises) and the two on-chain programs ([`OracleAdapter.lean`](../OracleAdapter.lean), [`EwmaOracle.lean`](../EwmaOracle.lean)) require human review:

| Lean syntax | Rust mental model |
|---|---|
| `Prop` / `def MyPromise : Prop := ...` | A formal specification / invariant claim (a type whose inhabitants are proofs). |
| `theorem my_proof : MyPromise := ...` | A compile-time guarantee checked by Lean's kernel that `MyPromise` holds for **all** inputs. |
| `∀ x, P x` | "For every possible input `x` (all `Chain`s, `Pubkey`s, `UInt64`s, accounts)..." — exhaustive over the full `2^64` state space. |
| `∃ x, P x` | "There exists a concrete input `x` such that `P x` holds." |
| `A → B` | "If precondition `A` holds, then postcondition `B` holds." |
| `dispatch input s = .ok () post` | `Result::Ok(post)` — the on-chain instruction succeeded and produced SVM state `post`. |
| `dispatch input s = .err e s` | `Result::Err(e)` — the instruction aborted with error code `e` and left state unchanged. |
| `adapterOk` / `ewmaOk` | Transaction succeeded under the real `OracleAdapter.dispatch` / `EwmaOracle.dispatch` with `defaultCpiHandler`. |
| `adapterOkWith cpiH` / `ewmaOkWith cpiH` | Transaction succeeded under the real `dispatch` parameterized over **any** external `cpiH : VerifyCpiHandler`. |
| `*NV` (Non-Vacuity Witness) | A **proved concrete integration test** (`∃ c ..., ...`) proving the universal promise's preconditions are satisfiable on a real transaction (prevents vacuous `False → anything` proofs!). |
| Why you don't need to read `Proofs/` | Lean's small trusted kernel machine-checks every proof under strictly standard axioms `[propext, Classical.choice, Quot.sound]` (zero `sorry`, zero `admit`, zero `native_decide`, zero `bv_decide`, zero `maxHeartbeats`). |
| Local verification | `lake build --wfail Percolator.Oracles.Audit.OraclesAll Percolator.Oracles.Abi.OracleAdapter Percolator.Oracles.Abi.EwmaOracle Percolator.Oracles.Proofs.OracleAdapterNV Percolator.Oracles.Proofs.EwmaOracleNV` |

---

## Implementation Coverage Checklist

| Program | Opcode | Handler | Universal Safety Promise | Universal Reject Promise | Paired `*NV` | Real Entrypoint `#guard`s |
|---|---|---|---|---|---|---|
| `OracleAdapter` | Op 0 `InitAdapter` | `handleInitAdapter` | `AdapterInitAuthAndPin` | `AdapterInitRejectsBadAuthOrParams` | 2 / 2 | 4 |
| `OracleAdapter` | Op 1 `CrankAdapter` | `handleCrankAdapter` | `AdapterCrankGuardAndClamp` | `AdapterCrankRejectsStaleOrBadFeed` | 2 / 2 | 6 |
| `OracleAdapter` | Op `≥ 2` (unknown) | `dispatch` fallthrough | — | `AdapterUnknownOpRejects` | 1 / 1 | 2 |
| `EwmaOracle` | Op 0 `InitEwma` | `handleInitEwma` | `EwmaInitAuthAndBudget` | `EwmaInitRejectsBadAuthOrBudget` | 2 / 2 | 4 |
| `EwmaOracle` | Op 1 `CrankEwma` | `handleCrankEwma` | `EwmaCrankGuardAndBounds` | `EwmaCrankRejectsTerminatedOrSpoofed` | 2 / 2 | 6 |
| `EwmaOracle` | Op 2 `TriggerSettle` | `handleTriggerSettle` | `EwmaTriggerSettleMonotonicAndFrame` | `EwmaTriggerSettleRejectsAfterHoursOrPremature` | 2 / 2 | 4 |
| `EwmaOracle` | Op `≥ 3` (unknown) | `dispatch` fallthrough | — | `EwmaUnknownOpRejects` | 1 / 1 | 2 |

---

## Audited Promises & 1-to-1 Paired Non-Vacuity Witnesses

Master theorems:
- `Percolator.Oracles.Proofs.oracleAdapter_complete : Percolator.Oracles.Audit.OracleAdapterPromises`
- `Percolator.Oracles.Proofs.ewmaOracle_complete : Percolator.Oracles.Audit.EwmaOraclePromises`
- `Percolator.Oracles.Proofs.oracles_all_complete : Percolator.Oracles.Audit.OraclesAllPromises`

### 1. `Percolator.OracleAdapter` (`Audit/OracleAdapter.lean` — 5 Promises + 5 `*NV`)

| # | Opcode | Promise (`Audit/OracleAdapter.lean`) | Paired Witness (`*NV`) | Plain-English Guarantee |
|---|---|---|---|---|
| 1 | Op 0 `InitAdapter` | `AdapterInitAuthAndPin` | `AdapterInitAuthAndPinNV` | Enforces `adp` writable/owned by `pid`/exact `AdapterOff.size` (`256B`)/uninitialized (`magic == 0`), `admin ∈ sg` and `adp ∈ sg`, valid `feedType ∈ {0,1,2,3}`, `qFeedType ∈ {0,1,2,3}`, `0 < maxAgeSlots`, `0 < maxConfBps ≤ 10_000`, `0 < minPrice ≤ maxPrice`, `ewmaHalfLife == 0 ∨ ewmaHalfLife ≤ 100_000`, valid `maxJumpBps ≤ 10_000`, exact off-curve SHA-256 PDA (`"oracle_auth"` + `mkt` + `pdaBump`), initializes all pinned `AdapterOff` fields (`magic`, `pdaBump`, `feedType`, `admin`, `percProg`, `mkt`, `feed`, `feedOwner`, bounds), and preserves every non-`adp` account bit-for-bit. |
| 2 | Op 0 `InitAdapter` | `AdapterInitRejectsBadAuthOrParams` | `AdapterInitRejectsBadAuthOrParamsNV` | Rejects (`adapterOk = false`, `accts' = c.accts`) whenever `admin ∉ sg`, `adp ∉ sg`, `adp` is already initialized (`magic ≠ 0`), `maxAgeSlots == 0`, `maxConfBps == 0`, `maxConfBps > 10_000`, `minPrice == 0`, `maxPrice < minPrice`, `feedType > 3`, `qFeedType > 3`, or `maxJumpBps > 10_000`. |
| 3 | Op 1 `CrankAdapter` | `AdapterCrankGuardAndClamp` | `AdapterCrankGuardAndClampNV` | Universally over **any** CPI handler `cpiH`: any passing Op 1 verified `adp` owned by `pid`/size `256B`/valid `magic`, pinned `percProg`/`mkt`/`feed`/`feedOwner`, exact off-curve SHA-256 PDA (`oracPda`), `mkt` owned by `percProg` with `MktOff.size`, and on Custom feeds (`FEED_CUSTOM`): `publishSlot ≤ c.slot`, `c.slot - publishSlot ≤ maxAgeSlots`, `0 < price`, `conf ≤ price * maxConfBps / 10_000`, `minPrice ≤ price ≤ maxPrice`, and exact jump-clamp / EWMA-smoothed price bounds. |
| 4 | Op 1 `CrankAdapter` | `AdapterCrankRejectsStaleOrBadFeed` | `AdapterCrankRejectsStaleOrBadFeedNV` | Universally over **any** CPI handler `cpiH`: Op 1 aborts **before CPI** (`cpiTrace = []`, state unchanged) whenever `adp` has wrong owner/magic, `percProg`/`mkt`/`feed`/`feedOwner` is spoofed, `oracPda` fails PDA derivation, or a Custom feed is stale, future-dated, zero-priced, over-confidence, or outside `[minPrice, maxPrice]`. |
| 5 | Op `≥ 2` | `AdapterUnknownOpRejects` | `AdapterUnknownOpRejectsNV` | Universally over **any** `cpiH`: empty `ix` or any opcode byte `≥ 2` always aborts with zero CPI and unchanged accounts. |

### 2. `Percolator.EwmaOracle` (`Audit/EwmaOracle.lean` — 7 Promises + 7 `*NV`)

| # | Opcode | Promise (`Audit/EwmaOracle.lean`) | Paired Witness (`*NV`) | Plain-English Guarantee |
|---|---|---|---|---|
| 6 | Op 0 `InitEwma` | `EwmaInitAuthAndBudget` | `EwmaInitAuthAndBudgetNV` | Enforces `cfg` writable/owned by `pid`/exact `EwoOff.size` (`376B`)/uninitialized (`magic == 0`), `admin ∈ sg` and `cfg ∈ sg`, valid `mode ∈ {0,1,2}`, `feedKind ∈ {0,1,2,3}`, `settleFeedKind ∈ {0,1,2,3}`, `0 < minPrice ≤ maxPrice`, `0 < maxFeedAge`, `0 < maxConfBps ≤ 10_000`, `0 < ewmaHalfLife ≤ 100_000`, `0 < maxStepBps ≤ 10_000`, `0 < maxBandBps ≤ 10_000`, exact off-curve SHA-256 PDA (`"ewma_oracle"` + `mkt` + `pdaBump`), bounded `mode`-specific expiry/settlement-age/settlement-conf invariants, writes all pinned `EwoOff` fields, starts in `STATE_LIVE`, and preserves every non-`cfg` account bit-for-bit. |
| 7 | Op 0 `InitEwma` | `EwmaInitRejectsBadAuthOrBudget` | `EwmaInitRejectsBadAuthOrBudgetNV` | Rejects (`ewmaOk = false`, `accts' = c.accts`) whenever `admin ∉ sg`, `cfg ∉ sg`, `cfg` is already initialized, `mode > 2`, `feedKind > 3`, `settleFeedKind > 3`, `minPrice == 0`, `maxPrice < minPrice`, `maxFeedAge == 0`, `maxConfBps == 0 ∨ > 10_000`, `ewmaHalfLife == 0 ∨ > 100_000`, `maxStepBps == 0 ∨ > 10_000`, `maxBandBps == 0 ∨ > 10_000`, or `mode == MODE_EXPIRING` with `expirySlot ≤ c.slot`. |
| 8 | Op 1 `CrankEwma` | `EwmaCrankGuardAndBounds` | `EwmaCrankGuardAndBoundsNV` | Universally over **any** CPI handler `cpiH`: any passing Op 1 verified writable `cfg` owned by `pid`/size `376B`/valid `magic`, `state ≠ STATE_TERMINATED`, pinned `percProg`/`mkt`/`feed`/`feedOwner`, exact off-curve SHA-256 PDA (`oracPda`), `mkt` owned by `percProg` with `MktOff.size`, active market status, and on Custom feeds: `publishSlot ≤ c.slot`, `c.slot - publishSlot ≤ maxFeedAge`, `0 < price`, `conf ≤ price * maxConfBps / 10_000`, and `minPrice ≤ price ≤ maxPrice` (plus non-negative slot monotonicity and EWMA/step/band bounds). |
| 9 | Op 1 `CrankEwma` | `EwmaCrankRejectsTerminatedOrSpoofed` | `EwmaCrankRejectsTerminatedOrSpoofedNV` | Universally over **any** CPI handler `cpiH`: Op 1 aborts **before CPI** (`cpiTrace = []`, state unchanged) whenever `cfg` is `STATE_TERMINATED`, `cfg` has wrong owner/magic, `percProg`/`mkt`/`feed`/`feedOwner` is spoofed, `oracPda` mismatches, or a Custom feed is stale, future-dated, zero-priced, over-confidence, or out of `[minPrice, maxPrice]`. |
| 10 | Op 2 `TriggerSettle` | `EwmaTriggerSettleMonotonicAndFrame` | `EwmaTriggerSettleMonotonicAndFrameNV` | Enforces writable `cfg` owned by `pid`/size `376B`/valid `magic`, `mode == MODE_EXPIRING`, `state == STATE_LIVE`, pinned `percProg`/`mkt`/`settleFeed`/`settleFeedOwner`, `mkt` owned by `percProg` with `MktOff.size` and `MKT_STATUS_ACTIVE`, `expirySlot ≤ c.slot`, monotonic transition to `STATE_SETTLING` or `STATE_TERMINATED` (when `settledPrice == mkt.markPrice`), `minPrice ≤ settledPrice ≤ maxPrice`, on Custom feeds `expirySlot ≤ publishSlot ≤ c.slot` and `conf ≤ price * settleMaxConfBps / 10_000` and exact `settledPrice`/`state`, and bit-for-bit frame preservation of every non-`cfg` account. |
| 11 | Op 2 `TriggerSettle` | `EwmaTriggerSettleRejectsAfterHoursOrPremature` | `EwmaTriggerSettleRejectsAfterHoursOrPrematureNV` | Rejects (`ewmaOk = false`, `accts' = c.accts`) whenever `mode ≠ MODE_EXPIRING`, `state ≠ STATE_LIVE`, `c.slot < expirySlot` (premature), or on Custom feeds when `publishSlot < expirySlot` (pre-expiry stale print) or `price < minPrice ∨ maxPrice < price`. |
| 12 | Op `≥ 3` | `EwmaUnknownOpRejects` | `EwmaUnknownOpRejectsNV` | Universally over **any** `cpiH`: empty `ix` or any opcode byte `≥ 3` always aborts with zero CPI and unchanged accounts. |

---

## Audit Surface, LOC Breakdown & Certified Binaries

| Layer | File(s) | LOC | Notes |
|---|---|---:|---|
| **Impl (deployed)** | `Percolator/OracleAdapter.lean` | 872 | Untouched (certified `.so` unchanged) |
| **Impl (deployed)** | `Percolator/EwmaOracle.lean` | 593 | Untouched (certified `.so` unchanged) |
| **Impl Total** | 2 files | **1,465** | — |
| **Audit Surface** | `Percolator/Oracles/Audit/OracleAdapter.lean` | 320 | `Audit / Impl = 0.37x`, ZERO `Percolator.Core` import |
| **Audit Surface** | `Percolator/Oracles/Audit/EwmaOracle.lean` | 465 | `Audit / Impl = 0.78x`, ZERO `Percolator.Core` import |
| **Audit Surface** | `Percolator/Oracles/Audit/OraclesAll.lean` | 18 | Combined bundle (`OraclesAllPromises`) |
| **Audit Total** | 3 files | **803** | **Combined `Audit / Impl = 0.55x` (`< 1.0x`)** |
| **Executable ABI** | `Percolator/Oracles/Abi/{OracleAdapter,EwmaOracle}.lean` | 443 | 28 real-entrypoint `#guard`s (12 + 16) |
| **Machine Proofs** | `Percolator/Oracles/Proofs/*.lean` (9 leaves, all `≤ 1,200L`) | 6,617 | Max leaf `1,165L` (`OracleAdapterInit.lean`) |

### Transitive Import Isolation (`Audit/` ZERO Core Leak)
The complete transitive `Percolator.*` import closure of `Percolator.Oracles.Audit.OraclesAll` contains only:
`Percolator.Layout`, `Percolator.OracleAdapter`, `Percolator.EwmaOracle`, and `Percolator.Oracles.Audit.*` (**0** references to `Percolator.Core` or `PercolatorCore`).

### Certified sBPF Binaries (Unmodified)
Because both companion oracle implementations were verified directly over their existing compiled `dispatch`/`entrypoint` without modifying `Percolator/OracleAdapter.lean` or `Percolator/EwmaOracle.lean`, their existing certified ELF pins in `Percolator/Verify/TypedCertified{OracleAdapter,EwmaOracle}.lean` remain valid and unchanged:
- `build/oracle_adapter.so`: `25,072 B`, SHA-256 `63d0b133bfbc4d688cad680e520b0a2bdc82116b404998290cb38c8d2390faa4`
- `build/ewma_oracle.so`: `26,928 B`, SHA-256 `299097d7b1e76558cb739d1d3d43b85fc3b02a741a4ed08d688ee55a032f02a7`

---

## Hygiene & `#print axioms` Verification Summary

Executed automatically at build time in [`Percolator/Oracles/Proofs/EwmaOracleNV.lean`](Proofs/EwmaOracleNV.lean) via:
```lean
#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Oracles."
```
Verified output:
- **`[Hygiene & Axiom Audit PASSED] 1055 theorems under Percolator.Oracles.: 0 unconstrained existentials, strictly [propext, Classical.choice, Quot.sound].`**
- Zero `sorry`, zero `admit`, zero `native_decide`, zero `bv_decide`, zero `maxHeartbeats`, zero `maxRecDepth`.
- Every `.lean` leaf under `Percolator/Oracles/` is strictly `≤ 1,200L`, `≤ 120` cols, zero trailing whitespace, zero `;`/`<;>`.

---

## Named Trust Assumptions

1. **`AgaveTxBounds`:** Transaction serialization satisfies Agave's account-count, instruction-length, account-size, and memory-layout bounds, with distinct non-aliased account metas (`NoDup`).
2. **`ClockSysvar`:** The Solana runtime Clock sysvar faithfully supplies the current slot `c.slot` and `unixTimestamp`.
3. **`Sha256` / Ed25519 Off-Curve PDA:** `sol_sha256` and `isOffCurveEd25519` match Solana's `Pubkey::create_program_address` semantics (real SHA-256/Ed25519 off-curve PDAs are checked in both `#guard` suites and `*NV` witnesses).
4. **`CoreOracleCpi` (Op 1 `CrankAdapter` & `CrankEwma`):** Op 1 invokes a PDA-signed CPI (`UpdateOracle` / `SettleMarket`) into `percProg` (`Percolator.Core`). All oracle-side isolation, feed-pinning, staleness, confidence, clamping/EWMA, and pre-CPI rejection guarantees are proved universally over **any** `cpiH : VerifyCpiHandler`; behavior inside `Percolator.Core` itself is verified separately under the Core audit (keeping `Oracles/Audit/` strictly Core-free).
5. **Runtime / Compiler TCB:** Lean-to-sBPF codegen, Agave runtime syscalls, and validator consensus outside the `LeanSVM` model.

---

## Honest Known Gaps

1. **External Callee Linking (`Op 1` CPI):** `OracleAdapter` Op 1 and `EwmaOracle` Op 1 quantify universally over arbitrary `cpiH : VerifyCpiHandler` for pre-CPI guards and rejections (so `Oracles/Audit/` stays 100% Core-free). End-to-end linked execution with `Percolator.Core.dispatch` is exercised by the LiteSVM Rust integration suite rather than imported into `Percolator/Oracles/Audit/`.
2. **Non-Custom Feed Parsers (Pyth V2 / Chainlink / Switchboard):** Key pinning, owner pinning, Pyth `feedId` pinning, expiry-slot monotonicity, and `[minPrice, maxPrice]` bounds hold universally across all feed kinds; full feed-internal arithmetic decoding equations (`price`, `conf`, `publishSlot` extraction) are stated explicitly on the `FEED_CUSTOM` clause and covered for Pyth/Chainlink/Switchboard by executable `#guard`s and LiteSVM tests.
3. **Optional Sub-Fields & Duplicate-Account Aliasing:** Optional secondary-feed / extended configuration sub-fields written during Op 0 (`OracleAdapter` quote-feed/EWMA options, `EwmaOracle` `liveFeedId`/`settleFeedId` and market-hours schedule bytes) are framed within the `adp`/`cfg` account write span (`Frame` preserves all other accounts bit-for-bit); duplicate transaction-meta aliasing is outside `AgaveTxBounds`.
4. **Post-CPI Writeback Semantics:** On Op 1 (`CrankAdapter` / `CrankEwma`), if an adversarial `cpiH` mutates memory during the CPI call, post-CPI state depends on `cpiH`; the universal Op 1 promises therefore verify all pre-CPI invariants (owner/magic/PDA/pinning/staleness/confidence/price bounds) and pre-CPI rejection (`cpiTrace = []`).
