# Companion Oracles Formal Audit Guide (`OracleAdapter` & `EwmaOracle`)

This audit guide documents the formally verified security promises for both Percolator companion oracle programs — **`Percolator.OracleAdapter`** and **`Percolator.EwmaOracle`** — stated directly over their **real compiled `dispatch` and `entrypoint`** functions with **ZERO transitive import of `Percolator.Core` / `PercolatorCore`** in `Audit/`.

- **Audit Statements (READ THIS — 926L total vs 1,465L Impl = `0.63x`):**
  - [`Percolator/Oracles/Audit/OracleAdapter.lean`](Audit/OracleAdapter.lean) (364L vs 872L Impl = `0.42x`) — 5 universal promises + 5 paired 1-to-1 `*NV` witnesses
  - [`Percolator/Oracles/Audit/EwmaOracle.lean`](Audit/EwmaOracle.lean) (544L vs 593L Impl = `0.92x`) — 7 universal promises + 7 paired 1-to-1 `*NV` witnesses
  - [`Percolator/Oracles/Audit/OraclesAll.lean`](Audit/OraclesAll.lean) (18L) — Combined master bundle (`OraclesAllPromises`)
- **Executable ABI Suites (28 `#guard`s, `FEED_CUSTOM` fixtures):**
  - [`Percolator/Oracles/Abi/OracleAdapter.lean`](Abi/OracleAdapter.lean) (203L) — 12 direct `OracleAdapter.entrypoint` `#guard`s (`5/5/2`, real off-curve SHA-256 PDA `["orac", adp, 252]`)
  - [`Percolator/Oracles/Abi/EwmaOracle.lean`](Abi/EwmaOracle.lean) (240L) — 16 `#guard`s (`5/4/5/2`: 14 direct `EwmaOracle.entrypoint` + 2 `runEwma` dispatch-committed checks, real off-curve SHA-256 PDA `["ewo", cfg, 254]`)
- **Kernel-Checked Proofs (14 leaves, all `≤ 1,200L`, machine-verified, no human read needed):**
  - [`Percolator/Oracles/Proofs/OracleAdapterCommon.lean`](Proofs/OracleAdapterCommon.lean) (1,022L) — Shared SVM/frame/clock/PDA/Custom-feed helpers for `OracleAdapter`
  - [`Percolator/Oracles/Proofs/OraclesCpiHelper.lean`](Proofs/OraclesCpiHelper.lean) (863L) — Shared CPI `UpdateOracle` payload extraction & `parseOracleFeed` state-equality lemmas
  - [`Percolator/Oracles/Proofs/OracleAdapterInit.lean`](Proofs/OracleAdapterInit.lean) (1,165L) — Universal Op 0 proofs (`AdapterInitAuthAndPin`, `AdapterInitRejectsBadAuthOrParams`)
  - [`Percolator/Oracles/Proofs/OracleAdapterCrank.lean`](Proofs/OracleAdapterCrank.lean) (1,119L) — Op 1 pre-CPI facts, `computeCrankStep` clamp, rejection, and unknown-op proofs
  - [`Percolator/Oracles/Proofs/OracleAdapterCrankPost.lean`](Proofs/OracleAdapterCrankPost.lean) (1,046L) — Universal Op 1 actual CPI payload + Hybrid AH horizon + clamp proof (`AdapterCrankGuardAndClamp`)
  - [`Percolator/Oracles/Proofs/OracleAdapterNV.lean`](Proofs/OracleAdapterNV.lean) (163L) — All 5 `OracleAdapter` `*NV` witnesses + `oracleAdapter_complete`
  - [`Percolator/Oracles/Proofs/EwmaOracleInitPda.lean`](Proofs/EwmaOracleInitPda.lean) (598L) — Exact SHA-256 `["ewo", cfg, bump]` PDA & Clock sysvar helpers for `EwmaOracle`
  - [`Percolator/Oracles/Proofs/EwmaOracleInitHelper.lean`](Proofs/EwmaOracleInitHelper.lean) (1,028L) — Modular store/readback & frame helpers for `EwmaOracle` Op 0
  - [`Percolator/Oracles/Proofs/EwmaOracleInit.lean`](Proofs/EwmaOracleInit.lean) (1,167L) — Universal Op 0 proofs (`EwmaInitAuthAndBudget`, `EwmaInitRejectsBadAuthOrBudget`)
  - [`Percolator/Oracles/Proofs/EwmaOracleCrank.lean`](Proofs/EwmaOracleCrank.lean) (1,142L) — Op 1 pre-CPI setup, live-feed validation, and unknown-op proofs
  - [`Percolator/Oracles/Proofs/EwmaOracleCrankAh.lean`](Proofs/EwmaOracleCrankAh.lean) (227L) — After-hours EWMA drift, step-cap, and `[bandLo, bandHi]` band-clamp proof helpers
  - [`Percolator/Oracles/Proofs/EwmaOracleCrankPost.lean`](Proofs/EwmaOracleCrankPost.lean) (1,107L) — Universal Op 1 actual CPI payload, fallback, and pre-CPI rejection proofs (`EwmaCrankGuardAndBounds`, `EwmaCrankRejectsTerminatedOrSpoofed`)
  - [`Percolator/Oracles/Proofs/EwmaOracleSettle.lean`](Proofs/EwmaOracleSettle.lean) (971L) — Universal Op 2 proofs (`EwmaTriggerSettleMonotonicAndFrame`, `EwmaTriggerSettleRejectsAfterHoursOrPremature`)
  - [`Percolator/Oracles/Proofs/EwmaOracleNV.lean`](Proofs/EwmaOracleNV.lean) (249L) — All 7 `EwmaOracle` `*NV` witnesses + `ewmaOracle_complete` + `oracles_all_complete` + full `Percolator.Oracles.` namespace hygiene audit

---

## Reading Lean as a Rust Engineer (2-Minute Primer)

You do **not** need to know Lean to audit what these oracle programs guarantee. Only `Audit/*.lean` (926L of concise universal promises) and the two on-chain programs ([`OracleAdapter.lean`](../OracleAdapter.lean), [`EwmaOracle.lean`](../EwmaOracle.lean)) require human review:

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
| `adapterDispatchWith cpiH` / `ewmaDispatchWith cpiH` | Execution under the real `dispatch` parameterized over **any** external `cpiH : VerifyCpiHandler`. |
| `*NV` (Non-Vacuity Witness) | A **proved concrete integration test** (`∃ c ..., ...`) proving the universal promise's preconditions are satisfiable on a real transaction (prevents vacuous `False → anything` proofs!). |
| Why you don't need to read `Proofs/` | Lean's small trusted kernel machine-checks every proof under strictly standard axioms `[propext, Classical.choice, Quot.sound]` (zero `sorry`, zero `admit`, zero `native_decide`, zero `bv_decide`, zero `maxHeartbeats`). |
| Local verification | `lake build --wfail Percolator.Oracles.Audit.OraclesAll Percolator.Oracles.Abi.OracleAdapter Percolator.Oracles.Abi.EwmaOracle Percolator.Oracles.Proofs.OracleAdapterNV Percolator.Oracles.Proofs.EwmaOracleNV` |

---

## Implementation Coverage Checklist

| Program | Opcode | Handler | Universal Safety Promise | Universal Reject Promise | Paired `*NV` | ABI `#guard`s |
|---|---|---|---|---|---|---|
| `OracleAdapter` | Op 0 `InitAdapter` | `handleInitAdapter` | `AdapterInitAuthAndPin` | `AdapterInitRejectsBadAuthOrParams` | 2 / 2 | 5 (`entrypoint`) |
| `OracleAdapter` | Op 1 `Crank` | `handleCrank` | `AdapterCrankGuardAndClamp` | `AdapterCrankRejectsStaleOrBadFeed` | 2 / 2 | 5 (`entrypoint`) |
| `OracleAdapter` | Op `≥ 2` & empty | `dispatch` fallthrough | — | `AdapterUnknownOpRejects` | 1 / 1 | 2 (`entrypoint`) |
| `EwmaOracle` | Op 0 `InitEwmaOracle` | `handleInitEwmaOracle` | `EwmaInitAuthAndBudget` | `EwmaInitRejectsBadAuthOrBudget` | 2 / 2 | 5 (4 `entrypoint` + 1 `runEwma` commit) |
| `EwmaOracle` | Op 1 `Crank` | `handleCrank` | `EwmaCrankGuardAndBounds` | `EwmaCrankRejectsTerminatedOrSpoofed` | 2 / 2 | 4 (`entrypoint`) |
| `EwmaOracle` | Op 2 `TriggerSettle` | `handleTriggerSettle` | `EwmaTriggerSettleMonotonicAndFrame` | `EwmaTriggerSettleRejectsAfterHoursOrPremature` | 2 / 2 | 5 (4 `entrypoint` + 1 `runEwma` commit) |
| `EwmaOracle` | Op `≥ 3` & empty | `dispatch` fallthrough | — | `EwmaUnknownOpRejects` | 1 / 1 | 2 (`entrypoint`) |

---

## Audited Promises & 1-to-1 Paired Non-Vacuity Witnesses

Master theorems:
- `Percolator.Oracles.Proofs.oracleAdapter_complete : Percolator.Oracles.Audit.OracleAdapterPromises`
- `Percolator.Oracles.Proofs.ewmaOracle_complete : Percolator.Oracles.Audit.EwmaOraclePromises`
- `Percolator.Oracles.Proofs.oracles_all_complete : Percolator.Oracles.Audit.OraclesAllPromises`

### 1. `Percolator.OracleAdapter` (`Audit/OracleAdapter.lean` — 5 Promises + 5 `*NV`)

| # | Opcode | Promise (`Audit/OracleAdapter.lean`) | Paired Witness (`*NV`) | Plain-English Guarantee (Verbatim Match to Lean) |
|---|---|---|---|---|
| 1 | Op 0 `InitAdapter` | `AdapterInitAuthAndPin` | `AdapterInitAuthAndPinNV` | Zero-admin initialization (`28 ≤ ix.size`): enforces `adp ∈ sg`, `metaIsWritable`, `(c.acctOrEmpty adp.key).owner = pid`, `validAdapterSize` (`AdpOff.size = 312B` or `AdpOff.hybridSize = 328B`), fresh `magic = 0`, `mkt` owned by `percProg` with `MktOff.size`, `MAGIC_MARKET`, `status ≠ STATUS_TOMBSTONED`, and `oracleAuth ≠ Pubkey.zero`, `feedType ≤ FEED_SWITCHBOARD`, `1 ≤ maxFeedAge ≤ MAX_ORACLE_STALENESS`, `maxConfBps ≤ BPS_DEN`, `fundingBpsPerStep ≤ BPS_DEN`, nonzero Pyth `feedId` when `60 ≤ ix.size ∧ feedType = FEED_PYTH_V2`, persists `magic = MAGIC_ADAPTER`, `feedType`, `percProg`, `market`, `feedAccount`, `feedOwner`, `maxFeedAge`, `maxConfBps`, `fundingBpsPerStep`, and preserves every account `k ≠ adp.key` bit-for-bit. |
| 2 | Op 0 `InitAdapter` | `AdapterInitRejectsBadAuthOrParams` | `AdapterInitRejectsBadAuthOrParamsNV` | Under `28 ≤ ix.size`: rejects (`adapterOk = false`, `accts' = c.accts`) whenever `adp ∉ sg`, `magic ≠ 0`, `maxFeedAge = 0`, `MAX_ORACLE_STALENESS < maxFeedAge`, or `FEED_SWITCHBOARD < feedType`. |
| 3 | Op 1 `Crank` | `AdapterCrankGuardAndClamp` | `AdapterCrankGuardAndClampNV` | Universally over **any** `cpiH : VerifyCpiHandler`: any passing Op 1 verified `adp` owned by `pid` / `validAdapterSize` (`312B` or `328B`) / `MAGIC_ADAPTER`, pinned `percProg`/`market`/`feedAccount`/`feedOwner`, `mkt` owned by `percProg` with `MktOff.size` and `MAGIC_MARKET`, Pyth `feedId` pinning when `feedType = FEED_PYTH_V2 ∧ FLAG_PIN_FID ≠ 0`, non-hybrid `FEED_CUSTOM` freshness/price/confidence bounds, AND Hybrid AH (`FLAG_HYBRID_AH ≠ 0`) 328B enforcement: either (a) fresh publication — directly binding `f0.publishSlot ≠ 2^64 - 1`, `lastBaseId < f0.publishSlot + 1`, and full freshness/price/conf equations for `FEED_CUSTOM`, or an existential `pubId ≠ 2^64 - 1 ∧ lastBaseId < pubId + 1` for non-Custom feeds — or (b) bounded carry-forward (`lastBaseId ≠ 0`, `lastValidBaseSlot ≤ c.slot`, `c.slot - lastValidBaseSlot ≤ mkt.maxStaleness`, `0 < ewmaPrice`). Directly ties the **actual emitted CPI invocation** (`post.cpiTrace = [inv]`, `inv.dataLen = 18`, `inv.metasLen = 2`, `post.readU8 inv.dataPtr = IxOp.updateOracle`) so `cpiNewP = post.readU64 (inv.dataPtr + 1)` and `cpiFundE6 = post.readU64 (inv.dataPtr + 10)` satisfy empty-market zero-funding (`cpiFundE6 = 0`), loaded-market combined step+funding clamp (`|cpiNewP - oldP| + cpiFundE6 ≤ ⌊oldP * effMaxMove / 10000⌋` under no-wrap & `1 ≤ oldP`), and empty-market single-leg non-hybrid Custom EWMA convexity (`min(ewmaPrice, f0.price) ≤ cpiNewP ≤ max(ewmaPrice, f0.price)` when `0 < ewmaAlphaBps`, `ewmaMaxDevBps = 0`, `0 < ewmaPrice ≤ MAX_PRICE`). |
| 4 | Op 1 `Crank` | `AdapterCrankRejectsStaleOrBadFeed` | `AdapterCrankRejectsStaleOrBadFeedNV` | Universally over **any** `cpiH`: Op 1 aborts **before CPI** (`t.cpiTrace = []`, `adapterOk = false`, `accts' = c.accts`) whenever `percProg ≠ a0.percProg`, `mkt ≠ a0.market`, `feed ≠ a0.feedAccount`, `feed.owner ≠ a0.feedOwner`, OR on a non-hybrid `FEED_CUSTOM` feed when `c.slot < f0.publishSlot` (future-dated), `a0.maxFeedAge < c.slot - f0.publishSlot` (stale), or `⌊f0.price * a0.maxConfBps / 10000⌋ < f0.conf` (wide-conf) (witnessed with explicit non-hybrid Custom premises). |
| 5 | Op `≥ 2` & empty | `AdapterUnknownOpRejects` | `AdapterUnknownOpRejectsNV` | Universally over **any** `cpiH`: `ix.size = 0` or `2 ≤ byteArrayRead ix 0` always aborts pre-CPI (`t.cpiTrace = []`) with `adapterOk = false` and unchanged accounts. |

### 2. `Percolator.EwmaOracle` (`Audit/EwmaOracle.lean` — 7 Promises + 7 `*NV`)

| # | Opcode | Promise (`Audit/EwmaOracle.lean`) | Paired Witness (`*NV`) | Plain-English Guarantee (Verbatim Match to Lean) |
|---|---|---|---|---|
| 6 | Op 0 `InitEwmaOracle` | `EwmaInitAuthAndBudget` | `EwmaInitAuthAndBudgetNV` | Zero-key initialization (`72 ≤ ix.size`): enforces `cfg ∈ sg`, `metaIsWritable`, `(c.acctOrEmpty cfg.key).owner = pid`, `EwoOff.size` (`376B`), fresh `magic = 0`, `percProg.executable = true`, `percProg ≠ pid`, `ewoPda ∉ sg`, exact SHA-256 PDA (`Sha256.hash ("ewo" ++ cfg.key ++ [pdaBump] ++ pid ++ pdaMarkerBytes) = ewoPda.key`), `mkt` owned by `percProg` with `MAGIC_MARKET`, `STATUS_ACTIVE`, and `oracleAuth = ewoPda.key`, `mode ∈ {MODE_AFTER_HOURS = 0, MODE_TERMINAL = 1}`, `feedKind ≤ FEED_SWITCHBOARD`, `ahBandBps ≤ BPS_DEN`, `1 ≤ maxFeedAge ≤ 9000`, `settleMaxAge ≤ 9000`, `1 ≤ markHorizonSlots ≤ MAX_MARK_HORIZON_SLOTS`, `evBudgetOkU64 = true`, persists all 26 `EwoOff` fields (`magic = MAGIC_EWMA_ORACLE`, `state = STATE_LIVE`, `pdaBump`, `mode`, `feedKind`, `settleFeedKind`, `ahBandBps`, `percProg`, `market`, `liveFeed`, `liveFeedOwner`, `settleFeed`, `settleFeedOwner`, `maxFeedAge`, `maxConfBps`, `markHorizonSlots`, `expirySlot`, `minSettlePrice`, `maxSettlePrice`, `settleMaxAge`, `settleMaxConfBps`, `settledPrice = 0`, `ewmaPrice = lastLivePrice = mkt.markPrice`, `lastCrankSlot = c.slot`, `decaySlots`), and preserves every account `k ≠ cfg.key` bit-for-bit. |
| 7 | Op 0 `InitEwmaOracle` | `EwmaInitRejectsBadAuthOrBudget` | `EwmaInitRejectsBadAuthOrBudgetNV` | Under `72 ≤ ix.size`: rejects (`ewmaOk = false`, `accts' = c.accts`) whenever `cfg ∉ sg`, `magic ≠ 0`, `9000 < maxFeedAge`, `mode ∉ {MODE_AFTER_HOURS, MODE_TERMINAL}`, or `evBudgetOkU64 = false`. |
| 8 | Op 1 `Crank` | `EwmaCrankGuardAndBounds` | `EwmaCrankGuardAndBoundsNV` | Universally over **any** `cpiH`: any passing Op 1 verified writable `cfg` owned by `pid`/`376B`/`MAGIC_EWMA_ORACLE`, `state ∈ {STATE_LIVE, STATE_SETTLING}`, pinned `percProg`/`market`, `mkt` owned by `percProg` with `MktOff.size` and `MAGIC_MARKET`, and directly ties the **actual emitted CPI invocation** (`post.cpiTrace = [inv]`, `inv.dataLen = 18`, `inv.metasLen = 2`, `post.readU8 inv.dataPtr = IxOp.updateOracle`, `post.readU8 (inv.dataPtr + 9) = 0`, `post.readU64 (inv.dataPtr + 10) = 0`, `cpiNewP = post.readU64 (inv.dataPtr + 1)`) to: (a) in `STATE_SETTLING`, exact `settledPrice` snap on empty markets or monotonic convergence inside `[min curMark settledPrice, max curMark settledPrice]` bounded by `maxAllowedNat` on non-empty markets; (b) in `STATE_LIVE`, pinned `liveFeed`/`liveFeedOwner`, Pyth `liveFeedId` pinning when `feedKind = FEED_PYTH_V2 ∧ FLAG_PIN_LIVE_FID ≠ 0`, and EITHER a live tight-confidence feed (step bounded by `maxAllowedNat` on non-empty markets, plus full `FEED_CUSTOM` freshness/price/conf equations and monotonic step toward `flooredP = max BPS_DEN f0.price`) OR an authorized **after-hours fallback** on a **non-empty** market (`isEmpty = false`) with `cpiNewP ≠ curMark` (C-1 zero-drift fix), `premBiased ∉ {0, PREM_ZERO}`, step bounded by `maxAllowedNat` (when `BPS_DEN ≤ curMark ≤ MAX_PRICE ∧ rawMaxMove ≤ BPS_DEN`), and when `ahBandBps ≠ 0 ∧ lastLivePrice ≠ 0`, directional band safety (`PREM_ZERO < premBiased → curMark < bandHi ∧ cpiNewP ≤ bandHi`, `premBiased < PREM_ZERO → bandLo < curMark ∧ bandLo ≤ cpiNewP`). |
| 9 | Op 1 `Crank` | `EwmaCrankRejectsTerminatedOrSpoofed` | `EwmaCrankRejectsTerminatedOrSpoofedNV` | Universally over **any** `cpiH`: Op 1 aborts **before CPI** (`t.cpiTrace = []`, `ewmaOk = false`, `accts' = c.accts`) whenever `state ∉ {STATE_LIVE, STATE_SETTLING}`, `percProg ≠ e0.percProg`, `mkt ≠ e0.market`, OR in `STATE_LIVE` when `liveFeed ≠ e0.liveFeed`, `liveFeed.owner ≠ e0.liveFeedOwner`, OR on an **empty** market with `feedKind = FEED_CUSTOM` when `data.size < 32B`, `magic ≠ MAGIC_FEED`, `c.slot < f0.publishSlot`, `e0.maxFeedAge < c.slot - f0.publishSlot`, `f0.price = 0`, `MAX_PRICE < f0.price`, or `⌊f0.price * e0.maxConfBps / 10000⌋ < f0.conf`. |
| 10 | Op 2 `TriggerSettle` | `EwmaTriggerSettleMonotonicAndFrame` | `EwmaTriggerSettleMonotonicAndFrameNV` | Enforces writable `cfg` owned by `pid`/`376B`/`MAGIC_EWMA_ORACLE`, `mode = MODE_TERMINAL`, `state = STATE_LIVE`, pinned `percProg`/`market`/`settleFeed`/`settleFeedOwner`, `mkt` owned by `percProg` with `STATUS_ACTIVE`, `expirySlot ≤ c.slot`, irreversible transition `e1.state ∈ {STATE_SETTLING, STATE_TERMINATED}`, `minSettlePrice ≤ e1.settledPrice ≤ maxSettlePrice`, on `FEED_CUSTOM` proves `expirySlot ≤ f0.publishSlot ≤ c.slot`, configured max-age freshness `(c.slot - f0.publishSlot) ≤ effMaxAge`, `f0.conf ≤ ⌊f0.price * e0.settleMaxConfBps / 10000⌋`, `e1.settledPrice = f0.price`, exact `e1.state` (`STATE_TERMINATED` iff `mkt.markPrice == f0.price`), and bit-for-bit frame preservation of every account `k ≠ cfg.key`. |
| 11 | Op 2 `TriggerSettle` | `EwmaTriggerSettleRejectsAfterHoursOrPremature` | `EwmaTriggerSettleRejectsAfterHoursOrPrematureNV` | Rejects (`ewmaOk = false`, `accts' = c.accts`) whenever `mode ≠ MODE_TERMINAL`, `state ≠ STATE_LIVE`, `c.slot < expirySlot`, OR on `FEED_CUSTOM` when `f0.publishSlot < expirySlot`, `f0.price < minSettlePrice`, or `maxSettlePrice < f0.price`. |
| 12 | Op `≥ 3` & empty | `EwmaUnknownOpRejects` | `EwmaUnknownOpRejectsNV` | Universally over **any** `cpiH`: `ix.size = 0` or `3 ≤ byteArrayRead ix 0` always aborts pre-CPI (`t.cpiTrace = []`) with `ewmaOk = false` and unchanged accounts. |

---

## Audit Surface, LOC Breakdown & Certified Binaries

| Layer | File(s) | LOC | Notes |
|---|---|---:|---|
| **Impl (deployed)** | `Percolator/OracleAdapter.lean` | 872 | Untouched (certified `.so` unchanged) |
| **Impl (deployed)** | `Percolator/EwmaOracle.lean` | 593 | Untouched (certified `.so` unchanged) |
| **Impl Total** | 2 files | **1,465** | — |
| **Audit Surface** | `Percolator/Oracles/Audit/OracleAdapter.lean` | 364 | `Audit / Impl = 0.42x`, ZERO `Percolator.Core` import |
| **Audit Surface** | `Percolator/Oracles/Audit/EwmaOracle.lean` | 544 | `Audit / Impl = 0.92x`, ZERO `Percolator.Core` import |
| **Audit Surface** | `Percolator/Oracles/Audit/OraclesAll.lean` | 18 | Combined bundle (`OraclesAllPromises`) |
| **Audit Total** | 3 files | **926** | **Combined `Audit / Impl = 0.63x` (`< 1.0x`)** |
| **Executable ABI** | `Percolator/Oracles/Abi/{OracleAdapter,EwmaOracle}.lean` | 443 | 28 `#guard`s (`12` direct Adapter + `14` direct & `2` commit EWMA) |
| **Machine Proofs** | `Percolator/Oracles/Proofs/*.lean` (14 leaves, all `≤ 1,200L`) | 11,867 | Max leaf `1,167L` (`EwmaOracleInit.lean`) |

### Transitive Import Isolation (`Audit/` ZERO Core Leak)
The complete transitive `Percolator.*` import closure of `Percolator.Oracles.Audit.OraclesAll` contains only:
`Percolator.Layout`, `Percolator.OracleAdapter`, `Percolator.EwmaOracle`, and `Percolator.Oracles.Audit.*` (**0** references to `Percolator.Core`, `PercolatorCore`, `Percolator.Verify`, or `Percolator.Oracles.Proofs`).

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
- **`[Hygiene & Axiom Audit PASSED] 1894 theorems under Percolator.Oracles.: 0 unconstrained existentials, strictly [propext, Classical.choice, Quot.sound].`**
- Zero `sorry`, zero `admit`, zero `native_decide`, zero `bv_decide`, zero `maxHeartbeats`, zero `maxRecDepth`.
- Every `.lean` leaf under `Percolator/Oracles/` is strictly `≤ 1,200L`, `≤ 120` cols, zero trailing whitespace, zero `;`/`<;>`.

---

## Named Trust Assumptions

1. **`AgaveTxBounds` & Runtime Non-Aliasing:** `AgaveTxBounds` bounds Agave transaction account count, instruction length, account data sizes, and serialized memory layout. It does **not** assume `NoDup`; instead, every handler explicitly enforces non-aliasing at runtime via `rawLoadU8 acc == ABI.nonDupMarker` (`PErr.aliasedAccounts`), and the proofs extract exact pairwise slot-disjointness directly from those runtime checks (with explicit `nonDup` / distinctness premises only where negative rejection theorems need a non-aliased account header to inspect).
2. **`ClockSysvar`:** The Solana runtime Clock sysvar faithfully supplies the current slot `c.slot` and `unixTimestamp`.
3. **`Sha256` / Ed25519 Off-Curve PDA:** `sol_sha256` and `isOffCurveEd25519` match Solana's `Pubkey::create_program_address` semantics. Exact SHA-256 PDA derivation (`["ewo", cfg.key, pdaBump]`) is formally asserted in `EwmaInitAuthAndBudget`; `OracleAdapter` PDA derivation (`["orac", adp.key, pdaBump]`) is enforced at runtime in `handleInitAdapter` and `invokeOracleUpdate` and exercised in the real-entrypoint ABI `#guard`s (bumps `252`/`254`) and `*NV` witnesses.
4. **`CoreOracleCpi` (Op 1 `Crank`):** Op 1 invokes a PDA-signed `UpdateOracle` CPI (`IxOp.updateOracle`, 18-byte payload, 2 metas) into `percProg` (`Percolator.Core`). All oracle-side isolation, feed-pinning, staleness/fallback/hybrid-horizon checks, actual CPI payload bounds (`cpiNewP`, `cpiFundE6`), and pre-CPI rejection guarantees are proved universally over **any** `cpiH : VerifyCpiHandler`; behavior inside `Percolator.Core` itself is verified separately under the Core audit (keeping `Oracles/Audit/` strictly Core-free).
5. **Runtime / Compiler TCB:** Lean-to-sBPF codegen, Agave runtime syscalls, and validator consensus outside the `LeanSVM` model.

---

## Honest Known Gaps

1. **External Callee Linking (`Op 1` CPI):** `OracleAdapter` Op 1 and `EwmaOracle` Op 1 quantify universally over arbitrary `cpiH : VerifyCpiHandler` so `Oracles/Audit/` remains 100% Core-free. Both promises prove `post.cpiTrace = [inv]` and bind the actual emitted `UpdateOracle` CPI payload (`cpiNewP`, plus `cpiFundE6` on Adapter), while end-to-end linked execution with `Percolator.Core.dispatch` is exercised by the LiteSVM Rust integration suite.
2. **Non-Custom Feed Parsers (Pyth V2 / Chainlink / Switchboard):** Key pinning, owner pinning, Pyth `feedId` pinning (`FLAG_PIN_FID` / `FLAG_PIN_LIVE_FID`), EWMA/Adapter step & band bounds, and settlement `[minSettlePrice, maxSettlePrice]` clamping hold universally across all feed kinds. Feed-internal decoding equations (`price`, `conf`, `publishSlot` extraction) are stated explicitly on `FEED_CUSTOM` clauses — in particular, on Hybrid AH `AdapterCrankGuardAndClamp`, `FEED_CUSTOM` binds publication monotonicity directly to `f0.publishSlot` (`f0.publishSlot ≠ 2^64 - 1 ∧ lastBaseId < f0.publishSlot + 1`), whereas for non-Custom feeds (`a0.feedType ≠ FEED_CUSTOM`) `pubId` is an abstract existential (`∃ pubId, pubId ≠ 2^64 - 1 ∧ lastBaseId < pubId + 1`) rather than unpacked to Pyth `publishTime` / Chainlink `roundId` / Switchboard `slot`. Both ABI `#guard` suites use `FEED_CUSTOM` fixtures, while Pyth V2 / Chainlink / Switchboard parsers are covered by the LiteSVM Rust integration suite.
3. **Optional Sub-Fields & PDA Pinning in `AdapterInitAuthAndPin`:** `EwmaInitAuthAndBudget` formally asserts exact SHA-256 PDA derivation and all 26 persisted `EwoOff` fields; `AdapterInitAuthAndPin` asserts the 9 core pinned `AdpOff` fields (`magic`, `feedType`, `percProg`, `market`, `feedAccount`, `feedOwner`, `maxFeedAge`, `maxConfBps`, `fundingBpsPerStep`) and bit-for-bit frame preservation of every other account, while `OracleAdapter` PDA derivation (`["orac", adp, bump]`) and optional extended fields (`pdaBump`, `flags`, quote-feed, `feedId`, EWMA options) are framed within `adp` and exercised by the ABI `#guard` suite and LiteSVM tests.
4. **Adversarial Post-CPI Account Mutation:** Under an arbitrary `cpiH : VerifyCpiHandler`, `OracleAdapter` and `EwmaOracle` Op 1 prove the exact `UpdateOracle` CPI payload emitted and preserved in `post` (stack buffer `< ACC_MEM_LO`), all pre-CPI guards, and pre-CPI rejection (`t.cpiTrace = []`); post-CPI account writebacks to `mkt` depend on `cpiH` (verified for `Percolator.Core` separately).
