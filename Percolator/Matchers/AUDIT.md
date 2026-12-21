# Percolator Companion Matchers Formal Audit Guide

This audit guide documents the formally verified security promises for all three Percolator
companion matcher programs, stated directly over their **real compiled `dispatch` functions**
and **`AgaveTxBounds`** transaction serialization:

1. **`Percolator.Matcher`** (PropAMM / Spread Matcher — 406L)
2. **`Percolator.LimitMatcher`** (On-Chain Limit Order Book Matcher — 828L)
3. **`Percolator.OracleAmmMatcher`** (Multi-Market Oracle AMM Matcher — 1,342L)

- **Audit Statements (READ THIS — 685L total, 26.6% of program LOC):**
  - [`Percolator/Matchers/Audit/Matcher.lean`](Audit/Matcher.lean) — PropAMM (4 universal + 4 `*NV`)
  - [`Percolator/Matchers/Audit/LimitMatcher.lean`](Audit/LimitMatcher.lean) — LimitMatcher (6 universal + 6 `*NV`)
  - [`Percolator/Matchers/Audit/OracleAmmMatcher.lean`](Audit/OracleAmmMatcher.lean) — OracleAmmMatcher (4 universal + 4 `*NV`)
  - [`Percolator/Matchers/Audit/MatchersAll.lean`](Audit/MatchersAll.lean) — Combined master bundle (`MatchersAllPromises`)
- **Shared Decoders & Layouts:** [`Percolator/Matchers/Impl/Common.lean`](Impl/Common.lean) (202L)
- **Executable Real-Entrypoint ABI Suite (31 `#guard` tests):**
  - [`Percolator/Matchers/Abi/Matcher.lean`](Abi/Matcher.lean) (10 `#guard`s)
  - [`Percolator/Matchers/Abi/LimitMatcher.lean`](Abi/LimitMatcher.lean) (11 `#guard`s)
  - [`Percolator/Matchers/Abi/OracleAmmMatcher.lean`](Abi/OracleAmmMatcher.lean) (10 `#guard`s)
- **Kernel-Checked Proofs (machine-verified, no human read needed — all 19 leaves <= 1,200L):**
  - [`Percolator/Matchers/Proofs/MatchersAll.lean`](Proofs/MatchersAll.lean) — Master closure theorem
    `matchers_all_complete : MatchersAllPromises` + namespace hygiene & zero-Core-leak audits

---

## Audit Surface LOC Ratio (`Audit/ < Impl/`)

Every companion matcher maintains a strictly smaller human-audited statement surface than its
on-chain implementation:

| Component | On-Chain Program (`Impl`) | Audit Statements (`Audit/`) | Ratio (`Audit / Impl`) | Executable ABI (`Abi/`) |
|---|---:|---:|---:|---:|
| `Percolator.Matcher` | 406L | 192L | 47.3% | 133L (10 `#guard`s) |
| `Percolator.LimitMatcher` | 828L | 260L | 31.4% | 216L (11 `#guard`s) |
| `Percolator.OracleAmmMatcher` | 1,342L | 212L | 15.8% | 233L (10 `#guard`s) |
| Combined / Shared | +202L (`Impl/Common.lean`) | +21L (`MatchersAll.lean`) | — | — |
| **Total** | **2,576L** (2,778L w/ shared) | **685L** | **26.6%** (24.7% w/ shared) | **582L (31 `#guard`s)** |

Machine-checked proof leaves (`Percolator/Matchers/Proofs/*.lean`): 12,626L across 19 modular
leaves (maximum single leaf: 1,197L <= 1,200L cap).

---

## Implementation Checklist

- [x] **Real compiled `dispatch` verified directly:** Zero shadow models — every theorem quantifies
      over `Percolator.Matcher.dispatch`, `Percolator.LimitMatcher.dispatch`, and
      `Percolator.OracleAmmMatcher.dispatch` via `LeanSVM.Verify.Contract.executeChainTxn`.
- [x] **Zero `Percolator.Core` transitive import leak:** `Percolator/Matcher.lean` defines its
      2-line `@[inline] def mulHi64` locally instead of importing `Percolator.Core.Kernels`,
      eliminating all Core dependencies from `Percolator.Matchers.*` (verified at compile time
      in `Proofs/MatchersAll.lean` and keeping `CERTIFIED_ARTIFACTS=OK (targets=12/12)` intact).
- [x] **100% 1-to-1 Non-Vacuity (`*NV`):** All 14 universal promises are paired 1-to-1 with 14
      concrete outer-existential (`∃`) witnesses executed on real serialized transactions.
- [x] **Zero-slop & strict hygiene:** Zero `sorry`, `admit`, `native_decide`, `bv_decide`,
      `maxHeartbeats`, `maxRecDepth`, zero `;` / `<;>`, all lines <= 120 columns, all leaves
      <= 1,200 lines.

---

## Audited Promises & Paired Non-Vacuity Witnesses (14 Universal + 14 `*NV`)

Master theorem:
- `Percolator.Matchers.Proofs.matchers_all_complete : Percolator.Matchers.Audit.MatchersAllPromises`

### 1. `Percolator.Matcher` — PropAMM / Spread Matcher (`Audit/Matcher.lean`)

| # | Opcode | Universal Promise | Paired Witness (`*NV`) | Plain-English Guarantee |
|---|---|---|---|---|
| M1 | Op 0 `InitMatcher` | `MatcherInitPinsOwnerParamsAndFrame` | `MatcherInitPinsOwnerParamsAndFrameNV` | Requires writable owner-owned `ctx` signer with exact `PropOff.size` (256B), uninitialized (`magic == 0`), valid spread/skew/allowlist params (`halfSpreadBps <= 10_000`, `skewBps <= halfSpreadBps`, `1 <= allowedCount <= 8`, nonzero market IDs). Initializes `magic = MAGIC_MRET`, pins `owner`, `halfSpreadBps`, `skewBps`, `allowedCount`, and all `allowedMarkets[0..allowedCount)`, and leaves every non-`ctx` account untouched. |
| M2 | Op 1 `UpdateMatcher` | `MatcherUpdateAuthAndImmutableAllowlist` | `MatcherUpdateAuthAndImmutableAllowlistNV` | Requires initialized `ctx` (`magic == MAGIC_MRET`), `owner` signature matching `ctx.owner`, and valid updated spread/skew (`halfSpreadBps <= 10_000`, `skewBps <= halfSpreadBps`). Updates spread/skew while preserving `magic`, `owner`, `allowedCount`, all `allowedMarkets`, and all non-`ctx` accounts. |
| M3 | Op 2 `MatchOrder` | `MatcherQuoteReturnFormatBoundsAndFrame` | `MatcherQuoteReturnFormatBoundsAndFrameNV` | Requires `ix[1] == 1` (v1 ABI), initialized `ctx`, non-paused, valid price (`markPrice > 0`), allowed market ID, and non-zero bounded fill. Writes exact 48B `MatcherReturn` (`magic = MAGIC_MRET`, `version = 1`, `execPrice`, `execQty`, `reqId`, `reserved = 0`), proves exact spread/skew directional price bounds (`execPrice >= markPrice` on buy / `execPrice <= markPrice` on sell within `[mark - spread, mark + spread]`), preserves `ctx` immutable header & allowlist, and leaves every non-`ctx` account untouched. |
| M4 | Ops 0/1/2/other | `MatcherRejectsBadAuthOrInvalidOp` | `MatcherRejectsBadAuthOrInvalidOpNV` | Rejects (`matcherOk = false`, `accts' = c.accts`) on unsigned Op 0, unsigned/wrong-owner Op 1, bad ABI version (`ix[1] != 1`) on Op 2, or any unknown opcode `op ∉ {0, 1, 2}`. |

### 2. `Percolator.LimitMatcher` — On-Chain Limit Order Book (`Audit/LimitMatcher.lean`)

| # | Opcode | Universal Promise | Paired Witness (`*NV`) | Plain-English Guarantee |
|---|---|---|---|---|
| L1 | Op 0 `InitLimitBook` | `LimitInitPinsOwnerPercDexAndFrame` | `LimitInitPinsOwnerPercDexAndFrameNV` | Requires writable `ctx` signer of exact `BookOff.size` (1,088B), `magic == 0`, non-zero executable `percProg`, and pinned `dex`. Stamps `magic = MAGIC_MRET`, pins `owner`, `percolatorProg`, `dex`, `maxSlippageBps <= 10_000`, `activeMask = 0`, and leaves all non-`ctx` accounts untouched. |
| L2 | Op 1 `PlaceOrder` | `LimitPlaceOrderAuthSlotBoundsAndFrame` | `LimitPlaceOrderAuthSlotBoundsAndFrameNV` | Requires `owner` signature matching `ctx.owner`, `slot < 8`, empty slot, valid order params (`qty > 0`, `triggerPrice > 0`, `side <= 1`, `mode <= 2`). Writes the exact 96B order slot, sets bit `slot` in `activeMask`, preserves header + all other 7 slots, and leaves all non-`ctx` accounts untouched. |
| L3 | Op 2 `CancelOrder` | `LimitCancelOrderAuthClearsSlotAndFrame` | `LimitCancelOrderAuthClearsSlotAndFrameNV` | Requires `owner` signature matching `ctx.owner`, `slot < 8`, active slot. Clears bit `slot` in `activeMask` and zeroes the slot's remaining quantity while preserving header + all other 7 slots and all non-`ctx` accounts. |
| L4 | Op 3 `FillOrder` | `LimitFillAuthPriceConservationAndFrame` | `LimitFillAuthPriceConservationAndFrameNV` | Requires `InstructionsSysvar` key (`SYSVAR_INSTRUCTIONS_KEY`), initialized `ctx` (`magic == MAGIC_MRET`), `lpPfl` owned by `ctx.percolatorProg` with `lpPfl.matcherCtx == ctx.key` and `lpPfl.dex == ctx.dex`, `ix[1] == 1` (v1 ABI), and matching active order. Enforces limit/stop trigger price bounds, exact remaining quantity conservation (`rem' = rem - execQty`, clearing `activeMask` bit iff `rem' == 0`), exact 48B `MatcherReturn` format, and leaves all non-`ctx` accounts untouched. |
| L5 | Op 4 `PauseLimitBook` | `LimitPauseAuthAndImmutableBookFrame` | `LimitPauseAuthAndImmutableBookFrameNV` | Requires `owner` signature matching `ctx.owner` and `paused <= 1`. Updates only `ctx.paused` while preserving `magic`, `owner`, `percolatorProg`, `dex`, `activeMask`, all 8 order slots, and all non-`ctx` accounts. |
| L6 | Ops 0-4/other | `LimitRejectsBadAuthOrInvalidOp` | `LimitRejectsBadAuthOrInvalidOpNV` | Rejects (`limitMatcherOk = false`, `accts' = c.accts`) on unsigned Op 0, unsigned/wrong-owner Op 1/2/4, wrong sysvar or bad ABI version (`ix[1] != 1`) on Op 3, or any unknown opcode `op ∉ {0..4}`. |

### 3. `Percolator.OracleAmmMatcher` — Multi-Market Oracle AMM (`Audit/OracleAmmMatcher.lean`)

| # | Opcode | Universal Promise | Paired Witness (`*NV`) | Plain-English Guarantee |
|---|---|---|---|---|
| A1 | Op 0 `InitOracleAmm` | `OracleAmmInitPinsPortfolioMarketsAndFrame` | `OracleAmmInitPinsPortfolioMarketsAndFrameNV` | Requires writable `ctx` signer of exact `AmmOff.size` (1,856B), `magic == 0`, non-zero `lpPfl`, executable `percProg ≠ pid`, valid spread/risk/cooldown parameters (`1 <= nMkts <= 8`, `cooldownSlots <= MAX_AMM_COOLDOWN`). Pins `magic = MAGIC_MRET`, `lpPfl`, `percolatorProg`, `dex`, `cooldownSlots`, `startSlot = lastRewardSlot = c.slot`, `allowedCount = nMkts`, and leaves all non-`ctx` accounts untouched. |
| A2 | Op 2 `QuoteOracleAmm` | `OracleAmmQuoteAuthRiskReturnAndFrame` | `OracleAmmQuoteAuthRiskReturnAndFrameNV` | Requires `ix[1] == 1` (v1 ABI), initialized `ctx`, pinned `lpPfl` (`lpPfl.key == ctx.lpPfl`, owned by `ctx.percolatorProg`, `MAGIC_PORTFOLIO`), and active allowed market slot. Writes exact 48B `MatcherReturn` (`magic = MAGIC_MRET`, `version = 1`, `execPrice > 0`, `execQty > 0`, `reqId`, `reserved = 0`), preserves immutable header (`magic`, `lpPfl`, `percolatorProg`, `dex`, `cooldownSlots`, `allowedCount`, `exitRequestSlot`, `exitUnlockSlot`), and leaves all non-`ctx` accounts untouched. |
| A3 | Ops 3 & 4 `Request/CancelAmmExit` | `OracleAmmExitControlAuthCooldownAndFrame` | `OracleAmmExitControlAuthCooldownAndFrameNV` | Requires initialized `ctx` + pinned `lpPfl` (`lpPfl.key == ctx.lpPfl`, owned by `ctx.percolatorProg`, `MAGIC_PORTFOLIO`) + `lpOwner` signer matching `lpPfl.owner`. **Op 3 (`RequestAmmExit`):** requires `paused == 0` and `exitRequestSlot == 0`, sets `exitRequestSlot = c.slot`, `exitUnlockSlot = c.slot + cooldownSlots`, updates reward accumulator. **Op 4 (`CancelAmmExit`):** requires `exitRequestSlot != 0`, clears `exitRequestSlot = exitUnlockSlot = 0`, resets `startSlot = lastRewardSlot = c.slot`. Both preserve the entire immutable `[0, 312)` header and all non-`ctx` accounts. |
| A4 | Ops 0/2/3/4/other | `OracleAmmRejectsBadAuthOrInvalidOp` | `OracleAmmRejectsBadAuthOrInvalidOpNV` | Rejects (`oracleAmmOk = false`, `accts' = c.accts`) on unsigned Op 0, bad ABI version (`ix[1] != 1`) or mismatched `lpPfl` on Op 2, unsigned / wrong-owner / double-request on Op 3, unsigned / wrong-owner / no-pending-exit on Op 4, or any unknown opcode `op ∉ {0, 2, 3, 4}`. |

---

## Axiom, Hygiene & Zero-Core-Leak Verification Summary

Reproduce locally (targeted build, zero root rebuild needed):
```bash
lake build --wfail \
  Percolator.Matchers.Impl.Common \
  Percolator.Matchers.Audit.MatchersAll \
  Percolator.Matchers.Abi.Matcher \
  Percolator.Matchers.Abi.LimitMatcher \
  Percolator.Matchers.Abi.OracleAmmMatcher \
  Percolator.Matchers.Proofs.MatchersAll
```

Verified outputs from `Percolator/Matchers/Proofs/MatchersAll.lean`:
- **`LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Matchers."`:**
  `[Hygiene & Axiom Audit PASSED] 2059 theorems under Percolator.Matchers.: 0 unconstrained existentials, strictly [propext, Classical.choice, Quot.sound].`
- **Zero-Core-Leak Audit:**
  `[Zero-Core-Leak Audit PASSED] 0 Percolator.Core / PercolatorCore modules imported.`
- **Certified Artifacts:**
  `CERTIFIED_ARTIFACTS=OK (targets=12/12, pin=66fe2cb)` (all 3 matcher `.so` binaries unchanged).

---

## Trusted Base & Honest Known Gaps

### Trusted Base
1. **Lean 4 Kernel & Standard Axioms:** Strictly `[propext, Classical.choice, Quot.sound]` (zero `sorry`, `admit`, `native_decide`, `bv_decide`, or custom axioms).
2. **`LeanSVM` Execution Semantics & `AgaveTxBounds`:** Faithfulness of `LeanSVM`'s `SvmState`, `serializeTx`, `commitTx`, and `AgaveTxBounds` (transaction length / data-size non-overflow bounds) to the Agave Solana runtime, plus Lean-to-sBPF lowering (`lean-svm@66fe2cb`).
3. **Solana Sysvars (`Clock`, `Instructions`):** The runtime faithfully supplies `c.slot` via `Clock` (`OracleAmmMatcher` Ops 0/2/3/4) and instruction introspection data via `SYSVAR_INSTRUCTIONS_KEY` (`LimitMatcher` Op 3).

### Honest Known Gaps (Out of Scope Here)
1. **`OracleAmmMatcher` Op 2 Internal Pricing Curve & Oracle Feed Math:** Promise A2 proves signer/portfolio/ABI authentication, exact 48B `MatcherReturn` format (`execPrice > 0`, `execQty > 0`), immutable header preservation, and full non-`ctx` account framing, but does **not** prove closed-form economic bounds on the internal dynamic spread / toxic-flow EWMA / quadratic impact / cross-beta pricing formula or Pyth/Switchboard byte-level parsing internals.
2. **`OracleAmmMatcher` Op 0 Per-Market PDA Loop Details:** Promise A1 verifies header pinning, cooldown/slot initialization, and full account framing; the per-market `OracleAdapter` PDA derivation loop (`initAmmMarketsLoop`) is exercised concretely by `OracleAmmInitPinsPortfolioMarketsAndFrameNV` (with real SHA-256 PDA verification) rather than quantified symbolically over all `nMkts` slots in A1.
3. **Cross-Program Economic Composition with `Percolator.Core`:** Each matcher is verified as a standalone Solana program with zero Core import; end-to-end Core-invokes-Matcher economic invariants (e.g., portfolio solvency under arbitrary matcher fills) are tracked in the Core/Vault verification suites.
4. **Compute Unit (CU) Budgeting:** `LeanSVM`'s verification semantics do not model sBPF instruction-level CU metering; runtime CU limits are covered by LiteSVM integration tests (`cargo test --release`).
