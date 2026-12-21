# Percolator Companion Matchers Formal Audit Guide

This audit guide documents the formally verified security promises for all three Percolator
companion matcher programs, stated directly over their **real compiled `dispatch` functions**
and **`AgaveTxBounds`** transaction serialization via `LeanSVM.Verify.executeChainTxn`:

1. **`Percolator.Matcher`** (PropAMM / Spread Matcher — 406L, 272 B `PropCtx`)
2. **`Percolator.LimitMatcher`** (Personal 8-Slot Limit/SL/TP/Trailing/TWAP/OCO Orderbook Matcher — 828L, 896 B `LimitBookCtx`)
3. **`Percolator.OracleAmmMatcher`** (Zero-Owner Multi-Market EV+ Oracle AMM Matcher — 1,342L, 1,856 B `OracleAmmCtx`)

- **Audit Statements (READ THIS — 685L total, 26.6% of program LOC):**
  - [`Percolator/Matchers/Audit/Matcher.lean`](Audit/Matcher.lean) — PropAMM (4 universal + 4 `*NV`)
  - [`Percolator/Matchers/Audit/LimitMatcher.lean`](Audit/LimitMatcher.lean) — LimitMatcher (6 universal + 6 `*NV`)
  - [`Percolator/Matchers/Audit/OracleAmmMatcher.lean`](Audit/OracleAmmMatcher.lean) — OracleAmmMatcher (4 universal + 4 `*NV`)
  - [`Percolator/Matchers/Audit/MatchersAll.lean`](Audit/MatchersAll.lean) — Combined master bundle (`MatchersAllPromises`)
- **Shared Wrappers & Decoders:** [`Percolator/Matchers/Impl/Common.lean`](Impl/Common.lean) (202L)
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

Machine-checked proof leaves (`Percolator/Matchers/Proofs/*.lean`): **12,628L** across 19 modular
leaves (maximum single leaf: 1,197L <= 1,200L cap).

---

## Shared Return-Buffer Layout (`Percolator/Matchers/Impl/Common.lean`)

All three matchers are zero-custody, zero-CPI programs that write their quote response directly
into the prefix of their own program-owned `ctx` account:

- **16-byte `MatcherReturnView` header (`ctx[0..16)`):**
  - `magic : UInt32` at offset `0` (`MAGIC_MRET`)
  - `status : UInt32` at offset `4` (`0` on success)
  - `seq : UInt64` at offset `8` (echoed `reqSeq = byteArrayReadU64 ix 24` on quote/fill ops)
- **16-byte per-leg quote slots (`ctx[16 + j * 16 .. 16 + j * 16 + 16)`):**
  - `readQuotePrice b j : UInt64` at offset `16 + j * 16`
  - `readQuoteQty b j : UInt64` at offset `16 + j * 16 + 8`

---

## Implementation Checklist

- [x] **Real compiled `dispatch` verified directly:** Zero shadow models — every theorem quantifies
      over `Percolator.Matcher.dispatch`, `Percolator.LimitMatcher.dispatch`, and
      `Percolator.OracleAmmMatcher.dispatch` via `LeanSVM.Verify.executeChainTxn`.
- [x] **Zero `Percolator.Core` transitive import leak:** `Percolator/Matcher.lean` defines its
      12-line `@[inline] def mulHi64` locally instead of importing `Percolator.Core.Kernels`,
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

**Shared premises:** All 14 universal promises assume `AgaveTxBounds c ms sg ix` and `0 < ix.size`.
All 11 successful-execution universal promises (M1–M3, L1–L5, A1–A3) and their paired `*NV`
witnesses additionally assume `Live c ms` (every writable account in `ms` has non-zero lamports so
`commitTx` preserves it rather than garbage-collecting zero-lamport accounts). The 3 rejection
promises (M4, L6, A4) hold unconditionally without `Live c ms`.

### 1. `Percolator.Matcher` — PropAMM / Spread Matcher (`Audit/Matcher.lean`)

| # | Opcode | Universal Promise | Paired Witness (`*NV`) | Exact Guarantee in Lean |
|---|---|---|---|---|
| M1 | Op 0 `InitPropAmm` | `MatcherInitPinsAuthorityAndFrame` | `MatcherInitPinsAuthorityAndFrameNV` | Requires co-signed distinct `ctx` and `owner` (`ctx.key ≠ owner.key`), writable program-owned uninitialized 272 B `ctx` (`magic = 0`), `36 ≤ ix.size`, `1 ≤ nAllowed ≤ 8`, `28 + nAllowed * 8 ≤ ix.size`, `halfSpreadBps ≤ BPS_DEN`, and `0 < maxFillQty`. Writes `magic = MAGIC_MRET`, `status = 0`, pins `owner`, `halfSpreadBps`, `impactBps`, `maxFillQty`, `paused`, `allowedCount`, and positive `allowedMarkets[0..nAllowed-1]`, and preserves every account outside `{ctx}`. |
| M2 | Op 1 `UpdatePropAmm` | `MatcherUpdateAuthAndImmutableAllowlist` | `MatcherUpdateAuthAndImmutableAllowlistNV` | Requires distinct `ctx` and `owner`, `owner` signature matching `ctx.owner`, writable program-owned initialized `ctx` (`magic = MAGIC_MRET`), `28 ≤ ix.size`, `halfSpreadBps ≤ BPS_DEN`, and `0 < maxFillQty`. Updates `paused`, `halfSpreadBps`, `impactBps`, and `maxFillQty`, preserves `magic`, `owner`, `allowedCount`, and all 8 `allowedMarkets`, and leaves every account outside `{ctx}` untouched. |
| M3 | Op 2 `PropAmmQuote` | `MatcherQuoteBoundsReturnAndFrame` | `MatcherQuoteBoundsReturnAndFrameNV` | Requires writable program-owned initialized unpaused `ctx` (`paused = 0`), leg count `k = ix[1]` (`1 ≤ k ≤ 8`, `32 + k * 48 ≤ ix.size`), and `1 ≤ allowedCount ≤ 8`. Writes 16 B `MatcherReturnView` header `⟨MAGIC_MRET, 0, reqSeq⟩` and 16 B quote slots `(execP, fillQ)` satisfying `PropQuoteLegBound` for every `j < k` (valid mode `∈ {0, 1, 4}`, fresh mark flag `(rFlags &&& 1) = 0`, `0 < maxQty`, `0 < markP ≤ MAX_PRICE`, allowlisted `mid`, `fillQ = cappedFill maxQty c0.maxFillQty ≤ min(maxQty, c0.maxFillQty)`, LP-favorable Ask/Bid direction, and `maxMove` clamp `|execP - markP| ≤ markP * maxMove / BPS_DEN`), preserves all config fields and all 8 allowlist entries, and leaves every account outside `{ctx}` untouched. |
| M4 | Ops 0/1/2/≥3 | `MatcherRejectsBadAuthOrPausedOrUnknown` | `MatcherRejectsBadAuthOrPausedOrUnknownNV` | Rejects (`matcherOk = false`, `accts' = c.accts`) when Op 0 lacks `ctx` or `owner` signature, Op 1 lacks `owner` signature or mismatches `ctx.owner`, Op 2 is called on a paused `ctx` (`paused ≠ 0`), or `3 ≤ op`. |

### 2. `Percolator.LimitMatcher` — Personal 8-Slot Orderbook Matcher (`Audit/LimitMatcher.lean`)

| # | Opcode | Universal Promise | Paired Witness (`*NV`) | Exact Guarantee in Lean |
|---|---|---|---|---|
| L1 | Op 0 `InitBook` | `LimitInitPinsOwnerDexProgAndFrame` | `LimitInitPinsOwnerDexProgAndFrameNV` | Requires co-signed `ctx` and `owner`, writable program-owned uninitialized 896 B `ctx` (`magic = 0`), and genuine `Dex` (`owner = percProg`, `size = DexOff.size`, `magic = MAGIC_DEX`). Writes `magic = MAGIC_MRET`, `status = 0`, `paused = 0`, pins `(owner, percolatorProg, dex)`, clears all 8 order slots (`active = 0`), and leaves every account outside `{ctx}` untouched. |
| L2 | Op 1 `PlaceOrder` | `LimitPlaceOrderAuthValidationAndFrame` | `LimitPlaceOrderAuthValidationAndFrameNV` | Requires `owner` signature matching `ctx.owner`, writable program-owned initialized `ctx`, `54 ≤ ix.size`, `slotIdx < 8`, `otype ≤ OrdType.twap` (4), `0 < marketId`, `0 < remainingQty`, and `limitPrice ≤ MAX_PRICE`. Activates slot `slotIdx` with internal `triggered` flag cleared (`(s'.flags &&& OrdFlag.triggered) = 0`), writes `orderType`, `marketId`, `limitPrice`, and `remainingQty`, preserves `(magic, owner, percolatorProg, dex, paused)`, and leaves every account outside `{ctx}` untouched. |
| L3 | Op 2 `FillOrders` | `LimitFillCallerAuthReturnAndFrame` | `LimitFillCallerAuthReturnAndFrameNV` | Requires writable program-owned initialized unpaused `ctx`, pinned `lpPfl` (`owner = ctx.percolatorProg`, `size = PflOff.size`, `magic = MAGIC_PORTFOLIO`, `dex = ctx.dex`, `owner = ctx.owner`, `matcherCtx = ctx.key`), canonical `sysvarIx.key = sysvarIxPubkey`, and leg count `k = ix[1]` (`1 ≤ k ≤ 8`, `32 + k * 48 ≤ ix.size`). Writes 16 B `MatcherReturnView` header `⟨MAGIC_MRET, 0, reqSeq⟩` and 16 B quote slots satisfying `LimitFillLegBound` on every `j < k` (valid mode `∈ {0, 1, 4}`, `0 < maxQty`, `0 < markP`, `0 < execP ≤ MAX_PRICE`, `0 < fillQ ≤ maxQty`, and `takerLim` respected whenever `takerLim ≠ 0`), preserves immutable book headers, and leaves every account outside `{ctx}` untouched. |
| L4 | Ops 3 & 4 `CancelOrder` / `CancelAll` | `LimitCancelAuthClearsAndFrame` | `LimitCancelAuthClearsAndFrameNV` | Requires `owner` signature matching `ctx.owner` and writable program-owned initialized `ctx`. Op 3 enforces `2 ≤ ix.size`, `slotIdx < 8` and sets slot `slotIdx` inactive (`active = 0`). Op 4 sets all 8 slots inactive (`active = 0`). Both preserve immutable book headers and leave every account outside `{ctx}` untouched. |
| L5 | Op 5 `CrankTrailing` | `LimitCrankTrailingMonotoneAndFresh` | `LimitCrankTrailingMonotoneAndFreshNV` | Requires writable program-owned initialized `ctx`, `2 ≤ ix.size`, `slotIdx < 8`, genuine fresh active `Market` (`owner = ctx.percolatorProg`, `size = MktOff.size`, `magic = MAGIC_MARKET`, `dex = ctx.dex`, `status = STATUS_ACTIVE`, `lastOracleSlot ≤ c.slot`, `c.slot - lastOracleSlot ≤ maxStaleness`), and an unlatched active trailing-stop slot on the same `marketId`. Enforces non-strict monotone watermark bounds (`o'.triggerPrice ≤ o0.triggerPrice ∧ o'.triggerPrice ≤ m0.markPrice` for Buy, `o0.triggerPrice ≤ o'.triggerPrice ∧ m0.markPrice ≤ o'.triggerPrice` for Sell), preserves all other 7 slots and immutable book headers, and leaves every account outside `{ctx}` untouched. |
| L6 | Ops 0–5/≥6 | `LimitRejectsBadAuthOrPausedOrUnknown` | `LimitRejectsBadAuthOrPausedOrUnknownNV` | Rejects (`limitMatcherOk = false`, `accts' = c.accts`) when Op 0 lacks `ctx` or `owner` signature, Op 1/3/4 lacks `owner` signature or mismatches `ctx.owner`, Op 2 is called on a paused `ctx` or wrong `sysvarIx.key ≠ sysvarIxPubkey`, Op 5 targets a market with `status ≠ STATUS_ACTIVE`, or `6 ≤ op`. |

### 3. `Percolator.OracleAmmMatcher` — Multi-Market EV+ Oracle AMM (`Audit/OracleAmmMatcher.lean`)

| # | Opcode | Universal Promise | Paired Witness (`*NV`) | Exact Guarantee in Lean |
|---|---|---|---|---|
| A1 | Op 0 `InitOracleAmm` | `OracleAmmInitPinsPortfolioMarketsAndFrame` | `OracleAmmInitPinsPortfolioMarketsAndFrameNV` | Requires `ctx` signature, writable program-owned uninitialized 1,856 B `ctx` (`magic = 0`), `lpPfl.key ≠ Pubkey.zero`, executable external `percProg ≠ pid`, `1 ≤ nMkts ≤ 8`, `64 + nMkts * 80 ≤ ix.size`, EV+ spread/skew invariant (`1 ≤ baseSp`, `redSp ≤ baseSp ≤ BPS_DEN`, `crossB ≤ baseSp`, `maxSkew ≤ BPS_DEN`, `maxSkew + crossB ≤ baseSp + redSp`), and `1 ≤ maxUtil ≤ 20_000`. Writes `magic = MAGIC_MRET`, `status = 0`, pins `lpPfl`, `percolatorProg`, `allowedCount`, `baseSpreadBps`, `reduceSpreadBps`, `maxSkewBps`, bounded `cooldownSlots ≤ MAX_AMM_COOLDOWN`, `startSlot = c.slot`, `exitRequestSlot = 0`, and `exitUnlockSlot = 0`, and preserves every account outside `{ctx}`. |
| A2 | Op 2 `OracleAmmQuote` | `OracleAmmQuoteAuthRiskReturnAndFrame` | `OracleAmmQuoteAuthRiskReturnAndFrameNV` | Requires writable program-owned initialized `ctx`, `80 ≤ ix.size`, single-leg count `ix[1] = 1`, valid mode `∈ {0, 1, 4}`, `0 < maxQty`, `0 < markP`, `1 ≤ allowedCount ≤ 8`, allowlisted market slot `mSlot < allowedCount`, pinned `lpPfl` (`lpPfl.key = ctx.lpPfl`, `owner = ctx.percolatorProg`, `size = PflOff.size`, `magic = MAGIC_PORTFOLIO`, `dex = ctx.dex`, `matcherCtx = ctx.key`), and pinned oracle feed (`feedAcc.key = slot.feedAccount`, `feedAcc.owner = slot.feedOwner`). Writes 16 B `MatcherReturnView` header `⟨MAGIC_MRET, 0, reqSeq⟩` and 16 B quote slot 0 with `0 < execP ≤ MAX_PRICE` and upper-bounded fill `fillQ ≤ maxQty ∧ fillQ ≤ slot.maxFillQty`, preserves `lpPfl`, `dex`, `percolatorProg`, `baseSpreadBps`, `reduceSpreadBps`, `maxSkewBps`, `paused`, `allowedCount`, `cooldownSlots`, and all 8 `allowedMarkets`, and leaves every account outside `{ctx}` untouched. |
| A3 | Ops 3 & 4 `RequestAmmExit` / `CancelAmmExit` | `OracleAmmExitControlAuthCooldownAndFrame` | `OracleAmmExitControlAuthCooldownAndFrameNV` | Requires writable program-owned initialized `ctx`, pinned `lpPfl` (`lpPfl.key = ctx.lpPfl`, `owner = ctx.percolatorProg`, `size = PflOff.size`, `magic = MAGIC_PORTFOLIO`), and `lpOwner` signature matching `lpPfl.owner`. Op 3 enforces `paused = 0`, `exitRequestSlot = 0`, non-wrapping `c.slot + cooldownSlots < 2^64`, sets `exitRequestSlot = c.slot`, `exitUnlockSlot = c.slot + cooldownSlots`, `lastRewardSlot = c.slot`, and `c0.cumActiveSlots ≤ c'.cumActiveSlots`. Op 4 enforces `exitRequestSlot ≠ 0`, zeroes `exitRequestSlot` and `exitUnlockSlot`, and sets `startSlot = c.slot` and `lastRewardSlot = c.slot`. Both preserve `magic`, `lpPfl`, `dex`, `percolatorProg`, `allowedCount`, `cooldownSlots`, `paused`, all 8 `allowedMarkets`, and every account outside `{ctx}`. |
| A4 | Ops 0/2/3/4/other | `OracleAmmRejectsBadAuthOrInvalidOp` | `OracleAmmRejectsBadAuthOrInvalidOpNV` | Rejects (`oracleAmmOk = false`, `accts' = c.accts`) when Op 0 lacks `ctx` signature, Op 2 has leg count `ix[1] ≠ 1` (with `2 ≤ ix.size`) or mismatched `lpPfl.key ≠ ctx.lpPfl`, Op 3 lacks `lpOwner` signature / mismatches `lpPfl.owner` / has `exitRequestSlot ≠ 0`, Op 4 lacks `lpOwner` signature / mismatches `lpPfl.owner` / has `exitRequestSlot = 0`, or opcode `∉ {0, 2, 3, 4}`. |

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
3. **`Live c ms` Premise:** All 11 successful-execution universal promises assume writable transaction accounts have non-zero lamports (`Live c ms`), matching rent-exempt Solana accounts in production.
4. **Solana Sysvars (`Clock`, `Instructions`):** The runtime faithfully supplies `c.slot` via `Clock` (`LimitMatcher` Op 5, `OracleAmmMatcher` Ops 0/2/3/4) and instruction introspection data under `sysvarIxPubkey` (`LimitMatcher` Op 2).

### Honest Known Gaps (Out of Scope Here)
1. **`OracleAmmMatcher` Op 2 Internal Pricing Curve & Oracle Feed Math:** Promise A2 proves portfolio/feed/leg-count authentication, 16 B `MatcherReturnView` header + quote slot 0 format (`0 < execPrice ≤ MAX_PRICE`, `fillQty ≤ min(maxQty, slot.maxFillQty)`), immutable config/allowlist preservation, and non-`ctx` account framing, but does **not** prove closed-form economic bounds on the internal dynamic spread / toxic-flow EWMA / quadratic impact / cross-beta pricing formula, positive-fill lower bounds, or Pyth/Switchboard byte-level parsing internals.
2. **`OracleAmmMatcher` Op 0 Per-Market PDA Loop Details:** Promise A1 verifies header/EV+ spread pinning, bounded cooldown, `startSlot = c.slot`, zero exit slots, and full account framing; the per-market `OracleAdapter` PDA derivation loop (`initAmmMarketsLoop`, including `dex` pinning and `lastRewardSlot = c.slot`) is exercised concretely by `OracleAmmInitPinsPortfolioMarketsAndFrameNV` (with real SHA-256 PDA verification) rather than quantified symbolically over all `nMkts` slots in A1.
3. **`LimitMatcher` Op 2 Sysvar Introspection Contents & OCO/TWAP Internal Mechanics:** Promise L3 proves canonical `sysvarIx.key = sysvarIxPubkey`, `lpPfl` binding, 16 B `MatcherReturnView` header, per-leg `LimitFillLegBound`, and framing, but does **not** expose the decoded top-level instruction payload from `Sysvar1nstructions` or slot-level OCO/TWAP/remaining-quantity state transitions in the top-level audit statement.
4. **Cross-Program Economic Composition with `Percolator.Core`:** Each matcher is verified as a standalone Solana program with zero Core import; end-to-end Core-invokes-Matcher economic invariants (e.g., portfolio solvency under arbitrary matcher fills) are tracked in the Core/Vault verification suites.
5. **Compute Unit (CU) Budgeting:** `LeanSVM`'s verification semantics do not model sBPF instruction-level CU metering; runtime CU limits are covered by LiteSVM integration tests (`cargo test --release`).
