# PercolatorVault Formal Audit Guide (Half 1 + Half 2a: Delayed Exit, CPI Core Settlement & `#248` Closure)

This audit guide documents the formally verified promises for **`Percolator.PercolatorVault`** — the zero-key, permissionless Percolator liquidity vault program — stated directly over the **real compiled `Percolator.PercolatorVault.dispatch`**, **`Percolator.PercolatorVault.entrypoint`**, and (for the `#248` open-leg crank witness) **`Percolator.Core.dispatch`**.

- **Audit Statements (READ THIS):**
  - [`Percolator/Vault/Audit/Vault.lean`](Audit/Vault.lean) — Half 1 (`Ops 5, 6, 7, 8`)
  - [`Percolator/Vault/Audit/VaultCpi.lean`](Audit/VaultCpi.lean) — Half 2a (`Ops 2, 3, 9` + `#248` witnesses)
  - [`Percolator/Vault/Audit/VaultAll.lean`](Audit/VaultAll.lean) — Combined master bundle (`VaultAllPromises`)
- **Executable ABI Tests (34 real entrypoint `#guard`s):** [`Percolator/Vault/Abi/Vault.lean`](Abi/Vault.lean)
- **Kernel-Checked Proofs (machine-verified, no human read needed):**
  - [`Percolator/Vault/Proofs/Vault.lean`](Proofs/Vault.lean) — Half 1 proofs (`vault_complete`)
  - [`Percolator/Vault/Proofs/VaultCpiWithdraw.lean`](Proofs/VaultCpiWithdraw.lean) — Half 2a universal Op 3 proofs
  - [`Percolator/Vault/Proofs/VaultCpiDepSettle.lean`](Proofs/VaultCpiDepSettle.lean) — Half 2a universal Op 9 & Op 2 proofs
  - [`Percolator/Vault/Proofs/VaultCpi.lean`](Proofs/VaultCpi.lean) — Half 2a universal proof re-export barrel
  - [`Percolator/Vault/Proofs/VaultWitness248.lean`](Proofs/VaultWitness248.lean) — Shared witness kit + `#248` full-burn/pay=0 & Op 3 reject witnesses
  - [`Percolator/Vault/Proofs/VaultWitnessMatured.lean`](Proofs/VaultWitnessMatured.lean) — Op 5/Core Op 10 bridges + `#248` matured queued flat exit witness
  - [`Percolator/Vault/Proofs/VaultWitnessOpen.lean`](Proofs/VaultWitnessOpen.lean) — `#248` 4-step open-leg delayed exit witness (Op 5 -> advance -> Core Op 10 -> Op 3)
  - [`Percolator/Vault/Proofs/VaultWitnessOp29.lean`](Proofs/VaultWitnessOp29.lean) — Op 3/Op 9/Op 2 NV witnesses + `vaultCpi2a_complete` + `vault_all_complete` + full namespace audit

---

## Reading Lean as a Rust Engineer (2-Minute Primer)

You do **not** need to know Lean to audit what this program guarantees. Only `Audit/*.lean` (statements) and [`PercolatorVault.lean`](../PercolatorVault.lean) (the on-chain program) need human review:

| Lean syntax | Rust mental model |
|---|---|
| `Prop` / `def MyPromise : Prop := ...` | A formal specification / invariant claim (a type whose inhabitants are proofs). |
| `theorem my_proof : MyPromise := ...` | A compile-time guarantee checked by Lean's kernel that `MyPromise` holds for **all** inputs. |
| `∀ x, P x` | "For every possible input `x` (all `Chain`s, `Pubkey`s, `UInt64`s, accounts)..." — exhaustive over the entire 2⁶⁴ space. |
| `∃ x, P x` | "There exists a concrete input `x` such that `P x` holds." |
| `A → B` | "If precondition `A` holds, then postcondition `B` holds." |
| `A ∧ B` / `A ∨ B` / `¬A` | Logical `&&` / `\|\|` / `!`. |
| `dispatch input s = .ok () post` | `Result::Ok(post)` — the on-chain instruction succeeded and produced SVM state `post`. |
| `dispatch input s = .err e s` | `Result::Err(e)` — the instruction aborted with error code `e` and left state unchanged. |
| `vaultOk c pid ms sg ix = true` | Transaction succeeded under the real `PercolatorVault.dispatch` with default CPI handler. |
| `vaultCoreSplOk c pid corePid ms sg ix = true` | Transaction succeeded under the real `PercolatorVault.dispatch` linked directly to real `Percolator.Core.dispatch` + classic SPL Token (`defaultCpiHandler`) via `coreSplCpiHandler`. |
| `runVault` / `runVaultCoreSpl` / `runCore` | Committed post-transaction `Chain` (identical to `c` on error, committed account writebacks on `.ok`). |
| `*NV` (Non-Vacuity Witness) | A **proved integration test** (`∃ c ..., ...`) showing the promise's preconditions are satisfiable on a real concrete transaction (prevents `False → anything` vacuous proofs!). |
| Why you don't need to read `Proofs/` | Just as you trust `rustc`'s borrow checker without auditing every MIR pass, Lean's small trusted kernel verifies every step of `Proofs/*.lean` under strictly standard axioms `[propext, Classical.choice, Quot.sound]` (zero `sorry`, zero `admit`, zero `native_decide`). |
| `elan` / `lake` | `rustup` / `cargo`. Reproduce locally with `lake build --wfail Percolator.Vault.Audit.VaultAll Percolator.Vault.Proofs.VaultWitnessOp29 Percolator.Vault.Abi.Vault`. |

---

## Audited Promises & Paired Non-Vacuity Witnesses (Half 1 + Half 2a)

Master theorems:
- `Percolator.Vault.Proofs.vault_complete : Percolator.Vault.Audit.VaultPromises` (Half 1)
- `Percolator.Vault.Proofs.vaultCpi2a_complete : Percolator.Vault.Audit.VaultCpi2aPromises` (Half 2a + `#248`)
- `Percolator.Vault.Proofs.vault_all_complete : Percolator.Vault.Audit.VaultAllPromises` (Combined Half 1 + Half 2a)

### Half 1: Delayed-Exit Queue & AMM Exit Control (`Ops 5, 6, 7, 8`)

| # | Opcode | Promise (`Audit/Vault.lean`) | Paired Witness (`*NV`) | Plain-English Guarantee |
|---|---|---|---|---|
| 1 | Op 5 `RequestWithdrawVault` | `RequestWithdrawBooksAndAuth` | `RequestWithdrawBooksAndAuthNV` | **Forward (idle portfolio) + Backward (any flat or open portfolio):** Owner-signed request increments `vault.totalPendingShares` by `reqShares`, accrues active `cumShareSlots`, locks `withdrawRequestSlot := c.slot`, sets `withdrawUnlockSlot := c.slot + withdrawDelaySlots`, snapshots `exitCapPayout := floor(reqShares * (capital + totalLockedMm) / totalShares)`, enforces `0 < reqShares ≤ shares ≤ totalShares`, `totalShares - reqShares ≥ DEAD_PV_SHARES`, `pendingWithdrawShares == 0`, pinned vault/receipt/portfolio links, and leaves all other accounts untouched. |
| 2 | Op 5 `RequestWithdrawVault` | `RequestWithdrawRejectsUnauthorizedOrInvalid` | `RequestWithdrawRejectsUnauthorizedOrInvalidNV` | Rejects (`vaultOk = false`, `accts' = c.accts`) whenever `owner ∉ signers`, a request is already pending (`pendingWithdrawShares ≠ 0`), `reqShares == 0`, `reqShares > shares`, `shares > totalShares`, or `totalShares - reqShares < DEAD_PV_SHARES`. Witness proves pass/fail flip on the exact same fixture. |
| 3 | Op 6 `CancelWithdrawVault` | `CancelWithdrawBooksAndAuth` | `CancelWithdrawBooksAndAuthNV` | **Forward + Backward (unconditional on portfolio state):** Owner-signed cancel ALWAYS succeeds when `receipt.pendingWithdrawShares ≤ vault.totalPendingShares`, subtracts `pendingWithdrawShares` from `vault.totalPendingShares`, zeroes all 4 queued fields, restarts `startSlot := c.slot`, accrues active `cumShareSlots`, and leaves all other accounts untouched. |
| 4 | Op 6 `CancelWithdrawVault` | `CancelWithdrawRejectsUnauthorized` | `CancelWithdrawRejectsUnauthorizedNV` | Rejects (`vaultOk = false`, `accts' = c.accts`) whenever `owner ∉ signers` or `receipt.owner ≠ owner`. Witness proves pass/fail flip on the exact same fixture. |
| 5 | Op 7 `RequestVaultAmmExit` | `RequestVaultAmmExitGuardAndIsolation` | `RequestVaultAmmExitGuardAndIsolationNV` | For **any** CPI handler `cpiH`, any passing Op 7 passed full 5-account isolation (`vault`, `matcherProg`, `vaultPfl`, `vaultAuthPda`, `ammCtx`) AND verified a genuine liquidity shortfall (`0 < totalShares`, `0 < totalPendingShares ≤ totalShares`, `freeCap + lockedMm < 2^64`, and `pendVal > freeCap ∨ (totalIm > 0 ∧ totalIm > remEq / 5)`). |
| 6 | Op 7 `RequestVaultAmmExit` | `RequestVaultAmmExitRejectsNoShortfall` | `RequestVaultAmmExitRejectsNoShortfallNV` | For **any** CPI handler `cpiH`, Op 7 aborts **before CPI** whenever `AmmExitLiquidityShortfall` fails, leaving SVM state and chain accounts unchanged. |
| 7 | Op 8 `CancelVaultAmmExit` | `CancelVaultAmmExitRequiresZeroPending` | `CancelVaultAmmExitRequiresZeroPendingNV` | For **any** CPI handler `cpiH`, any passing Op 8 (Issue #189) passed full 5-account isolation AND verified `vault.totalPendingShares == 0`. |
| 8 | Op 8 `CancelVaultAmmExit` | `CancelVaultAmmExitRejectsPendingWithdraw` | `CancelVaultAmmExitRejectsPendingWithdrawNV` | For **any** CPI handler `cpiH`, Op 8 aborts **before CPI** whenever `vault.totalPendingShares ≠ 0`, leaving SVM state and chain accounts unchanged. |

### Half 2a: Core + SPL CPI Ops (`Ops 2, 3, 9`)

| # | Opcode | Promise (`Audit/VaultCpi.lean`) | Paired Witness (`*NV`) | Plain-English Guarantee |
|---|---|---|---|---|
| 9 | Op 3 `WithdrawVault` | `WithdrawVaultSafetyAndExitGate` | `WithdrawVaultSafetyAndExitGateNV` | For **any** CPI handler `cpiH`, any passing Op 3 enforced owner signature, writable distinct `vault`/`receipt`/`owner`, pinned `vault`/`receipt`/`dex`/`percProg`/`vaultPortfolio`, valid SPL/Token-2022 program, `0 < burn ≤ shares ≤ totalShares`, `totalShares - burn ≥ DEAD_PV_SHARES`, lockup elapsed, `delay == 0 ∨ (0 < pending ∧ burn ≤ pending ∧ unlock ≤ c.slot)`, and `capital + totalLockedMm < 2^64`. |
| 10 | Op 3 `WithdrawVault` | `WithdrawVaultRejectsUnauthorizedOrUnmatured` | `WithdrawVaultRejectsUnauthorizedOrUnmaturedNV` | For **any** CPI handler `cpiH`, Op 3 rejects **before CPI** (`cpiTrace = []`) whenever `owner ∉ signers`, `burn == 0`, `burn > shares`, `totalShares - burn < DEAD_PV_SHARES`, or `delay > 0` with unrequested/insufficient/unmatured queue. |
| 11 | Op 9 `SettleMaturedWithdrawVault` | `SettleMaturedWithdrawGuard` | `SettleMaturedWithdrawGuardNV` | Permissionless (`sg = []`) crank under **any** CPI handler `cpiH` enforces writable `vault`/`receipt`/`owner` (`receipt ≠ owner`), valid SPL/Token-2022 program, pinned `vault`/`receipt`/`dex`/`percProg`, Issue #194 recipient pinning (`destTok` initialized SPL/Token-2022 account owned by `receipt.owner` and matching `dex.quoteMint`), lockup elapsed, `0 < pendingWithdrawShares`, `withdrawUnlockSlot ≤ c.slot`, `pending ≤ totalPending`, and exact `vaultPfl` size (`PflOff.size`). |
| 12 | Op 9 `SettleMaturedWithdrawVault` | `SettleMaturedWithdrawRejectsPrematureOrSpoofed` | `SettleMaturedWithdrawRejectsPrematureOrSpoofedNV` | For **any** CPI handler `cpiH`, Op 9 rejects **before CPI** (`cpiTrace = []`) whenever `pendingWithdrawShares == 0`, `c.slot < withdrawUnlockSlot` (premature), or `destTok.owner ≠ receipt.owner` (spoofed recipient). |
| 13 | Op 2 `DepositVault` | `DepositVaultSafetyAndAuth` | `DepositVaultSafetyAndAuthNV` | For **any** CPI handler `cpiH`, any passing Op 2 enforced `(ix.size = 9 ∨ 17 ≤ ix.size)`, `depositor ∈ sg`, writable `vault`/`receipt`, pinned `vault`/`dex`/`percProg`, valid SPL/Token-2022 program, `receipt` owned by `pid` with exact `PvRecOff.size`, `0 < amount`, fresh receipt signed (`magic == 0 → receipt ∈ sg`), and existing receipt pinned to `(vault, depositor)`. |
| 14 | Op 2 `DepositVault` | `DepositVaultRejectsUnsignedOrZero` | `DepositVaultRejectsUnsignedOrZeroNV` | For **any** CPI handler `cpiH`, Op 2 rejects **before CPI** (leaving state unchanged) whenever `depositor ∉ sg`, `amount == 0`, or a fresh receipt (`magic == 0`) is unsigned. |

### Issue `#248` Complete Concrete Real-CPI Witness Closure (`Audit/VaultCpi.lean`)

All 5 concrete `#248` edge-case & multi-step real-CPI witnesses are proved directly over REAL `Percolator.PercolatorVault.dispatch`, pinned concretely (zero existential CPI handler or allowlist) to REAL `Percolator.Core.dispatch` + classic SPL Token (`defaultCpiHandler`) via `coreSplCpiHandler` and REAL SHA-256/Ed25519 off-curve PDAs:

| # | `#248` Witness (`Audit/VaultCpi.lean`) | What It Proves on Real Compiled Dispatch |
|---|---|---|
| W1 | `DelayedExitOpenLegWithRefreshNV` (`#248(a)/(b)`) | **4-step open-leg delayed exit (`delay = 10 > 0`):** (1) REAL Op 5 `RequestWithdrawVault(100_000)` at slot 32 on an open long-leg vault (`totalIm = 100_000`, `capital = 1_000_000`, `totalLockedMm = 50_000`) queues `pending = 100_000`, `unlock = 42`, `exitCap = 105_000`; (2) slot advances to `42` updating only the market oracle while preserving every non-market account; (3) REAL Core Op 10 `RefreshLeg` stamps `L0.lastRefreshSlot := 42` while preserving legs `1..7` and every account outside `{dex, mkt, pfl}`; (4) REAL Op 3 `WithdrawVault(100_000)` settles the matured queued exit (`Or.inr` branch) via `coreSplCpiHandler` (real `Core.dispatch` + `defaultCpiHandler`) with `m = 1` live expo `-8` pinned Pyth V2 feed (`price = 100_000_000`, `conf = 501`), paying `pay = 105_000`, debiting vault/receipt/DEX/portfolio/dexVault, crediting `destTok`, and preserving `owner` and all non-target accounts (`WithdrawPayEffects`). |
| W2 | `MaturedQueuedExitFlatNV` (`#248(b)`) | **Matured queued exit (`delay = 10 > 0`, `Or.inr` branch) on flat vault:** Op 5 `RequestWithdrawVault(100_000)` at slot 32 -> slot advance to `42` -> REAL Op 3 `WithdrawVault(100_000)` settling `pay = 100_000` via `coreSplCpiHandler` (real `Core.dispatch` + `defaultCpiHandler`), satisfying `WithdrawPayEffects` (including `owner` and third-party account preservation). |
| W3 | `WithdrawVaultFullBurnPayPosNV` (`#248(b)`) | **Full-burn positive-payout (`burn = shares = 500_000`, `pay = 500_000`):** REAL Op 3 via `coreSplCpiHandler` (real `Core.dispatch` + `defaultCpiHandler`) closes & reaps `receipt` (`accts' receipt = none`), refunds `1_000_000` rent lamports to `owner`, debits vault/Core/dexVault, credits `destTok` by `500_000`, and preserves all third-party non-target accounts (`WithdrawPayEffects`). |
| W4 | `WithdrawVaultFullBurnPayZeroNV` (`#248(b)`) | **Full-burn zero-payout (`burn = shares = 500_000`, `pay = 0`, `post.cpiTrace = []`):** REAL Op 3 performs zero CPI calls, closes & reaps `receipt`, refunds `1_000_000` rent lamports to `owner`, debits `vault.totalShares`, and leaves all other accounts bit-for-bit untouched (`WithdrawZeroEffects`). |
| W5 | `WithdrawVaultPartialPayZeroNV` (`#248(b)`) | **Partial-burn zero-payout (`burn = 100_000 < 500_000`, `pay = 0`, `post.cpiTrace = []`):** REAL Op 3 performs zero CPI calls, debits `vault.totalShares` and `receipt.shares` cleanly, and preserves `owner` and every other account bit-for-bit (`WithdrawZeroEffects`). |

---

## Executable Real-Entrypoint ABI Suite (`Percolator/Vault/Abi/Vault.lean`)

34 `#guard` tests execute the real compiled `Percolator.PercolatorVault.entrypoint` (and real `Percolator.Core.entrypoint` for Step 3 of `#248`) on serialized Solana transactions. **Scope note:** for fast `#guard` execution, `Abi/Vault.lean` uses an ABI CPI stub (`acceptMatcherCpi`, returning `0` without mutating caller memory) for CPI-invoking opcodes (`Ops 2, 3, 7, 8, 9`), whereas the formal `#248` proofs (`DelayedExitOpenLegWithRefreshNV`, `MaturedQueuedExitFlatNV`, `WithdrawVaultFullBurnPayPosNV`) execute the full real linked `Percolator.Core.dispatch` + classic SPL Token (`defaultCpiHandler`) CPI handler (`coreSplCpiHandler`):
- **Half 1 (17 guards):** Op 5 (6), Op 6 (4), Op 7 (4), Op 8 (3).
- **Half 2a & `#248` (17 guards):**
  - 4-step `#248` open-leg delayed exit (4 guards: Op 5 request @ slot 32, REAL Core Op 10 RefreshLeg @ slot 42, REAL Op 3 matured withdraw with expo `-8` Pyth V2 feed, stale unrefreshed rejection),
  - `#248` matured flat queued exit (2 guards), full-burn `pay > 0` (1), full-burn `pay = 0` (1), partial `pay = 0` (1), Op 3 unsigned & unmatured rejections (2),
  - Op 9 `SettleMaturedWithdrawVault` (3 guards: permissionless happy path `sg = []`, premature `slot 41 < 42`, spoofed `destTok.owner` Issue #194),
  - Op 2 `DepositVault` (4 guards: happy path, unsigned, zero amount, unsigned fresh receipt).

---

## Named Trust Assumptions

1. **`ClockSysvar`:** The Solana runtime Clock sysvar faithfully supplies the current slot `c.slot` and `unixTimestamp`.
2. **`MatcherCpi` (Ops 7 & 8):** Ops 7 & 8 invoke a 1-byte PDA-signed CPI (`op 3` / `op 4`) to `vault.allowedMatcherProg`. Vault-side isolation, shortfall, and zero-pending guards are proved universally over all `cpiH : VerifyCpiHandler`; behavior inside the external matcher program itself is audited separately under `OracleAmmMatcher`.
3. **`CoreAndSplCpi` (Ops 2, 3, 9):** Backward pre-CPI isolation/rejection promises quantify over ANY `cpiH : VerifyCpiHandler`; forward `#248` settlement witnesses pin the concrete linked `Percolator.Core.dispatch` + classic SPL Token (`defaultCpiHandler`) handler (`coreSplCpiHandler`) directly in the public propositions with real SHA-256/Ed25519 off-curve PDAs.
4. **`LocalTxSetup.keys` (Distinct Transaction Accounts):** Universal promises quantified over `LocalTxSetup c ms sg ix pid` assume distinct account keys across `ms` (non-aliased account metas). Duplicate-account rejection (`requireNonDup` / runtime aliasing checks) is outside universal `LocalTxSetup` statements.

---

## What Is NOT Audited Here

1. **Remaining Half 2b CPI Opcodes (scoped cleanly for Phase 6 Half 2b):**
   - Op 0 `InitVault` (Core `InitPortfolio` CPI)
   - Op 1 `SetVaultMatcher` (Core `SetPortfolioMatcher` one-shot CPI)
   - Op 4 `VaultTakeoverLiquidate` (Core `Liquidate` + `DepositCollateral` CPI)
2. **External Callee / Token-2022 Extensions:** Token-2022 transfer hooks/fees and matcher-internal state transitions beyond the vault's pre-CPI guards (tracked under `#250` and `OracleAmmMatcher` audit).
3. **Runtime / Compiler TCB:** Lean-to-sBPF lowering, Agave runtime syscall implementation, and hardware/consensus assumptions outside the `LeanSVM` execution model.
