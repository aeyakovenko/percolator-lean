# PercolatorVault Formal Audit Guide (Half 1: Delayed-Exit Queue & AMM Exit Control)

This audit guide documents the formally verified promises for **`Percolator.PercolatorVault`** — the zero-key, permissionless Percolator liquidity vault program — stated directly over the **real compiled `Percolator.PercolatorVault.dispatch`** and **`Percolator.PercolatorVault.entrypoint`**.

- **Audit Statements (READ THIS):** [`Percolator/Vault/Audit/Vault.lean`](Audit/Vault.lean)
- **Executable ABI Tests (real entrypoint `#guard`s):** [`Percolator/Vault/Abi/Vault.lean`](Abi/Vault.lean)
- **Kernel-Checked Proofs (machine-verified, no human read needed):** [`Percolator/Vault/Proofs/Vault.lean`](Proofs/Vault.lean)

---

## Reading Lean as a Rust Engineer (2-Minute Primer)

You do **not** need to know Lean to audit what this program guarantees. Only [`Audit/Vault.lean`](Audit/Vault.lean) (statements) and [`PercolatorVault.lean`](../PercolatorVault.lean) (the on-chain program) need human review:

| Lean syntax | Rust mental model |
|---|---|
| `Prop` / `def MyPromise : Prop := ...` | A formal specification / invariant claim (a type whose inhabitants are proofs). |
| `theorem my_proof : MyPromise := ...` | A compile-time guarantee checked by Lean's kernel that `MyPromise` holds for **all** inputs. |
| `∀ x, P x` | "For every possible input `x` (all `Chain`s, `Pubkey`s, `UInt64`s, accounts)..." — like exhaustive fuzzing over the entire 2⁶⁴ space. |
| `∃ x, P x` | "There exists a concrete input `x` such that `P x` holds." |
| `A → B` | "If precondition `A` holds, then postcondition `B` holds." |
| `A ∧ B` / `A ∨ B` / `¬A` | Logical `&&` / `\|\|` / `!`. |
| `dispatch input s = .ok () post` | `Result::Ok(post)` — the on-chain instruction succeeded and produced SVM state `post`. |
| `dispatch input s = .err e s` | `Result::Err(e)` — the instruction aborted with error code `e` and left state unchanged. |
| `vaultOk c pid ms sg ix = true` | Transaction succeeded under the real `PercolatorVault.dispatch` with default CPI handler. |
| `runVault c pid ms sg ix` | Committed post-transaction `Chain` (identical to `c` on error, committed account writebacks on `.ok`). |
| `*NV` (Non-Vacuity Witness) | A **proved integration test** (`∃ c ..., ...`) showing the promise's preconditions are actually satisfiable on a real concrete transaction (prevents `False → anything` vacuous proofs!). |
| Why you don't need to read `Proofs/` | Just as you trust `rustc`'s borrow checker without auditing every MIR pass, Lean's small trusted kernel verifies every step of `Proofs/Vault.lean` under strictly standard axioms `[propext, Classical.choice, Quot.sound]` (zero `sorry`, zero `admit`, zero `native_decide`). |
| `elan` / `lake` | `rustup` / `cargo`. Reproduce locally with `lake build --wfail Percolator.Vault.Audit.Vault Percolator.Vault.Proofs.Vault Percolator.Vault.Abi.Vault`. |

---

## Audited Promises & Paired Non-Vacuity Witnesses (Half 1)

Master theorem: `Percolator.Vault.Proofs.vault_complete : Percolator.Vault.Audit.VaultPromises`

| # | Opcode | Promise (`Audit/Vault.lean`) | Paired Witness (`*NV`) | Plain-English Guarantee |
|---|---|---|---|---|
| 1 | Op 5 `RequestWithdrawVault` | `RequestWithdrawBooksAndAuth` | `RequestWithdrawBooksAndAuthNV` | **Forward (idle portfolio) + Backward (any flat or open portfolio):** Owner-signed request increments `vault.totalPendingShares` by `reqShares`, accrues active `cumShareSlots`, locks `withdrawRequestSlot := c.slot`, sets `withdrawUnlockSlot := c.slot + withdrawDelaySlots`, snapshots `exitCapPayout := floor(reqShares * (capital + totalLockedMm) / totalShares)`, enforces `0 < reqShares ≤ shares ≤ totalShares`, `totalShares - reqShares ≥ DEAD_PV_SHARES`, `pendingWithdrawShares == 0`, pinned vault/receipt/portfolio links, and leaves all other accounts untouched. |
| 2 | Op 5 `RequestWithdrawVault` | `RequestWithdrawRejectsUnauthorizedOrInvalid` | `RequestWithdrawRejectsUnauthorizedOrInvalidNV` | Rejects (`vaultOk = false`, `accts' = c.accts`) whenever `owner ∉ signers`, a request is already pending (`pendingWithdrawShares ≠ 0`), `reqShares == 0`, `reqShares > shares`, `shares > totalShares`, or `totalShares - reqShares < DEAD_PV_SHARES`. Witness proves pass/fail flip on the exact same fixture. |
| 3 | Op 6 `CancelWithdrawVault` | `CancelWithdrawBooksAndAuth` | `CancelWithdrawBooksAndAuthNV` | **Forward + Backward (unconditional on portfolio state):** Owner-signed cancel ALWAYS succeeds when `receipt.pendingWithdrawShares ≤ vault.totalPendingShares`, subtracts `pendingWithdrawShares` from `vault.totalPendingShares`, zeroes all 4 queued fields, restarts `startSlot := c.slot`, accrues active `cumShareSlots`, and leaves all other accounts untouched. |
| 4 | Op 6 `CancelWithdrawVault` | `CancelWithdrawRejectsUnauthorized` | `CancelWithdrawRejectsUnauthorizedNV` | Rejects (`vaultOk = false`, `accts' = c.accts`) whenever `owner ∉ signers` or `receipt.owner ≠ owner`. Witness proves pass/fail flip on the exact same fixture. |
| 5 | Op 7 `RequestVaultAmmExit` | `RequestVaultAmmExitGuardAndIsolation` | `RequestVaultAmmExitGuardAndIsolationNV` | For **any** CPI handler `cpiH`, any passing Op 7 passed full 5-account isolation (`vault` owned by `pid`/`304 B`/`MAGIC_PVAULT`, `matcherProg == vault.allowedMatcherProg`, `vaultPfl == vault.vaultPortfolio`, `vaultPfl` owned by `vault.percProg`/`976 B`/`MAGIC_PORTFOLIO`, `vaultPfl.owner == vaultAuthPda`, `ammCtx.owner == matcherProg`, `ammCtx` writable) AND verified a genuine liquidity shortfall (`0 < totalShares`, `0 < totalPendingShares ≤ totalShares`, `freeCap + lockedMm < 2^64`, and `pendVal > freeCap ∨ (totalIm > 0 ∧ totalIm > remEq / 5)`). |
| 6 | Op 7 `RequestVaultAmmExit` | `RequestVaultAmmExitRejectsNoShortfall` | `RequestVaultAmmExitRejectsNoShortfallNV` | For **any** CPI handler `cpiH`, Op 7 aborts **before CPI** whenever `AmmExitLiquidityShortfall` fails (e.g., `totalPendingShares == 0` or free liquidity covers pending withdrawals within the 20% IM band), leaving SVM state and chain accounts unchanged. Witness proves pass/fail flip under the same matcher `cpiH`. |
| 7 | Op 8 `CancelVaultAmmExit` | `CancelVaultAmmExitRequiresZeroPending` | `CancelVaultAmmExitRequiresZeroPendingNV` | For **any** CPI handler `cpiH`, any passing Op 8 (Issue #189) passed full 5-account isolation AND verified `vault.totalPendingShares == 0`. |
| 8 | Op 8 `CancelVaultAmmExit` | `CancelVaultAmmExitRejectsPendingWithdraw` | `CancelVaultAmmExitRejectsPendingWithdrawNV` | For **any** CPI handler `cpiH`, Op 8 aborts **before CPI** whenever `vault.totalPendingShares ≠ 0` (preventing same-tx cancel starvation while withdrawals are queued), leaving SVM state and chain accounts unchanged. Witness proves pass/fail flip under the same matcher `cpiH`. |

---

## Executable Real-Entrypoint ABI Suite (`Percolator/Vault/Abi/Vault.lean`)

17 `#guard` tests execute the real compiled `Percolator.PercolatorVault.entrypoint` on serialized Solana transactions (including real off-curve SHA-256 PDA derivation for `["pvlt", vault, [255]]` in Ops 7 & 8):
- **Op 5 (6 guards):** happy queued request + exact post-state bytes, unsigned (`Err.missingRequiredSignature`), duplicate pending (`VErr.withdrawAlreadyPending`), zero shares / exceeding receipt / breaching `DEAD_PV_SHARES` (`PErr.insufficientFunds`).
- **Op 6 (4 guards):** happy cancel + exact post-state bytes, unsigned (`Err.missingRequiredSignature`), wrong owner (`PErr.ownerMismatch`), vault pending underflow (`Err.arithmeticOverflow`).
- **Op 7 (4 guards):** shortfall with accepting matcher CPI (`rc == 0`), zero pending (`VErr.withdrawNotRequested`), sufficient liquidity (`VErr.insufficientLiquidity`), spoofed matcher program (`VErr.matcherNotAllowed`).
- **Op 8 (3 guards):** zero pending with accepting matcher CPI (`rc == 0`), nonzero pending (`VErr.withdrawAlreadyPending`), spoofed matcher program (`VErr.matcherNotAllowed`).

---

## Named Trust Assumptions

1. **`ClockSysvar`:** The Solana runtime Clock sysvar faithfully supplies the current slot `c.slot`.
2. **`MatcherCpi` (Ops 7 & 8):** Ops 7 & 8 invoke a 1-byte PDA-signed CPI (`op 3` / `op 4`) to `vault.allowedMatcherProg`. Vault-side isolation, shortfall, and zero-pending guards are proved universally over all `cpiH : VerifyCpiHandler`; behavior inside the external matcher program itself is audited separately under `OracleAmmMatcher`.

---

## What Is NOT Audited Here

1. **Half 2 CPI Opcodes (tracked for Phase 6 Half 2 / `#248` & `#203`):**
   - Op 0 `InitVault` (Core `InitPortfolio` CPI)
   - Op 1 `SetVaultMatcher` (Core `SetPortfolioMatcher` one-shot CPI)
   - Op 2 `DepositVault` (SPL + Core `DepositCollateral` CPI)
   - Op 3 `WithdrawVault` (Core `WithdrawCollateral` + SPL CPI, full-burn/pay=0/matured/open-leg witnesses)
   - Op 4 `VaultTakeoverLiquidate` (Core `Liquidate` + `DepositCollateral` CPI)
   - Op 9 `SettleMaturedWithdrawVault` (permissionless matured settlement CPI)
2. **External Callee / Token-2022 Extensions:** Token-2022 transfer hooks/fees and matcher-internal state transitions beyond the vault's pre-CPI guards (tracked under `#250` and `OracleAmmMatcher` audit).
3. **Runtime / Compiler TCB:** Lean-to-sBPF lowering, Agave runtime syscall implementation, and hardware/consensus assumptions outside the `LeanSVM` execution model.
