# Percolator Insurance Module (`Percolator.InsuranceModule`) — Audit Guide

This directory contains the standalone, human-auditable formal specification, real-entrypoint ABI checks, and kernel-checked Lean 4 proofs for **`Percolator.InsuranceModule`** (the companion insurance / buffer LP pool program for Percolator).

**Scope (Complete — Half 1 + Half 2):** All 6 live handlers (`Op 0 InitPool`, `Op 1 Deposit`, `Op 2 Withdraw`, `Op 3 CloseReceipt`, `Op 4 RequestWithdraw`, `Op 5 CancelWithdraw`) plus unknown-opcode rejection (`op ≥ 6`) are fully specified, paired 1-to-1 with concrete outer-`∃` non-vacuity witnesses (`*NV`), ABI-checked against the real compiled entrypoint, and kernel-proved directly over real `Percolator.InsuranceModule.dispatch`.

- **Certified ELF:** `build/insurance_module.so` (`28,672` B, `3,542` sBPF instructions, zero-allocation, SHA-256 `c4d66534a0303abb6754e9301a6c1e9afc644b56afa72249c32220b971fa1329`)
- **LiteSVM Integration Suite:** `100/100` tests passing (`cargo test --manifest-path svm-runner/Cargo.toml --release`)
- **Zero Cross-Program Core Leak:** `Percolator/Insurance/Audit/` imports **neither** `Percolator.Core.Dispatch` nor any `Verify/` / `Proofs/` / `CPI` / `QueryByte` module. Cross-program `Core.dispatch` composition witnesses live strictly under `Percolator/Insurance/Proofs/` (`InsuranceCpiNVWdr.lean`, `InsuranceCpiNVCore.lean`).

---

## Reading Lean as a Rust Engineer

If you read Rust (`solana-program` / Anchor / Pinocchio) and have never read Lean 4, you only need six correspondences to audit `Percolator/Insurance/Audit/`:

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
   Just as a Rust engineer audits function signatures and traits without reading `rustc`'s borrow-checker source code, you only audit:
   - [`Audit/Insurance.lean`](./Audit/Insurance.lean) and [`Audit/InsuranceCpi.lean`](./Audit/InsuranceCpi.lean) — the human-readable promises and concrete non-vacuity witness types (zero `Core.Dispatch` / `Verify/` / `Proofs/` / `CPI` / `QueryByte` imports, zero shadow handlers — every promise calls the real compiled `Percolator.InsuranceModule.dispatch`).
   - [`Abi/Insurance.lean`](./Abi/Insurance.lean) and [`Abi/InsuranceCpi.lean`](./Abi/InsuranceCpi.lean) — executable `#guard` tests running the real `Percolator.InsuranceModule.entrypoint`.
   - Lean's small trusted kernel mechanically checks that `Proofs/Insurance.lean` proves `insurance_complete : InsurancePromises` and `Proofs/InsuranceCpiNVDep.lean` proves `insurance_cpi_complete : InsuranceCpiPromises` using strictly the three standard axioms `[propext, Classical.choice, Quot.sound]` (zero `sorry`, zero `admit`, zero `native_decide`, zero `bv_decide`).

2. **Every universal promise (`∀`) has a paired 1-to-1 non-vacuity witness (`*NV` with outer `∃`).**
   Every promise in `Audit/Insurance.lean` (8 universal + 8 `*NV`) and `Audit/InsuranceCpi.lean` (5 universal + 5 `*NV`) is paired with an outer-existential `*NV` theorem — a **kernel-proved concrete integration test** exhibiting real accounts, signers, off-curve PDA derivation, and instruction bytes that genuinely pass (and for negative promises, genuinely fail when tampered with while passing untampered).

### Toolchain Equivalence (`elan` / `lake` ≈ `rustup` / `cargo`)

To independently verify the entire Insurance audit bundle locally:

```bash
lake build --wfail \
  Percolator.Insurance.Audit.Insurance \
  Percolator.Insurance.Abi.Insurance \
  Percolator.Insurance.Proofs.Insurance \
  Percolator.Insurance.Audit.InsuranceCpi \
  Percolator.Insurance.Abi.InsuranceCpi \
  Percolator.Insurance.Proofs.InsuranceDepositCommit \
  Percolator.Insurance.Proofs.InsuranceDeposit \
  Percolator.Insurance.Proofs.InsuranceWithdraw \
  Percolator.Insurance.Proofs.InsuranceCpiNVWdr \
  Percolator.Insurance.Proofs.InsuranceCpiNVCore \
  Percolator.Insurance.Proofs.InsuranceCpiNVDepBase \
  Percolator.Insurance.Proofs.InsuranceCpiNVDep
```

A zero exit code confirms that:
1. All 26 conjuncts (`16` in `InsurancePromises` + `10` in `InsuranceCpiPromises`) are kernel-checked with zero warnings (`--wfail`),
2. `LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Insurance.Proofs."` reports 0 unconstrained existentials and strictly `[propext, Classical.choice, Quot.sound]`, and
3. All real-entrypoint `#guard`s in `Abi/Insurance.lean` and `Abi/InsuranceCpi.lean` pass.

---

## Audited Surface (`Percolator/Insurance/`)

| File | Role | Human-Audited? |
| --- | --- | --- |
| [`Audit/Insurance.lean`](./Audit/Insurance.lean) | Half-1 promises (`InsurancePromises`: Ops 0, 3, 4, 5), typed views (`InsPoolView`, `InsReceiptView`), canonical builders, and 8 `*NV` witness types directly over real `Percolator.InsuranceModule.dispatch`. Zero `Core.Dispatch` / `Verify/` / `Proofs/` / `CPI` / `QueryByte` imports. | **YES** |
| [`Audit/InsuranceCpi.lean`](./Audit/InsuranceCpi.lean) | Half-2 promises (`InsuranceCpiPromises`: Op 1 Deposit `#252`, Op 2 Withdraw `F > 0`, unknown `op ≥ 6`), abstract Core payout/deposit CPI contract (`depositCoreCheckCpi`, `runInsLinked`), and 5 `*NV` witness types directly over real `Percolator.InsuranceModule.dispatch`. Zero `Core.Dispatch` / `Verify/` / `Proofs/` / `CPI` / `QueryByte` imports. | **YES** |
| [`Abi/Insurance.lean`](./Abi/Insurance.lean) | 19 concrete `#guard`s executing real `Percolator.InsuranceModule.entrypoint` (Ops 0, 3, 4, 5 + `#252` `F > 0` deposit-dilution regression `#guard`s). | **YES** |
| [`Abi/InsuranceCpi.lean`](./Abi/InsuranceCpi.lean) | 10 concrete `#guard`s executing real `Percolator.InsuranceModule.entrypoint` on off-curve bump-253 PDAs (`Op 1 Deposit`, `Op 2 Withdraw`, `#252` `F > 0` reject both with `maxFrontBps = 0` and `maxFrontBps = 5000`, unknown `op ≥ 6`). | **YES** |
| [`Proofs/Insurance.lean`](./Proofs/Insurance.lean) | Kernel-checked Half-1 proof `insurance_complete : InsurancePromises`. | **No** (checked by Lean kernel) |
| [`Proofs/InsuranceDepositCommit.lean`](./Proofs/InsuranceDepositCommit.lean) | Kernel-checked post-receipt memory-frame, CPI slot-preservation, and commit-slot lemmas for `Op 1 Deposit`. | **No** (checked by Lean kernel) |
| [`Proofs/InsuranceDeposit.lean`](./Proofs/InsuranceDeposit.lean) | Kernel-checked universal proofs for `Op 1 Deposit` (`#252`) and unknown `op ≥ 6`. | **No** (checked by Lean kernel) |
| [`Proofs/InsuranceWithdraw.lean`](./Proofs/InsuranceWithdraw.lean) | Kernel-checked universal proofs for `Op 2 Withdraw` (liquid cash-only redemption & bounds). | **No** (checked by Lean kernel) |
| [`Proofs/InsuranceCpiNVWdr.lean`](./Proofs/InsuranceCpiNVWdr.lean) | Kernel-checked concrete `*NV` witnesses for `Op 2 Withdraw` (real 2-level linked `InsuranceModule.dispatch -> Core.dispatch Op 9 -> SPL Token v1` while `mkt.insFronted = 2,000 > 0`) + unknown-op witness. | **No** (checked by Lean kernel) |
| [`Proofs/InsuranceCpiNVDepBase.lean`](./Proofs/InsuranceCpiNVDepBase.lean) | Shared `Op 1 Deposit` fixture accounts, `getClockSlot` frame lemma, and 7-account CPI staging lemma for `InsuranceCpiNVDep.lean`. | **No** (checked by Lean kernel) |
| [`Proofs/InsuranceCpiNVDep.lean`](./Proofs/InsuranceCpiNVDep.lean) | Kernel-checked concrete `*NV` witnesses for `Op 1 Deposit` (including `#252` `F = 2,000 > 0` REJECT ↔ `F = 0` PASS) + master Half-2 bundle `insurance_cpi_complete : InsuranceCpiPromises`. | **No** (checked by Lean kernel) |
| [`Proofs/InsuranceCpiNVCore.lean`](./Proofs/InsuranceCpiNVCore.lean) | Cross-program composition proof (NOT imported by `Audit/`) verifying real `Core.dispatch` Op 8 (`DepositInsurance`) + SPL Token v1 transfer on the exact `Op 1 Deposit` fixture. | **No** (checked by Lean kernel) |

---

## User Stories from Genesis

1. **Genesis Pool Creation (`Op 0 InitPool`):**
   An operator creates a PDA-owned `InsPool` (`poolKind = 0` insurance or `poolKind = 1` buffer) bound immutably to a Core `Dex`, `Market` (`marketId`), `quoteMint`, `cooldown`, and `withdrawDelay`. Duplicate or under-funded pools and non-matching market authorities are rejected (`InitPoolCreatesBoundPool`, `InitPoolRejectsBadSetup`).
2. **LP Deposit with Zero Fronted-Debt Dilution (`Op 1 Deposit`, Issue `#252`):**
   An LP deposits `amount > 0` quote tokens into an active market's pool. The handler verifies pool/receipt/market ownership and bindings, blocks insurance-pool (`kind = 0`) deposits whenever `mkt.insFronted > 0` (preventing both instant dilution on fronted-insurance write-off and front-running of repayments), mints `minted = floor(amount * totalShares / nav)` on subsequent deposits (or `amount - 1_000` on first deposit, permanently locking `DEAD_INS_SHARES = 1_000` dead shares against ERC-4626 donation inflation), commits `pool.totalShares = newTotSh` and `receipt.shares = oldRecSh + minted`, and forwards the exact `[8, amount:u64]` deposit CPI to Core (`DepositZeroDilutionAndBooks`, `DepositRejectsFrontedOrBadAuth`). Full Core Op 8 + SPL Token v1 settlement on the exact same fixture is proved in `Proofs/InsuranceCpiNVCore.lean` (`depCore_settled`, kept outside `Audit/` per `#247` so `Core.dispatch` does not inflate Insurance's audit surface).
3. **Queued / Delayed Exit (`Op 4 RequestWithdraw` & `Op 5 CancelWithdraw`):**
   On delayed pools (`delay > 0`), an LP locks `pending` shares and snapshots `exitCap = floor(reqShares * nav / totalShares)` (automatically `0` on closed/reincarnated markets). Canceling clears the queue and resets `startSlot := c.slot`, preventing cooldown-bypass gaming (`RequestWithdrawLocksQueueAndExitCap`, `CancelWithdrawClearsQueueAndResetsClock`).
4. **LP Withdrawal — Live Even While `insFronted > 0` (`Op 2 Withdraw`):**
   An LP burns `shares` (subject to cooldown / unlock slot / `exitCap`) and receives `payout` strictly from **liquid** pool cash `I` (`mkt.insurance` for `kind = 0`, `mkt.buffer` for `kind = 1` — never over-drawing `mkt.insFronted`). Withdrawals remain 100% live even when `mkt.insFronted > 0` (`WithdrawCashOnlyAndBounds`, `WithdrawRejectsInvalidCall`). Universal withdrawal promises quantify over `insCpiOk` (`linkedCalleeProgs := []`), while the positive/negative withdrawal `*NV` witnesses execute the identical `InsuranceModule.dispatch` under `insLinkedOk` (`linkedCalleeProgs := [pubkeyToBytes corePid]`) so real 2-level `InsuranceModule -> Core Op 9 -> SPL v1` token settlement is mechanically verified.
5. **Receipt Closure & Rent Reclamation (`Op 3 CloseReceipt`):**
   Once `receipt.shares = 0`, the LP reaps the receipt account and recovers 100% of its rent lamports; non-empty or unauthorized closures fail (`CloseReceiptReapsEmptyAndRefundsRent`, `CloseReceiptRejectsNonEmptyOrUnsigned`).
6. **Closed Dispatch Surface (`op ≥ 6`):**
   Any unknown instruction opcode is rejected with zero state mutation (`DispatchRejectsUnknownOpcode`).

---

## Issue `#252` Resolution (`insFronted` LP Deposit Dilution)

- **Root Cause:** Previously, `handleDeposit` priced `kind = 0` insurance LP shares at `I + F` (`mkt.insurance + mkt.insFronted`) while `handleWithdraw` / `cashOut` redeemed strictly against liquid cash `I`. An LP depositing while `F > 0` received fewer shares and suffered immediate dilution if `F` was written off; conversely, pricing deposits at `I` while `F > 0` would let incoming LPs front-run pending `insFronted` repayments at existing LPs' expense.
- **Proof-Driven Fix (Option b — implemented in `Percolator/InsuranceModule.lean`):**
  `depositNav` rejects `kind == 0` deposits whenever `mkt.insFronted > 0` (`PErr.nonzeroState = 119`).
  - Protects **incoming LPs** from instant dilution on fronted-insurance write-offs.
  - Protects **existing LPs** from front-running of fronted-insurance repayments.
  - Keeps **`Op 2 Withdraw` 100% live** while `mkt.insFronted > 0` (existing LPs can always exit against liquid `I`).
- **Proved Properties:**
  - `DepositZeroDilutionAndBooks`: Every succeeding `kind = 0` deposit implies `mkt.insFronted = 0`, commits `pool'.totalShares = newTotSh` and `rec'.shares = oldRecSh + minted`, and on subsequent deposits (`totalShares > 0`) satisfies `cashOut ≤ amount` and (whenever `I ≤ newTotSh`) `amount ≤ cashOut + 1` (zero dilution beyond 1-atom floor rounding; the very first deposit on an empty pool locks `DEAD_INS_SHARES = 1_000` dead shares against ERC-4626 donation inflation).
  - `DepositRejectsFrontedOrBadAuth`: Every `kind = 0` deposit with `mkt.insFronted ≠ 0` (or missing signer / `amount = 0`) is rejected with zero chain state mutation.
  - `DepositRejectsFrontedOrBadAuthNV`: Concrete kernel-checked witness exhibiting `mkt.insFronted = 2,000 > 0` REJECT vs identical state with `mkt.insFronted = 0` PASS on real `Percolator.InsuranceModule.dispatch`.
  - `WithdrawCashOnlyAndBoundsNV`: Concrete kernel-checked 2-level linked-CPI witness (`InsuranceModule.dispatch -> Core.dispatch Op 9 -> SPL Token v1`) proving `Op 2 Withdraw` succeeds and settles real tokens while `mkt.insFronted = 2,000 > 0`.

---

## Proved Promises Summary (All 6 Live Opcodes + Unknown Opcodes)

### Half 1 (`InsurancePromises` — 8 Universal + 8 `*NV`, Ops 0, 3, 4, 5)

| Opcode | Positive / Safety Promise | Negative / Rejection Promise | Paired NV Witnesses |
| --- | --- | --- | --- |
| **Op 0 (`InitPool`)** | `InitPoolCreatesBoundPool` | `InitPoolRejectsBadSetup` | `InitPoolCreatesBoundPoolNV`, `InitPoolRejectsBadSetupNV` |
| **Op 3 (`CloseReceipt`)** | `CloseReceiptReapsEmptyAndRefundsRent` | `CloseReceiptRejectsNonEmptyOrUnsigned` | `CloseReceiptReapsEmptyAndRefundsRentNV`, `CloseReceiptRejectsNonEmptyOrUnsignedNV` |
| **Op 4 (`RequestWithdraw`)** | `RequestWithdrawLocksQueueAndExitCap` | `RequestWithdrawRejectsInvalidQueue` | `RequestWithdrawLocksQueueAndExitCapNV`, `RequestWithdrawRejectsInvalidQueueNV` |
| **Op 5 (`CancelWithdraw`)** | `CancelWithdrawClearsQueueAndResetsClock` | `CancelWithdrawRejectsUnauthorized` | `CancelWithdrawClearsQueueAndResetsClockNV`, `CancelWithdrawRejectsUnauthorizedNV` |

### Half 2 (`InsuranceCpiPromises` — 5 Universal + 5 `*NV`, Ops 1, 2, ≥ 6)

| Opcode | Positive / Safety Promise | Negative / Rejection Promise | Paired NV Witnesses |
| --- | --- | --- | --- |
| **Op 1 (`Deposit`)** | `DepositZeroDilutionAndBooks` (`#252` zero-dilution + exact share books) | `DepositRejectsFrontedOrBadAuth` (`F > 0` / unsigned / zero-amount) | `DepositZeroDilutionAndBooksNV`, `DepositRejectsFrontedOrBadAuthNV` (`F = 2,000` vs `F = 0`) |
| **Op 2 (`Withdraw`)** | `WithdrawCashOnlyAndBounds` (liquid cash-only redemption, live under `F > 0`) | `WithdrawRejectsInvalidCall` (unsigned / wrong owner / zero / over-balance) | `WithdrawCashOnlyAndBoundsNV` (real 2-level Core+SPL CPI under `F = 2,000`), `WithdrawRejectsInvalidCallNV` |
| **Op ≥ 6 (Unknown)** | — | `DispatchRejectsUnknownOpcode` | `DispatchRejectsUnknownOpcodeNV` |

---

## External Risks & Trust Boundaries

Auditors and integrators must account for **three external risks** outside single-program arithmetic safety, plus the runtime/compiler trust boundary:

1. **Price Risk (Oracle / Mark-Price Volatility):**
   Severe market price jumps can create liquidation shortfalls that draw down liquid `mkt.insurance` (`I`) or increase `mkt.insFronted` (`F`). While `InsuranceModule` guarantees exact pro-rata accounting over liquid `I` and blocks `F > 0` deposits (`#252`), it does not guarantee principal preservation against adverse mark-price moves.
2. **Keeper Risk (Crank & Settlement Liveness):**
   Clearing `mkt.insFronted > 0` back to `0` (so `Op 1 Deposit` reopens on `kind = 0` pools) and settling market bad debt rely on permissionless keeper/crank transactions (`RefreshLeg` / Core settlement). Delayed withdrawals also depend on Solana slot progression past `unlockSlot`.
3. **Counterparty Risk (Core Market Solvency & Token Program Scope):**
   Insurance LPs act as backstop counterparties to Core market traders; uncollateralized trader bad debt reduces `I` (potentially to `0`, wiping out pool NAV). Additionally, **Issue `#250` (Token-2022 Extensions):** the formal SPL Token CPI proofs cover **classic SPL Token v1** (zero transfer fee, no transfer hook / permanent delegate); Token-2022 mints with non-zero transfer fees or hooks are outside the verified token transfer model.

### Runtime & Compiler Trust Boundary

- Proofs hold over `LeanSVM`'s formal sBPF/Agave model (`serializeTx`, `commitTx`, `defaultCpiHandler` for SystemProgram & classic SPL Token v1, `Sysvar::Clock` via `c.slot`, and kernel SHA-256 / Ed25519 off-curve PDA derivation).
- sBPF ELF code generation (certified by `lean-svm --certify` on `build/insurance_module.so`), Solana validator consensus, RPC/gossip transport, and off-chain transaction construction lie outside the Lean kernel proof boundary.
