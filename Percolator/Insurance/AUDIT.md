# Percolator Insurance Module (`Percolator.InsuranceModule`) — Audit Guide

This directory contains the standalone, human-auditable formal specification, real-entrypoint ABI checks, and kernel-checked Lean 4 proofs for **`Percolator.InsuranceModule`** (the companion insurance / buffer LP pool program for Percolator).

**Scope:** All 6 live handlers (`Op 0 InitPool`, `Op 1 Deposit`, `Op 2 Withdraw`, `Op 3 CloseReceipt`, `Op 4 RequestWithdraw`, `Op 5 CancelWithdraw`), unknown-opcode rejection (`op ≥ 6` / empty ix), paying LP exit liveness (`WithdrawLive` + 2-tx `DelayedExitLive`), global share-sum ledger (`ShareLedgerGenesis`), and cross-op owner-only receipt framing (`OwnerOnlyReceiptFrame`) are specified directly over real compiled `Percolator.InsuranceModule.dispatch` and paired 1-to-1 with concrete outer-`∃` non-vacuity witnesses (`*NV`).

- **Certified ELF:** `build/insurance_module.so` (`28,672` B, `3,542` sBPF instructions, zero-allocation, SHA-256 `c4d66534a0303abb6754e9301a6c1e9afc644b56afa72249c32220b971fa1329`)
- **LiteSVM Integration Suite:** `100/100` tests passing (`cargo test --manifest-path svm-runner/Cargo.toml --release`)
- **Zero Cross-Program Core Leak:** `Percolator/Insurance/Audit/` imports **zero** `Percolator.Core.*` modules (and zero `Verify/` / `Proofs/` / `CPI` / `QueryByte` modules). Cross-program `Core.dispatch` settlement witnesses live strictly under `Percolator/Insurance/Proofs/` (`InsuranceCpiNVCore.lean` for Op 8 deposit, `InsuranceCpiNVWdr.lean` for 2-level linked Op 9 withdraw).

---

## Audit Surface vs. Implementation LOC

`Audit < Impl` holds strictly (code LOC excludes blank lines and comments):

| Layer | File(s) | Code LOC | Raw LOC | Imports `Percolator.Core`? | Human-Audited? |
| --- | --- | ---: | ---: | :---: | :---: |
| **Implementation** | [`../InsuranceModule.lean`](../InsuranceModule.lean) | **825** | 1,055 | No | Reference impl |
| **Audit Spec (Half 1)** | [`Audit/Insurance.lean`](./Audit/Insurance.lean) | **351** | 477 | **No** | **YES** |
| **Audit Spec (Half 2)** | [`Audit/InsuranceCpi.lean`](./Audit/InsuranceCpi.lean) | **455** | 670 | **No** | **YES** |
| **Total Audit Spec** | `Percolator/Insurance/Audit/*.lean` | **806** | 1,147 | **No (`0` imports)** | **YES (`806 < 825`)** |
| **ABI `#guard`s** | [`Abi/Insurance.lean`](./Abi/Insurance.lean), [`Abi/InsuranceCpi.lean`](./Abi/InsuranceCpi.lean) | — | 597 | No | **YES** (29 `#guard`s) |
| **Proofs** | `Percolator/Insurance/Proofs/*.lean` | — | — | Only `InsuranceCpiNVCore` / `InsuranceCpiNVWdr` | **No** (Lean kernel) |

---

## By-Hand Handler Checklist

Every handler in `Percolator.InsuranceModule.dispatch` (all 6 live opcodes + unknown-opcode fallback + cross-op global invariants) is accounted for below:

| Handler / Property | Safety / Liveness Promise (`∀`) | Negative / Rejection Promise (`∀`) | Paired `*NV` Witness (`∃`) | Exact Premise Alignment |
| --- | --- | --- | --- | --- |
| **Op 0 (`InitPool`)** | `InitPoolCreatesBoundPool` (PDA binding, `totalShares = 0`, frame outside `pool`/`payer`) | `InitPoolRejectsBadSetup` (missing payer sig, pool sig, non-zero owner/size, low rent, cooldown overflow) | `InitPoolCreatesBoundPoolNV`, `InitPoolRejectsBadSetupNV` | `insOk` / `runIns` |
| **Op 1 (`Deposit`)** | `DepositZeroDilutionAndBooks` (`#252` `kind = 0 → insFronted = 0`, exact `pool'.totalShares` & `rec'.shares`, dead-share / no-dilution bounds) | `DepositRejectsFrontedOrBadAuth` (`kind = 0 ∧ insFronted ≠ 0`, missing owner sig, `amount = 0`) | `DepositZeroDilutionAndBooksNV`, `DepositRejectsFrontedOrBadAuthNV` (`F = 2,000` REJECT vs `F = 0` PASS) | `insCpiOk` + `depositCoreCheckCpi` |
| **Op 2 (`Withdraw`) — Safety & Books** | `WithdrawCashOnlyAndBounds` (cash-only `payout ≤ I`, staying-LP ratio monotonicity, **unconditional** `withdrawnPool`/`withdrawnReceipt` on BOTH `payout = 0` and `payout > 0` for any `cpi`, works while `insFronted > 0`) | `WithdrawRejectsInvalidCall` (unsigned, wrong owner, `burn = 0`, `burn > shares`, `shares > totalShares`, active cooldown, missing/immature queue) | `WithdrawCashOnlyAndBoundsNV`, `WithdrawRejectsInvalidCallNV` | `insCpiOk` + `withdrawCoreCheckCpi` (matches `∀` premise directly) |
| **Op 2 (`Withdraw`) — Paying Exit Liveness (`WdLive`)** | `WithdrawLive` (instant `delay = 0` & matured delayed `delay > 0`, `kind = 0/1`, paying `payout > 0` & `payout = 0`, even while `insFronted > 0`, under named `CoreAccepts` premise) | *(covered by `WithdrawRejectsInvalidCall`)* | `WithdrawLiveNV` (`delay = 0`, `insFronted > 0`, `burn > 0`, `payout > 0`, `CoreAccepts`) | `insCpiOk` + `CoreAccepts` (inhabited by `withdrawCoreCheckCpi`) |
| **Op 4 → Tick → Op 2 (`Exit`)** | `DelayedExitLive` (2-tx queued exit: `Op 4 RequestWithdraw` → slot tick `slot2 ≥ slot + delay` → paying `Op 2 Withdraw` under `CoreAccepts`) | *(covered by `RequestWithdrawRejectsInvalidQueue` + `WithdrawRejectsInvalidCall`)* | `DelayedExitLiveNV` (`delay > 0`, `pending = 0`, `slot2 ≥ slot + delay`, `payout > 0`, `CoreAccepts`) | `insOk` → `insCpiOk` + `CoreAccepts` |
| **Op 3 (`CloseReceipt`)** | `CloseReceiptReapsEmptyAndRefundsRent` (`shares = 0`, reaps receipt, refunds 100% rent to owner, preserves all other accounts) | `CloseReceiptRejectsNonEmptyOrUnsigned` (`shares ≠ 0` or missing owner sig) | `CloseReceiptReapsEmptyAndRefundsRentNV`, `CloseReceiptRejectsNonEmptyOrUnsignedNV` | `insOk` / `runIns` |
| **Op 4 (`RequestWithdraw`)** | `RequestWithdrawLocksQueueAndExitCap` (`delay > 0`, locks `pending`, snapshots `exitCap`, `0` on closed/reincarnated markets) | `RequestWithdrawRejectsInvalidQueue` (unsigned, `delay = 0`, `pending ≠ 0`, `req = 0`, `req > shares`) | `RequestWithdrawLocksQueueAndExitCapNV`, `RequestWithdrawRejectsInvalidQueueNV` | `insOk` / `runIns` |
| **Op 5 (`CancelWithdraw`)** | `CancelWithdrawClearsQueueAndResetsClock` (clears queue fields, resets `startSlot := c.slot` against cooldown gaming) | `CancelWithdrawRejectsUnauthorized` (unsigned or wrong owner) | `CancelWithdrawClearsQueueAndResetsClockNV`, `CancelWithdrawRejectsUnauthorizedNV` | `insOk` / `runIns` |
| **Op ≥ 6 / Empty** | — | `DispatchRejectsUnknownOpcode` (`ix.size = 0 ∨ 6 ≤ op` rejects and rolls back for any `cpi`) | `DispatchRejectsUnknownOpcodeNV` | `insCpiOk` (any `cpi`) |
| **Cross-Op Share Ledger (`Genesis` + All Ops)** | `ShareLedgerGenesis` (Op 0 Genesis establishes `Σ live receipts ≤ totalShares = 0`; ALL ops `0..5` + `≥ 6` preserve `∃ keys', ShareLedgerInv`, using `defaultCpiHandler` on Op 0 and `CpiNoForgePid` on non-Op-0 ops under `CoreDistinctFromPid`) | — | `ShareLedgerGenesisNV` (3-part: Op 0 Genesis + Op 0 preservation with `defaultCpiHandler` + Op 2 Withdraw preservation under `CpiNoForgePid`) | `insOk` (Op 0) / `insCpiOk` (Op 0 `defaultCpiHandler` & Op `≥ 1` `CpiNoForgePid`) |
| **Cross-Op Owner-Only Receipt Frame** | `OwnerOnlyReceiptFrame` (across ALL ops `0..5` + `≥ 6`, any live `pid`-owned `InsReceipt` whose owner did not sign keeps `owner = pid` and exact `data` bytes) | — | `OwnerOnlyReceiptFrameNV` | `insOk` (Op 0) / `insCpiOk` (`Op ≥ 1`, any `cpi`) |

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
   Audit only [`Audit/Insurance.lean`](./Audit/Insurance.lean), [`Audit/InsuranceCpi.lean`](./Audit/InsuranceCpi.lean), [`Abi/Insurance.lean`](./Abi/Insurance.lean), and [`Abi/InsuranceCpi.lean`](./Abi/InsuranceCpi.lean). Lean's kernel mechanically verifies `Proofs/Insurance.lean` (`insurance_complete : InsurancePromises`, 16 conjuncts) and `Proofs/InsuranceCpiNVDep.lean` (`insurance_cpi_complete : InsuranceCpiPromises`, 18 conjuncts) using strictly `[propext, Classical.choice, Quot.sound]` with zero `sorry`, zero `admit`, zero `native_decide`, and zero `bv_decide`.
2. **Every universal promise (`∀`) has a paired 1-to-1 `*NV` witness (`∃`) on the exact same runner and premise.**
   All 17 universal promises (8 in `Audit/Insurance.lean` + 9 in `Audit/InsuranceCpi.lean`) have paired outer-existential `*NV` witnesses — kernel-proved concrete integration tests exercising real serialized accounts, off-curve PDA derivation, and instruction bytes.

### Local Verification Command

To verify the entire Insurance Audit + ABI + Proofs bundle without building unrelated Core/Verify targets:

```bash
lake build --wfail \
  Percolator.Insurance.Abi.Insurance \
  Percolator.Insurance.Abi.InsuranceCpi \
  Percolator.Insurance.Proofs.Insurance \
  Percolator.Insurance.Proofs.InsuranceCpiNVCore \
  Percolator.Insurance.Proofs.InsuranceCpiNVDep
```

A zero exit code confirms that all 34 conjuncts (`16` in `InsurancePromises` + `18` in `InsuranceCpiPromises`), both Core settlement witnesses (`depCore_settled`, `withdraw_core_settled`), all 29 real-entrypoint `#guard`s, and `LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Insurance.Proofs."` pass with zero warnings (`--wfail`).

---

## Issue `#252` Resolution (`insFronted` LP Deposit Dilution)

- **Root Cause:** Previously, `handleDeposit` priced `kind = 0` insurance LP shares at `I + F` (`mkt.insurance + mkt.insFronted`) while `handleWithdraw` / `cashOut` redeemed strictly against liquid cash `I`. An LP depositing while `F > 0` received fewer shares and risked immediate dilution on `F` write-offs; pricing deposits at `I` while `F > 0` would let incoming LPs front-run pending `insFronted` repayments at existing LPs' expense.
- **Fix (Option b in `Percolator/InsuranceModule.lean`):**
  `depositNav` rejects `kind == 0` deposits whenever `mkt.insFronted > 0` (`PErr.nonzeroState = 119`).
  - Protects incoming LPs from instant dilution on fronted-insurance write-offs and existing LPs from front-running of fronted-insurance repayments.
  - Leaves `Op 2 Withdraw` enabled while `mkt.insFronted > 0` (existing LPs can withdraw against liquid `I` whenever cooldown, delay, and Core payout CPI preconditions hold).
- **Proved Properties:**
  - `DepositZeroDilutionAndBooks`: Every passing `kind = 0` deposit implies `mkt.insFronted = 0`, commits `pool'.totalShares = newTotSh` and `rec'.shares = oldRecSh + minted`, and on subsequent deposits (`totalShares > 0`) satisfies `cashOut ≤ amount`, plus `amount ≤ cashOut + 1` whenever `I ≤ newTotSh` (integer floor rounding; first deposit on an empty pool locks `DEAD_INS_SHARES = 1_000` dead shares against donation inflation).
  - `DepositRejectsFrontedOrBadAuth` & `DepositRejectsFrontedOrBadAuthNV`: Rejects `kind = 0` deposits with `mkt.insFronted ≠ 0` (and concrete `F = 2,000 > 0` REJECT vs `F = 0` PASS witness).
  - `WithdrawCashOnlyAndBounds`, `WithdrawLive`, `DelayedExitLive`, and paired `*NV` witnesses: Withdrawals redeem strictly against liquid `I` and succeed even while `mkt.insFronted = 2,000 > 0`.

---

## Known Gaps & Trust Boundaries

Auditors and integrators must explicitly note the following scope boundaries and external dependencies:

1. **Core CPI Premise Boundary (`CoreAccepts` & `CpiNoForgePid`):**
   To keep `Percolator/Insurance/Audit/` decoupled from `Percolator.Core` (`Audit < Impl`), universal exit liveness (`WithdrawLive`, `DelayedExitLive`) assumes `CoreAccepts core op pay cpi` — quantifying over every Agave-valid CPI invocation matching program key `core`, 9-byte instruction `[op, pay]`, `7` account infos, `7` metas, `cpiPrivilegesOk`, and self-consistent pre-call data lengths, asserting that `cpi mem inv` returns `(0, mem')` with `cpiDataLensValid`, `cpiCommittedWritebackOk`, and `cpiTotalDataIncrease ≤ MAX_PERMITTED_DATA_INCREASE`. Likewise, `ShareLedgerGenesis` preservation uses `defaultCpiHandler` on `Op 0` (System Program `Assign`) and assumes `CpiNoForgePid` on non-Op-0 ops alongside `CoreDistinctFromPid` (`pool.core ≠ pid`). End-to-end Core + SPL token settlement is proved separately outside `Audit/`: concretely in `Proofs/InsuranceCpiNVCore.lean` (`depCore_settled`, Core Op 8 + SPL v1) and `Proofs/InsuranceCpiNVWdr.lean` (`withdraw_core_settled`, 2-level linked Core Op 9 + SPL v1), and universally for the Core withdraw-CPI path in `Verify/PromiseInsBufWithdrawCpi.lean`.
2. **Classic SPL Token v1 Only (`#250` Token-2022 Extensions):**
   The formal SPL Token CPI settlement proofs cover **classic SPL Token v1** (zero transfer fee, no transfer hook, no permanent delegate). Token-2022 mints with non-zero transfer fees, hooks, or permanent delegates are outside the verified token transfer model.
3. **Price / Market Solvency Risk:**
   Severe oracle or mark-price moves can cause trader liquidation shortfalls that draw down liquid `mkt.insurance` (`I`) or increase `mkt.insFronted` (`F`), potentially reducing `I` to `0` (`payout = 0`). Formal proofs guarantee exact pro-rata share accounting and non-dilution of staying LPs, not principal preservation against market bad debt.
4. **Keeper & Clock Liveness:**
   Reopening `Op 1 Deposit` on `kind = 0` pools after `mkt.insFronted > 0` requires permissionless keeper/crank settlement (`RefreshLeg` / Core repayment) to return `insFronted` to `0`. Delayed exits (`DelayedExitLive`) rely on Solana slot progression (`c.slot` via `Sysvar::Clock`) reaching `slot + delay`.
5. **First-Deposit Dead Shares & Floor Rounding:**
   The initial deposit on an empty pool (`totalShares = 0`) permanently locks `DEAD_INS_SHARES = 1_000` dead shares (`minted = amount - 1_000`), so the first depositor cannot immediately withdraw those 1,000 dust units. On subsequent deposits (`totalShares > 0`), floor rounding yields `amount ≤ cashOut + 1` in the proved `I ≤ newTotSh` regime; when `I > newTotSh` (share price `> 1` quote unit per share), floor rounding dust is bounded by up to `ceil(I / newTotSh)` quote atoms.
6. **Runtime & Compiler Trust Boundary:**
   Proofs hold over `LeanSVM`'s formal sBPF/Agave model (`serializeTx`, `commitTx`, `defaultCpiHandler` for SystemProgram & classic SPL Token v1, `Sysvar::Clock`, and kernel SHA-256 / Ed25519 off-curve PDA checks). sBPF ELF code generation (certified by `lean-svm --certify` on `build/insurance_module.so`), Solana validator consensus, RPC transport, and off-chain transaction construction lie outside the Lean kernel proof boundary.
