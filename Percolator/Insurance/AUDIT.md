# Percolator Insurance Module (`Percolator.InsuranceModule`) — Audit Guide

This directory contains the standalone, human-auditable formal specification, real-entrypoint ABI checks, and kernel-checked Lean 4 proofs for **`Percolator.InsuranceModule`** (the companion insurance / buffer LP pool program for Percolator).

**Current Scope (Half 1 of 2):** All 4 non-Core-CPI handlers (`Op 0 InitPool`, `Op 3 CloseReceipt`, `Op 4 RequestWithdraw`, `Op 5 CancelWithdraw`) are fully specified, non-vacuously witnessed, ABI-checked against the real compiled entrypoint, and kernel-proved directly over real `Percolator.InsuranceModule.dispatch`. `Op 1 Deposit` and `Op 2 Withdraw` (SPL Token + Core CPI) are scheduled for Half 2.

---

## Reading Lean as a Rust Engineer

If you read Rust (`solana-program` / Anchor / Pinocchio) and have never read Lean 4, you only need six correspondences to audit `Percolator/Insurance/Audit/Insurance.lean`:

| Lean 4 syntax | Rust mental model |
| --- | --- |
| `Prop` / `def MyPromise : Prop := ...` | A boolean specification / contract invariant (a statement to be proved, not code to execute). |
| `theorem foo : MyPromise := ...` | A compiler-checked proof that `MyPromise` holds for **all** inputs, not just sampled test cases. |
| `∀ x y, P x y → Q x y` | "For every `x`, `y`, if `P(x, y)` holds then `Q(x, y)` holds" (like a universal `assert!` over every possible account layout and chain state). |
| `∃ x, P x ∧ Q x` | "There exists at least one concrete `x` such that `P(x) && Q(x)`" (used in `*NV` witnesses and post-state existence). |
| `∧` / `∨` / `¬` / `→` | Logical `&&` / `\|\|` / `!` / `if ... then ...`. |
| `dispatch input s0 = .ok () post` | Rust `Result::Ok(post)` from executing the real program entrypoint on serialized SVM memory `s0`. `.err code _` is `Result::Err(code)`. |

### Two Key Audit Principles

1. **You do NOT need to read `Proofs/Insurance.lean`.**
   Just as a Rust engineer audits function signatures and traits without reading `rustc`'s borrow-checker source code, you only audit:
   - [`Audit/Insurance.lean`](./Audit/Insurance.lean) — the human-readable promises and concrete non-vacuity witness types (zero `Verify/`/`Proofs/`/`CPI`/`QueryByte` imports, zero shadow handlers — every promise calls the real compiled `Percolator.InsuranceModule.dispatch`).
   - [`Abi/Insurance.lean`](./Abi/Insurance.lean) — executable `#guard` tests running the real `Percolator.InsuranceModule.entrypoint`.
   - Lean's small trusted kernel mechanically checks that [`Proofs/Insurance.lean`](./Proofs/Insurance.lean) proves `insurance_complete : InsurancePromises` using strictly the three standard axioms `[propext, Classical.choice, Quot.sound]` (zero `sorry`, zero `admit`, zero `native_decide`, zero `bv_decide`).

2. **Every universal promise (`∀`) has a paired non-vacuity witness (`*NV` with outer `∃`).**
   A classic formal-verification failure mode is writing contradictory preconditions so `∀ ..., False → Anything` passes vacuously. Every promise in `Audit/Insurance.lean` is paired with an outer-existential `*NV` theorem — a **kernel-proved concrete integration test** exhibiting real accounts, signers, off-curve PDA derivation, and instruction bytes that genuinely pass (and for negative promises, genuinely fail when tampered with while passing untampered).

### Toolchain Equivalence (`elan` / `lake` ≈ `rustup` / `cargo`)

- `elan` manages Lean toolchains (like `rustup`).
- `lake` builds and verifies packages (like `cargo`).

To independently verify the entire Insurance audit bundle locally:

```bash
lake build --wfail \
  Percolator.Insurance.Audit.Insurance \
  Percolator.Insurance.Proofs.Insurance \
  Percolator.Insurance.Abi.Insurance
```

A zero exit code confirms that:
1. Every theorem in `InsurancePromises` is kernel-checked with zero warnings (`--wfail`),
2. `LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Insurance.Proofs."` reports 0 unconstrained existentials and strictly `[propext, Classical.choice, Quot.sound]`, and
3. All 17 real-entrypoint `#guard`s in `Abi/Insurance.lean` pass.

---

## Audited Surface (`Percolator/Insurance/`)

| File | Role | Human-Audited? |
| --- | --- | --- |
| [`Audit/Insurance.lean`](./Audit/Insurance.lean) | Clean, self-contained promises (`InsurancePromises`), typed views (`InsPoolView`, `InsReceiptView`), canonical instruction/account builders, and `*NV` witness types directly over real `Percolator.InsuranceModule.dispatch`. Zero `Verify/`/`Proofs/`/`CPI`/`QueryByte` imports. | **YES** |
| [`Abi/Insurance.lean`](./Abi/Insurance.lean) | 17 concrete `#guard` tests executing real `Percolator.InsuranceModule.entrypoint` (including real SHA-256 + Ed25519 off-curve 5-seed PDA fixture, pre-funded & transfer-funded `InitPool`, `CloseReceipt`, live & reincarnated-market `RequestWithdraw`, `CancelWithdraw`, and failure paths). | **YES** |
| [`Proofs/Insurance.lean`](./Proofs/Insurance.lean) | Kernel-checked proof `insurance_complete : InsurancePromises` + hygiene/axiom audit. | **No** (checked by Lean kernel) |

---

## Half-1 Proved Promises & Concrete Witnesses (Ops 0, 3, 4, 5)

All 16 conjuncts of `InsurancePromises` (8 universal promises + 8 concrete outer-`∃` non-vacuity witnesses) are proved in `Percolator.Insurance.Proofs.insurance_complete`:

| Opcode | Positive / Safety Promise | Negative / Rejection Promise | Paired NV Witnesses | Real-Entrypoint `#guard`s (`Abi/Insurance.lean`) |
| --- | --- | --- | --- | --- |
| **Op 0 (`InitPool`)** | `InitPoolCreatesBoundPool` | `InitPoolRejectsBadSetup` | `InitPoolCreatesBoundPoolNV`, `InitPoolRejectsBadSetupNV` | 5 `#guard`s (pre-funded init, transfer-funded top-up + init, unsigned payer reject, already-initialized reject, rent-below-floor reject) |
| **Op 3 (`CloseReceipt`)** | `CloseReceiptReapsEmptyAndRefundsRent` | `CloseReceiptRejectsNonEmptyOrUnsigned` | `CloseReceiptReapsEmptyAndRefundsRentNV`, `CloseReceiptRejectsNonEmptyOrUnsignedNV` | 4 `#guard`s (empty receipt reaped + rent refunded, non-zero shares reject, unsigned owner reject, wrong owner reject) |
| **Op 4 (`RequestWithdraw`)** | `RequestWithdrawLocksQueueAndExitCap` | `RequestWithdrawRejectsInvalidQueue` | `RequestWithdrawLocksQueueAndExitCapNV`, `RequestWithdrawRejectsInvalidQueueNV` | 5 `#guard`s (live-market exit cap locked, reincarnated-market `exitCap = 0`, already-pending reject, over-balance shares reject, unsigned owner reject) |
| **Op 5 (`CancelWithdraw`)** | `CancelWithdrawClearsQueueAndResetsClock` | `CancelWithdrawRejectsUnauthorized` | `CancelWithdrawClearsQueueAndResetsClockNV`, `CancelWithdrawRejectsUnauthorizedNV` | 3 `#guard`s (clears pending/unlock/requestSlot/exitCap & resets `startSlot := c.slot`, unsigned owner reject, wrong owner reject) |

### Plain-English Summary of Each Proved Promise

#### Op 0 — `InitPool`
- **`InitPoolCreatesBoundPool`**: Any succeeding Op 0 transaction on `Percolator.InsuranceModule.dispatch` must have passed:
  - `payer ∈ signers`, `pool ∉ signers`, `sysProg = SystemProgram` (`Pubkey.zero`),
  - `18 ≤ ix.size`, `poolKind ≤ 1`, `cooldown ≤ MAX_COOLDOWN_SLOTS`, `delay ≤ MAX_WITHDRAW_DELAY_SLOTS`, `rent ≥ 2_060_160`,
  - Uninitialized `pool` (`owner = Pubkey.zero`, `data.size = 0`),
  - Core-owned `Market` and `Dex` accounts (`owner = percProg`, valid magic & sizes, `m0.dex = dex`, `d0.quoteMint = quoteMint`, and `m0.insuranceAuth = pool` for `poolKind = 0` or `m0.bufferAuth = pool` for `poolKind = 1`),
  - Real cryptographic PDA derivation: `pdaDerive (insPoolSeedBytes poolKind mkt cooldown delay bump) (pubkeyToBytes pid) = pubkeyToBytes pool` (4-seed when `delay = 0`, 5-seed when `delay > 0`).
  - Post-state: `pool` is committed as a `pid`-owned `168`-byte `InsPoolView` with `lamports ≥ rent`, `totalShares = 0`, and exact bound `core`/`dex`/`market`/`quoteMint`/`delay`/`marketId`; **every other account `k ≠ pool, payer` is byte-for-byte unchanged**.
- **`InitPoolRejectsBadSetup`**: Rejects and rolls back all chain state (`accts = c.accts`) whenever `payer` did not sign, `pool` signed, `pool` is already initialized/non-empty, `rent < 2_060_160`, or `cooldown > MAX_COOLDOWN_SLOTS`.

#### Op 3 — `CloseReceipt`
- **`CloseReceiptReapsEmptyAndRefundsRent`** (bidirectional — both forward liveness and backward soundness):
  - Succeeds iff `owner` signed, `receipt ≠ owner`, `receipt` is a `pid`-owned `136`-byte `InsReceipt` with `magic = MAGIC_INS_RECPT`, `r0.owner = owner`, and `r0.shares = 0` (plus non-overflowing lamport sum).
  - Post-state: `receipt` is reaped to `none`, `owner.lamports` increases by `receipt.lamports`, and **every other account `k ≠ receipt, owner` is unchanged**.
- **`CloseReceiptRejectsNonEmptyOrUnsigned`**: Rejects and rolls back whenever `owner ∉ signers`, `r0.owner ≠ owner`, or `r0.shares ≠ 0`.

#### Op 4 — `RequestWithdraw`
- **`RequestWithdrawLocksQueueAndExitCap`** (bidirectional — both forward liveness and backward soundness):
  - Succeeds on a delayed pool (`delay > 0`, `totalShares > 0`, `pool.market = mkt`) for an owner-signed receipt (`pending = 0`, `0 < reqShares ≤ shares`).
  - Post-state: writes `pending := reqShares`, `requestSlot := c.slot`, `unlock := c.slot + delay`, and `exitCap := floor(reqShares * nav / totalShares)` where `nav = 0` automatically when `mkt` is closed or reincarnated (`!insMktMatchesPool`, e.g., mismatched `marketId`, owner, size, or magic); leaves `shares`, `pool`, `owner`, `startSlot`, `depositSlot`, `minShares` untouched, and **every other account `k ≠ receipt` is unchanged**.
- **`RequestWithdrawRejectsInvalidQueue`**: Rejects and rolls back whenever `owner ∉ signers`, `r0.owner ≠ owner`, `r0.pending ≠ 0`, `reqShares = 0`, `reqShares > r0.shares`, or `p0.delay = 0`.

#### Op 5 — `CancelWithdraw`
- **`CancelWithdrawClearsQueueAndResetsClock`** (bidirectional — both forward liveness and backward soundness):
  - Succeeds for an owner-signed `pid`-owned `136`-byte `InsReceipt` (`r0.owner = owner`).
  - Post-state: clears `pending := 0`, `unlock := 0`, `requestSlot := 0`, `exitCap := 0`, **resets `startSlot := c.slot`** (preventing cooldown-bypass gaming), preserves `shares`/`pool`/`owner`/`depositSlot`/`minShares`, and **every other account `k ≠ receipt` is unchanged**.
- **`CancelWithdrawRejectsUnauthorized`**: Rejects and rolls back whenever `owner ∉ signers` or `r0.owner ≠ owner`.

---

## What Is NOT Audited (Explicit Scope & Trust Boundaries)

Auditors should explicitly account for the following items that are **outside** the Half-1 proof boundary:

1. **Half 2 Instructions (`Op 1 Deposit`, `Op 2 Withdraw`):**
   - `Op 1 Deposit` and `Op 2 Withdraw` perform SPL Token transfers and Core CPIs (`SetInsurance`) and are **not yet** ported into `Percolator/Insurance/Audit/Insurance.lean` in Half 1. They will be added in Half 2 on this same `p6-ins` branch.
2. **Issue `#249` — `insFronted` Write-Off Dilution on Pool NAV:**
   - In `InsuranceModule.lean`, `insPoolNav` reads `market.insBalance` (for `kind = 0`) or `market.bufferBalance` (for `kind = 1`). Any NAV dilution or accounting interaction caused by Core `insFronted` write-offs affecting `Deposit` minting or `Withdraw` redemption rates is **not** mitigated or proved in Half 1; Half 2 will state the exact NAV condition proved for `Deposit`/`Withdraw` and document `#249` explicitly.
3. **Issue `#250` — Token-2022 Extensions:**
   - Half 1 handles only SystemProgram CPI (`InitPool`) and local state (`CloseReceipt`, `RequestWithdraw`, `CancelWithdraw`). Token-2022 mint extensions (transfer fees, permanent delegates, transfer hooks) are outside Half-1 scope and will be explicitly scoped in Half 2.
4. **SVM Runtime Model & Compilation Trust Boundary:**
   - Proofs hold over `LeanSVM`'s formal sBPF/Agave model (`serializeTx`, `commitTx`, `defaultCpiHandler` for `SystemProgram::{Transfer, Allocate, Assign}`, `Sysvar::Clock` via `c.slot`, and kernel SHA-256 / Ed25519 off-curve PDA derivation).
   - SBF ELF code generation, Solana runtime validator consensus, RPC/gossip layers, and off-chain client transaction construction are not proved here.
5. **Reallocation / Account Revival Across Multiple Transactions:**
   - Half 1 proves single-transaction safety, rejection, and account-set framing for Ops 0, 3, 4, 5. Multi-transaction trace invariants (combining `Deposit`/`Withdraw` with `RequestWithdraw`/`CancelWithdraw`/`CloseReceipt`) belong to Half 2 once all 6 opcodes are ported.
