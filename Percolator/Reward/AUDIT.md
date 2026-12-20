# Percolator RewardModule — Formal Audit Specification (`#247`)

This directory is the self-contained audit boundary for `Percolator.RewardModule` — the
companion sealed-epoch `xy = k` batch-auction buyback-and-burn program that converts market
quote-token rewards into target-token burns or sink transfers.

An auditor only needs to read **the small Audit/ABI surface** (zero `Verify/`, `Proofs/`, `CPI`,
or `QueryByte` imports in `Audit/`, zero shadow handlers; `Abi/Reward.lean` uses only the SDK
`WitnessAuto` fixture harness to drive real `entrypoint` `#guard`s):

1. **`Percolator/Reward/Audit/Reward.lean`** (with shared readers in
   **`Percolator/Reward/Audit/RewardBase.lean`** and Op 0 / Op 2 specs in
   **`Percolator/Reward/Audit/RewardInitBid.lean`**) — all 10 formal promises + 10 paired
   non-vacuity witnesses stated directly over the REAL compiled
   `Percolator.RewardModule.dispatch` covering **all 5 opcodes (`Op 0`–`Op 4`)**.
2. **`Percolator/Reward/Abi/Reward.lean`** — concrete canonical accounts and 16 real
   `Percolator.RewardModule.entrypoint` `#guard` checks covering all 5 opcodes (`Op 0`–`Op 4`).
3. **This file (`Percolator/Reward/AUDIT.md`)** — plain-English map of all 10 promises, 10
   witnesses, trust assumptions, and what is explicitly NOT audited.

---

## Reading Lean as a Rust Engineer (2-Minute Primer)

If you read Rust, you already know how to read `Audit/Reward.lean`:

| Lean syntax | Rust mental model |
| --- | --- |
| `Prop` / `theorem foo : P` | A compile-time contract type `P` plus a proof value inhabiting it |
| `∀ x, P x` | "For every input `x`, `P x` holds" (universal property over all valid inputs) |
| `∃ y, Q y` | "There exists a concrete output/state `y` satisfying `Q y`" |
| `A → B` | Logical implication: "if precondition `A` holds, then `B` holds" |
| `A ∧ B` / `A ∨ B` | Logical `&&` (both hold) and `\|\|` (at least one holds) |
| `rewardOk c pid ms sg ix = true` | `dispatch(tx)` returned `Ok(())` (`SvmStep.ok () sPost`) |
| `runReward c pid ms sg ix` | Committed post-transaction `Chain` (identical to `c` on `Err`) |
| `*NV` witness (`∃ c ..., ...`) | A kernel-proved integration test showing the preconditions are satisfiable |
| `elan` / `lake` | `rustup` / `cargo` for Lean 4 |

**Why you do not have to read `Proofs/`:**
Just as you review a Rust crate's public API and trait bounds and trust `rustc`'s borrow
checker to validate the function bodies, Lean's small trusted kernel checks that
`Percolator.Reward.Proofs.reward_complete` genuinely inhabits
`Percolator.Reward.Audit.RewardPromises` with **zero `sorry`**, **zero unconstrained
existentials**, and strictly the 3 standard Lean axioms
`[propext, Classical.choice, Quot.sound]`.

**Verify it yourself locally:**

```bash
lake build --wfail Percolator.Reward.Audit.Reward \
  Percolator.Reward.Proofs.Reward \
  Percolator.Reward.Abi.Reward
```

---

## Audited Promises (`Percolator/Reward/Audit/Reward.lean` & `RewardInitBid.lean`)

All **10 promises** and **10 paired non-vacuity witnesses** across **all 5 opcodes (`Op 0`–`Op 4`)**
are bundled into the single top-level contract `RewardPromises` and proved by
`Percolator.Reward.Proofs.reward_complete`.

### 1. `InitRewardBindsConfigAndPda` (Op 0 — `InitReward`)
- **Theorem:** `Percolator.Reward.Proofs.initRewardBindsConfigAndPda_proved`
- **Witness:** `InitRewardBindsConfigAndPdaNV` (`initRewardBindsConfigAndPdaNV_proved`)
- **What it guarantees:** Any passing Op 0 call on REAL `RewardModule.dispatch` (proved over
  `AgaveTxBounds` + `RewardLive` WITHOUT assuming distinct account keys, covering Solana
  duplicate-account slots when `targetMint = quoteMint` or `targetTokProg = quoteTokProg`) enforces:
  - `28 ≤ ix.size`, `cfg` is a signer and uninitialized (`cfg.magic = 0`), `rewAuthPda` is NOT a
    signer and equals the exact SHA-256 PDA `expectedRewAuthPda cfg.key bump pid`,
  - `dex` and `market` are `percProg`-owned accounts of exact sizes (`DexOff.size`, `MktOff.size`)
    and magics (`MAGIC_DEX`, `MAGIC_MARKET`) with `mkt.dex = dex`, `dex.quoteMint = quoteMint`,
    and `mkt.rewardRecipient = rewAuthPda`,
  - `quoteVault ≠ targetEscrow`, both are empty (`splAmount = 0`) PDA-owned SPL accounts for
    `quoteMint` and `targetMint` respectively,
  - valid parameter bounds: `burnMode ≤ 1`, `MIN_EPOCH_SLOTS ≤ epochSlots ≤ MAX_EPOCH_SLOTS`,
    `1 ≤ minBatchQuote ≤ 4_611_686_018_427`, `MIN_RATE_E6 ≤ initReserveRateE6 ≤ MAX_RATE_E6`,
  - exact one-shot initialization of `RewardCfg` (`magic = MAGIC_REWARD`, pinned pubkeys,
    `marketId`, `bump`, `burnMode`, zeroed `activeEpochId = activeQuote = rolloverQuote =
    pendingClaims = 0`, and distinct `burnSinkTok` pinned when `burnMode = 1`),
  - strict frame: every account outside `cfg` is strictly unchanged.

### 2. `InitRewardRejectsBadAuthPdaOrReinit` (Op 0 — `InitReward`)
- **Theorem:** `Percolator.Reward.Proofs.initRewardRejectsBadAuthPdaOrReinit_proved`
- **Witness:** `InitRewardRejectsBadAuthPdaOrReinitNV`
  (`initRewardRejectsBadAuthPdaOrReinitNV_proved`)
- **What it guarantees:** Any Op 0 call (over `AgaveTxBounds`, WITHOUT assuming distinct keys)
  that lacks `cfg` signature, targets an already-initialized `cfg` (`magic ≠ 0`), passes a signer
  as `rewAuthPda`, passes truncated ix data (`ix.size < 28`), passes a wrong PDA / bump, sets
  `minBatchQuote = 0`, or passes an out-of-range `initReserveRateE6` fails (`rewardOk = false`)
  and leaves all chain accounts unchanged. The paired witness shows the same chain failing with a
  mismatched bump and succeeding with the exact derived bump.

### 3. `StartEpochConservesPotAndClearsTerminal` (Op 1 — `StartEpoch`)
- **Theorem:** `Percolator.Reward.Proofs.startEpochConservesPotAndClearsTerminal_proved`
- **Witness:** `StartEpochConservesPotAndClearsTerminalNV`
  (`startEpochConservesPotAndClearsTerminalNV_proved`)
- **What it guarantees:** Any passing Op 1 call on REAL `RewardModule.dispatch` (under
  distinct-key `LocalTxSetup`, `RewardLive`, and `defaultCpiHandler`) checks
  `cfg.magic = MAGIC_REWARD`, fresh `epochAcc.magic = 0`, idle
  `cfg.activeQuote = 0`, pinned `percProg`, `dex`, `market`, `quoteMint`, `quoteVault`, and
  `quoteVault.owner = rewAuthPda`. Under `defaultCpiHandler`, `availMkt = 0` (so `totalPot =
  cfg.rolloverQuote` with zero Core CPI pull). It enforces the exact handler funding gate
  `totalPot ≥ minBatchQuote ∨ (mktTerminal ∧ 0 < totalPot)` — where `mktTerminal` holds whenever
  the market account is no longer live/matching or has `status = STATUS_RESOLVED`, and
  `minBatchQuote ≥ 1` is an `InitReward` pre-state invariant (if `minBatchQuote = 0` in a forged
  pre-state, `handleStartEpoch` alone does not require `0 < totalPot`). On commit it conserves
  total quote in exact `Nat` arithmetic (`epoch'.quotePot = cfg'.activeQuote`,
  `cfg'.activeQuote + cfg'.rolloverQuote = totalPot`), and on terminal dust sweeps
  (`mktTerminal ∧ (totalPot < minBatchQuote ∨ totalPot = 1)`) sets `epVirtBids = 0` so 100% of
  remaining quote clears cleanly (`epoch'.quotePot = cfg'.activeQuote = totalPot`,
  `cfg'.rolloverQuote = 0`).

### 4. `StartEpochRejectsActiveEpoch` (Op 1 — `StartEpoch`)
- **Theorem:** `Percolator.Reward.Proofs.startEpochRejectsActiveEpoch_proved`
- **Witness:** `StartEpochRejectsActiveEpochNV` (`startEpochRejectsActiveEpochNV_proved`)
- **What it guarantees:** Any Op 1 call when `cfg.activeQuote ≠ 0` fails (`rewardOk = false`)
  and leaves every chain account unchanged (`(runReward ...).accts = c.accts`). The paired
  witness shows the same transaction template failing when `activeQuote = 100` and succeeding
  when `activeQuote = 0`.

### 5. `SubmitBidTransfersEscrowAndCreditsReceipt` (Op 2 — `SubmitBid`)
- **Theorem:** `Percolator.Reward.Proofs.submitBidTransfersEscrowAndCreditsReceipt_proved`
- **Witness:** `SubmitBidTransfersEscrowAndCreditsReceiptNV`
  (`submitBidTransfersEscrowAndCreditsReceiptNV_proved`)
- **What it guarantees:** Any passing Op 2 call on REAL `RewardModule.dispatch` (under
  distinct-key `LocalTxSetup`, `RewardSplLive`, `pid ≠ splToken2022ProgId`, and
  `defaultCpiHandler`) enforces:
  - `9 ≤ ix.size`, `0 < amount`, `bidder ∈ sg`,
  - `rewMagic cfg = MAGIC_REWARD`, `epMagic ep = MAGIC_EPOCH`, `epCfg ep = cfg.key`, and open
    active `EpochState` (`0 < activeQuote`, `epochAcc = cfg.activeEpochAcc`, `settled = 0`,
    `c.slot < endSlot`),
  - pinned `targetEscrow`, `targetMint`, `targetTokProg` (`= splTokenProgId` under
    `defaultCpiHandler`),
  - fresh receipt initialization (`bidMagic = 0` requires `bidReceipt ∈ sg`) or bound existing
    receipt (`bidMagic = MAGIC_BID`, matching `cfg`, `epochAcc`, `bidder`, `epochId`),
  - exact Agave SPL Token v1 delegate-precedence authority (`rewSplV1AuthOk`), exact `srcTok`
    debit (`src'.splAmount = src.splAmount - amt`), and exact `targetEscrow` credit
    (`esc'.splAmount = esc.splAmount + amt < 2^64`),
  - overflow-free bid accounting (`epoch'.totalBids = epoch.totalBids + amt` with
    `totalBids + amt + virtBids < 2^64`, `receipt'.amount = prevAmt + amt < 2^64`, and pinned
    receipt bindings),
  - strict 4-account frame: every account outside `{epochAcc, bidReceipt, bidderTargetTok,
    targetEscrow}` is strictly unchanged.

### 6. `SubmitBidRejectsBadAuthClosedOrAliased` (Op 2 — `SubmitBid`)
- **Theorem:** `Percolator.Reward.Proofs.submitBidRejectsBadAuthClosedOrAliased_proved`
- **Witness:** `SubmitBidRejectsBadAuthClosedOrAliasedNV`
  (`submitBidRejectsBadAuthClosedOrAliasedNV_proved`)
- **What it guarantees:** Any Op 2 call with truncated ix data (`ix.size < 9`), zero bid amount,
  missing `bidder` signature, inactive / settled / expired epoch (`c.slot ≥ endSlot`), unsigned
  fresh receipt, wrong-magic or wrong-bidder existing receipt, OR aliased
  `bidderTargetTok = targetEscrow` (proved over `AgaveTxBounds` WITHOUT assuming distinct keys!)
  fails and leaves all chain accounts unchanged. The paired witness shows the same chain failing
  without `bidder`'s signature and succeeding with it.

### 7. `SettleEpochClearingAndConservation` (Op 3 — `SettleEpoch`)
- **Theorem:** `Percolator.Reward.Proofs.settleEpochClearingAndConservation_proved`
- **Witness:** `SettleEpochClearingAndConservationNV`
  (`settleEpochClearingAndConservationNV_proved`)
- **What it guarantees:** Any passing Op 3 call on REAL `RewardModule.dispatch` (under
  distinct-key `LocalTxSetup`, `RewardSplLive`, `pid ≠ splToken2022ProgId`, and
  `defaultCpiHandler`) enforces
  `0 < cfg.activeQuote`, `epochAcc = cfg.activeEpochAcc`, `epoch.settled = 0`,
  `epoch.endSlot ≤ c.slot`, and pinned `(targetEscrow, targetMint, targetTokProg)`. On commit:
  - `epoch'.settled = 1` and `cfg'.activeQuote = 0`,
  - `epoch'.quotePaid = floor(quotePot * totalBids / (totalBids + virtBids)) ≤ quotePot`,
  - overflow-free quote updates:
    `cfg'.rolloverQuote = cfg.rolloverQuote + (quotePot - epoch'.quotePaid)` and
    `cfg'.pendingClaims = cfg.pendingClaims + epoch'.quotePaid` (both `< 2^64`),
  - exact 3-bucket `Nat` conservation under the `StartEpoch` pre-state invariant
    `cfg.activeQuote = epoch.quotePot`:
    `cfg'.activeQuote + cfg'.rolloverQuote + cfg'.pendingClaims = cfg.activeQuote + cfg.rolloverQuote + cfg.pendingClaims`,
  - adaptive reserve rate stays clamped in `[MIN_RATE_E6, MAX_RATE_E6]` under the pre-state
    invariant `MIN_RATE_E6 ≤ cfg.reserveRateE6 ≤ MAX_RATE_E6`,
  - empty-epoch shortcut (`totalBids = 0`): `quotePaid = 0`, 100% of `quotePot` rolls into
    `rolloverQuote`, `pendingClaims` is unchanged, and every account outside `{cfg, epochAcc}`
    is strictly untouched,
  - universal batch solvency and `xy = k` invariant:
    `∑_i floor(Q * b_i / (B + B_v)) ≤ epochQuotePaidNat Q B B_v ≤ Q` and
    `(B_v + B) * epochRolloverNat Q B B_v ≥ B_v * Q`.

### 8. `SettleEpochRejectsEarlyOrSettled` (Op 3 — `SettleEpoch`)
- **Theorem:** `Percolator.Reward.Proofs.settleEpochRejectsEarlyOrSettled_proved`
- **Witness:** `SettleEpochRejectsEarlyOrSettledNV`
  (`settleEpochRejectsEarlyOrSettledNV_proved`)
- **What it guarantees:** Any Op 3 call when `activeQuote = 0`, `settled ≠ 0`, or
  `c.slot < endSlot` fails and leaves all chain accounts unchanged. The paired witness shows
  identical accounts failing at `slot = 149` and succeeding at `slot = 150`.

### 9. `ClaimQuotePayoutAndReceiptClose` (Op 4 — `ClaimQuote`)
- **Theorem:** `Percolator.Reward.Proofs.claimQuotePayoutAndReceiptClose_proved`
- **Witness:** `ClaimQuotePayoutAndReceiptCloseNV` (`claimQuotePayoutAndReceiptCloseNV_proved`)
- **What it guarantees:** Any passing Op 4 call on REAL `RewardModule.dispatch` (under
  distinct-key `LocalTxSetup`, `RewardSplLive`, `pid ≠ splToken2022ProgId`, and
  `defaultCpiHandler`) enforces:
  - `bidder` signature, `epoch.settled = 1`, `bidReceipt.magic = MAGIC_BID`, and receipt binding
    to `(cfg, epochAcc, bidder, epochId)`,
  - pinned `quoteVault = cfg.quoteVault` and `quoteMint = cfg.quoteMint`,
  - permanent receipt auto-close and reaping (`accts bidReceipt = none`) with overflow-free 100%
    rent refund (`bidder'.lamports = bidder.lamports + bidReceipt.lamports < 2^64`),
  - overflow-free monotonic `epoch'.claimedBids = epoch.claimedBids + bidAmount ≤ epoch.totalBids`,
  - monotonic `epoch'.claimedQuote` (`claimedQuote + pay ≤ claimedQuote'`), exact dust transfer
    to `cfg'.rolloverQuote` (`rolloverQuote' = rolloverQuote + (claimedQuote' - (claimedQuote + pay))`,
    sweeping `quotePaid - (claimedQuote + pay)` on the final claim and leaving `rolloverQuote`
    unchanged on non-final claims), and exact `Nat` liability conservation:
    `cfg'.pendingClaims + cfg'.rolloverQuote + pay = cfg.pendingClaims + cfg.rolloverQuote`,
  - for classic SPL Token v1 (`quoteTokProg = splTokenProgId`) and `pay > 0`: exact
    `quoteVault` debit (`v'.splAmount = v.splAmount - pay`) and `bidderQuoteTok` credit
    (`dst'.splAmount = dst.splAmount + pay`),
  - strict frame: every account outside `{cfg, epochAcc, bidReceipt, bidder, quoteVault,
    bidderQuoteTok}` is strictly unchanged.

### 10. `ClaimQuoteRejectsUnauthorizedOrUnsettled` (Op 4 — `ClaimQuote`)
- **Theorem:** `Percolator.Reward.Proofs.claimQuoteRejectsUnauthorizedOrUnsettled_proved`
- **Witness:** `ClaimQuoteRejectsUnauthorizedOrUnsettledNV`
  (`claimQuoteRejectsUnauthorizedOrUnsettledNV_proved`)
- **What it guarantees:** Any Op 4 call that lacks `bidder`'s signature, targets an unsettled
  epoch (`settled ≠ 1`), passes a closed/wrong-magic receipt (`magic ≠ MAGIC_BID`), passes a
  mismatched `bidder`, OR aliases `bidReceipt = bidder` / `quoteVault = bidderQuoteTok` (proved
  over `AgaveTxBounds` WITHOUT assuming distinct keys!) fails and leaves all chain accounts
  unchanged.

---

## Real `entrypoint` ABI `#guard` Suite (`Percolator/Reward/Abi/Reward.lean`)

16 executable `#guard` tests invoke REAL `Percolator.RewardModule.entrypoint` on concrete
serialized transactions across all 5 opcodes:

- **Op 0 (`InitReward`):** valid initialization + missing-signature rejection + wrong-PDA rejection
  (`RErr.recipientBad`) + already-initialized rejection.
- **Op 1 (`StartEpoch`):** terminal dust clear (`virtBids = 0`, `activeQuote = 500`,
  `rolloverQuote = 0`) + active-epoch rejection (`RErr.epochActive`).
- **Op 2 (`SubmitBid`):** valid bid + SPL transfer (`totalBids = 500`, `bidAmount = 500`) +
  missing-signature rejection + zero-amount rejection.
- **Op 3 (`SettleEpoch`):** valid empty-epoch settle (`settled = 1`, `rolloverQuote = 700`,
  `reserveRateE6 = 500_000`) + early-slot rejection (`slot = 149`) + already-settled rejection.
- **Op 4 (`ClaimQuote`):** valid claim + receipt reap + rent refund + SPL payout
  (`v = 25`, `dst = 75`, `bidder.lamports = 15_000`) + final-claim non-zero dust sweep
  (`dust = 1`, `rolloverQuote = 26`, `claimedQuote = 75`, `v = 26`, `dst = 37`) + unsigned
  rejection + unsettled-epoch rejection.

---

## Trust Assumptions

1. **Solana Runtime & Clock Sysvar (`ClockSysvar`):** The runtime accurately supplies `c.slot`
   via `sol_get_clock_sysvar`, enforces account signer/writable flags, and commits serialized
   account buffers as modeled by `LeanSVM.Svm.Decl.executeChainTxn`.
2. **Classic SPL Token Program (`SplTokenProgram`):** Under `defaultCpiHandler`, classic SPL
   Token v1 (`splTokenProgId`) transfers and burns obey the Agave SPL Token semantics modeled
   in `LeanSVM.Verify.SplTokenSpecs`.
3. **Permissionless Crank Liveness (`PermissionlessCrank`):** Anyone may crank `StartEpoch`
   and `SettleEpoch` once preconditions hold — safety and conservation do not depend on crank
   honesty, only liveness does.
4. **Live Account Invariant (`RewardSplLive`):** Existing writable accounts on chain have
   non-zero lamports, and native-wrapped SPL accounts satisfy `splAmount < lamports`.

---

## What Is NOT Audited (Explicit Exclusions)

- **Token-2022 CPI execution (`#250`):** `RewardModule` accepts `splToken2022ProgId` on-chain,
  but `defaultCpiHandler` models classic SPL Token v1 transfers/burns — Token-2022 extension
  semantics (e.g., TransferFee, TransferHook, PermanentDelegate) are NOT modeled or audited
  here.
- **Cross-program CPI into `Percolator.Core` (`Op 1` `ClaimReward` branch):** Under
  `defaultCpiHandler`, `StartEpoch` only succeeds when `availMkt = 0` (rollover/dust path); live
  cross-program `Percolator.Core` `ClaimReward` CPI composition (`availMkt > 0`) is NOT modeled
  or audited under `defaultCpiHandler` here.
- **BPF compiler lowering & Solana validator consensus:** Proofs verify the Lean 4 source
  implementation of `Percolator.RewardModule.dispatch`, not the sBPF codegen backend, LLVM
  linker, or validator runtime implementation.
