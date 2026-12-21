# IncentivesModule Formal Audit Guide

This audit guide documents the formally verified guarantees for **`Percolator.IncentivesModule`** -- the epoch-based
SPL reward-minting and governance-parameterized emissions companion program -- stated directly over the **real compiled
`Percolator.IncentivesModule.dispatch`** and **`Percolator.IncentivesModule.entrypoint`** (certified sBPF ELF:
`38680` bytes, SHA-256 `4fc407a4b1f345e4b75f1a47e54785d0bbde15d1c88465f23157016cbc02b8e5`).

- **Audit Statements (READ THIS -- 400L, zero proof/verify imports):**
  [`Percolator/Incentives/Audit/Incentives.lean`](Audit/Incentives.lean) (`IncentivesAllPromises`)
- **Executable ABI Suite (23 real-entrypoint `#guard`s, all opcodes `0..8` + rejects):**
  [`Percolator/Incentives/Abi/Incentives.lean`](Abi/Incentives.lean)
- **Kernel-Checked Proofs (machine-verified, strictly `[propext, Classical.choice, Quot.sound]`):**
  - [`Percolator/Incentives/Proofs/IncentivesHelpers.lean`](Proofs/IncentivesHelpers.lean) -- shared dispatch/frame kit
  - [`Percolator/Incentives/Proofs/IncentivesAdmin.lean`](Proofs/IncentivesAdmin.lean) -- Ops `0, 1, 4, 8` + Unknown
  - [`Percolator/Incentives/Proofs/IncentivesClose.lean`](Proofs/IncentivesClose.lean) -- Ops `6, 7` (drain & aliasing)
  - [`Percolator/Incentives/Proofs/IncentivesAdminNV.lean`](Proofs/IncentivesAdminNV.lean) -- Half 1 `*NV` witnesses
  - [`Percolator/Incentives/Proofs/IncentivesClaim.lean`](Proofs/IncentivesClaim.lean) -- Ops `2, 5` universal proofs
  - [`Percolator/Incentives/Proofs/IncentivesClaimOp3.lean`](Proofs/IncentivesClaimOp3.lean) -- Op `3` SPL MintTo CPI
  - [`IncentivesCpiFwdHelpers.lean`](Proofs/IncentivesCpiFwdHelpers.lean) -- CPI forward kit
  - [`IncentivesOp2NV.lean`](Proofs/IncentivesOp2NV.lean) -- Op `2` `*NV` witness
  - [`IncentivesOp3NV.lean`](Proofs/IncentivesOp3NV.lean) -- Op `3` SPL MintTo `*NV` witness
  - [`IncentivesOp5Alloc.lean`](Proofs/IncentivesOp5Alloc.lean) -- Op `5` PDA prefix unpack
  - [`IncentivesOp5Step1.lean`](Proofs/IncentivesOp5Step1.lean) -- Op `5` System Allocate CPI
  - [`Percolator/Incentives/Proofs/IncentivesOp5NV.lean`](Proofs/IncentivesOp5NV.lean) -- Op `5` System Assign + `*NV`
  - [`Percolator/Incentives/Proofs/IncentivesClaimNV.lean`](Proofs/IncentivesClaimNV.lean) -- Half 2 `*NV` aggregator
  - [`Percolator/Incentives/Proofs/Incentives.lean`](Proofs/Incentives.lean) -- master `incentives_all_complete` + audit

---

## Reading Lean as a Rust Engineer (90-Second Primer)

Only [`Audit/Incentives.lean`](Audit/Incentives.lean) and [`IncentivesModule.lean`](../IncentivesModule.lean) require
human review. Lean's small kernel verifies every file in `Proofs/` under standard axioms only (`0` `sorry`, `0` `admit`,
`0` `native_decide`):

| Lean syntax | Rust mental model |
|---|---|
| `def MyPromise : Prop := ...` | Formal specification type (like a compile-time invariant claim). |
| `theorem p : MyPromise := ...` | Kernel-checked proof that `MyPromise` holds for all quantified inputs. |
| `∀ c pid ms sg ix, ...` | Exhaustive over all chains, pubkeys, account metas, signers, and bytes. |
| `incOk c pid ms sg ix = true` | Real `IncentivesModule.dispatch` returned `Ok(())` under `defaultCpiHandler`. |
| `incRejects c pid ms sg ix` | Real `IncentivesModule.dispatch` returned `Err(_)` and left `c` unchanged. |
| `incDispatchWith ... cpiH` | Real `IncentivesModule.dispatch` parameterized over **any** CPI handler `cpiH`. |
| `*NV` (`Op*NV`) | Concrete proved integration test (`∃ c ..., ...`) ruling out vacuous `False → P`. |

Reproduce locally:
```bash
lake build --wfail \
  Percolator.Incentives.Audit.Incentives \
  Percolator.Incentives.Abi.Incentives \
  Percolator.Incentives.Proofs.Incentives
```

---

## Lifecycle User Stories (From Genesis)

1. **Bootstrap (`Op 0 InitWithGenesisTargets`):** Deployer signs fresh `IncentiveConfig` PDA, pins SPL `mint` (whose
   mint authority is the program's `incAuth` PDA), `govProg`, `vaultProg`, emission schedule (`terminalEpochMint`,
   `epochLenSlots`, `claimDelaySlots`), and optional genesis `EmissionTarget` weights.
2. **PDA Rent Allocation (`Op 5 AllocRecord`):** Any payer funds System-program `CreateAccount` CPI to create a
   deterministic PDA (`Target`, `EpochPool`, `AppliedProposal`, or `ReceiptCheckpoint` for `kind ∈ {0, 1, 2, 3}`).
3. **Epoch Pool Opening (`Op 1 InitEpochPool`):** Once `c.slot` enters epoch `e`, anyone snapshots the target's share
   of emissions into `EpochPool(e)`, capping `epochMintCap := floor(budget * weightBps / 10_000) ≤ terminalEpochMint`.
4. **LP Receipt Scoring (`Op 2 SubmitReceipt`):** During epoch `e`, a vault LP signs to checkpoint their vault receipt
   delta `(shares * Δslots) / scoreUnit` into `ReceiptCheckpoint` and `EpochPool.totalScore` (never double-counted).
5. **Reward Minting (`Op 3 ClaimEpoch`):** Once `c.slot ≥ incClaimOpenSlot` (epoch end + claim delay), the receipt
   owner signs to mint `payout = floor(epochScore * epochMintCap / totalScore)` SPL tokens to `destTok` via PDA-signed
   SPL `MintTo` CPI, setting `hasClaimed = 1` and preserving `totalMinted + payout ≤ epochMintCap`.
6. **Governance Parameter Updates & Veto (`Op 4 ApplyGovProposal`, `Op 8 VetoPendingActivation`):** A passed governance
   proposal schedules a delayed mint-bps/weight change (`pendingMintActivateEpoch > curEpoch`), recorded in
   `AppliedProposal` against replay. Before activation, a passed veto cancels the pending change back to `0`.
7. **Rent Reclamation (`Op 6 CloseReceiptCheckpoint`, `Op 7 CloseAppliedProposal`):** Owner closes a claimed checkpoint
   (or anyone closes an `AppliedProposal` past `closeDeadlineSlot`), transferring all lamports to a distinct `dest`
   account and reaping the closed account (`accts' k = none`). Self-drain aliasing (`target == dest`) is rejected.

---

## The Three External Risks

1. **Price Risk:** Emissions are denominated in fixed token units (`terminalEpochMint`, `epochMintCap`) rather than USD
   value. Market price swings of the minted reward token or vault collateral affect real APR outside the program's math.
2. **Keeper Risk:** Opening epoch pools (`Op 1`), submitting receipts before an epoch ends (`Op 2`), claiming rewards
   (`Op 3`), applying/vetoing governance proposals before activation (`Ops 4, 8`), and reclaiming expired rent (`Op 7`)
   rely on LPs or off-chain keepers submitting transactions within the relevant slot windows.
3. **Counterparty Risk:** `IncentivesModule` trusts the pinned `govProg` account layouts (`Proposal` pass/veto flags),
   the pinned `vaultProg` receipt balances (`shares`, `cumShareSlots`), and the SPL `mint` whose authority is `incAuth`.
   If an external governance quorum passes a malicious schedule or a buggy vault inflates shares, `IncentivesModule`
   still strictly enforces `totalMinted ≤ epochMintCap ≤ terminalEpochMint` and single-claim per checkpoint.

---

## Formally Verified Promises (`Audit/Incentives.lean`, `incentives_all_complete`)

Every live opcode `0..8` plus unknown/empty opcodes has a universal theorem AND a paired concrete `*NV` witness:

| # | Op | Promise + `*NV` | Proved Guarantee Over Real `IncentivesModule.dispatch` |
|---|---|---|---|
| 1 | Op 0 | `Op0InitIncentives` (+`NV`) | Fresh cfg writes `INC_CFG_MAGIC`, pins `mint`, frames others (`ix=113`). |
| 2 | Op 1 | `Op1InitEpochPool` (+`NV`) | Sets `epochMintCap ≤ terminalEpochMint`, `totalMinted = 0`, no re-init. |
| 3 | Op 2 | `Op2SubmitReceipt` (+`NV`) | Owner checkpoint adds `Δscore` to pool + chk, rejects unsigned/epoch. |
| 4 | Op 3 | `Op3ClaimEpoch` (+`NV`) | Pays `floor(score*cap/total)`, mints SPL, caps total, rejects `∀cpiH`. |
| 5 | Op 4 | `Op4ApplyGovProposal` (+`NV`) | Passed proposal stamps `applied = 1`, schedules bps, rejects replay. |
| 6 | Op 5 | `Op5AllocRecord` (+`NV`) | Under `∀ cpiH`, `kind ≤ 3`, CPIs target System, rejects bad kind/prog. |
| 7 | Op 6 | `Op6CloseReceiptCheckpoint` (+`NV`) | Owner drain reaps `chk`, pays `dest`, no alias (`AgaveTxBounds`). |
| 8 | Op 7 | `Op7CloseAppliedProposal` (+`NV`) | Post-deadline drain reaps `applied`, credits `dest`, no early/alias. |
| 9 | Op 8 | `Op8VetoPendingActivation` (+`NV`) | Vetoed proposal zeroes pending bps/epoch, rejects unvetoed/mismatch. |
| 10 | `≥9,∅` | `UnknownOpcodeRejects` (+`NV`) | Under `AgaveTxBounds`, empty `ix` or `op ≥ 9` rejects unchanged. |

---

## Executable Real-Entrypoint ABI Suite (`Abi/Incentives.lean`)

23 `#guard` tests run the real compiled `Percolator.IncentivesModule.entrypoint` with `defaultCpiHandler` and real
SHA-256/Ed25519 off-curve PDAs (`incAuthKey` bump 254, target/pool/chk/applied bump 255):
- Op 0 (2), Op 1 (3), Op 2 (2), Op 3 (2, real SPL `MintTo` CPI), Op 4 (2), Op 5 (2, real System CPI),
  Op 6 (3 incl. alias), Op 7 (3 incl. early & alias), Op 8 (2), Op 9 & empty `ix` (2).

---

## Honest Trust Assumptions & Scope Boundaries

1. **`ClockSysvar`:** Agave's Clock sysvar faithfully reports `c.slot`.
2. **Classic SPL Token v1 (`defaultCpiHandler`):** Op 3 positive supply/balance custody is proved under classic SPL
   Token v1 (`splTokenProgId`, `defaultCpiHandler`), matching `IncentivesModule`'s `tokProg.key = splTokenProgId` check.
   Op 3 pre-CPI rejections and Op 5 System-only CPI targets hold universally for **every** `cpiH : VerifyCpiHandler`.
3. **Account Distinctness (`LocalTxSetup` vs `AgaveTxBounds`):** Most universal positive promises assume distinct keys
   in `ms` (`LocalTxSetup.keys`). Alias-rejection clauses (`Op 6`, `Op 7`, and `UnknownOpcodeRejects`) use the weaker
   `AgaveTxBounds` (allowing duplicate keys) so self-drain rejection is non-vacuously proved on aliased metas.
4. **Op 0 Genesis-Target Loop:** `Op0InitIncentives` covers the `ix.size = 113` (`numTargets = 0`) base initialization
   path. Multi-target genesis loops (`ix.size > 113`) are outside `Op0InitIncentives` and use the same `cfg` setup.
5. **Compiler & Runtime TCB:** Lean-to-sBPF lowering, Agave runtime syscalls, and hardware/consensus are outside
   `LeanSVM`.
