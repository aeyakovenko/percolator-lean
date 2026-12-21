# IncentivesModule Formal Audit Guide

This audit guide documents the formally verified guarantees for **`Percolator.IncentivesModule`** -- the epoch-based
SPL reward-minting and governance-parameterized emissions companion program -- stated directly over the **real compiled
`Percolator.IncentivesModule.dispatch`** and **`Percolator.IncentivesModule.entrypoint`** (certified sBPF ELF:
`38680` bytes, SHA-256 `4fc407a4b1f345e4b75f1a47e54785d0bbde15d1c88465f23157016cbc02b8e5`).

- **Audit Statements (READ THIS -- 597L, zero proof/verify/core imports):**
  [`Percolator/Incentives/Audit/Incentives.lean`](Audit/Incentives.lean) (`IncentivesAllPromises`)
- **Executable ABI Suite (24 real-entrypoint `#guard`s, all opcodes `0..8` + rejects):**
  [`Percolator/Incentives/Abi/Incentives.lean`](Abi/Incentives.lean)
- **Kernel-Checked Proofs (machine-verified, strictly `[propext, Classical.choice, Quot.sound]`):**
  - [`IncentivesHelpers.lean`](Proofs/IncentivesHelpers.lean) -- shared dispatch/frame kit
  - [`IncentivesPdaBind.lean`](Proofs/IncentivesPdaBind.lean) -- canonical SHA-256 PDA & identity-field bridges
  - [`IncentivesAdmin.lean`](Proofs/IncentivesAdmin.lean) -- Ops `0, 1, 4` + Unknown
  - [`IncentivesClose.lean`](Proofs/IncentivesClose.lean) -- Ops `6, 7, 8` (drain, alias, veto)
  - [`IncentivesLiveCap.lean`](Proofs/IncentivesLiveCap.lean) -- live-chain `GlobalIssuanceCap` + 2-target `*NV`
  - [`IncentivesAdminNV.lean`](Proofs/IncentivesAdminNV.lean) -- Half 1 `*NV`s + `incentives_admin_complete`
  - [`IncentivesOp5SysCpi.lean`](Proofs/IncentivesOp5SysCpi.lean) -- System Allocate/Assign CPI kit
  - [`IncentivesOp5Custody.lean`](Proofs/IncentivesOp5Custody.lean) -- Op `5` custody, signer, frame
  - [`IncentivesClaim.lean`](Proofs/IncentivesClaim.lean) -- Ops `2, 5` universal proofs
  - [`IncentivesClaimOp3.lean`](Proofs/IncentivesClaimOp3.lean) -- Op `3` SPL MintTo CPI
  - [`IncentivesCpiFwdHelpers.lean`](Proofs/IncentivesCpiFwdHelpers.lean) -- CPI forward kit
  - [`IncentivesOp2NV.lean`](Proofs/IncentivesOp2NV.lean) -- Op `2` `*NV` witness
  - [`IncentivesOp3NV.lean`](Proofs/IncentivesOp3NV.lean) -- Op `3` SPL MintTo `*NV` witness
  - [`IncentivesOp5Alloc.lean`](Proofs/IncentivesOp5Alloc.lean) -- Op `5` PDA prefix unpack
  - [`IncentivesOp5Step1.lean`](Proofs/IncentivesOp5Step1.lean) -- Op `5` System Allocate CPI
  - [`IncentivesOp5NV.lean`](Proofs/IncentivesOp5NV.lean) -- Op `5` funded Transfer+Assign `*NV`
  - [`IncentivesClaimNV.lean`](Proofs/IncentivesClaimNV.lean) -- Half 2 `*NV` aggregator
  - [`Incentives.lean`](Proofs/Incentives.lean) -- master `incentives_all_complete` + audit

---

## Reading Lean as a Rust Engineer (90-Second Primer)

Only [`Audit/Incentives.lean`](Audit/Incentives.lean) and [`IncentivesModule.lean`](../IncentivesModule.lean) require
human review. Lean's small kernel verifies every file in `Proofs/` under standard axioms only (`0` `sorry`, `0` `admit`,
`0` `native_decide`):

| Lean syntax | Rust mental model |
|---|---|
| `def MyPromise : Prop := ...` | Formal specification type (compile-time invariant claim). |
| `theorem p : MyPromise := ...` | Kernel-checked proof that `MyPromise` holds for all quantified inputs. |
| `incOk c pid ms sg ix = true → P` | **Backward guarantee:** whenever `dispatch` returns `Ok(())`, `P` holds. |
| `Bad → incRejects c pid ms sg ix` | **Forward reject:** whenever `Bad` holds, `dispatch` errors & leaves `c` intact. |
| `incDispatchWith ... cpiH` | Real `dispatch` parameterized over **any** CPI handler `cpiH`. |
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

1. **Bootstrap (`Op 0 InitWithGenesisTargets`):** Deployer signs a fresh `IncentiveConfig` account (`cfg.key ∈ sg`),
   pins classic SPL `mint` (whose mint authority is PDA `["incm", cfg.key]` and freeze authority is `None`),
   `govProgram`, `govRealm`, and birth schedule (`initEpochMint`, `rampStep`, `terminalEpochMint`, `epochLenSlots ≥ 2`,
   `activationDelayEpochs ≥ 1`, `maxTargets`), with `weightReserve = 0` at `ix.size = 113` (or genesis targets).
2. **PDA Rent Allocation (`Op 5 AllocRecord`):** Any payer funds and initializes a canonical PDA (`EpochPool`,
   `ReceiptCheckpoint`, `AppliedProposal`, or `IncentiveTarget` for `kind ∈ {0, 1, 2, 3}`) via System-program CPIs
   only: `Transfer` (when `lamports > 0`, requiring `payer.key ∈ sg`), `Allocate`, and `Assign` to `pid`.
3. **Epoch Pool Opening (`Op 1 InitEpochPool`):** During epoch `e = (c.slot - genesisSlot) / epochLenSlots`, anyone
   snapshots `epochMintCap := floor(floor(base * bps / 10_000) * w / 10_000)` with `w ≤ tgtBound` and `totalMinted = 0`.
4. **LP Receipt Scoring (`Op 2 SubmitReceipt`):** Before `claimOpenSlot = epochEnd + epochLenSlots / 2`, a receipt
   owner signs to score `delta = floor(activeShares(shares, pendingShares) * uncountedSlots / epochLenSlots)` into
   `ReceiptCheckpoint.epochScore` and `EpochPool.totalScore`, advancing `lastCountedSlot` strictly past credited slots.
5. **Reward Minting (`Op 3 ClaimEpoch`):** Once `c.slot ≥ claimOpenSlot`, the receipt owner signs to mint
   `payout = floor(epochScore * epochMintCap / totalScore)` SPL tokens to `destTok` via PDA-signed SPL `MintTo` CPI,
   setting `hasClaimed = 1` and preserving `totalMinted + payout ≤ epochMintCap ≤ terminalEpochMint`.
6. **Governance Timelock & Veto (`Op 4 ApplyGovProposal`, `Op 8 VetoPendingActivation`):** A passed governance proposal
   (`applied = 0`, before `applyDeadline`) stamps `applied = 1`, sets `pending = p0.newValue` at exact
   `activateEpoch = cur + activationDelayEpochs`, and conserves `cfg.weightReserve ≤ 10_000`. Before activation, a
   vetoed proposal (`passed = 2`) cancels the pending change back to `0` and releases its `weightReserve`.
7. **Rent Reclamation (`Op 6 CloseReceiptCheckpoint`, `Op 7 CloseAppliedProposal`):** Owner closes a claimed/forfeited
   checkpoint (or anyone closes an `AppliedProposal` at/past `applyDeadline`), crediting all lamports to distinct `dest`
   and reaping the closed account (`accts' k = none`). Self-drain aliasing (`target == dest`) is rejected.

---

## The Three External Risks

1. **Price Risk:** Emissions are denominated in fixed token units (`terminalEpochMint`, `epochMintCap`) rather than USD
   value. Market price swings of the minted reward token or underlying collateral affect real APR outside program math.
2. **Keeper Risk:** Opening pools (`Op 1`), submitting receipts before `claimOpenSlot` (`Op 2`), claiming rewards
   (`Op 3`), applying/vetoing governance proposals (`Ops 4, 8`), and reclaiming rent (`Op 7`) rely on LPs or keepers
   submitting transactions within the relevant slot windows.
3. **Counterparty Risk:** `IncentivesModule` trusts pinned `govProgram`/`govRealm` proposal flags, per-target
   `receiptProgram` account fields (`shares`, `pendingShares`, `startSlot`, `reqSlot`), and the SPL `mint`. Even if
   external governance schedules max weights or a receipt program inflates shares, `GlobalIssuanceCap` proves over
   live chain accounts of any `(cfgKey, epoch)` (`cfg` and pairs `(tp.1, tp.2) ∈ pools` with distinct target keys
   `(pools.map Prod.fst).Nodup`, live on `c`, owned by `pid`, at canonical `["inct", cfgKey, t.targetKey]` /
   `["incp", tp.1, epoch]` PDAs, with `t.cfg = cfgKey`, `p.cfg = cfgKey`, `p.epoch = epoch`, `p.target = tp.1`,
   lifecycle cap `p.epochMintCap ≤ base * tgtBound t / 10_000` established by Op 1 and immune to subsequent Op 4 `bps`
   updates, `p.totalMinted ≤ p.epochMintCap` maintained by Op 3, and `Σ tgtBound ≤ cfg.weightReserve ≤ BPS_DEN`
   established at birth by Op 0 and conserved by Ops 4 & 8) that unconditionally
   `Σ p.epochMintCap ≤ base ≤ cfg.terminalEpochMint` and `Σ p.totalMinted ≤ base ≤ cfg.terminalEpochMint`; whenever
   `bps ≤ BPS_DEN` (`10_000`) and each pool's stored cap also satisfies the current-schedule opening snapshot
   `p.epochMintCap ≤ budget * effW / 10_000`, both sums are tightly bounded by `budget := base * bps / 10_000 ≤ base`. Paired with live 2-target PDA witness `GlobalIssuanceCapNV`;
   `Op 3` enforces single-claim per checkpoint.

---

## Formally Verified Promises (`Audit/Incentives.lean`, `incentives_all_complete`)

Every live opcode `0..8`, live-chain `GlobalIssuanceCap`, and unknown/empty opcodes have a universal promise paired
with concrete `*NV` witnesses (12 `*NV` witnesses across all 11 rows, including dedicated Kind-2 + Kind-0 Op 4 `*NV`s,
with `isCanonicalIncPda` binding both `tryFindPda` canonicality and exact SHA-256 `pdaDerive`):

| # | Op | Promise | NV | Proved Guarantee Over Real `IncentivesModule.dispatch` |
|---|---|---|---|---|
| 1 | Op 0 | `Op0InitIncentives` | `*NV` | Bwd: signer, `["incm",cfg]` PDA mint auth, `reserve=0`, frame. Fwd reject. |
| 2 | Op 1 | `Op1InitEpochPool` | `*NV` | Bwd: `t0.cfg`, `["incp"]` PDA, `p'.cfg/ep/tgt`, `cap≤base*bnd/1e4`. Fwd. |
| 3 | Op 2 | `Op2SubmitReceipt` | `*NV` | Bwd: `t0/p0` cfg/tgt, `["inct"]/["incc"]` PDAs, `k'.cfg/rcpt`, `delta`. |
| 4 | Op 3 | `Op3ClaimEpoch` | `*NV` | Bwd: exact payout, SPL supply+dest custody, frame. Fwd `∀cpiH` reject. |
| 5 | Op 4 | `Op4ApplyGovProposal` | `2*NV` | Bwd: `["inca"]` PDA, K0 `["inct"]` PDA & `t'` fields, reserve (K2+K0). |
| 6 | Op 5 | `Op5AllocRecord` | `*NV` | `∀cpiH` System CPI + reject. `defaultCpiHandler`: signer, lamports, frame. |
| 7 | Op 6 | `Op6CloseReceiptCheckpoint` | `*NV` | Bwd: drain+reap+frame. Fwd: unsigned/early + `AgaveTxBounds` alias. |
| 8 | Op 7 | `Op7CloseAppliedProposal` | `*NV` | Bwd: drain+reap+frame. Fwd: early/mismatch + `AgaveTxBounds` alias. |
| 9 | Op 8 | `Op8VetoPendingActivation` | `*NV` | Bwd: zeroes pending, conserves reserve & `tgt`, frame. Fwd reject. |
| 10 | All | `GlobalIssuanceCap` | `*NV` | Live-chain `(c,pid,cfg,ep,pools)`: lifecycle `≤base≤term` + snap `≤budget`. |
| 11 | `≥9,∅` | `UnknownOpcodeRejects` | `*NV` | Fwd (`AgaveTxBounds`): empty `ix` or `op ≥ 9` rejects unchanged. |

---

## Executable Real-Entrypoint ABI Suite (`Abi/Incentives.lean`)

24 `#guard` tests run the real compiled `Percolator.IncentivesModule.entrypoint` with `defaultCpiHandler` and real
SHA-256/Ed25519 off-curve PDAs (`incAuthKey` bump 254, target/pool/chk/applied bump 255):
- Op 0 (2), Op 1 (3), Op 2 (2), Op 3 (2, real SPL `MintTo` CPI), Op 4 (2), Op 5 (3, funded Transfer+Allocate+Assign
  `1_000_000` lamports + unsigned + bad-kind), Op 6 (3 incl. alias), Op 7 (3 incl. early & alias), Op 8 (2), Op 9/∅ (2).

---

## Honest Trust Assumptions & Scope Boundaries

1. **Backward vs Forward Scope:** Positive state transitions are **backward** (`incOk → post`), proving that every
   succeeding execution satisfies all safety, custody, conservation, and frame invariants. Explicit negative clauses
   (unsigned, wrong epoch, expired, replay, bad kind, alias, unknown op) are **forward** (`Bad → incRejects`), and
   paired `*NV` concrete witnesses rule out vacuous `False → P` on every opcode.
2. **`ClockSysvar`:** Agave's Clock sysvar faithfully reports `c.slot`.
3. **Classic SPL Token v1 & System Program (`defaultCpiHandler`):** Op 3 SPL custody and Op 5 Transfer/Allocate/Assign
   custody & frame hold under `defaultCpiHandler`. Op 3 pre-CPI rejections and Op 5 System-only CPI targets hold
   universally for **every** `cpiH : VerifyCpiHandler`.
4. **Account Distinctness (`LocalTxSetup` vs `AgaveTxBounds`):** Positive ops assume distinct keys (`LocalTxSetup`).
   Alias-reject (`Op 6`, `Op 7`) and `UnknownOpcodeRejects` use weaker `AgaveTxBounds` (allowing duplicate keys).
5. **Op 0 Genesis-Target Loop:** `Op0InitIncentives` covers the `ix.size = 113` (`weightReserve = 0`) base path.
   Multi-target genesis loops (`ix.size > 113`) are outside `Op0InitIncentives` and share `handleInitIncentives`.
6. **Compiler & Runtime TCB:** Lean-to-sBPF lowering, Agave runtime syscalls, and consensus lie outside `LeanSVM`.
