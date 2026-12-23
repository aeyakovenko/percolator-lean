# Percolator GovernanceModule Formal Audit Guide (`governance_module.so`)

This audit guide documents the formally verified promises for **`Percolator.GovernanceModule`** — the standalone, non-custodial, coin-weighted `50% + 1` voting & veto program (`governance_module.so`) — stated directly over the **real compiled `Percolator.GovernanceModule.dispatch`** and **`#128` declarative DSL handlers** (`LeanSVM.Svm.Decl`) with **ZERO transitive imports of `Percolator.Core` or `Percolator.Verify`**.

- **Declarative Implementation (`Impl/`, human-audited):**
  - [`Percolator/Governance/Impl/Layout.lean`](Impl/Layout.lean) — Constants, `GErr` error codes, typed `svm_struct` layouts (`GovRealm`, `VoteEscrow`, `GovProposal`, `VoteRecord`), and pure majority arithmetic (`strictMajority`, `strictVetoMajority`, `finalizeEndSlot`).
  - [`Percolator/Governance/Impl/Handlers.lean`](Impl/Handlers.lean) — `#128` DSL handlers (`finalizeProposalHandler : VerifiedHandlerEv`, `vetoProposalHandler : VerifiedHandlerNEv 2`, both `DeclEvent.silent` / 0 CU), `DslLedger.LedgerSpec` escrow liability model (`escrowLedger`), 1-line cross-program read-only consumer contracts (`ProposalPassedContract`, `ProposalVetoedContract`), and canonical meta/ix builders.
  - [`Percolator/GovernanceModule.lean`](../GovernanceModule.lean) — Deployed program dispatcher wiring Op 5 (`FinalizeProposal`) and Op 10 (`VetoProposal`) directly via `dsl_entry` (true `handler = model`, zero dead shadow handlers) and Ops 0 (`Impl/OpenRealm.lean`), 1, 2 (`Impl/Lock.lean`), 3 (`Impl/Propose.lean`), 7 and 9 (`Impl/Close.lean`), alongside the remaining 3 handlers.
  - [`Percolator/Governance/Impl/OpenRealm.lean`](Impl/OpenRealm.lean) — Op 0, one declared `Handler` behind the check of the vault authority's address.
  - [`Percolator/Governance/Impl/Lock.lean`](Impl/Lock.lean) — Ops 1 and 2, each one declared `Handler`: which accounts, which checks, what is written, and the one token transfer.
  - [`Percolator/Governance/Impl/Propose.lean`](Impl/Propose.lean) — Op 3, one declared `Handler` that writes the realm's next number and the new proposal.
  - [`Percolator/Governance/Impl/Close.lean`](Impl/Close.lean) — Ops 7 and 9, each one declared `Handler` followed by the close of the account.
  - [`Percolator/Governance/Impl/GovDsl.lean`](Impl/GovDsl.lean) — `Query`, `Scalar`, and `Writes` stages run by Ops 4, 6 and 8 (signer/writable checks, post-clock arithmetic/checks, and scalar word writes). Account loading (Op 6 uses `parseSlotsFlat` via `unroll_entry_flat`), duplicate checks, PDA derivations, `u32`/`u8`/pubkey copies, close drains, and CPIs stay in `GovernanceModule.lean`.
- **Audit Statements (`Audit/`, human-audited — `Audit/ < Impl/`):**
  - [`Percolator/Governance/Audit/OpenRealm.lean`](Audit/OpenRealm.lean) — the two promises about opening a realm.
  - [`Percolator/Governance/Audit/Lock.lean`](Audit/Lock.lean) — the four promises about locking and unlocking coins.
  - [`Percolator/Governance/Audit/Propose.lean`](Audit/Propose.lean) — the two promises about opening a proposal.
  - [`Percolator/Governance/Audit/Close.lean`](Audit/Close.lean) — the four promises about closing an escrow and a proposal.
  - [`Percolator/Governance/Audit/Governance.lean`](Audit/Governance.lean) — the promises about the other opcodes and about all opcodes together, and the bundle `AllPromises`, in which every promise has a concrete example (`*NV`).
- **Executable Real-Entrypoint ABI Suite (`Abi/`, 48 `#guard`s):**
  - [`Percolator/Governance/Abi/Governance.lean`](Abi/Governance.lean) — Fast `WitnessKit` fixtures (including real off-curve SHA-256/Ed25519 escrow authority PDA `abiEscAuthKey`, bump `255`) executing real `Percolator.GovernanceModule.entrypoint` across Ops 0, 1, 2, 3, 5, 7, 8, 9 and 10, and unknown/empty opcodes.
- **Kernel-Checked Proofs (`Proofs/`, machine-verified, no human read needed):**
  - [`Percolator/Governance/Proofs/GovDslEq.lean`](Proofs/GovDslEq.lean) — Written by ripsolve `port.sh`: each of the Op 4, 6 and 8 handlers equals its text before the port (`656b67c0`), for every input and state.
  - [`Percolator/Governance/Proofs/Helpers.lean`](Proofs/Helpers.lean) & [`GovernanceHelpers.lean`](Proofs/GovernanceHelpers.lean) — Exact `dsl_entry` identities, byte-level `patchPassedWord0`/`splAmount` bridge, `derivePda_ok`, `commit_slot_frame`, and `commit_spl_slot_facts`.
  - [`Percolator/Governance/Proofs/Governance.lean`](Proofs/Governance.lean) — Exact `↔` proofs for Op 5 (`FinalizeProposalIff`) and Op 10 (`VetoProposalIff`), and unknown/empty opcode rejection.
  - [`Percolator/Governance/Proofs/Lock.lean`](Proofs/Lock.lean) & [`LockWorks.lean`](Proofs/LockWorks.lean), [`LockPromises.lean`](Proofs/LockPromises.lean) — The four lock and unlock promises. [`OldWords.lean`](Proofs/OldWords.lean) says them in the words of the older proofs.
  - [`Percolator/Governance/Proofs/Propose.lean`](Proofs/Propose.lean) — The two promises about opening a proposal.
  - [`Percolator/Governance/Proofs/OldSteps.lean`](Proofs/OldSteps.lean) & [`OldLockFacts.lean`](Proofs/OldLockFacts.lean) — What those promises say in the older one-transaction model (`runGov`), which the promises about all opcodes still use.
  - [`Percolator/Governance/Proofs/OpenRealm.lean`](Proofs/OpenRealm.lean) & [`OldRealmFacts.lean`](Proofs/OldRealmFacts.lean) — The two promises about opening a realm, and what they say in the older model.
  - [`GovernanceOp4CastVote.lean`](Proofs/GovernanceOp4CastVote.lean), [`GovernanceOp6Alloc.lean`](Proofs/GovernanceOp6Alloc.lean), & [`GovernanceOpsClose.lean`](Proofs/GovernanceOpsClose.lean) — What successful Ops 4, 6 and 8 did.
  - [`Percolator/Governance/Proofs/Close.lean`](Proofs/Close.lean) & [`OldCloseFacts.lean`](Proofs/OldCloseFacts.lean) — The four promises about the closes, and what they say in the older model.
  - [`Percolator/Governance/Proofs/GovernanceEscrowBytes.lean`](Proofs/GovernanceEscrowBytes.lean) & [`GovernanceEscrowLedger.lean`](Proofs/GovernanceEscrowLedger.lean) — Full-op (0–10 + unknown) assembly proving `EscrowBytesOnlyOwnerOrVoteLock` and `EscrowGenesisAndPreservation`.
  - [`Percolator/Governance/Proofs/GovernanceKernelWitnesses.lean`](Proofs/GovernanceKernelWitnesses.lean) & [`GovernanceNV.lean`](Proofs/GovernanceNV.lean) — Paired 1-to-1 concrete `*NV` witnesses + master theorem `audit_complete : Percolator.Governance.Audit.AllPromises` + namespace hygiene & `#print axioms` checks.

---

## Impl Checklist (All 11 Opcodes of `GovernanceModule`)

Physical program-ID isolation: `GovernanceModule` holds **ZERO mint authority** and **ZERO treasury custody**. Its only SPL Token CPI is `TransferChecked` between a voter and the realm's single pinned `escrowVault` (mint has `freeze_authority == None`). Consumers such as `IncentivesModule` read finalized `GovProposal` accounts read-only via `ProposalPassedContract` / `ProposalVetoedContract` and never call into `GovernanceModule` or `Percolator.Core`.

| Op | Instruction | Implementation Style | CPIs | Status |
|---|---|---|---|---|
| 0 | `InitGovRealm` | Declared `Handler` behind an address check (`Impl/OpenRealm.lean`) | None | Both promises of `Audit/OpenRealm.lean` proved; genesis solvency (`EscrowGenesisAndPreservation.1`) proved |
| 1 | `LockVoteCoins` | Declared `Handler` (`Impl/Lock.lean`) | SPL `TransferChecked` (voter-signed) | All four promises of `Audit/Lock.lean` proved; solvency preservation proved |
| 2 | `UnlockVoteCoins` | Declared `Handler` (`Impl/Lock.lean`) | SPL `TransferChecked` (PDA-signed `["govv", realm, bump]`) | As Op 1 |
| 3 | `CreateProposal` | Declared `Handler` (`Impl/Propose.lean`) | None | Both promises of `Audit/Propose.lean` proved; escrow immutability & solvency preservation proved |
| 4 | `CastVote` | Mixed `Query`/`Scalar`/`Writes` (`GovDsl.lean`) + `SolanaM` (`checkPdaKey`) | None | Canonical `VoteRecord` PDA `["govr", prop, voter]`; preserves `magic`, `realm`, `owner`, `amount` with monotonic `e0.unlockSlot ≤ e'.unlockSlot`, and preserves escrow solvency |
| 5 | `FinalizeProposal` | **`#128` DSL `VerifiedHandlerEv` + `dsl_entry` (`DeclEvent.silent`)** | None | **100% `handler = model`:** exact `↔` spec (`FinalizeProposalIff`), strict majority `2 * yes > max(snapshot, live)` within `slot < endSlot + period`, sets `passed := 1` |
| 6 | `AllocVoteRecord` | Mixed `parseSlotsFlat`/`Query` (`GovDsl.lean`) + `SolanaM` (`derivePda`) | System Program only | Permissionless canonical `VoteRecord` allocation; escrow immutability & solvency preservation proved |
| 7 | `CloseVoteEscrow` | Declared `Handler` that closes (`Impl/Close.lean`) | None | Both promises of `Audit/Close.lean` proved; escrow exclusivity & solvency preservation proved |
| 8 | `CloseVoteRecord` | Mixed `Query`/`Scalar` (`GovDsl.lean`) + `SolanaM` (`checkPdaKey`) | None | Voter-signed rent reclaim after proposal voting closes (`DEAD_MAGIC` tombstone), or once the proposal account is no longer program-owned (purged, even if re-funded with lamports); escrow immutability & solvency preservation proved |
| 9 | `CloseProposal` | Declared `Handler` that closes (`Impl/Close.lean`) | None | Both promises of `Audit/Close.lean` proved; escrow immutability & solvency preservation proved |
| 10 | `VetoProposal` | **`#128` DSL `VerifiedHandlerNEv 2` + `dsl_entry` (`DeclEvent.silent`)** | None | **100% `handler = model`:** exact `↔` spec (`VetoProposalIff`), atomic 2-target flip (`vetoProp.passed := 1`, `origProp.passed := 2`) |
| `≥ 11` / empty | Unknown / empty ix | `GovernanceModule.dispatch` | None | Universally proved to abort with `GErr.badOp` / `Err.invalidInstructionData` and zero account mutation |

---

## Audited Promises & Paired 1-to-1 Non-Vacuity Witnesses (`AllPromises`)

Master theorem: `Percolator.Governance.Proofs.audit_complete : Percolator.Governance.Audit.AllPromises`.

| # | Scope | Universal Promise (`Audit/Governance.lean`) | Paired Witness (`*NV`) | Plain-English Guarantee |
|---|---|---|---|---|
| 1 | Op 5 `FinalizeProposal` | `FinalizeProposalIff` | `FinalizeProposalIffNV` | Under `GovTxBounds`, exact `↔` characterization of Op 5 acceptance (`govOk = true ↔` writable, owner/size/magic, `p0.realm = realm`, `r0.mint = mint`, `actionKind ≠ 3`, `passed = 0`, `slot < endSlot + period < 2^64`, `max(snapshot, live) < 2 * yes`), zero mutation on reject, and (when `pA.lamports ≠ 0`) committed `ProposalPassedContract` transition (`passed := 1`) + frame on pass. |
| 2 | Op 10 `VetoProposal` | `VetoProposalIff` | `VetoProposalIffNV` | Under `GovTxBounds`, exact `↔` characterization of Op 10 acceptance (`govOk = true ↔` both writable, owner/size/magic, `vpKind = 3`, `opKind ≠ 3`, `vp.targetKey = origProp`, `vp.passed = 0`, `op.passed = 1`, `slot < vetoEndSlot + period < 2^64`, `strictVetoMajority`), zero mutation on reject, and (when both proposals have `lamports ≠ 0`) committed atomic 2-target flip + frame on pass. |
| 3 | Dispatch | `GovernanceRejectsUnknownOpcode` | `GovernanceRejectsUnknownOpcodeNV` | Empty instruction data (`ix.size = 0`) and every opcode `≥ 11` reject with zero account mutation. |
| 4 | All Ops 0–10 + unknown | `EscrowBytesOnlyOwnerOrVoteLock` | `EscrowBytesOnlyOwnerOrVoteLockNV` | Across ALL GovernanceModule opcodes (0–10 + unknown), a live `VoteEscrow`'s bytes never change unless its owner signed (`e0.owner ∈ sg`) via `Lock` (Op 1), `Unlock` (Op 2), `Close` (Op 7, empty & unlocked), or `CastVote` (Op 4, preserving `magic`, `realm`, `owner`, and `amount` with monotonic `e0.unlockSlot ≤ e'.unlockSlot`). |
| 5 | Genesis + All Ops 0–10 | `EscrowGenesisAndPreservation` | `EscrowGenesisAndPreservationNV` | (1) Genesis: under `GovTxBounds`, passing Op 0 (`InitGovRealm`) with funded realm & vault (`lamports ≠ 0`), non-native vault (`splIsNative = 0`), and zero initial escrow contributions (`∀ k, escrowContrib ... = 0`) establishes `RealmEscrowSolvent`. (2) Preservation: EVERY GovernanceModule op (0–10 + unknown) under `GovTxBounds`, `escAuth ∉ sg`, and `NoEscrowPdaCollision` (no distinct `GovRealm`-shaped account in `ms` with matching owner, size, and `GOV_REALM_MAGIC` colliding on `escAuth`) preserves `RealmEscrowSolvent` (`SPL(realm.escrowVault) ≥ Σ live escrow.amount`). Witness directly instantiates both `.1` (Genesis) and `.2` (Preservation). |
| 6 | Ops 1 and 2 `LockVoteCoins`, `UnlockVoteCoins` | `LockPromises` (`Audit/Lock.lean`) | `LockPromisesNV` | (1) A lock that succeeds moves exactly the amount from the voter's token account into the vault of the realm and adds it to the voter's escrow; nothing else changes. (2) An unlock that succeeds was signed by the owner after the lock ended, and pays exactly the amount, which the escrow held; nothing else changes. (3) A voter can always lock coins that they own. (4) When the lock is over, the owner can always take out any part of the escrow. (3) and (4) assume what SPL Token asks for (`SplTransferFacts`). (1) and (2) also say that the only call of another program is one transfer by SPL Token. Each op takes exactly the accounts that it names. |
| 7 | Op 3 `CreateProposal` | `ProposePromises` (`Audit/Propose.lean`) | `ProposePromisesNV` | (1) Exactly when a proposal can be opened: anyone can, at any time, in an unused account of this program that signs, for one of the four kinds that exist. The instruction takes exactly three accounts. (2) The new proposal holds exactly what the instruction says, has no votes, and can be voted on for the whole voting period of its realm. Its number is the next one of the realm. Nothing else changes and no other program is called. |
| 8 | Op 0 `InitGovRealm` | `OpenRealmPromises` (`Audit/OpenRealm.lean`) | `OpenRealmPromisesNV` | (1) Exactly when a realm can be opened: an unused account of this program that signs, a mint without freeze authority, a voting period above 0, and a vault that only this program can move coins out of. The vault has no delegate and no close authority, is not wrapped SOL, and belongs to an address that is different for every realm. The instruction takes exactly four accounts. (2) The new realm holds what was given, and its first proposal gets the number 0. Nothing else changes and no other program is called. |
| 9 | Op 7 `CloseVoteEscrow` and Op 9 `CloseProposal` | `ClosePromises` (`Audit/Close.lean`) | `ClosePromisesNV` | (1) Exactly when an escrow can be closed: its owner signs, it holds no coins, and its lock is over. (2) Its rent goes to the owner. (3) Exactly when a proposal can be closed, by anybody: it can no longer pass, or it is a veto whose time is over. One that passed never closes, also not after a veto. (4) Who closes it says who receives the rent. The closed address holds nothing afterwards, nothing else changes, and no other program is called. |

---

## Certified Binary, LiteSVM & Axiom Verification Summary

- **Certified sBPF v3 Binary (`build/governance_module.so`):**
  - Size: `31,192` bytes (`.text`: `30,856` B, `.rodata`: `0` B, `3,857` instructions, `0` heap bytes)
  - Strict compiler certification: `validateLowerProgramABICursorScratch = true`, `certifyLoweredProg = true`, `validateOptProgram = true` (`146` verified pass steps), `validateProgramRefinement = true` (`0` unverified peephole rewrites)
  - SHA-256: `49699283189b493a3f52c0b4319082b1f50d8fd70f739ded7e5ac138aaa6a346` (pinned in `Percolator/Verify/TypedCertifiedGovernanceModule.lean`)
- **LiteSVM Integration Tests (`svm-runner`):**
  - `boring_79_governance_veto_pending_activation` — **PASS** against the exact certified `governance_module.so` (`49699283...`) + `incentives_module.so` (`95884637...`) pair.
  - `boring_79` also covers Op 8 `CloseVoteRecord` after Op 9 purges the proposal and its address is re-funded with `890,880` lamports: the record's rent reaches `dest`.
  - `boring_86_incentives_submit_watermark_protection` — **PASS** against the exact certified pair.
- **Executable Real-Entrypoint ABI Suite (`Percolator/Governance/Abi/Governance.lean`):**
  - `48` `#guard` assertions covering Op 0 Genesis (3), Op 7 (6), Op 9 (5), Op 3 (4), Op 5 (4), Op 10 (3), Op 2 with real off-curve SHA-256/Ed25519 PDA SPL `TransferChecked` (6, incl. wrong-owner err 711), Op 1 exact-credit & SPL transfer (4), unknown/empty dispatch (2), Op 8 reclaim against a dust-funded purged proposal plus the live-proposal rejection (4), and concrete post-state mutations on `GovProposal.passed` and SPL vault/destination balances (4).
- **Axiom & Hygiene Audit (`#print axioms` + `LeanSVM.Verify.Hygiene.auditNamespace`):**
  - `Percolator.Governance.Proofs.audit_complete` depends strictly on `[propext, Classical.choice, Quot.sound]` (`0` `sorry`, `0` `admit`, `0` `native_decide`, `0` `bv_decide`, `0` `Lean.ofReduceBool`, `0` `Lean.trustCompiler`).
  - Zero transitive imports of `Percolator.Core` or `Percolator.Verify` anywhere under `Percolator/Governance/`.

---

## Audit Surface LOC Summary

| Layer | Files | Total Lines | Code LOC | Role |
|---|---|---|---|---|
| `Impl/` | `Layout.lean`, `Handlers.lean`, `OpenRealm.lean`, `Lock.lean`, `Propose.lean`, `Close.lean`, `GovDsl.lean` | 920 | 655 | Human-audited: layouts, declared handlers, consumer contracts, the stages of the opcodes that are not one declared handler yet |
| `ProgImpl` | `GovernanceModule.lean` | 275 | 176 | Deployed dispatcher (declared handlers for Ops 0, 1, 2, 3, 5, 7, 9 and 10, and 3 staged handlers) |
| `Audit/` | `OpenRealm.lean`, `Lock.lean`, `Propose.lean`, `Close.lean`, `Governance.lean` | 524 | 325 | Human-audited promises, each with a concrete example (**`Audit / Impl = 0.50x`** code LOC) |
| `Abi/` | `Abi/Governance.lean` | 357 | 273 | 48 executable real-entrypoint `#guard` tests |
| `Proofs/` | 22 files | 9,819 | 9,129 | Machine-verified proofs, no human read required |

---

## Trusted Base (Named Assumptions)

1. **`AgaveTxBounds` & Account Distinctness (`GovTxBounds`):** Transactions obey Solana serialized-input bounds (`metas.length ≤ 255`, 64-bit address arithmetic) with distinct account keys across `ms`.
2. **`ClockSysvar`:** The Solana Clock sysvar faithfully reports `c.slot`.
3. **Classic SPL Token v1 (`defaultCpiHandler`):** `runGov` / `govOk` model classic SPL Token v1 `TransferChecked` and System program CPIs under `defaultCpiHandler`.
4. **Off-Curve Escrow PDA Collision Resistance (`NoEscrowPdaCollision`):** No distinct live `GovRealm` account in `ms` SHA-256 collides with `realmKey`'s escrow authority PDA `escAuth` under `TAG_GOV_ESCROW`, and `escAuth ∉ sg`.
5. **Compiler & Runtime TCB:** Lean 4 kernel (`[propext, Classical.choice, Quot.sound]`), `lean-svm` certified sBPF v3 lowering (`validateProgramRefinement = true`), and Agave/Solana runtime execution.

---

## Honest Known Gaps & Future Scope

1. **Handlers Not Yet Whole on the `#128` DSL (`#274`):** Ops 0, 1, 2, 3, 5 and 10 are whole DSL handlers. Ops 4 and 6–9 run their guard checks (including signer/writable checks), reads, post-clock `Scalar` checks/arithmetic, and scalar `Writes` batches on `#128` DSL (`GovDsl.lean`), and Op 6 uses `parseSlotsFlat` via `unroll_entry_flat`. Duplicate checks in original first-failure order, PDA derivations (`derivePda`/`checkPdaKey`), `u32`/`u8`/pubkey copies, close drains (`resolveDrainDest`/`drainClosedAccount`), and CPIs stay in `GovernanceModule.lean`. [`Proofs/GovDslEq.lean`](Proofs/GovDslEq.lean) proves the other changed handlers/helpers strictly `same` as their text at `656b67c0`. That file is written by `port.sh`, so it is over the usual line-length and file-size limits.
2. **External-Program / Multi-Tx Trace Composition:** `EscrowGenesisAndPreservation` proves Genesis from Op 0 and single-step preservation across EVERY GovernanceModule opcode (0–10 + unknown) on arbitrary real `Chain` states; lifting this into an interleaved `ChainTrace` with arbitrary external Solana programs (using `externalTx_pda_vault_non_debit` for unsolicited SPL donations and Agave foreign-owner non-interference) is clean follow-on work.
3. **Token-2022 Extensions:** `InitGovRealm` takes only classic 82-byte mints (`freeze_authority == None`) and 165-byte token accounts of SPL Token; Token-2022 mints with transfer fees or hooks are rejected by design.
