# Percolator GovernanceModule Formal Audit Guide (`governance_module.so`)

This audit guide documents the formally verified promises for **`Percolator.GovernanceModule`** — the standalone, non-custodial, coin-weighted `50% + 1` voting & veto program (`governance_module.so`) — stated directly over the **real compiled `Percolator.GovernanceModule.dispatch`** and **`#128` declarative DSL handlers** (`LeanSVM.Svm.Decl`) with **ZERO transitive imports of `Percolator.Core`**.

- **Declarative Implementation (`Impl/`, human-audited):**
  - [`Percolator/Governance/Impl/Layout.lean`](Impl/Layout.lean) — Constants, `GErr` error codes, typed `svm_struct` layouts (`GovRealm`, `VoteEscrow`, `GovProposal`, `VoteRecord`), and pure majority arithmetic (`strictMajority`, `strictVetoMajority`, `finalizeEndSlot`).
  - [`Percolator/Governance/Impl/Handlers.lean`](Impl/Handlers.lean) — `#128` DSL handlers (`finalizeProposalHandler : VerifiedHandlerEv`, `vetoProposalHandler : VerifiedHandlerNEv 2`, both `DeclEvent.silent` / 0 CU), `DslLedger.LedgerSpec` escrow liability model (`escrowLedger`), 1-line cross-program read-only consumer contracts (`ProposalPassedContract`, `ProposalVetoedContract`), and canonical meta/ix builders.
  - [`Percolator/GovernanceModule.lean`](../GovernanceModule.lean) — Deployed program dispatcher wiring Op 5 (`FinalizeProposal`) and Op 10 (`VetoProposal`) directly via `dsl_entry` (true `handler = model`, zero dead shadow handlers) alongside the remaining 9 handlers.
- **Audit Statements (`Audit/`, human-audited — `Audit/ < Impl/`):**
  - [`Percolator/Governance/Audit/Governance.lean`](Audit/Governance.lean) — 7 universal protocol promises + 7 paired 1-to-1 concrete outer-existential (`∃`) `*NV` witnesses bundled in `@[irreducible] def AllPromises`, stated over `AgaveTxBounds`, `DslLedger.LedgerSpec`, and real `GovernanceModule.dispatch`.
- **Executable Real-Entrypoint ABI Suite (`Abi/`, 18 `#guard`s):**
  - [`Percolator/Governance/Abi/Governance.lean`](Abi/Governance.lean) — Fast `WitnessKit` fixtures (including real off-curve SHA-256/Ed25519 escrow authority PDA `abiEscAuthKey`, bump `255`) executing real `Percolator.GovernanceModule.entrypoint`.
- **Kernel-Checked Proofs (`Proofs/`, machine-verified, no human read needed — all `<= 1,200L`):**
  - [`Percolator/Governance/Proofs/Helpers.lean`](Proofs/Helpers.lean) — Exact `dsl_entry` identities, byte-level `patchPassedWord0`/`splAmount` bridge, dispatch routing, `Outcome` theorems, and DSL eval extractors.
  - [`Percolator/Governance/Proofs/Governance.lean`](Proofs/Governance.lean) — Universal proofs of all 7 protocol promises directly from `VerifiedHandlerEv.verify_prefix`, `VerifiedHandlerNEv.verify_prefix`, `DslLedger`, and `GovernanceModule.dispatch`.
  - [`Percolator/Governance/Proofs/GovernanceNV.lean`](Proofs/GovernanceNV.lean) — Paired 1-to-1 concrete `*NV` witnesses + master theorem `audit_complete : Percolator.Governance.Audit.AllPromises` + namespace hygiene & `#print axioms` checks.

---

## Impl Checklist (All 11 Opcodes of `GovernanceModule`)

Physical program-ID isolation: `GovernanceModule` holds **ZERO mint authority** and **ZERO treasury custody**. Its only SPL Token CPI is `TransferChecked` between a voter and the realm's single pinned `escrowVault` (mint has `freeze_authority == None`). Consumers such as `IncentivesModule` read finalized `GovProposal` accounts read-only via `ProposalPassedContract` / `ProposalVetoedContract` and never call into `GovernanceModule` or `Percolator.Core`.

| Op | Instruction | Implementation Style | CPIs | Status |
|---|---|---|---|---|
| 0 | `InitGovRealm` | Direct `SolanaM` (uses `derivePda`) | None | Birth-freezes mint (no freeze auth), single `escrowVault`, `votingPeriodSlots > 0`, canonical bump |
| 1 | `LockVoteCoins` | Direct `SolanaM` (uses `derivePda`) | SPL `TransferChecked` (voter-signed) | Credits owner-bound `VoteEscrow`; fresh escrow requires `escrow` signature |
| 2 | `UnlockVoteCoins` | Direct `SolanaM` | SPL `TransferChecked` (PDA-signed `["govv", realm, bump]`) | Owner-signed exit once `slot >= unlockSlot`; unsigned/locked/zero/overdraw rejection universally proved |
| 3 | `CreateProposal` | Direct `SolanaM` | None | Snapshots live mint supply (`> 0`), increments `nextProposalId`, opens `[slot, slot + period)` |
| 4 | `CastVote` | Direct `SolanaM` (uses `checkPdaKey`) | None | Canonical `VoteRecord` PDA `["govr", prop, voter]`; one vote per `(prop, voter)`; extends `unlockSlot := max(unlockSlot, votingEndSlot)` |
| 5 | `FinalizeProposal` | **`#128` DSL `VerifiedHandlerEv` + `dsl_entry` (`DeclEvent.silent`)** | None | **100% `handler = model`:** strict majority `2 * yes > max(snapshot, live)` within `slot < endSlot + period`, `actionKind != 3`, `passed == 0`, sets `passed := 1` |
| 6 | `AllocVoteRecord` | Direct `SolanaM` (uses `derivePda`) | System Program only | Permissionless canonical `VoteRecord` allocation |
| 7 | `CloseVoteEscrow` | Direct `SolanaM` | None | Owner-signed rent reclaim of empty (`amount == 0`) & unlocked escrow (`DEAD_MAGIC` tombstone) |
| 8 | `CloseVoteRecord` | Direct `SolanaM` (uses `checkPdaKey`) | None | Voter-signed rent reclaim after proposal voting closes (`DEAD_MAGIC` tombstone) |
| 9 | `CloseProposal` | Direct `SolanaM` | None | Permissionless rent reclaim of non-passing or veto proposal after finalization window (`DEAD_MAGIC` tombstone) |
| 10 | `VetoProposal` | **`#128` DSL `VerifiedHandlerNEv 2` + `dsl_entry` (`DeclEvent.silent`)** | None | **100% `handler = model`:** atomic 2-target flip (`vetoProp.passed := 1`, `origProp.passed := 2`) once `strictVetoMajority` holds within `slot < vetoEndSlot + period` |
| `≥ 11` / empty | Unknown / empty ix | `GovernanceModule.dispatch` | None | Universally proved to abort with `GErr.badOp` / `Err.invalidInstructionData` and zero account mutation |

---

## Audited Promises & Paired 1-to-1 Non-Vacuity Witnesses (`AllPromises`)

Master theorem: `Percolator.Governance.Proofs.audit_complete : Percolator.Governance.Audit.AllPromises`.

| # | Scope | Universal Promise (`Audit/Governance.lean`) | Paired Witness (`*NV`) | Plain-English Guarantee |
|---|---|---|---|---|
| 1 | Op 5 `FinalizeProposal` | `FinalizeProposalStrictMajority` | `FinalizeProposalStrictMajorityNV` | Under `GovTxBounds` (`AgaveTxBounds` + distinct keys) with a nonzero-lamport proposal, any passing Op 5 refines `finalizeProposalHandler.model`, enforces `p0.realm = realm`, `r0.mint = mint`, `actionKind ≠ 3`, `passed = 0`, `slot < endSlot + period < 2^64`, strict coin majority `max(snapshot, live) < 2 * yes`, transitions `prop` into `ProposalPassedContract pid realm p'` (`passed := 1`, all other fields bit-identical), and leaves every other live account unchanged. |
| 2 | Op 5 `FinalizeProposal` | `FinalizeProposalRejectsNoMajorityOrLate` | `FinalizeProposalRejectsNoMajorityOrLateNV` | Rejects (`govOk = false ∧ accts' = c.accts`) whenever `strictMajority = false`, `endSlot + period ≤ c.slot`, `actionKind = 3`, or `passed ≠ 0`. Witness flips pass ↔ fail on the same realm/mint fixture. |
| 3 | Op 10 `VetoProposal` | `VetoProposalAtomicFlip` | `VetoProposalAtomicFlipNV` | Under `GovTxBounds` with nonzero-lamport `vetoProp` and `origProp`, any passing Op 10 refines `vetoProposalHandler.model`, enforces `vpKind = 3`, `opKind ≠ 3`, `vp.targetKey = origProp`, `vp.passed = 0`, `op.passed = 1`, `slot < vetoEndSlot + period < 2^64`, `strictVetoMajority`, atomically flips `vetoProp` to `ProposalPassedContract` and `origProp` to `ProposalVetoedContract` (preserving all other fields), and leaves every other live account unchanged. |
| 4 | Op 10 `VetoProposal` | `VetoProposalRejectsInsufficientOrUnpassed` | `VetoProposalRejectsInsufficientOrUnpassedNV` | Rejects (`govOk = false ∧ accts' = c.accts`) whenever `strictVetoMajority = false`, `origProp.passed ≠ 1`, `vetoProp.passed ≠ 0`, `vetoProp.actionKind ≠ 3`, or `vetoEndSlot + period ≤ c.slot`. Witness flips pass ↔ fail on the same fixture. |
| 5 | Ops 5 & 10 + `DslLedger` | `EscrowLedgerPreservedAcrossLocalOps` | `EscrowLedgerPreservedAcrossLocalOpsNV` | Under `GovTxBounds`, `LiveKeys`, and initial solvency, over any finite distinct escrow key list `ks`, both Op 5 and Op 10 preserve `DslLedger` full-reserve solvency `(escrowLedger pid realm ks hNd).Solvent vaultKey` (`∑ escrow.amount ≤ vaultSplBalance`). |
| 6 | Dispatch | `GovernanceRejectsUnknownOpcode` | `GovernanceRejectsUnknownOpcodeNV` | Empty instruction data (`ix.size = 0`) and every opcode `≥ 11` reject with zero account mutation. |
| 7 | Op 2 `UnlockVoteCoins` | `UnlockVoteCoinsRejectsUnsignedOrLocked` | `UnlockVoteCoinsRejectsUnsignedOrLockedNV` | Op 2 rejects (`govOk = false ∧ accts' = c.accts`) whenever `owner ∉ signers`, `amount = 0`, `c.slot < escrow.unlockSlot`, or `escrow.amount < amount`. Witness proves unsigned rejection and signed real-PDA SPL `TransferChecked` acceptance on the exact same fixture. |

---

## Certified Binary, LiteSVM & Axiom Verification Summary

- **Certified sBPF v3 Binary (`build/governance_module.so`):**
  - Size: `26,704` bytes (`.text`: `26,368` B, `.rodata`: `0` B, `3,296` instructions, `0` heap bytes)
  - Strict compiler certification: `validateLowerProgramABICursorScratch = true`, `certifyLoweredProg = true`, `validateOptProgram = true` (`143` verified pass steps), `validateProgramRefinement = true` (`0` unverified peephole rewrites)
  - SHA-256: `327b50f73c69a07915da6420dbb399753774677516a86f3610822cae88804cae` (pinned in `Percolator/Verify/TypedCertifiedGovernanceModule.lean`)
- **LiteSVM Integration Tests (`svm-runner`):**
  - `boring_79_governance_veto_pending_activation` — **PASS** against the exact certified `governance_module.so` (`327b50f7...`) + `incentives_module.so` (`4fc407a4...`) pair (Agave/LiteSVM lifecycle: `InitGovRealm` → `LockVoteCoins` → `CreateProposal` → directly provisioned vote records → `CastVote` → `FinalizeProposal` → `VetoProposal` → `IncentivesModule` veto rejection).
  - `boring_86_incentives_submit_watermark_protection` — **PASS** against the exact certified pair.
- **Executable Real-Entrypoint ABI Suite (`Percolator/Governance/Abi/Governance.lean`):**
  - `18` `#guard` assertions covering Op 5 (4), Op 10 (3), Op 2 with real off-curve SHA-256/Ed25519 PDA SPL `TransferChecked` (5), unknown/empty dispatch (2), and concrete post-state mutations on `GovProposal.passed` and SPL vault/destination balances (4).
- **Axiom & Hygiene Audit (`#print axioms` + `LeanSVM.Verify.Hygiene.auditNamespace`):**
  - `Percolator.Governance.Proofs.audit_complete` depends strictly on `[propext, Classical.choice, Quot.sound]` (`0` `sorry`, `0` `admit`, `0` `native_decide`, `0` `bv_decide`, `0` `Lean.ofReduceBool`, `0` `Lean.trustCompiler`).
  - Zero transitive imports of `Percolator.Core` or `PercolatorCore` anywhere under `Percolator/Governance/`.

---

## Audit Surface LOC Summary

| Layer | Files | Total Lines | Code LOC | Role |
|---|---|---|---|---|
| `Impl/` | `Impl/Layout.lean` (105L / 74c), `Impl/Handlers.lean` (254L / 179c) | 359 | 253 | Human-audited `#128` DSL handlers, layouts, `DslLedger` model, consumer contracts |
| `ProgImpl` | `GovernanceModule.lean` | 510 | 393 | Deployed dispatcher (`dsl_entry` for Ops 5 & 10 + 9 remaining handlers) |
| `Audit/` | `Audit/Governance.lean` | 257 | 186 | Human-audited promises + 1-to-1 `*NV` witnesses (**`Audit / Impl = 0.735x`** code LOC, **`Audit / (Impl + ProgImpl) = 0.288x`**) |
| `Abi/` | `Abi/Governance.lean` | 217 | 164 | 18 executable real-entrypoint `#guard` tests |
| `Proofs/` | `Proofs/Helpers.lean` (803L), `Proofs/Governance.lean` (808L), `Proofs/GovernanceNV.lean` (180L) | 1,791 | 1,649 | Machine-verified proofs (297 audited theorems, all leaves `<= 1,200L`, no human read required) |

---

## Trusted Base (Named Assumptions)

1. **`AgaveTxBounds` & Account Distinctness (`GovTxBounds`):** Transactions obey Solana serialized-input bounds (`metas.length ≤ 255`, 64-bit address arithmetic) with distinct account keys across `ms`.
2. **`ClockSysvar`:** The Solana Clock sysvar faithfully reports `c.slot`.
3. **Classic SPL Token v1 (`defaultCpiHandler`):** `runGov` / `govOk` model classic SPL Token v1 `TransferChecked` and System program CPIs under `defaultCpiHandler`.
4. **Compiler & Runtime TCB:** Lean 4 kernel (`[propext, Classical.choice, Quot.sound]`), `lean-svm` certified sBPF v3 lowering (`validateProgramRefinement = true`), and Agave/Solana runtime execution.

---

## Honest Known Gaps & Future Scope

1. **Remaining Opcodes Pending `#128` DSL Migration:** Ops 0 (`InitGovRealm`), 1 (`LockVoteCoins`), 2 (`UnlockVoteCoins`), 3 (`CreateProposal`), 4 (`CastVote`), 6 (`AllocVoteRecord`), 7 (`CloseVoteEscrow`), 8 (`CloseVoteRecord`), and 9 (`CloseProposal`) still execute as direct `SolanaM` bodies in `GovernanceModule.lean` (many require `derivePda`/`checkPdaKey` or duplicate-destination resolution `resolveDrainDest`). Legacy symbolic specs for all 11 handlers remain in `Percolator/Verify/AbstractGovernanceSpecs.lean` and forward Op 2 exit liveness in `Percolator/Verify/PromiseGovIncRewardFwd.lean`; lifting Ops 1, 2, 3, 4, 7, 9 onto `Audit/Governance.lean` positive/trace promises and `#128` DSL combinators is clean follow-on work.
2. **Multi-Tx Arbitrary-Interleaving Escrow Solvency Trace:** `EscrowLedgerPreservedAcrossLocalOps` proves `DslLedger` solvency preservation across Ops 5 & 10 on arbitrary real `Chain` states; full multi-tx `Reach` trace composition across Ops 1 (`LockVoteCoins`), 2 (`UnlockVoteCoins`), and external SPL donations on real `Chain` states (extending the abstract `EscrowTrace` in `AbstractGovernanceSpecsCore.lean`) is tracked for follow-on work.
3. **Token-2022 Extensions:** `GovernanceModule` pins classic 82-byte mints (`freeze_authority == None`) and 165-byte SPL accounts via `checkTokenProg`; Token-2022 mints with transfer fees or hooks are rejected by design.
