# lean-svm: forms that nobody uses after the port (#210)

State: lean-svm main e35573e5, percolator-lean main 6a6eb3ff and its landing branches (2026-12-23). Read only; nothing was deleted or built for this.

How: the graph of all declarations of the finished Percolator build (it holds lean-svm at 3908d6d, 46 files older), started at the files of Percolator that stay and at the new files of six branches (core-landing, core-386-wmain, w185-vaultinit, w272-pool, w143-gov-vote, incentives-swap). For limit-277, port-oracles-ewma, vault-v3-pause, w-frame, w-init-reward and all uses of tactics I searched the text. lean-svm is a library: "not used by Percolator" is not by itself a reason to delete, so groups 2 and 5 need a decision. Lines are whole files.

Size: 451,929 lines of Lean, 255,056 of them in Verify.

## Summary

| Group | files | lines | proposal |
|---|---:|---:|---|
| 1. Old handler forms without a user after the port | 14 | 6,067 | goes (#210) |
| 2. Id tables, feeds and callee composition of the first DSL | 14 | 7,259 | decide |
| 3. Witness files for single tests | 5 | 1,802 | goes |
| 4. Tactics for proofs in the old style | 24 | 13,727 | goes once the old Percolator proofs are gone, if no example needs them |
| 5. Pool arithmetic of the old Percolator proofs | 7 | 6,180 | decide: general library or example |
| 6. Token-callee facts behind VerifiedCpiHandler2 | 11 | 1,729 | goes with that type |
| 7. Left from the last forms, small | 10 | 1,408 | look at each |
| **Sum** | 85 | 38,172 | |

These files have 25 test files that import them directly (9,835 lines). Some of those tests also cover forms that stay.

## The handler types of #210

"Direct users" are files of the port, not old code that goes with a landing.

| Type | Direct users after the landings | What must happen |
|---|---|---|
| `VerifiedMatcherCpiHandler` | none | waits for a step of `Handler` that reads what the call wrote |
| `BranchHandlerN`, `BranchHandlerNEv`, `VerifiedTailHandler` | none | a decision: `Svm/Decl.lean` and the checker name them |
| `VerifiedReallocHandler`, `VerifiedCreateHandler`, `VerifiedCloseHandler` | none | the same decision |
| `VerifiedCpiClockHandler` | none | goes |
| `VerifiedCloseHandlerSilent` | none after incentives-swap | goes after that landing |
| `VerifiedCpiEffectHandler` | none after Core Ops 9, 21, 25 | goes after core-386-wmain |
| `VerifiedPostStage` | EwmaOracle Op 0 (`Oracle/Impl/EwmaDsl.lean:339`) | a new handler for Op 0, on no branch yet |
| `VerifiedCpiHandler2` | **Insurance Op 1 Deposit** (`DepositDsl.lean:111`), counted as done | move to `Handler` |
| `VerifiedHandlerEv` | **Insurance Op 4 Request** (`RequestDsl.lean:68`) and **Op 5 Cancel** (`CancelDsl.lean:27`), **Core Op 14** (`Core/Impl/Core.lean:51`), all counted as done | move to `Handler` |
| `VerifiedHandlerNEv` | **Insurance Op 6 Forfeit** (`ForfeitDsl.lean:57`), counted as done; **Core Op 13 ClearPosition** (`ClearPositionDsl.lean:50` on core-landing), new | move to `Handler`; Core before it lands |
| `VerifiedHandler`, `VerifiedHandler2` | none as a handler; names of them inside lemmas for `Handler` | fold in |
| `VerifiedHandlerN` | `Handler` extends it, and `Handler.signedEntry`, `createEntry` and `signedClosesEntry` take it as their argument (they add the call themselves). Every new handler of this type goes into one of these entries, so it is in the final form already | nothing in Percolator; whether the name goes is a lean-svm decision |

So #210 cannot finish with the landings that exist now: seven operations hold four old types, and five of the seven are marked done in OPS.md.

## Groups 2 and 5: used by

Rule of the lead: the library keeps only what an example or Percolator uses. Checked on lean-svm main 9738eb5 (text), the declaration graph at 3908d6d, percolator-lean main and all landing branches. No Insurance or Vault file that stays, on main or on a branch, uses the pool arithmetic.

| File | lines | in lean-svm | in Percolator | Result |
|---|---:|---|---|---|
| `DslCalleeCompCommit`, `RouterElim`, `RouterInv`, `RouterSpec`, `SelfAuth` | 2,410 | each other, `DslCalleeCompAuditTest`, `DslCalleeCompSplPayTest`; `CheckerSurfaceTest` lines 41-42 name all five | - | one commit with `DslCalleeComp`, `DslCalleeCompIff` and all their tests, after the user's yes; see "The callee group" |
| `DslCalleeComp`, `DslCalleeCompIff` | 1,134 | `DeclExt`, tests | only the import of `DslCalleeCompInvTest` in `Reward/Proofs/SubmitBidWrites`, for a lemma that moves to `MemBytesCore`; the import changes with the next version step | names wait for the user; goes together with the row above |
| `DslIdTable`, `DslIdTableCore`, `DslIdTableExec` | 1,766 | `DeclExt`, `DslIdTableTest`, `CheckerDeclTest` | - | names wait for the user |
| `DslFootprintFrame`, `DslCpiPolicyFrame` | 1,037 | `DeclExt`, `DslCalleeComp`, tests | - | names wait for the user |
| `DslFeedsChainlink` | 341 | `Decl`, `DslB25Test` | - | names wait for the user |
| `DslFeeds` | 571 | `Decl`, `DslIxSysvar` (2 names, and the port uses that file), example `DslCertGate` | imported by `Oracle/Impl/Feed`, which uses no declaration of it | stays as long as the example does |
| `WaterfallAlgebra` | 902 | `TypedMath` (2 lemmas) | - (main, all branches and worktrees searched) | being deleted; the two lemmas move to `TypedMath` |
| `ChainLegSum` | 884 | `DispatchWaveAuto`, `ReceiptPoolTrace`, `HygieneCheck` | - | goes after `ReceiptPoolTrace`; `DispatchWaveAuto` is in group 4 |
| `ReceiptPoolTrace`, `ReceiptIndex` | 401 | `HygieneCheck` | `Promise6ProgCompiledRefinement` (goes) | with that file |
| `SharePoolAuto` | 533 | `HygieneCheck` | `AbstractInsuranceSpecsModel`, `PromiseVaultLp` (both go) | with these files |
| `SharePoolMath` | 2,383 | `ReceiptPoolTrace`, `HygieneCheck` | `TypedCompanionFixes` (**protected**) | waits for the protected files |
| `SharePool` | 739 | `SharePoolMath` | `AbstractInsuranceSpecsModel`, `PromiseVaultLp` (go), `AbstractCensorshipBounds` (**protected**) | waits for the protected files |
| `ProRata` | 675 | `MathSpecs`, `TypedMath`, `HandlerScaffolding`, `StructFrameAuto`, `SharePool` | six files, four of them **protected** | waits; the first three are used by the port, so its few general lemmas move there |

## The callee group: what replaces its promise

What it shows, on one example (a router that calls a matcher): the caller and its callee keep a joint invariant, over
every sequence of router calls, direct matcher calls and other steps. `DslCalleeCompAuditTest` holds the example.
Its limit: that a router call succeeds when its conditions hold is proved for two concrete transactions only.

Nothing replaces it today.

* `ProgramTrace.linked_callee_joint_trace_preserves` stays without this group (`ChainInvTactic` uses it, group 4). It is
  the same argument for any two kinds of steps, but it assumes the facts about each step. It does not say that a real
  call runs the callee's program.
* `AskHandler` (w137, worktree `lsvm-171-checker`, on no Percolator branch) and `OfferCall` (wwalk) are, as the lead
  reads them, about the caller's side only. I did not check their theorems.

A replacement would be one sentence over real histories with two programs: a caller written as a `Handler` calls a
second declared program, and an invariant over the accounts of both holds after every entry.

## Files

### 1. Old handler forms without a user after the port

Proposal: goes (#210). `Handler` and `StepHandler`. Most are named in `Svm/Decl.lean` or `DeclExt.lean`, the audited declaration surface, so the removal needs a decision. `DslMatcherCpi` waits for a step that reads the answer of a call.

| File | lines | used by Percolator today (lines) | imported by, tests left out |
|---|---:|---:|---|
| `DslCpiTraceErr` | 764 | 0 | Decl, DslCpiMintBurn, DslLiveness |
| `DslPdaAndDelta` | 750 | 0 | Decl, DslPdaQueryCore |
| `DslForLegs` | 696 | 0 | DeclExt |
| `DslCloseExt` | 651 | 0 | - |
| `DslIxOpt` | 524 | 0 | Decl |
| `DslMatcherCpi` | 506 | 0 | - |
| `DslSpecN` | 439 | 10 | Decl |
| `DslCpiPostCheck` | 429 | 0 | DeclExt |
| `DslCpiEffectExt` | 420 | 84 | Decl, DslGenericEntry, DslLedgerExt, DslSplSelfAuth |
| `DslPlanRefine` | 316 | 0 | Decl, DslPostStage |
| `DslPdaExtCpi` | 214 | 10 | DslGenericEntry |
| `DslTrailAndMatcherExt` | 193 | 0 | Decl, DslCpiPostCheck, DslMatcherCpi |
| `DslCloseStep` | 115 | 0 | DslCloseExt |
| `DslMatcherInvoke` | 50 | 0 | - |

### 2. Id tables, feeds and callee composition of the first DSL

Proposal: decide. nothing in the port uses them; the port reads feeds with its own queries. Also in the declaration surface.

| File | lines | used by Percolator today (lines) | imported by, tests left out |
|---|---:|---:|---|
| `DslCalleeComp` | 726 | 0 | DeclExt, DslCalleeCompIff |
| `DslCalleeCompRouterElim` | 708 | 0 | DslCalleeCompRouterInv |
| `DslIdTableCore` | 698 | 0 | DslIdTableExec |
| `DslIdTableExec` | 665 | 0 | DslIdTable |
| `DslCalleeCompRouterInv` | 597 | 0 | - |
| `DslFootprintFrame` | 595 | 0 | DeclExt, DslCalleeComp, DslCpiPolicyFrame |
| `DslFeeds` | 571 | 0 | Decl, DslFeedsChainlink, DslIxSysvar |
| `DslCalleeCompSelfAuth` | 443 | 0 | - |
| `DslCpiPolicyFrame` | 442 | 0 | DeclExt |
| `DslCalleeCompIff` | 408 | 0 | DeclExt |
| `DslIdTable` | 403 | 0 | DeclExt |
| `DslCalleeCompRouterSpec` | 349 | 0 | - |
| `DslFeedsChainlink` | 341 | 0 | Decl |
| `DslCalleeCompCommit` | 313 | 0 | DslCalleeCompRouterElim |

### 3. Witness files for single tests

Proposal: goes. only their own test uses them.

| File | lines | used by Percolator today (lines) | imported by, tests left out |
|---|---:|---:|---|
| `DslCpiBurnWitnessReady` | 398 | 0 | - |
| `ChainExtFreeAssign` | 372 | 0 | - |
| `DslCpiClockT22Flat` | 369 | 0 | - |
| `QueryCpiUpdateWitness` | 367 | 0 | - |
| `DslCpiBurnWitnessState` | 296 | 0 | DslCpiBurnWitnessReady |

### 4. Tactics for proofs in the old style

Proposal: goes once the old Percolator proofs are gone, if no example needs them. the run and `Works` lemmas of `Handler`. DispatchAuto, StructUpdateAuto and CpiChainStepAuto are still used by other lean-svm modules or examples.

| File | lines | used by Percolator today (lines) | imported by, tests left out |
|---|---:|---:|---|
| `HandlerStepAuto` | 1,802 | 61 | UInt64ArithAuto |
| `StructUpdateAuto` | 1,743 | 34 | ConstructiveAuto, StructFrameAuto |
| `DispatchAuto` | 1,007 | 81 | CpiInvokeAuto, TxCommitAuto |
| `OwnerNiAuto` | 939 | 17 | ChainInvTactic, DslFootprintFrame |
| `TokenTransferAuto` | 797 | 0 | - |
| `TokenCpiBridge` | 758 | 72 | TokenTransferAuto |
| `CpiChainStepAuto` | 696 | 0 | DslCpiEffect, OpContractAuto |
| `StructFrameAuto` | 694 | 0 | HandlerStepAuto |
| `TypedProgram` | 598 | 0 | TxCommitFrame |
| `DispatchWaveAuto` | 591 | 9 | - |
| `CpiStageTactic` | 563 | 0 | - |
| `ChainInvTactic` | 548 | 0 | DispatchWaveAuto |
| `MultiAccountFrameAuto` | 510 | 0 | ChainInvTactic, CpiStageTactic |
| `ConstructiveExitAuto` | 467 | 29 | ConstructiveTokenOpsAuto, ExitViewAuto, SplExitAuto |
| `WitnessExecTactic` | 450 | 65 | - |
| `HandlerFootprint` | 409 | 0 | - |
| `LoopAuto` | 296 | 0 | - |
| `CheckedProgramAuto` | 193 | 0 | - |
| `ScopedPda` | 172 | 15 | - |
| `TxCommitAuto` | 152 | 0 | CpiChainStepAuto, TxCpiWallAuto |
| `WireAuto` | 144 | 0 | - |
| `FrameAuto` | 109 | 0 | DslCpiClockT22Flat, WireAuto |
| `CertifiedProgramAuto` | 83 | 0 | CheckedProgramAuto |
| `UInt64ArithAuto` | 6 | 0 | - |

### 5. Pool arithmetic of the old Percolator proofs

Proposal: decide: general library or example. no file of the port uses it.

| File | lines | used by Percolator today (lines) | imported by, tests left out |
|---|---:|---:|---|
| `SharePoolMath` | 2,383 | 27 | ReceiptPoolTrace |
| `WaterfallAlgebra` | 902 | 0 | TypedMath |
| `ChainLegSum` | 884 | 0 | DispatchWaveAuto, ReceiptPoolTrace |
| `SharePool` | 739 | 39 | SharePoolMath |
| `ProRata` | 675 | 19 | HandlerScaffolding, MathSpecs, SharePool |
| `SharePoolAuto` | 533 | 23 | HygieneCheck |
| `ReceiptIndex` | 64 | 49 | - |

### 6. Token-callee facts behind VerifiedCpiHandler2

Proposal: goes with that type. the last handler on it is Insurance Deposit. `HandlerLedger` and `HandlerCpiLedger` are also imported by Query modules.

| File | lines | used by Percolator today (lines) | imported by, tests left out |
|---|---:|---:|---|
| `HandlerCpiForwarded` | 893 | 712 | VerifiedCpiHandler |
| `HandlerCpiLedger` | 139 | 100 | HandlerCpiValidate |
| `CalleeEntry` | 112 | 86 | CalleeGrant, CalleeImage, CalleePacket |
| `CalleeTransfer` | 99 | 84 | - |
| `CalleeGrant` | 98 | 82 | CalleeForward |
| `CalleeForward` | 86 | 69 | CalleeOrdered |
| `HandlerLedger` | 84 | 66 | HandlerCpiLedger, QueryClose, QueryMultiUpdate |
| `CalleeSlots` | 75 | 58 | CalleeEntry |
| `CalleeImage` | 63 | 40 | CalleeForward, CalleeTransfer |
| `CalleeOrdered` | 52 | 42 | HandlerCpiForwarded |
| `CalleePacket` | 28 | 21 | - |

### 7. Left from the last forms, small

Proposal: look at each. no user in the port.

| File | lines | used by Percolator today (lines) | imported by, tests left out |
|---|---:|---:|---|
| `CpiTrail` | 204 | 171 | - |
| `ReadBytesInverse` | 201 | 90 | MemBytesCore |
| `TransactionOld` | 180 | 0 | - |
| `VerifiedHandlerCert` | 176 | 0 | - |
| `CpiHeader` | 163 | 107 | - |
| `CpiFunding` | 146 | 22 | - |
| `HandlerCertified` | 138 | 77 | StrictInput |
| `QueryByte` | 112 | 0 | - |
| `ExitInput` | 66 | 0 | - |
| `StrictInput` | 22 | 8 | VerifiedHandlerCert |

## Files that stay, but are mostly there for old forms

| File | lines | declaration lines | reached by the port |
|---|---:|---:|---:|
| `DslCpiEffect` | 2,351 | 2,266 | 135 |
| `VerifiedCpiHandler` | 1,552 | 1,373 | 264 |
| `DslMultiWrite` | 936 | 849 | 473 |
| `DslBranch` | 935 | 819 | 13 |
| `DslEvent` | 771 | 645 | 218 |
| `DslLedgerExt` | 707 | 616 | 11 |
| `DslLedger` | 634 | 591 | 14 |
| `DslWritesExt` | 597 | 512 | 9 |
| `DslPostStage` | 586 | 489 | 117 |
| `DslLifecycle` | 552 | 529 | 18 |
| `DslCloseSilent` | 448 | 374 | 23 |

## Not legacy: new, waiting for a first user

Added on 2026-12-22 and 23: `CallLamports` (523), `StepHandler` (500), `StepMemory` (208), `StepLoop` (184), `TransferAccepted` (847), `BurnAccepted` (687), `TransferWrapped` (223), `QueryFindPassed` (252), `HandlerMeetsSignedCloses` (185), `SignedCloses` (257), `SignedClosesForm` (31), `RecordAddressKept` (124), `InstructionsAccount` (85), `HistoryStays` (74), `TransactionBetween` (238), `TransactionKeeping` (152), `TransactionRunCore` (43). Together 4,613 lines. The Limit order book (limit-277) uses the `Step*` files.
