# Percolator: what is legacy

State: percolator-lean main 6a6eb3ff (2026-12-23), Lean files 393,365 lines in 838 files. Read only; nothing was deleted or built for this. Main has moved since: d6c620a5 adds InitReward, and commits around it add StartEpoch (new form, not in this list).
How the verdicts were made: program folders by hand (is it the final declared form or the text before it), the other files from the graph of all declarations of the finished full build: which statements mention an old handler, directly or through a definition. Users of a tactic do not show in that graph, so tactic files were checked by text search. A verdict on a whole file is not a proof that every line of it may go; the build after deletion decides.

## Totals (Lean)

| | files | lines |
|---|---:|---:|
| stays | 253 | 44,817 |
| stays, but its text changes with a landing | 53 | 15,139 |
| mixed: holds text of finished operations or words that new files use; move or restate that part, the rest goes; do not delete the file whole | 20 | 5,506 |
| goes | 402 | 256,496 |
| goes, but INVARIANTS.md or an Audit file rests on it: first the same sentence on the new program, or one that implies it | 46 | 25,942 |
| hand-written model without a proved tie to the program: decide | 11 | 2,467 |
| Ripsolve tactic: decide (4 of its 17 users go; or move it to lean-svm) | 6 | 2,970 |
| protected: the 12 certified leaves, stay and get new pins | 12 | 1,003 |
| protected: the others, waiting for the answer of the user | 35 | 39,025 |

The port keeps 60,959 lines of what is on main today. 282,438 lines go; with the 35 protected files it would be 321,463. 5,506 lines are in 20 mixed files, of which part stays. 5,437 lines are undecided. The new files on the branches are not counted.

## What goes, by landing

| Landing | files | lines | state |
|---|---:|---:|---|
| Core (core-landing) | 88 | 53,538 | no declared entry on any Core branch I read for Ops 0, 2, 4, 5; 6, 8, 24 and 9, 21, 25 are on core-386-wmain, 7 on core-op7, 19, 22, 26 on wrip-ops-on-core; the trades (11, 23) have no entry yet and did not certify at the handoff; Op 14 counts as done but is still a VerifiedHandlerEv, on every branch |
| Reward swap | 71 | 50,450 | all five handlers exist; the swap itself is open |
| Incentives (incentives-swap) | 44 | 30,818 |  |
| Vault swap | 30 | 27,993 | waits for Core |
| shared files, with the last program they speak of | 61 | 25,285 |  |
| Insurance (w272-pool) | 35 | 23,628 | Op 3 is done; the new handlers of Ops 0 and 2 are written but not proved, and most of these lines hang on them |
| OracleAmm | 17 | 11,976 | only half of Op 0 exists; nothing for Ops 2, 3, 4 |
| Limit (limit-277) | 20 | 11,576 |  |
| Adapter (port-oracles-ewma) | 16 | 10,794 |  |
| Governance (w143-gov-vote) | 12 | 4,830 | deletes 6 of its files; the 7 Old* files stay on the branch, see below |
| EwmaOracle Op 0 | 4 | 3,754 | only the plan of the checks exists |
| PropAmm | 4 | 1,854 | Op 0 is new; nothing for Ops 1, 2 |


## Legacy that the new code still carries

These would survive the landings as they are now.

| Where | What | For whom |
|---|---|---|
| `Vault/Impl/VaultQueue.lean:50,61` (final form) | reads `lastRefreshSlot` and `postOracle` of a position, two fields that Core is to drop | Vault and Core together |
| `Core/Records.lean` on core-landing | `nextPortfolioId`, `windDownSlot`, `exitWindow`, `totalInsShares`, `legCount`, `portfolioId`: no program reads or writes them, old or new (search included the generated `get_` and `set_` functions). `bankruptMark`, `postOracle`: no new Core file, only Vault and OracleAmm. `cumFronted`, `cumRepaid`, `cumBadDebtPaid`: counters that are written and never decide anything | Core |
| `Percolator/Layout.lean` | `DexOff`, `MktOff`, `PflOff`, `LegOff` repeat the record offsets under a second name, and 4 lemmas say so (about 190 lines). `EvtTag` (21 lines) is documented as not emitted. `PErr.exitWindowActive` and `PErr.invalidVaultState` are used nowhere. Dead opcodes named in comments of `IxOp` | Core |
| `Vault/Impl/Layout.lean` | `PvOff`, `PvRecOff`: 27 final-form files use the constants or offsets of this file; the records in `Vault/Records.lean` have the fields | Vault |
| new handlers on old lean-svm types | Insurance Op 1 (`VerifiedCpiHandler2`), Ops 4 and 5 (`VerifiedHandlerEv`), Op 6 (`VerifiedHandlerNEv`), Core Op 14 (`VerifiedHandlerEv`): counted as done. Core Op 13 on core-landing (`VerifiedHandlerNEv`). They keep these types alive in lean-svm (#210) | Insurance, Core |
| `Vault/Impl/VaultDispatch.lean` and 7 others | namespace `PercolatorVault.V3` | Vault |
| `Reward/Impl/Layout.lean` | `RewOff`, `EpochOff`, `BidOff`: all new handlers use them. there is no record file for Reward yet | Reward |
| `Insurance/Impl/Layout.lean`, `Audit/Insurance.lean`, `Audit/InsuranceCpi.lean` | `InsPoolOff`, `InsRecOff` and the old views: 28, 25 and 17 final-form files use them, next to `Impl/Records.lean`. `IErr.pdaMismatch` is used nowhere | Insurance |
| `Insurance/Impl/Helpers.lean:46-95` | two address formats: 4 seeds for pools without delay "keeps the legacy 4-seed PDA (backward-compatible addresses)", 5 seeds with delay. One format is enough | Insurance Op 0 |
| `Oracle/Impl/AdapterDsl.lean` | the new adapter files on port-oracles-ewma still take 42 lines from it (feed kinds, errors, `AdpOff`) and 44 from `OracleAdapter.lean` (`FeedOff`, `PythOff`, `ChainlinkOff`, `SwitchboardOff`). 312 and 328 byte accounts are both accepted | Adapter |
| `Governance/Proofs/Old*.lean` | 991 lines on main, 1,194 on w143-gov-vote (`OldVoteFacts` is new). They exist because `Audit/Governance.lean` states its promises over the old model (`runGov`, `govOk`). They go when those are stated over a history of real transactions, as in Incentives | Governance |
| new files that name old offsets | `limit-277`: 6 of the files it adds, `core-landing`: 14, `port-oracles-ewma`: 3 (`DexOff`, `MktOff`, `PflOff`, `LegOff`, `EwoOff`, `BookOff`, `OrdOff`). Also the promises of EwmaOracle Ops 1 and 2 on main (`EwoOff`, `MktOff`). w143-gov-vote and incentives-swap add none | each program |
| `Insurance/Proofs/EarningStarts.lean`, `DepositFrame.lean`, `DepositLinked.lean` | final-form promises proved from old proof files (Op 0, Op 2, linked Core call); these three keep most of the old Insurance proofs alive | Insurance |
| `Matchers/Impl/OracleAmmBase.lean` | `AmmOff`, `AmmSlotOff`: also read by the final Vault pause code | OracleAmm with Vault |

What the new Core needs from the old one is small: of all the old Core text the new files on core-landing use about 25 (in `Impl/Core.lean` and `Impl/AdminOpsDsl.lean`).

## Documents, scripts, tests

| File | lines | why legacy | replaced by | landing |
|---|---:|---|---|---|
| `PROOFS.md` | 2,225 | describes the 101-file Verify stack by layer and file; §2 compares with the stack before it (417,123 lines) at a commit long past; "History", "changed meaning", "statements that were removed", "Removed with the legacy stack", "Restored since", gaps marked "Discharged". §4, §6 and §7 (about 1,900 lines) speak of old handlers and Verify files | a short guide: what a promise is, the trusted base (§5.1, §9), how to reproduce (§10); the promises themselves are the Audit folders | shrinks with every landing, rest with the last |
| `INVARIANTS.md` | 462 | the catalogue is wanted, but most rows link to Verify files | rows linking to Audit files | per landing |
| `AUDIT_CORE.md` | 465 | field tables and per-op matrix of the old Core, with "Legacy reserved zero" rows | `Core/AUDIT.md`, rewritten | Core |
| `ARCHITECTURE.md` | 260 | offsets with "(formerly ...)", dead opcodes, old `EvtTag` constants | the records themselves | Core |
| `Percolator/*/AUDIT.md` | 1,690 | checklists of the old handlers, line counts, issue history ("Issue #252 Resolution") | shorter files on the new handlers; Incentives and Governance branches do it | per program |
| `ZTS.md` | 64 | work plan and progress of issue #262 and older sprints | nothing | now |
| `.agents/skills/zts/SKILL.md` | 91 | the method behind ZTS.md | your decision | now |
| `OPS.md`, `scripts/ops_table.py` | 241 | progress table of the port: Declared, Green, "not deployed" | nothing, once all operations are done | last |
| `scripts/check_certified_artifacts.py:319` | 2 | looks for a name (`StrictElfArtifact`) that only comments still have | nothing | now |
| `svm-runner/src/boring_tests.rs`, `main.rs` | 28,532 | 169 sizes and byte offsets by hand (Core, Vault, Insurance, Reward, adapter 312 and 328) and instruction builders for the old wire formats; suites named by issue numbers | tests on the new formats, one kit per program as `incentives_kit.rs` does | per program |
| 66 Lean files of Incentives | 1 line each | "Not yet part of the deployed program" | nothing | incentives-swap, done there |
| 175 Lean files | 470 lines | issue numbers in comments; most tell history, some name an open limit | the reason in words | with each file |


## Move first: files that go, but that staying files still use

Computed from the graph: start at every declaration of a file that stays and at the finished operations in the mixed files, follow all uses, stop at the dispatchers (they still name every old handler). 122 files that go are reached; 74 of them directly from a staying, changing or mixed file, listed here. The others are reached only through these or through protected files. A user that is itself swapped in the same landing (the module files) needs no work.

| File that goes | staying, changing or mixed files that use it | what they use (examples) |
|---|---|---|
| `Oracle/Impl/AdapterDsl` | 34: OracleAmmAdd, Common, OracleAmmAddPlan, OracleAmmAdd, AdapterCrankDsl ... | `DISC_CHAINLINK`, `DISC_PYTH_V2`, `DISC_SWITCHBOARD`, `FEED_CHAINLINK` |
| `Vault/Impl/Layout` | 27: Pause, Payout, Queue, Reopen, VaultPause ... | `DEAD_PV_SHARES`, `EVT_PV_CANCEL_WITHDRAW`, `EVT_PV_REQ_WITHDRAW`, `MAGIC_PVAULT` |
| `Reward/Impl/Layout` | 20: ClaimQuote, Records, SettleEpoch, SubmitBid, ClaimQuoteDsl ... | `EVT_CLAIM_QUOTE`, `EVT_SETTLE_EPOCH`, `EVT_SUBMIT_BID`, `MAGIC_BID` |
| `OracleAdapter` | 20: Common, AdapterRead, AdapterRecordDsl, AdapterRecordPlan, EwmaDsl ... | `conf`, `decimals`, `divU128By64`, `entryAnswerHi` |
| `Matchers/Impl/OracleAmmBase` | 15: OracleAmmParams, Common, OracleAmmCreate, OracleAmmStored, OracleAmmParams ... | `MAX_AMM_COOLDOWN`, `allowedCount`, `allowedMarkets`, `ammSatAdd64` |
| `Matchers/Impl/MatcherDsl` | 9: Matcher, Matcher, Matcher, PropAmmInit, Common ... | `QuoteArgs`, `UpdateRead`, `allowedCount`, `allowedMarkets` |
| `Verify/AbstractToken2022VaultCpiTypes` | 5: Cash, CashFrame, Deposit, Pots, Withdraw | `Authorization`, `PreGen`, `Slots`, `TransferSlots` |
| `Core/VaultOps` | 4: Deposit, DepositWorks, Pots, Withdraw | `handleClaimReward`, `handleDepositBuffer`, `handleDepositCollateral`, `handleDepositInsurance` |
| `Insurance/Impl/InsuranceDsl` | 4: DepositRun, InsuranceDispatch, RecordRun, InsuranceModule | `ClosePos`, `closeAction`, `handleCloseReceipt`, `handleInitPool` |
| `Verify/AbstractVaultSpecsCollateral` | 4: Deposit, DepositWorks, Pots, Withdraw | `Slots`, `depositHandler_bounded`, `depositHandler_eval_ok_iff`, `handleWithdrawCollateral_complete` |
| `Verify/AbstractToken2022VaultCpi` | 4: CashFrame, Deposit, Pots, Withdraw | `FrameSlots`, `PostGen`, `SameLegs`, `VaultResult` |
| `Verify/AbstractVaultSpecsFinalize` | 4: CashFrame, Deposit, Pots, Withdraw | `RtMeta`, `SiblingsFresh`, `Slots`, `TokenEffectGen` |
| `Core/Kernels` | 3: Withdraw, Withdraw, SimpleOps | `adlDustMargin`, `checkAllLegsFreshLoop`, `checkOracleFresh`, `checkTokenProg` |
| `Insurance/Impl/Queries` | 3: DepositDsl, DepositMeaning, DepositRun | `readKey` |
| `Governance/Proofs/OldWords` | 3: Lock, LockPromises, LockWorks | `Accepted`, `Did`, `IsEscrow`, `IsRealm` |
| `Oracles/Proofs/ChainlinkBounds` | 3: AdapterRecordProgram, EwmaCrankProgram, EwmaSettle | `entry_fits`, `ring_index`, `ring_index_if` |
| `TypedAccounts` | 2: InitPortfolio, SimpleOps | `Bundle`, `adminKey`, `adminPtr`, `allNonDup` |
| `Core/Impl/VaultPayoutsDsl` | 2: PotsExact, Pots | `PayoutRead`, `amt`, `avail`, `bump` |
| `Core/Impl/SimpleOpsDsl` | 2: InitPortfolio, SimpleOps | `Bucket4`, `ResolveOut`, `ResolveRead`, `checkLegsFlatQuery` |
| `Verify/PromiseWindDown` | 2: Core, InitPortfolio | `allowed`, `bounded`, `contract`, `enabled` |
| `Core/Audit/BufferAndIns` | 2: PotsExact, Pots | `PayoutSplDyn2022Iff`, `PayoutSplV1Iff`, `payoutEffHandler`, `payoutSlotIdx` |
| `Oracles/Audit/OracleAdapter` | 2: EwmaOracle, EwmaPythNV | `PythV2View`, `feedId`, `postedSlot`, `publishTime` |
| `Governance/Proofs/OldRealmFacts` | 2: GovernanceEscrowBytes, GovernanceEscrowLedger | `InitRealmStepFacts`, `frame`, `initRealm_step_facts`, `openRealm_min` |
| `Governance/Proofs/GovernanceHelpers` | 2: GovernanceEscrowBytes, GovernanceEscrowLedger | `acct_eq_of_frame` |
| `Insurance/Proofs/InsuranceFrameKit` | 2: DepositFrame, EarningStarts | `MemOnlyIn`, `StkOr01`, `acct_some_of_owner_ne_zero`, `lift_non01_frame` |
| `Insurance/Proofs/InsuranceOpFrames` | 2: DepositFrame, EarningStarts | `SlotFrameInv`, `SlotPostInv`, `op3_cpi_agnostic`, `slotFrameInv_init` |
| `Insurance/Proofs/InsuranceLedgerKit` | 2: EarningStarts, ExitFrames | `isInsReceipt_eq_of_accts`, `isInsReceipt_false_of_ne_magic`, `isInsReceipt_true_iff`, `liveReceiptSum_le_of_pointwise` |
| `Governance/Proofs/OldDecideFacts` | 2: GovernanceEscrowBytes, GovernanceEscrowLedger | `FinalizeStepFacts`, `VetoStepFacts`, `finalize_min`, `finalize_step_facts` |
| `Governance/Proofs/OldCloseFacts` | 2: GovernanceEscrowBytes, GovernanceEscrowLedger | `CloseEscrowStepFacts`, `ClosePropStepFacts`, `closeEscrow_min`, `closeEscrow_step_facts` |
| `Governance/Proofs/GovernanceOpsClose` | 2: GovernanceEscrowBytes, GovernanceEscrowLedger | `CloseVoteRecStepFacts`, `closeVoteRec_step_facts`, `destPostData`, `destPostLive` |
| `Governance/Proofs/GovernanceOp6Alloc` | 2: GovernanceEscrowBytes, GovernanceEscrowLedger | `AllocVoteStepFacts`, `allocVoteRecord_step_facts`, `otherPostNotNewEscrow`, `payerPostNotNewEscrow` |
| `Governance/Proofs/GovernanceOp4CastVote` | 2: GovernanceEscrowBytes, GovernanceEscrowLedger | `CastVoteStepFacts`, `castVote_step_facts`, `escMagic`, `escOwn` |
| `Governance/Proofs/OldLockFacts` | 2: GovernanceEscrowBytes, GovernanceEscrowLedger | `CreateProposalStepFacts`, `LockStepFacts`, `SameToken`, `UnlockStepFacts` |
| `Core/Impl/AdminOpsDsl` | 1: SimpleOps | `ClaimRead`, `ClearCloseRead`, `OracleRead`, `claimPayoutHandler` |
| `Core/Impl/InitOpsDsl` | 1: SimpleOps | `CreateMktInitRead`, `CreateMktValRead`, `createMarketCopyAuthHandler`, `createMarketInitHandler` |
| `Verify/AbstractKernelSpecsCtx` | 1: Withdraw | `BufRel`, `BufResolvedRoutingM`, `BufResolvedSweepM`, `BufStatusMonoM` |
| `Audit/ExitStep` | 1: InitPortfolio | `DupViolates`, `PrefixWithDup`, `dupViolates_iff_aliased_distinct`, `lenLe` |
| `Core/Proofs/OpOutcomeBridge` | 1: InitPortfolio | `distinct`, `initPortfolioSpans`, `initPortfolio_opOutcome`, `targetFootprint` |
| `Core/Proofs/OpOutcome` | 1: InitPortfolio | `Enabled`, `OpTx`, `Passes`, `Rejected` |
| `Core/Proofs/SimpleOpsDsl` | 1: InitPortfolio | `initPortfolio_safe` |
| `Governance/Impl/GovDsl` | 1: GovernanceModule | `LiveVote`, `PropState`, `RecordCloseSlot`, `VoteArgs` |
| `Core/Proofs/VaultPayoutsFwd` | 1: Pots | `payout_splV1_prefix_iff`, `withdrawBuffer_splDyn2022_iff`, `withdrawBuffer_splV1_iff`, `withdrawInsurance_splDyn2022_iff` |
| `Governance/Proofs/OldSteps` | 1: GovernanceNV | `Ends`, `attempt_of_old_exactly` |
| `Incentives/Impl/SubmitDsl` | 1: IncentivesModule | `SubmitRead`, `submitCommitStage`, `submitGuardReadStage` |
| `Incentives/Impl/Layout` | 1: IncentivesModule | `BPS_DEN`, `DEAD_MAGIC`, `INC_APPLIED_MAGIC`, `INC_CFG_MAGIC` |
| `Incentives/Impl/DslKit` | 1: IncentivesModule | `applyDeadlineScalar`, `claimOpenScalar` |
| `Incentives/Impl/ClaimDsl` | 1: IncentivesModule | `checkpoint`, `claimStage`, `closeAppliedGuardStage`, `closeAppliedStage` |
| `Matchers/Proofs/OracleAmmMatcherInitQuote` | 1: PausePromises | `oracleAmmQuoteAuthRiskReturnAndFrame_proved` |
| `Matchers/Audit/OracleAmmMatcher` | 1: PausePromises | `OracleAmmQuoteContent` |
| `Core/Proofs/AdminAndOracle` | 1: InitPortfolio | `initPortfolio_example` |
| `Verify/PromiseVaultLp` | 1: PromiseMasterIndex | `Pool`, `VaultStep`, `mk`, `vault_ledger_witness` |
| `PercolatorVault` | 1: SetVaultMatcher | `checkAmmNoCustomFeedLoop`, `checkPvMarketAllowedLoop`, `checkSubsetMarketsLoop`, `handleSetVaultMatcher` |
| `Verify/PromiseCoreFlatExit` | 1: PromiseMasterIndex | `FullExit`, `alice`, `mkt`, `outage_exit_witness` |
| `Matchers/Proofs/OracleAmmMatcher` | 1: PausePromises | `oracleAmmExitControlAuthCooldownAndFrame_proved` |
| `Incentives/Impl/InitDsl` | 1: IncentivesModule | `InitArgs`, `allocArgsQ`, `genesisTargetStage`, `initArgsQ` |
| `Incentives/Impl/IncentivesDsl` | 1: IncentivesModule | `initEpochPoolStage` |
| `Incentives/Impl/VetoDsl` | 1: IncentivesModule | `VetoRead`, `actionKind`, `epochLen`, `genesis` |
| `Verify/AbstractKernelSpecs` | 1: Withdraw | `InsRel`, `LockFacts`, `LockMove`, `MainConcl` |
| `Insurance/Proofs/InsuranceCpiClean` | 1: DepositFrame | `cpiInfosClean_of_slots` |
| `Vault/Proofs/VaultSpotSettle` | 1: SetVaultMatcher | `pure_bind_peel` |
| `Vault/Proofs/VaultDslEq` | 1: SetVaultMatcher | `handleSetVaultMatcher_eq` |
| `Verify/PromiseCoreKernelFootprints` | 1: Withdraw | `AcctB`, `BankruptW`, `CoreW`, `OracleB` |
| `Insurance/Proofs/RealCoreLinkedBridge` | 1: DepositLinked | `linked_cpi_preserves_insOwnedTyped`, `sysInvokeSignedC_linked_to_direct` |
| `Insurance/Proofs/RealCoreNoForge` | 1: DepositLinked | `real_core_no_forge_pid` |
| `Insurance/Proofs/InsuranceCoreDistinct` | 1: DepositLinked | `ins_owned_typed_genesis` |
| `Insurance/Proofs/Insurance` | 1: EarningStarts | `closeReceiptReapsEmptyAndRefundsRent_proved`, `initPoolCreatesBoundPool_proved` |
| `Insurance/Proofs/InsuranceOp2Frame` | 1: EarningStarts | `op2_slot_frame` |
| `Insurance/Proofs/InsuranceWithdraw` | 1: EarningStarts | `withdraw_cash_only_and_bounds` |
| `Insurance/Proofs/InsuranceOp0Frame` | 1: EarningStarts | `op0_payer_frame` |
| `Governance/Proofs/GovDslEq` | 1: GovernanceEscrowBytes | `allocVotePrefix_eq`, `handleCastVote_eq`, `handleCloseVoteRecord_eq` |
| `Verify/Promise6ProgRg` | 1: CoreRely | `CoreRely`, `coreRely_of_accts_eq` |
| `Oracles/Proofs/OracleAdapterCommon` | 1: EwmaOracleCrank | `ix_readU8` |
| `Incentives/Impl/ApplyDsl` | 1: IncentivesModule | `ApplyRead`, `actionKind`, `addTargetStage`, `appliedFlag` |
| `Core/Proofs/VaultPayoutsNV` | 1: Pots | `bufIns2022Chain`, `op25_iff_and_t22_nv`, `op9_iff_and_t22_nv`, `openUserAta170Acct` |

## Which handler type each operation uses (lean-svm#210)

Read from the code of main 0c36a802 and the branches on 2026-12-23. `Handler` includes a `VerifiedHandlerN` started by `Handler.signedEntry`, `createEntry` or `signedClosesEntry`: these entries take that type and add the call.

Finished operations: 16. `Handler`: 11 (Governance 0, 1, 2, 3, 5, 7, 9, 10; EwmaOracle 1, 2; PropAmm 0). Older type: 5.

| Finished, older type | Type | Place |
|---|---|---|
| Insurance 1 Deposit | `VerifiedCpiHandler2` | `Insurance/Impl/DepositDsl.lean:111` |
| Insurance 4 RequestWithdraw | `VerifiedHandlerEv` | `Insurance/Impl/RequestDsl.lean:68` |
| Insurance 5 CancelWithdraw | `VerifiedHandlerEv` | `Insurance/Impl/CancelDsl.lean:27` |
| Insurance 6 Forfeit | `VerifiedHandlerNEv` | `Insurance/Impl/ForfeitDsl.lean:57` |
| Core 14 StartWindDown | `VerifiedHandlerEv` | `Core/Impl/Core.lean:51` |

New handlers that are not deployed:

| Where | `Handler` | Passed-account walk | Older type |
|---|---|---|---|
| core-landing | Core 16, 17 | Core 10, 12 (`svm_passed_walk`) | **Core 13 ClearPosition**, `VerifiedHandlerNEv`, `ClearPositionDsl.lean:50` |
| core-386-wmain | Core 6, 8, 9, 21, 24, 25 | - | - |
| core-op7 | Core 7 | - | - |
| wrip-ops-on-core | Core 19, 22, 26 | - | - |
| incentives-swap (handlers on main) | all 14 | - | - |
| limit-277 | all 6 | - | - |
| w143-gov-vote | Governance 4, 8 | - | - |
| w272-pool | Insurance 0, 2, 3 | - | - |
| Vault (main, vault-v3-pause, w185-vaultinit) | Vault 0, 1, 2, 3, 5, 6, 7, 8 and WithdrawAll | - | - |
| Reward (main) | all 5 | - | - |
| Adapter (main, port-oracles-ewma) | Init, Crank | - | - |

`ClearPositionDsl.lean` is also on the branches that are built on core-landing; it is one handler. The walk is a declared form of its own beside `Handler`; it is not one of the types that #210 removes.

## The 11 model files without a proved tie to the program

| File | lines | Promise it was meant to support | Used by | When it can go |
|---|---:|---|---|---|
| `PureTradeCore` | 123 | none: definitions only, no theorem | nobody | deleted, 909de490 |
| `AdlDustBoundary` | 11 | a true example on Core's own margin formula: deleveraging by one unit can raise a margin from 100 to 101 | `Percolator.lean`, TypedHygieneCheck | goes with the Core switch: w271's headline page has the rounding sentence |
| `PromiseCoreWorld` | 279 | the state of rows 1 to 5: custody, outflow, frozen rules, owner-only custody | the next two | with them |
| `PromiseCoreConservation` | 219 | rows 1, 2, 3: the vault covers what is owed; money leaves only by the named operations; rules of a live market stay | PromiseCoreFlatExit | when proved for all operations on main (w271 reports each): row 1 `Headline.StaysSane`; row 2 `Never.VaultFallsOnlyForSigners`; row 3 `Never.RulesNeverChange`, `ADexStays`, `NumbersAreNew` |
| `PromiseCoreCustodyNi` | 204 | rows 4, 5, 15: nobody else lowers a user's cash; withdrawing needs the owner; another market cannot take a position's locked margin | PromiseCoreFlatExit | when proved for all operations on main (w271 reports each): row 4 `Headline.Untouched` and `Never.OnlyMeTakesOutAndNamesAMatcher`; row 5 `Never.OnlyMeTakesOutAndNamesAMatcher`; row 15 `Headline.LockStaysWithUnits` |
| `PromiseCoreMultiDex` | 261 | row 17: one DEX cannot touch another. The disjointness part is derived from the runtime commit rule | PromiseMasterIndex | when proved for all operations on main (w271 reports each): row 17 `Never.DexesAreApart` |
| `PromiseCrossProgram6` | 323 | row 24: the six programs together keep all their promises | Promise6ProgCompiledRefinement | when row 24 is stated on the new handlers |
| `PromiseLpExitGame` | 294 | row 23: a queued exit takes a bounded number of attempts and pays the capped share | PromiseVaultLp, PromiseInsuranceLp | when Vault and Insurance both state the queued exit over real histories |
| `AbstractExitGame` | 244 | the general game behind row 23, also used for wind-down (row 16) and governance | PromiseLpExitGame, PromiseCoreOutageWindDown, PromiseGovernanceAndIncentives | with its last user |
| `AbstractRelyGuarantee` | 195 | the composition rule behind rows 17 and 24 | PromiseCoreMultiDex, PromiseCrossProgram6 | with its last user |
| `AbstractWorld` | 314 | the state type behind the files above | also PromiseCoreCompiledBridge, which is protected | only after the answer on the protected files |

So 134 lines have no promise behind them; none of the 11 is protected itself.

## The 47 protected files

"Old" is the number of theorems whose statement speaks of an old handler. "Carries" is what documents rest on it (rows of INVARIANTS.md; "text" is prose there). "Used by" leaves out the root file.

| File | lines | theorems | old | speaks of | carries | used by | proposal |
|---|---:|---:|---:|---|---|---|---|
| `AbstractCensorshipBounds` | 299 | 34 | 5 | Core | 10, 7, 8 | PromiseCoreLiqAndAdl, PromiseCoreOutageWindDown | goes after Core, once its rows have a new sentence |
| `AbstractCompanionSuite` | 1,289 | 47 | 35 | Adapter, Core, Limit, OracleAmm, Vault | 2s, LimitMatcher, OracleAmmMatcher, PercolatorVault, text | PromiseLinkedCoreCpi, PromiseRewardAndOracles, PromiseVaultLp, TypedCertifiedPercolatorVault and 1 more | goes after Adapter + Core + Limit + OracleAmm + Vault, once its rows have a new sentence |
| `AbstractGovernanceSpecs` | 315 | 16 | 10 | Governance | GovernanceModule | AbstractIncentivesSpecs, PromiseRewardAndOracles, TypedCertifiedGovernanceModule | goes after Governance, once its rows have a new sentence |
| `AbstractGovernanceSpecsCore` | 372 | 37 | 0 | - | - | AbstractGovernanceSpecs, PromiseCoreWaveHandlersSimple | arithmetic of an escrow model, not tied to a program |
| `AbstractIncentivesSpecs` | 1,467 | 78 | 65 | Incentives | IncentivesModule, text | PromiseGovernanceAndIncentives, PromiseIncentiveClaim, TypedCertifiedIncentivesModule | on incentives-swap the names already stand on the new sentences |
| `AbstractInsuranceSpecs` | 1,053 | 85 | 67 | Insurance | InsuranceModule | DepositTx, Insurance, PromiseCompBackwardSafety, TypedCertifiedInsuranceModule | goes after Insurance, once its rows have a new sentence |
| `AbstractSimpleSpecs` | 3,515 | 90 | 39 | Core | 25, text | AdminAndOracle, Core, InitPortfolio, LedgerC14 and 5 more | goes after Core, once its rows have a new sentence |
| `AbstractTradeAndLiqSpecs` | 1,475 | 64 | 46 | Core | 12, 13, text | AbstractToken2022VaultCpiTypes, LiquidateDslPreFacts, PromiseCoreBackwardSafety, PromiseCoreKernelFootprints and 4 more | goes after Core, once its rows have a new sentence |
| `PromiseCompBackwardSafety` | 436 | 7 | 6 | Insurance, Vault | LimitMatcher, PercolatorVault, text | PromiseMasterIndex | goes after Insurance + Vault, once its rows have a new sentence |
| `PromiseCoreBackwardSafety` | 877 | 21 | 19 | Core | text | PromiseMasterIndex | goes after Core, once its rows have a new sentence |
| `PromiseCoreCompiledBridge` | 839 | 32 | 14 | Core | 12, 13, 3, 5, 7, text | LedgerTraceInitDexAccounting, LedgerTraceNonNative, Promise6ProgCompiledRefinement, PromiseInsBufWithdrawCpi and 1 more | goes after Core, once its rows have a new sentence |
| `PromiseCoreCranksFwd` | 815 | 47 | 22 | Core | 16, text | PromiseMasterIndex, TradeOps, VaultCpiWithdraw, VaultWitness248 and 2 more | goes after Core, once its rows have a new sentence |
| `PromiseCoreFlatWithdrawFwd` | 687 | 30 | 5 | Core | 6, text | BufferAndIns, BufferAndInsSafety, Cash, LedgerNVHelpers and 4 more | goes after Core, once its rows have a new sentence |
| `PromiseCoreLiqAndAdl` | 307 | 14 | 6 | Core | 10, 11, 12, 14, text | PromiseCoreBackwardSafety | goes after Core, once its rows have a new sentence |
| `PromiseCoreMktInsLaw` | 435 | 25 | 8 | Core, Insurance | 18, text | Promise6ProgCompiledRefinement | goes after Core + Insurance, once its rows have a new sentence |
| `PromiseCoreTradeFwd` | 537 | 47 | 13 | Core | 14, text | LiquidateDslNVBase, PromiseMasterIndex, RiskTradeArith, RiskTradeInstances and 2 more | goes after Core, once its rows have a new sentence |
| `PromiseCoreWaveHandlersLiq` | 1,542 | 91 | 33 | Core | 2c, text | LedgerC13, Promise6ProgCompiledRefinement, Promise6ProgRg, PromiseCoreCompiledBridge and 5 more | goes after Core, once its rows have a new sentence |
| `PromiseCoreWaveHandlersTrade` | 1,519 | 89 | 21 | Core | - | PromiseCoreWaveHandlersSimple, PromiseCoreWaveHandlersTradeCore, TradeAndLiqHelpers, WindDown | goes after Core |
| `PromiseCoreWindDownFwd` | 764 | 11 | 5 | Core | 16, text | AdminAndOracle, LedgerNVHelpers, PromiseCoreCranksFwd, PromiseCoreFlatWithdrawFwd and 3 more | goes after Core, once its rows have a new sentence |
| `PromiseGovIncRewardFwd` | 101 | 15 | 11 | Governance | text | PromiseMasterIndex | already on the new Governance promises (S13) |
| `PromiseInsBufDelayedExitFwd` | 980 | 47 | 43 | Insurance | InsuranceModule, text | ExitStepQueueInstances, ExitStepReadback, Insurance, InsuranceExitFwd and 4 more | goes after Insurance, once its rows have a new sentence |
| `PromiseInsBufWithdrawCpi` | 2,855 | 85 | 32 | Insurance | 18, 19, InsuranceModule, text | InsuranceCpiNVWdr, Promise6ProgLinkedCpi, PromiseMasterIndex | goes after Insurance, once its rows have a new sentence |
| `PromiseInsuranceTxSpecs` | 277 | 13 | 11 | Insurance | text | AbstractInsuranceSpecsTrace | goes after Insurance, once its rows have a new sentence |
| `PromiseRewardClaimFwd` | 448 | 67 | 38 | Reward | text | PromiseMasterIndex | goes after Reward, once its rows have a new sentence |
| `PromiseToken2022Trace` | 557 | 24 | 4 | Core | 25 | Promise6ProgRg | goes after Core, once its rows have a new sentence |
| `PromiseVaultDelayedExitFwd` | 1,550 | 379 | 56 | Vault | PercolatorVault, text | Promise6ProgCompiledRefinement, PromiseMasterIndex, PromiseVaultPayFwd, Simd0460Safety and 2 more | goes after Vault, once its rows have a new sentence |
| `PromiseVaultPayFwd` | 10,247 | 340 | 161 | Adapter, Core, OracleAmm, Vault | PercolatorVault, text | PromiseMasterIndex, Simd0460Safety, VaultCpiWithdraw, VaultExitFwd and 2 more | goes with the Vault swap; the largest file of the repository |
| `RefineWindDown` | 140 | 7 | 7 | Core | 16, text | Core, PromiseCoreWindDownFwd, SimpleOpsDsl | goes after Core, once its rows have a new sentence |
| `TypedAdlSafety` | 228 | 23 | 2 | Core | 10, 9 | AbstractCensorshipBounds, PromiseCoreLiqAndAdl | goes after Core, once its rows have a new sentence |
| `TypedCertifiedCore` | 196 | 9 | 9 | Core | Core | TypedCertifiedIndex | stays, new rows and pins with the landing |
| `TypedCertifiedEvilMatcher` | 132 | 5 | 0 | - | EvilMatcher | TypedCertifiedIndex | stays |
| `TypedCertifiedEwmaOracle` | 51 | 6 | 6 | Adapter | EwmaOracle | TypedCertifiedIndex | stays, new rows and pins with the landing |
| `TypedCertifiedGovernanceModule` | 87 | 10 | 10 | Governance | GovernanceModule | TypedCertifiedIndex | stays, new rows and pins with the landing |
| `TypedCertifiedIncentivesModule` | 37 | 4 | 4 | Incentives | IncentivesModule | IncentivesHelpers, PromiseIncentiveClaim, TypedCertifiedIndex | stays, new rows and pins with the landing |
| `TypedCertifiedInsuranceModule` | 40 | 4 | 4 | Insurance | InsuranceModule | PromiseInsBufDelayedExitFwd, PromiseInsBufWithdrawCpi, TypedCertifiedIndex | stays, new rows and pins with the landing |
| `TypedCertifiedLimitMatcher` | 39 | 5 | 5 | Limit | LimitMatcher | TypedCertifiedIndex | stays, new rows and pins with the landing |
| `TypedCertifiedMatcher` | 150 | 6 | 6 | PropAmm | Matcher | TypedCertifiedIndex | stays, new rows and pins with the landing |
| `TypedCertifiedOracleAdapter` | 52 | 6 | 6 | Adapter | OracleAdapter | TypedCertifiedIndex | stays, new rows and pins with the landing |
| `TypedCertifiedOracleAmmMatcher` | 108 | 7 | 7 | Adapter, OracleAmm | OracleAmmMatcher | TypedCertifiedIndex | stays, new rows and pins with the landing |
| `TypedCertifiedPercolatorVault` | 42 | 5 | 5 | Vault | PercolatorVault | ExitStepReadback, PromiseVaultDelayedExitFwd, PromiseVaultPayFwd, TypedCertifiedIndex and 1 more | stays, new rows and pins with the landing |
| `TypedCertifiedRewardModule` | 69 | 9 | 9 | Reward | RewardModule | PromiseRewardClaimFwd, TypedCertifiedIndex | stays, new rows and pins with the landing |
| `TypedChainComposition` | 853 | 66 | 18 | Core | 1c, 2c, text | AbstractCompanionSuite, AbstractKernelSpecsCtx, AbstractWorld, CashFrame and 9 more | goes after Core, once its rows have a new sentence |
| `TypedCompanionFixes` | 314 | 28 | 27 | Adapter, PropAmm, Reward, Vault | EwmaOracle, OracleAdapter, PercolatorVault, RewardModule, text | PromiseRewardAndOracles | goes after Adapter + PropAmm + Reward + Vault, once its rows have a new sentence |
| `TypedEwmaAndOcoSpecs` | 210 | 14 | 8 | Adapter, Limit | EwmaOracle, LimitMatcher, text | AbstractCompanionSuite, PromiseRewardAndOracles, PromiseVaultDelayedExitFwd, TypedCertifiedEwmaOracle and 1 more | goes after Adapter + Limit, once its rows have a new sentence |
| `TypedOracleAdapterSpecs` | 505 | 18 | 13 | Adapter, Core | 7, OracleAdapter, text | AbstractCensorshipBounds, PromiseRewardAndOracles, TypedCertifiedOracleAdapter | goes after Adapter + Core, once its rows have a new sentence |
| `TypedOracleAmmSpecs` | 307 | 10 | 9 | Adapter, OracleAmm | OracleAmmMatcher | PromiseCompanionFootprints, PromiseRewardAndOracles, TypedCertifiedOracleAmmMatcher | goes after Adapter + OracleAmm, once its rows have a new sentence |
| `TypedRewardModuleSpecs` | 910 | 41 | 26 | Reward | RewardModule, text | PromiseRewardAndOracles, RewardCrossPrep, RewardStart, RewardStartFundedExec and 1 more | goes after Reward, once its rows have a new sentence |

## Every file that goes or changes

Sorted by size. Protected files are in the table above, files that stay as they are in the list at the end.

| File | lines | verdict | why it is legacy | what replaces it | landing |
|---|---:|---|---|---|---|
| `Insurance/Proofs/Insurance.lean` | 3,399 | goes | proofs that speak only of the old handler | Insurance/Impl/{InitPool,Deposit,Withdraw,Close,Request,Cancel,Forfeit}Dsl.lean and their Audit files | w272-pool: Op 3 is done, the handlers of Ops 0 and 2 are written, not proved |
| `Incentives/Proofs/IncentivesDslEq.lean` | 3,244 | goes | proves the handler equal to its text before the DSL | the 14 declared handlers (Incentives/Impl/*.lean) and Incentives/Audit | incentives-swap, deletes this file already |
| `Verify/PromiseCoreDebitFwd.lean` | 2,560 | goes, sentence first | sentence about several programs, stated on the old handlers of Core + Insurance | the same sentence on the new handlers, or a sentence of the new Audit files that implies it | the last of Core + Insurance; INVARIANTS.md rows text |
| `Core/Proofs/WindDown.lean` | 2,485 | goes | proofs that speak only of the old handler | Core/Impl/{Portfolio*,Settle,Takeover,Claim,ClearPositionDsl,Resolve,...}.lean and Core/Audit/{Portfolio,Positions,ClearPosition,Resolve,...} | core-landing |
| `Vault/Proofs/Vault.lean` | 1,994 | goes | proofs that speak only of the old handler | Vault/Impl/Vault{Init,Deposit,Withdraw,Queue,Pause,SetMatcher}.lean, Vault/Audit/{Queue,Requests,Pause,Reopen,Payout,SetVaultMatcher} | Vault swap, in one push with Core (vault-v3-pause, w185-vaultinit) |
| `Vault/Proofs/VaultExitFwd.lean` | 1,927 | goes | proofs that speak only of the old handler | Vault/Impl/Vault{Init,Deposit,Withdraw,Queue,Pause,SetMatcher}.lean, Vault/Audit/{Queue,Requests,Pause,Reopen,Payout,SetVaultMatcher} | Vault swap, in one push with Core (vault-v3-pause, w185-vaultinit) |
| `Verify/TypedRefreshDslBridge.lean` | 1,897 | goes | proofs that speak of the old handlers of Core | the new proofs | the last of Core |
| `Verify/AbstractVaultSpecsCollateral.lean` | 1,841 | goes, sentence first | sentence about several programs, stated on the old handlers of Core | the same sentence on the new handlers, or a sentence of the new Audit files that implies it | the last of Core; INVARIANTS.md rows 2s |
| `Core/Proofs/LiquidateDslMode1.lean` | 1,817 | goes | proofs that speak only of the old handler | Core/Impl/{Portfolio*,Settle,Takeover,Claim,ClearPositionDsl,Resolve,...}.lean and Core/Audit/{Portfolio,Positions,ClearPosition,Resolve,...} | core-landing |
| `Vault/Proofs/VaultWitness248.lean` | 1,814 | goes | proofs that speak only of the old handler | Vault/Impl/Vault{Init,Deposit,Withdraw,Queue,Pause,SetMatcher}.lean, Vault/Audit/{Queue,Requests,Pause,Reopen,Payout,SetVaultMatcher} | Vault swap, in one push with Core (vault-v3-pause, w185-vaultinit) |
| `Matchers/Proofs/LimitMatcherFillLoop.lean` | 1,781 | goes | proofs that speak only of the old handler | Percolator/LimitBook* and Matchers/Audit/LimitBook.lean | limit-277, deletes this file already |
| `Core/Proofs/LiquidateDsl.lean` | 1,761 | goes | proofs that speak only of the old handler | Core/Impl/{Portfolio*,Settle,Takeover,Claim,ClearPositionDsl,Resolve,...}.lean and Core/Audit/{Portfolio,Positions,ClearPosition,Resolve,...} | core-landing |
| `Core/Proofs/LiquidateDslModes.lean` | 1,758 | goes | proofs that speak only of the old handler | Core/Impl/{Portfolio*,Settle,Takeover,Claim,ClearPositionDsl,Resolve,...}.lean and Core/Audit/{Portfolio,Positions,ClearPosition,Resolve,...} | core-landing |
| `Incentives/Proofs/IncentivesScoreLedger.lean` | 1,757 | goes | proofs that speak only of the old handler | the 14 declared handlers (Incentives/Impl/*.lean) and Incentives/Audit | incentives-swap, deletes this file already |
| `Oracles/Proofs/OracleAdapterCrankPost.lean` | 1,724 | goes | proofs that speak only of the old handler | Oracle/Impl/Adapter{Init,Crank,Record}Dsl.lean, Oracle/Records.lean, Oracle/Impl/Scale.lean | port-oracles-ewma |
| `PercolatorVault.lean` | 1,711 | goes | old handler form: hand-written SolanaM around Query stages (VerifiedPostStage, CpiUpdate2, *HandlerEv/NEv) | Vault/Impl/Vault{Init,Deposit,Withdraw,Queue,Pause,SetMatcher}.lean, Vault/Audit/{Queue,Requests,Pause,Reopen,Payout,SetVaultMatcher} | Vault swap, in one push with Core (vault-v3-pause, w185-vaultinit) |
| `Core/Proofs/AdminAndOracle.lean` | 1,653 | goes | proofs that speak only of the old handler | Core/Impl/{Portfolio*,Settle,Takeover,Claim,ClearPositionDsl,Resolve,...}.lean and Core/Audit/{Portfolio,Positions,ClearPosition,Resolve,...} | core-landing |
| `Matchers/Proofs/LimitMatcherFillL3.lean` | 1,651 | goes | proofs that speak only of the old handler | Percolator/LimitBook* and Matchers/Audit/LimitBook.lean | limit-277, deletes this file already |
| `Vault/Proofs/VaultWitnessOpen.lean` | 1,556 | goes | proofs that speak only of the old handler | Vault/Impl/Vault{Init,Deposit,Withdraw,Queue,Pause,SetMatcher}.lean, Vault/Audit/{Queue,Requests,Pause,Reopen,Payout,SetVaultMatcher} | Vault swap, in one push with Core (vault-v3-pause, w185-vaultinit) |
| `Vault/Proofs/VaultCpiWithdraw.lean` | 1,544 | goes | proofs that speak only of the old handler | Vault/Impl/Vault{Init,Deposit,Withdraw,Queue,Pause,SetMatcher}.lean, Vault/Audit/{Queue,Requests,Pause,Reopen,Payout,SetVaultMatcher} | Vault swap, in one push with Core (vault-v3-pause, w185-vaultinit) |
| `Vault/Proofs/VaultSettlePre.lean` | 1,531 | goes | proofs that speak only of the old handler | Vault/Impl/Vault{Init,Deposit,Withdraw,Queue,Pause,SetMatcher}.lean, Vault/Audit/{Queue,Requests,Pause,Reopen,Payout,SetVaultMatcher} | Vault swap, in one push with Core (vault-v3-pause, w185-vaultinit) |
| `Reward/Proofs/RewardStart.lean` | 1,469 | goes | proofs that speak only of the old handler | Reward/Impl/{InitReward,StartEpoch,SubmitBid,SettleEpoch,ClaimQuote}Dsl.lean and their Audit files | Reward swap, after w-frame and w-init-reward |
| `Incentives/Proofs/IncentivesAdmin.lean` | 1,440 | goes | proofs that speak only of the old handler | the 14 declared handlers (Incentives/Impl/*.lean) and Incentives/Audit | incentives-swap, deletes this file already |
| `Core/Proofs/LiquidateDslNVMode1Pre.lean` | 1,431 | goes | proofs that speak only of the old handler | Core/Impl/{Portfolio*,Settle,Takeover,Claim,ClearPositionDsl,Resolve,...}.lean and Core/Audit/{Portfolio,Positions,ClearPosition,Resolve,...} | core-landing |
| `Verify/PromiseCoreWaveHandlersTradeMatcher.lean` | 1,417 | goes | proofs that speak of the old handlers of Core | the new proofs | the last of Core |
| `Vault/Proofs/VaultSettleFwd.lean` | 1,411 | goes | proofs that speak only of the old handler | Vault/Impl/Vault{Init,Deposit,Withdraw,Queue,Pause,SetMatcher}.lean, Vault/Audit/{Queue,Requests,Pause,Reopen,Payout,SetVaultMatcher} | Vault swap, in one push with Core (vault-v3-pause, w185-vaultinit) |
| `Vault/Proofs/VaultCpiDepSettle.lean` | 1,407 | goes | proofs that speak only of the old handler | Vault/Impl/Vault{Init,Deposit,Withdraw,Queue,Pause,SetMatcher}.lean, Vault/Audit/{Queue,Requests,Pause,Reopen,Payout,SetVaultMatcher} | Vault swap, in one push with Core (vault-v3-pause, w185-vaultinit) |
| `Core/Kernels.lean` | 1,392 | goes | old handler form: hand-written SolanaM around Query stages (VerifiedPostStage, CpiUpdate2, *HandlerEv/NEv) | Core/Impl/{Portfolio*,Settle,Takeover,Claim,ClearPositionDsl,Resolve,...}.lean and Core/Audit/{Portfolio,Positions,ClearPosition,Resolve,...} | core-landing |
| `Reward/Proofs/RewardClaimCore.lean` | 1,392 | goes | proofs that speak only of the old handler | Reward/Impl/{InitReward,StartEpoch,SubmitBid,SettleEpoch,ClaimQuote}Dsl.lean and their Audit files | Reward swap, after w-frame and w-init-reward |
| `Reward/Proofs/RewardBid.lean` | 1,385 | goes | proofs that speak only of the old handler | Reward/Impl/{InitReward,StartEpoch,SubmitBid,SettleEpoch,ClaimQuote}Dsl.lean and their Audit files | Reward swap, after w-frame and w-init-reward |
| `Core/Proofs/TradeMatcher.lean` | 1,381 | goes | proofs that speak only of the old handler | Core/Impl/{Portfolio*,Settle,Takeover,Claim,ClearPositionDsl,Resolve,...}.lean and Core/Audit/{Portfolio,Positions,ClearPosition,Resolve,...} | core-landing |
| `Matchers/Proofs/OracleAmmQuote.lean` | 1,374 | goes | proofs that speak only of the old handler | OracleAmm{Create,AddPlan,Stored}.lean is the first half of Init; Ops 2, 3, 4 have nothing | OracleAmm: NO LANDING YET |
| `Oracles/Proofs/EwmaOracleInit.lean` | 1,357 | goes | proofs that speak only of the old handler | EwmaInitPlan.lean is the start; Op 0 has no declared handler yet | EwmaOracle Op 0: NO LANDING YET |
| `Oracles/Proofs/EwmaOracleInitHelper.lean` | 1,356 | goes | proofs that speak only of the old handler | EwmaInitPlan.lean is the start; Op 0 has no declared handler yet | EwmaOracle Op 0: NO LANDING YET |
| `Core/Proofs/TradeMatcherNV.lean` | 1,345 | goes | proofs that speak only of the old handler | Core/Impl/{Portfolio*,Settle,Takeover,Claim,ClearPositionDsl,Resolve,...}.lean and Core/Audit/{Portfolio,Positions,ClearPosition,Resolve,...} | core-landing |
| `Verify/Promise6ProgCompiledRefinement.lean` | 1,343 | goes, sentence first | sentence about several programs, stated on the old handlers of Core + Governance + Incentives + Insurance + Limit + OracleAmm + Reward + Vault | the same sentence on the new handlers, or a sentence of the new Audit files that implies it | the last of Core + Governance + Incentives + Insurance + Limit + OracleAmm + Reward + Vault; INVARIANTS.md rows 24,text |
| `Reward/Proofs/RewardBidCore.lean` | 1,342 | goes | proofs that speak only of the old handler | Reward/Impl/{InitReward,StartEpoch,SubmitBid,SettleEpoch,ClaimQuote}Dsl.lean and their Audit files | Reward swap, after w-frame and w-init-reward |
| `Verify/InsuranceContract.lean` | 1,322 | goes | support that only old proofs use | nothing; the new proofs do not use it | with Insurance |
| `Reward/Proofs/RewardInitCore.lean` | 1,299 | goes | proofs that speak only of the old handler | Reward/Impl/{InitReward,StartEpoch,SubmitBid,SettleEpoch,ClaimQuote}Dsl.lean and their Audit files | Reward swap, after w-frame and w-init-reward |
| `Incentives/Proofs/IncentivesOp3NV.lean` | 1,289 | goes | proofs that speak only of the old handler | the 14 declared handlers (Incentives/Impl/*.lean) and Incentives/Audit | incentives-swap, deletes this file already |
| `Vault/Proofs/VaultSpotEquity.lean` | 1,287 | goes | proofs that speak only of the old handler | Vault/Impl/Vault{Init,Deposit,Withdraw,Queue,Pause,SetMatcher}.lean, Vault/Audit/{Queue,Requests,Pause,Reopen,Payout,SetVaultMatcher} | Vault swap, in one push with Core (vault-v3-pause, w185-vaultinit) |
| `Vault/Proofs/VaultExitFwdNV.lean` | 1,279 | goes | proofs that speak only of the old handler | Vault/Impl/Vault{Init,Deposit,Withdraw,Queue,Pause,SetMatcher}.lean, Vault/Audit/{Queue,Requests,Pause,Reopen,Payout,SetVaultMatcher} | Vault swap, in one push with Core (vault-v3-pause, w185-vaultinit) |
| `Reward/Proofs/RewardInitPeel.lean` | 1,249 | goes | proofs that speak only of the old handler | Reward/Impl/{InitReward,StartEpoch,SubmitBid,SettleEpoch,ClaimQuote}Dsl.lean and their Audit files | Reward swap, after w-frame and w-init-reward |
| `Matchers/Proofs/LimitMatcherSvm.lean` | 1,247 | goes | proofs that speak only of the old handler | Percolator/LimitBook* and Matchers/Audit/LimitBook.lean | limit-277, deletes this file already |
| `Core/Proofs/LiquidateDslBase.lean` | 1,235 | goes | proofs that speak only of the old handler | Core/Impl/{Portfolio*,Settle,Takeover,Claim,ClearPositionDsl,Resolve,...}.lean and Core/Audit/{Portfolio,Positions,ClearPosition,Resolve,...} | core-landing |
| `Verify/AbstractToken2022VaultCpi.lean` | 1,234 | goes | support that only old proofs use | nothing; the new proofs do not use it | with its last old user: AbstractVaultSpecsFinalize, PromiseToken2022Trace |
| `Incentives/Proofs/IncentivesEpochInvOps.lean` | 1,226 | goes | proofs that speak only of the old handler | the 14 declared handlers (Incentives/Impl/*.lean) and Incentives/Audit | incentives-swap, deletes this file already |
| `Incentives/Proofs/IncentivesOp5Step1.lean` | 1,226 | goes | proofs that speak only of the old handler | the 14 declared handlers (Incentives/Impl/*.lean) and Incentives/Audit | incentives-swap, deletes this file already |
| `Vault/Proofs/VaultSettleClock.lean` | 1,226 | goes | proofs that speak only of the old handler | Vault/Impl/Vault{Init,Deposit,Withdraw,Queue,Pause,SetMatcher}.lean, Vault/Audit/{Queue,Requests,Pause,Reopen,Payout,SetVaultMatcher} | Vault swap, in one push with Core (vault-v3-pause, w185-vaultinit) |
| `Core/Proofs/LiquidateDslHelpers.lean` | 1,220 | goes | proofs that speak only of the old handler | Core/Impl/{Portfolio*,Settle,Takeover,Claim,ClearPositionDsl,Resolve,...}.lean and Core/Audit/{Portfolio,Positions,ClearPosition,Resolve,...} | core-landing |
| `Verify/PromiseCoreKernelFwd.lean` | 1,217 | goes, sentence first | sentence about several programs, stated on the old handlers of Core | the same sentence on the new handlers, or a sentence of the new Audit files that implies it | the last of Core; INVARIANTS.md rows 14 |
| `Incentives/Proofs/IncentivesOp5NV.lean` | 1,216 | goes | proofs that speak only of the old handler | the 14 declared handlers (Incentives/Impl/*.lean) and Incentives/Audit | incentives-swap, deletes this file already |
| `Reward/Proofs/RewardDslEq.lean` | 1,202 | goes | proves the handler equal to its text before the DSL | Reward/Impl/{InitReward,StartEpoch,SubmitBid,SettleEpoch,ClaimQuote}Dsl.lean and their Audit files | Reward swap, after w-frame and w-init-reward |
| `Core/Proofs/Withdraw.lean` | 1,201 | changes | final form or thin module, but the records or the entry change | itself | core-landing |
| `Incentives/Proofs/IncentivesOp5Custody.lean` | 1,198 | goes | proofs that speak only of the old handler | the 14 declared handlers (Incentives/Impl/*.lean) and Incentives/Audit | incentives-swap, deletes this file already |
| `Core/Proofs/LiquidateDslNVMode1Fee.lean` | 1,188 | goes | proofs that speak only of the old handler | Core/Impl/{Portfolio*,Settle,Takeover,Claim,ClearPositionDsl,Resolve,...}.lean and Core/Audit/{Portfolio,Positions,ClearPosition,Resolve,...} | core-landing |
| `Vault/Proofs/VaultWitnessMatured.lean` | 1,187 | goes | proofs that speak only of the old handler | Vault/Impl/Vault{Init,Deposit,Withdraw,Queue,Pause,SetMatcher}.lean, Vault/Audit/{Queue,Requests,Pause,Reopen,Payout,SetVaultMatcher} | Vault swap, in one push with Core (vault-v3-pause, w185-vaultinit) |
| `Matchers/Proofs/OracleAmmFeed.lean` | 1,186 | goes | proofs that speak only of the old handler | OracleAmm{Create,AddPlan,Stored}.lean is the first half of Init; Ops 2, 3, 4 have nothing | OracleAmm: NO LANDING YET |
| `Core/Proofs/LiquidateDslNVBase.lean` | 1,184 | goes | proofs that speak only of the old handler | Core/Impl/{Portfolio*,Settle,Takeover,Claim,ClearPositionDsl,Resolve,...}.lean and Core/Audit/{Portfolio,Positions,ClearPosition,Resolve,...} | core-landing |
| `Oracles/Proofs/OracleAdapterInit.lean` | 1,178 | goes | proofs that speak only of the old handler | Oracle/Impl/Adapter{Init,Crank,Record}Dsl.lean, Oracle/Records.lean, Oracle/Impl/Scale.lean | port-oracles-ewma |
| `Oracles/Proofs/OracleAdapterCrank.lean` | 1,174 | goes | proofs that speak only of the old handler | Oracle/Impl/Adapter{Init,Crank,Record}Dsl.lean, Oracle/Records.lean, Oracle/Impl/Scale.lean | port-oracles-ewma |
| `Verify/AbstractKernelSpecs.lean` | 1,138 | goes, sentence first | sentence about several programs, stated on the old handlers of Core | the same sentence on the new handlers, or a sentence of the new Audit files that implies it | the last of Core; INVARIANTS.md rows 11,15,text |
| `Verify/PromiseCoreWaveHandlersSimple.lean` | 1,131 | goes, sentence first | sentence about several programs, stated on the old handlers of Core | the same sentence on the new handlers, or a sentence of the new Audit files that implies it | the last of Core; INVARIANTS.md rows 7 |
| `Core/Proofs/TradeOps.lean` | 1,128 | goes | proofs that speak only of the old handler | Core/Impl/{Portfolio*,Settle,Takeover,Claim,ClearPositionDsl,Resolve,...}.lean and Core/Audit/{Portfolio,Positions,ClearPosition,Resolve,...} | core-landing |
| `Core/Proofs/LedgerNVHelpers.lean` | 1,115 | goes | proofs that speak only of the old handler | Core/Impl/{Portfolio*,Settle,Takeover,Claim,ClearPositionDsl,Resolve,...}.lean and Core/Audit/{Portfolio,Positions,ClearPosition,Resolve,...} | core-landing |
| `Governance/Proofs/GovernanceEscrowLedger.lean` | 1,106 | changes | final form or thin module, but the records or the entry change | itself | w143-gov-vote |
| `Vault/Proofs/VaultSpotSettle.lean` | 1,106 | goes | proofs that speak only of the old handler | Vault/Impl/Vault{Init,Deposit,Withdraw,Queue,Pause,SetMatcher}.lean, Vault/Audit/{Queue,Requests,Pause,Reopen,Payout,SetVaultMatcher} | Vault swap, in one push with Core (vault-v3-pause, w185-vaultinit) |
| `Incentives/Proofs/IncentivesClaimOp3.lean` | 1,105 | goes | proofs that speak only of the old handler | the 14 declared handlers (Incentives/Impl/*.lean) and Incentives/Audit | incentives-swap, deletes this file already |
| `Incentives/Proofs/IncentivesOp5Step0.lean` | 1,105 | goes | proofs that speak only of the old handler | the 14 declared handlers (Incentives/Impl/*.lean) and Incentives/Audit | incentives-swap, deletes this file already |
| `Insurance/Proofs/RealCoreNoForge.lean` | 1,105 | goes | proofs that speak only of the old handler | Insurance/Impl/{InitPool,Deposit,Withdraw,Close,Request,Cancel,Forfeit}Dsl.lean and their Audit files | w272-pool: Op 3 is done, the handlers of Ops 0 and 2 are written, not proved |
| `Insurance/Proofs/RealCoreOp0.lean` | 1,104 | goes | proofs that speak only of the old handler | Insurance/Impl/{InitPool,Deposit,Withdraw,Close,Request,Cancel,Forfeit}Dsl.lean and their Audit files | w272-pool: Op 3 is done, the handlers of Ops 0 and 2 are written, not proved |
| `Core/Proofs/LiquidateDslEq.lean` | 1,101 | goes | proves the handler equal to its text before the DSL | Core/Impl/{Portfolio*,Settle,Takeover,Claim,ClearPositionDsl,Resolve,...}.lean and Core/Audit/{Portfolio,Positions,ClearPosition,Resolve,...} | core-landing |
| `Governance/Proofs/GovernanceOp6Alloc.lean` | 1,094 | goes | proofs that speak only of the old handler | Governance/Impl/{OpenRealm,Lock,Propose,Vote,Decide,Close}.lean and Governance/Audit | w143-gov-vote |
| `Reward/Proofs/RewardLedgerStart.lean` | 1,094 | goes | proofs that speak only of the old handler | Reward/Impl/{InitReward,StartEpoch,SubmitBid,SettleEpoch,ClaimQuote}Dsl.lean and their Audit files | Reward swap, after w-frame and w-init-reward |
| `Incentives/Proofs/IncentivesEpochInv.lean` | 1,087 | goes | proofs that speak only of the old handler | the 14 declared handlers (Incentives/Impl/*.lean) and Incentives/Audit | incentives-swap, deletes this file already |
| `Core/Proofs/TradeMatcherCpiNV.lean` | 1,085 | goes | proofs that speak only of the old handler | Core/Impl/{Portfolio*,Settle,Takeover,Claim,ClearPositionDsl,Resolve,...}.lean and Core/Audit/{Portfolio,Positions,ClearPosition,Resolve,...} | core-landing |
| `Reward/Proofs/RewardCrossReadback.lean` | 1,084 | goes | proofs that speak only of the old handler | Reward/Impl/{InitReward,StartEpoch,SubmitBid,SettleEpoch,ClaimQuote}Dsl.lean and their Audit files | Reward swap, after w-frame and w-init-reward |
| `Matchers/Proofs/LimitMatcherCore.lean` | 1,072 | goes | proofs that speak only of the old handler | Percolator/LimitBook* and Matchers/Audit/LimitBook.lean | limit-277, deletes this file already |
| `Vault/Proofs/VaultSpotCpi7.lean` | 1,069 | goes | proofs that speak only of the old handler | Vault/Impl/Vault{Init,Deposit,Withdraw,Queue,Pause,SetMatcher}.lean, Vault/Audit/{Queue,Requests,Pause,Reopen,Payout,SetVaultMatcher} | Vault swap, in one push with Core (vault-v3-pause, w185-vaultinit) |
| `Reward/Proofs/RewardClaimNV.lean` | 1,068 | goes | proofs that speak only of the old handler | Reward/Impl/{InitReward,StartEpoch,SubmitBid,SettleEpoch,ClaimQuote}Dsl.lean and their Audit files | Reward swap, after w-frame and w-init-reward |
| `Reward/Proofs/RewardBurnPrep.lean` | 1,066 | goes | proofs that speak only of the old handler | Reward/Impl/{InitReward,StartEpoch,SubmitBid,SettleEpoch,ClaimQuote}Dsl.lean and their Audit files | Reward swap, after w-frame and w-init-reward |
| `RewardModule.lean` | 1,055 | goes | old handler form: hand-written SolanaM around Query stages (VerifiedPostStage, CpiUpdate2, *HandlerEv/NEv) | Reward/Impl/{InitReward,StartEpoch,SubmitBid,SettleEpoch,ClaimQuote}Dsl.lean and their Audit files | Reward swap, after w-frame and w-init-reward |
| `Matchers/Proofs/OracleAmmMatcherInitQuote.lean` | 1,054 | goes | proofs that speak only of the old handler | OracleAmm{Create,AddPlan,Stored}.lean is the first half of Init; Ops 2, 3, 4 have nothing | OracleAmm: NO LANDING YET |
| `Reward/Proofs/RewardSettle.lean` | 1,052 | goes | proofs that speak only of the old handler | Reward/Impl/{InitReward,StartEpoch,SubmitBid,SettleEpoch,ClaimQuote}Dsl.lean and their Audit files | Reward swap, after w-frame and w-init-reward |
| `Matchers/Proofs/OracleAmmMatcherNVKit.lean` | 1,051 | goes | proofs that speak only of the old handler | OracleAmm{Create,AddPlan,Stored}.lean is the first half of Init; Ops 2, 3, 4 have nothing | OracleAmm: NO LANDING YET |
| `Matchers/Proofs/LimitMatcherFillBooks.lean` | 1,050 | goes | proofs that speak only of the old handler | Percolator/LimitBook* and Matchers/Audit/LimitBook.lean | limit-277, deletes this file already |
| `Insurance/Proofs/InsuranceExitNV.lean` | 1,047 | goes | proofs that speak only of the old handler | Insurance/Impl/{InitPool,Deposit,Withdraw,Close,Request,Cancel,Forfeit}Dsl.lean and their Audit files | w272-pool: Op 3 is done, the handlers of Ops 0 and 2 are written, not proved |
| `Reward/Proofs/RewardSettleCore.lean` | 1,044 | goes | proofs that speak only of the old handler | Reward/Impl/{InitReward,StartEpoch,SubmitBid,SettleEpoch,ClaimQuote}Dsl.lean and their Audit files | Reward swap, after w-frame and w-init-reward |
| `Core/Proofs/LiquidateDslNV.lean` | 1,037 | goes | proofs that speak only of the old handler | Core/Impl/{Portfolio*,Settle,Takeover,Claim,ClearPositionDsl,Resolve,...}.lean and Core/Audit/{Portfolio,Positions,ClearPosition,Resolve,...} | core-landing |
| `Reward/Proofs/RewardLedgerBid.lean` | 1,037 | goes | proofs that speak only of the old handler | Reward/Impl/{InitReward,StartEpoch,SubmitBid,SettleEpoch,ClaimQuote}Dsl.lean and their Audit files | Reward swap, after w-frame and w-init-reward |
| `Insurance/Proofs/InsuranceExitWriteback.lean` | 1,024 | goes | proofs that speak only of the old handler | Insurance/Impl/{InitPool,Deposit,Withdraw,Close,Request,Cancel,Forfeit}Dsl.lean and their Audit files | w272-pool: Op 3 is done, the handlers of Ops 0 and 2 are written, not proved |
| `Matchers/Proofs/OracleAmmMatcherQuoteSvm.lean` | 1,024 | goes | proofs that speak only of the old handler | OracleAmm{Create,AddPlan,Stored}.lean is the first half of Init; Ops 2, 3, 4 have nothing | OracleAmm: NO LANDING YET |
| `Oracles/Proofs/OracleAdapterCommon.lean` | 1,022 | goes | proofs that speak only of the old handler | Oracle/Impl/Adapter{Init,Crank,Record}Dsl.lean, Oracle/Records.lean, Oracle/Impl/Scale.lean | port-oracles-ewma |
| `Insurance/Proofs/InsuranceExitFwd.lean` | 1,021 | goes | proofs that speak only of the old handler | Insurance/Impl/{InitPool,Deposit,Withdraw,Close,Request,Cancel,Forfeit}Dsl.lean and their Audit files | w272-pool: Op 3 is done, the handlers of Ops 0 and 2 are written, not proved |
| `Matchers/Proofs/OracleAmmMatcherInitSvm.lean` | 1,017 | goes | proofs that speak only of the old handler | OracleAmm{Create,AddPlan,Stored}.lean is the first half of Init; Ops 2, 3, 4 have nothing | OracleAmm: NO LANDING YET |
| `Insurance/Proofs/InsuranceFrameKit.lean` | 1,016 | goes | proofs that speak only of the old handler | Insurance/Impl/{InitPool,Deposit,Withdraw,Close,Request,Cancel,Forfeit}Dsl.lean and their Audit files | w272-pool: Op 3 is done, the handlers of Ops 0 and 2 are written, not proved |
| `Reward/Proofs/RewardLedgerSettle.lean` | 1,011 | goes | proofs that speak only of the old handler | Reward/Impl/{InitReward,StartEpoch,SubmitBid,SettleEpoch,ClaimQuote}Dsl.lean and their Audit files | Reward swap, after w-frame and w-init-reward |
| `Reward/Proofs/RewardBidNV.lean` | 987 | goes | proofs that speak only of the old handler | Reward/Impl/{InitReward,StartEpoch,SubmitBid,SettleEpoch,ClaimQuote}Dsl.lean and their Audit files | Reward swap, after w-frame and w-init-reward |
| `Reward/Proofs/RewardSettleTail.lean` | 985 | goes | proofs that speak only of the old handler | Reward/Impl/{InitReward,StartEpoch,SubmitBid,SettleEpoch,ClaimQuote}Dsl.lean and their Audit files | Reward swap, after w-frame and w-init-reward |
| `Reward/Proofs/RewardClaimLiveness.lean` | 982 | goes | proofs that speak only of the old handler | Reward/Impl/{InitReward,StartEpoch,SubmitBid,SettleEpoch,ClaimQuote}Dsl.lean and their Audit files | Reward swap, after w-frame and w-init-reward |
| `Verify/ClaimResolvedDslSpec.lean` | 980 | goes | proofs that speak of the old handlers of Core | the new proofs | the last of Core |
| `Core/Proofs/WithdrawNV.lean` | 976 | goes | proofs that speak only of the old handler | Core/Impl/{Portfolio*,Settle,Takeover,Claim,ClearPositionDsl,Resolve,...}.lean and Core/Audit/{Portfolio,Positions,ClearPosition,Resolve,...} | core-landing |
| `Core/Proofs/LiquidateDslPortHealth.lean` | 964 | goes | proofs that speak only of the old handler | Core/Impl/{Portfolio*,Settle,Takeover,Claim,ClearPositionDsl,Resolve,...}.lean and Core/Audit/{Portfolio,Positions,ClearPosition,Resolve,...} | core-landing |
| `Core/Proofs/LedgerNV.lean` | 957 | goes | proofs that speak only of the old handler | Core/Impl/{Portfolio*,Settle,Takeover,Claim,ClearPositionDsl,Resolve,...}.lean and Core/Audit/{Portfolio,Positions,ClearPosition,Resolve,...} | core-landing |
| `Reward/Proofs/RewardBurnFwd.lean` | 957 | goes | proofs that speak only of the old handler | Reward/Impl/{InitReward,StartEpoch,SubmitBid,SettleEpoch,ClaimQuote}Dsl.lean and their Audit files | Reward swap, after w-frame and w-init-reward |
| `Incentives/Proofs/IncentivesClaimFwd.lean` | 954 | goes | proofs that speak only of the old handler | the 14 declared handlers (Incentives/Impl/*.lean) and Incentives/Audit | incentives-swap, deletes this file already |
| `Vault/Proofs/VaultSpotNoDilution.lean` | 950 | goes | proofs that speak only of the old handler | Vault/Impl/Vault{Init,Deposit,Withdraw,Queue,Pause,SetMatcher}.lean, Vault/Audit/{Queue,Requests,Pause,Reopen,Payout,SetVaultMatcher} | Vault swap, in one push with Core (vault-v3-pause, w185-vaultinit) |
| `Matchers/Proofs/MatcherCalleeContract.lean` | 948 | goes | proofs that speak only of the old handler | MatcherInit.lean for Op 0; Ops 1 and 2 have nothing | PropAmm: NO LANDING YET |
| `Verify/PromiseCoreWaveHandlersTradeCore.lean` | 946 | goes | proofs that speak of the old handlers of Core | the new proofs | the last of Core |
| `Reward/Proofs/RewardLedgerSettlePre.lean` | 943 | goes | proofs that speak only of the old handler | Reward/Impl/{InitReward,StartEpoch,SubmitBid,SettleEpoch,ClaimQuote}Dsl.lean and their Audit files | Reward swap, after w-frame and w-init-reward |
| `Incentives/Proofs/IncentivesCpiFwdHelpers.lean` | 941 | goes | proofs that speak only of the old handler | the 14 declared handlers (Incentives/Impl/*.lean) and Incentives/Audit | incentives-swap, deletes this file already |
| `Verify/Ripsolve/Rules.lean` | 939 | decide | tactic; besides itself 17 files use it, 4 of them *DslEq files that go | lean-svm, if it stays | decide |
| `Reward/Proofs/RewardLedgerClaim.lean` | 928 | goes | proofs that speak only of the old handler | Reward/Impl/{InitReward,StartEpoch,SubmitBid,SettleEpoch,ClaimQuote}Dsl.lean and their Audit files | Reward swap, after w-frame and w-init-reward |
| `Incentives/Proofs/IncentivesClaim.lean` | 921 | goes | proofs that speak only of the old handler | the 14 declared handlers (Incentives/Impl/*.lean) and Incentives/Audit | incentives-swap, deletes this file already |
| `Governance/Proofs/GovDslEq.lean` | 920 | goes | proves the handler equal to its text before the DSL | Governance/Impl/{OpenRealm,Lock,Propose,Vote,Decide,Close}.lean and Governance/Audit | w143-gov-vote |
| `Insurance/Proofs/InsuranceOp0Frame.lean` | 913 | goes | proofs that speak only of the old handler | Insurance/Impl/{InitPool,Deposit,Withdraw,Close,Request,Cancel,Forfeit}Dsl.lean and their Audit files | w272-pool: Op 3 is done, the handlers of Ops 0 and 2 are written, not proved |
| `Incentives/Audit/Incentives.lean` | 908 | goes | promises stated about the old handler | the 14 declared handlers (Incentives/Impl/*.lean) and Incentives/Audit | incentives-swap, deletes this file already |
| `Insurance/Proofs/RealCoreLinkedBridge.lean` | 906 | goes | proofs that speak only of the old handler | Insurance/Impl/{InitPool,Deposit,Withdraw,Close,Request,Cancel,Forfeit}Dsl.lean and their Audit files | w272-pool: Op 3 is done, the handlers of Ops 0 and 2 are written, not proved |
| `Insurance/Proofs/InsuranceWithdraw.lean` | 899 | goes | proofs that speak only of the old handler | Insurance/Impl/{InitPool,Deposit,Withdraw,Close,Request,Cancel,Forfeit}Dsl.lean and their Audit files | w272-pool: Op 3 is done, the handlers of Ops 0 and 2 are written, not proved |
| `Matchers/Proofs/OracleAmmMatcherSvm.lean` | 895 | goes | proofs that speak only of the old handler | OracleAmm{Create,AddPlan,Stored}.lean is the first half of Init; Ops 2, 3, 4 have nothing | OracleAmm: NO LANDING YET |
| `Reward/Proofs/RewardClaim.lean` | 888 | goes | proofs that speak only of the old handler | Reward/Impl/{InitReward,StartEpoch,SubmitBid,SettleEpoch,ClaimQuote}Dsl.lean and their Audit files | Reward swap, after w-frame and w-init-reward |
| `Verify/AbstractKernelSpecsCtx.lean` | 882 | goes, sentence first | sentence about several programs, stated on the old handlers of Core | the same sentence on the new handlers, or a sentence of the new Audit files that implies it | the last of Core; INVARIANTS.md rows 15 |
| `Reward/Proofs/RewardClaimFwd.lean` | 867 | goes | proofs that speak only of the old handler | Reward/Impl/{InitReward,StartEpoch,SubmitBid,SettleEpoch,ClaimQuote}Dsl.lean and their Audit files | Reward swap, after w-frame and w-init-reward |
| `OracleAdapter.lean` | 865 | goes | old handler form: hand-written SolanaM around Query stages (VerifiedPostStage, CpiUpdate2, *HandlerEv/NEv) | Oracle/Impl/Adapter{Init,Crank,Record}Dsl.lean, Oracle/Records.lean, Oracle/Impl/Scale.lean | port-oracles-ewma |
| `Insurance/Proofs/InsuranceOp2Frame.lean` | 861 | goes | proofs that speak only of the old handler | Insurance/Impl/{InitPool,Deposit,Withdraw,Close,Request,Cancel,Forfeit}Dsl.lean and their Audit files | w272-pool: Op 3 is done, the handlers of Ops 0 and 2 are written, not proved |
| `Incentives/Proofs/IncentivesClose.lean` | 854 | goes | proofs that speak only of the old handler | the 14 declared handlers (Incentives/Impl/*.lean) and Incentives/Audit | incentives-swap, deletes this file already |
| `Incentives/Proofs/IncentivesEpochInvStepOps.lean` | 852 | goes | proofs that speak only of the old handler | the 14 declared handlers (Incentives/Impl/*.lean) and Incentives/Audit | incentives-swap, deletes this file already |
| `Verify/TypedTradeDslBridge.lean` | 850 | goes, sentence first | sentence about several programs, stated on the old handlers of Core | the same sentence on the new handlers, or a sentence of the new Audit files that implies it | the last of Core; INVARIANTS.md rows 13,text |
| `Reward/Proofs/RewardSettleFwd.lean` | 845 | goes | proofs that speak only of the old handler | Reward/Impl/{InitReward,StartEpoch,SubmitBid,SettleEpoch,ClaimQuote}Dsl.lean and their Audit files | Reward swap, after w-frame and w-init-reward |
| `Incentives/Proofs/IncentivesEpochInvSteps.lean` | 840 | goes | proofs that speak only of the old handler | the 14 declared handlers (Incentives/Impl/*.lean) and Incentives/Audit | incentives-swap, deletes this file already |
| `Oracles/Proofs/OraclesCpiBound.lean` | 838 | goes | proofs that speak only of the old handler | Oracle/Impl/Adapter{Init,Crank,Record}Dsl.lean, Oracle/Records.lean, Oracle/Impl/Scale.lean | port-oracles-ewma |
| `Verify/Ripsolve/Reader.lean` | 834 | decide | tactic; besides itself 17 files use it, 4 of them *DslEq files that go | lean-svm, if it stays | decide |
| `Reward/Proofs/RewardLedgerSteps.lean` | 833 | goes | proofs that speak only of the old handler | Reward/Impl/{InitReward,StartEpoch,SubmitBid,SettleEpoch,ClaimQuote}Dsl.lean and their Audit files | Reward swap, after w-frame and w-init-reward |
| `Oracles/Proofs/OraclesCpiHelper.lean` | 831 | goes | proofs that speak only of the old handler | Oracle/Impl/Adapter{Init,Crank,Record}Dsl.lean, Oracle/Records.lean, Oracle/Impl/Scale.lean | port-oracles-ewma |
| `Verify/LedgerTraceOpAccounting.lean` | 829 | goes, sentence first | sentence about several programs, stated on the old handlers of Core | the same sentence on the new handlers, or a sentence of the new Audit files that implies it | the last of Core; INVARIANTS.md rows 3 |
| `Insurance/Proofs/InsuranceDirectFrame.lean` | 824 | goes | proofs that speak only of the old handler | Insurance/Impl/{InitPool,Deposit,Withdraw,Close,Request,Cancel,Forfeit}Dsl.lean and their Audit files | w272-pool: Op 3 is done, the handlers of Ops 0 and 2 are written, not proved |
| `Verify/InitDexDslSpec.lean` | 816 | goes | proofs that speak of the old handlers of Core | the new proofs | the last of Core |
| `Incentives/Proofs/IncentivesOp5Alloc.lean` | 811 | goes | proofs that speak only of the old handler | the 14 declared handlers (Incentives/Impl/*.lean) and Incentives/Audit | incentives-swap, deletes this file already |
| `Vault/Abi/Vault.lean` | 807 | changes | tests or promises on the old wire format and layouts; to be rewritten, not deleted | the same file on the new program | Vault swap, in one push with Core (vault-v3-pause, w185-vaultinit) |
| `Core/Proofs/TradeMatcherTailNV.lean` | 803 | goes | proofs that speak only of the old handler | Core/Impl/{Portfolio*,Settle,Takeover,Claim,ClearPositionDsl,Resolve,...}.lean and Core/Audit/{Portfolio,Positions,ClearPosition,Resolve,...} | core-landing |
| `Reward/Proofs/RewardCpiHelpers.lean` | 803 | goes | proofs that speak only of the old handler | Reward/Impl/{InitReward,StartEpoch,SubmitBid,SettleEpoch,ClaimQuote}Dsl.lean and their Audit files | Reward swap, after w-frame and w-init-reward |
| `Reward/Proofs/RewardClaimCei.lean` | 802 | goes | proofs that speak only of the old handler | Reward/Impl/{InitReward,StartEpoch,SubmitBid,SettleEpoch,ClaimQuote}Dsl.lean and their Audit files | Reward swap, after w-frame and w-init-reward |
| `Matchers/Proofs/LimitMatcherFillSvm.lean` | 800 | goes | proofs that speak only of the old handler | Percolator/LimitBook* and Matchers/Audit/LimitBook.lean | limit-277, deletes this file already |
| `Core/Proofs/VaultPayoutsFwd.lean` | 792 | goes | proofs that speak only of the old handler | Core/Impl/{Portfolio*,Settle,Takeover,Claim,ClearPositionDsl,Resolve,...}.lean and Core/Audit/{Portfolio,Positions,ClearPosition,Resolve,...} | core-landing |
| `Verify/ClearDeadLegDslSpec.lean` | 785 | goes | proofs that speak of the old handlers of Core | the new proofs | the last of Core |
| `Matchers/Proofs/OracleAmmQuoteTx.lean` | 784 | goes | proofs that speak only of the old handler | OracleAmm{Create,AddPlan,Stored}.lean is the first half of Init; Ops 2, 3, 4 have nothing | OracleAmm: NO LANDING YET |
| `Incentives/Proofs/IncentivesOp5SysCpi.lean` | 776 | goes | proofs that speak only of the old handler | the 14 declared handlers (Incentives/Impl/*.lean) and Incentives/Audit | incentives-swap, deletes this file already |
| `Core/Proofs/LiquidateDslNVMode1TakerGen.lean` | 770 | goes | proofs that speak only of the old handler | Core/Impl/{Portfolio*,Settle,Takeover,Claim,ClearPositionDsl,Resolve,...}.lean and Core/Audit/{Portfolio,Positions,ClearPosition,Resolve,...} | core-landing |
| `Insurance/Proofs/RealCoreExit.lean` | 768 | goes | proofs that speak only of the old handler | Insurance/Impl/{InitPool,Deposit,Withdraw,Close,Request,Cancel,Forfeit}Dsl.lean and their Audit files | w272-pool: Op 3 is done, the handlers of Ops 0 and 2 are written, not proved |
| `Core/Proofs/LiquidateDslSettleFacts.lean` | 767 | goes | proofs that speak only of the old handler | Core/Impl/{Portfolio*,Settle,Takeover,Claim,ClearPositionDsl,Resolve,...}.lean and Core/Audit/{Portfolio,Positions,ClearPosition,Resolve,...} | core-landing |
| `Oracles/Proofs/OraclesPyth.lean` | 767 | goes | proofs that speak only of the old handler | Oracle/Impl/Adapter{Init,Crank,Record}Dsl.lean, Oracle/Records.lean, Oracle/Impl/Scale.lean | port-oracles-ewma |
| `Oracle/Impl/EwmaDsl.lean` | 766 | changes | final form or thin module, but the records or the entry change | itself | EwmaOracle Op 0: NO LANDING YET |
| `Verify/Promise6ProgLinkedCpi.lean` | 766 | goes, sentence first | sentence about several programs, stated on the old handlers of Core + Insurance | the same sentence on the new handlers, or a sentence of the new Audit files that implies it | the last of Core + Insurance; INVARIANTS.md rows 24,text |
| `Reward/Proofs/RewardCrossStep.lean` | 764 | goes | proofs that speak only of the old handler | Reward/Impl/{InitReward,StartEpoch,SubmitBid,SettleEpoch,ClaimQuote}Dsl.lean and their Audit files | Reward swap, after w-frame and w-init-reward |
| `Matchers/Proofs/LimitMatcher.lean` | 756 | goes | proofs that speak only of the old handler | Percolator/LimitBook* and Matchers/Audit/LimitBook.lean | limit-277, deletes this file already |
| `Insurance/Proofs/InsuranceWithdrawCommit.lean` | 754 | goes | proofs that speak only of the old handler | Insurance/Impl/{InitPool,Deposit,Withdraw,Close,Request,Cancel,Forfeit}Dsl.lean and their Audit files | w272-pool: Op 3 is done, the handlers of Ops 0 and 2 are written, not proved |
| `Reward/Proofs/RewardStartFundedExec.lean` | 753 | goes | proofs that speak only of the old handler | Reward/Impl/{InitReward,StartEpoch,SubmitBid,SettleEpoch,ClaimQuote}Dsl.lean and their Audit files | Reward swap, after w-frame and w-init-reward |
| `Reward/Proofs/RewardStartCpiFrame.lean` | 741 | goes | proofs that speak only of the old handler | Reward/Impl/{InitReward,StartEpoch,SubmitBid,SettleEpoch,ClaimQuote}Dsl.lean and their Audit files | Reward swap, after w-frame and w-init-reward |
| `Reward/Proofs/RewardStartFundedStep.lean` | 740 | goes | proofs that speak only of the old handler | Reward/Impl/{InitReward,StartEpoch,SubmitBid,SettleEpoch,ClaimQuote}Dsl.lean and their Audit files | Reward swap, after w-frame and w-init-reward |
| `Incentives/Proofs/IncentivesEpochInvOp68.lean` | 739 | goes | proofs that speak only of the old handler | the 14 declared handlers (Incentives/Impl/*.lean) and Incentives/Audit | incentives-swap, deletes this file already |
| `Reward/Proofs/RewardSubmitBidFwd.lean` | 734 | goes | proofs that speak only of the old handler | Reward/Impl/{InitReward,StartEpoch,SubmitBid,SettleEpoch,ClaimQuote}Dsl.lean and their Audit files | Reward swap, after w-frame and w-init-reward |
| `Matchers/Proofs/Matcher.lean` | 729 | mixed | the proofs of Op 0 stay; those of Ops 1 and 2 go | MatcherInit.lean for Op 0; Ops 1 and 2 have nothing | PropAmm: NO LANDING YET |
| `Reward/Proofs/RewardStartFundedReadback.lean` | 726 | goes | proofs that speak only of the old handler | Reward/Impl/{InitReward,StartEpoch,SubmitBid,SettleEpoch,ClaimQuote}Dsl.lean and their Audit files | Reward swap, after w-frame and w-init-reward |
| `Verify/CoreGenesisTraceWitness.lean` | 720 | goes, sentence first | sentence about several programs, stated on the old handlers of Core | the same sentence on the new handlers, or a sentence of the new Audit files that implies it | the last of Core; INVARIANTS.md rows 1c,3 |
| `Verify/CoreGenesisTraceWitnessBase.lean` | 720 | goes | proofs that speak of the old handlers of Core | the new proofs | the last of Core |
| `Matchers/Proofs/OracleAmmMatcher.lean` | 714 | goes | proofs that speak only of the old handler | OracleAmm{Create,AddPlan,Stored}.lean is the first half of Init; Ops 2, 3, 4 have nothing | OracleAmm: NO LANDING YET |
| `Insurance/Proofs/InsuranceShareLedger.lean` | 708 | goes | proofs that speak only of the old handler | Insurance/Impl/{InitPool,Deposit,Withdraw,Close,Request,Cancel,Forfeit}Dsl.lean and their Audit files | w272-pool: Op 3 is done, the handlers of Ops 0 and 2 are written, not proved |
| `Reward/Proofs/RewardInit.lean` | 706 | goes | proofs that speak only of the old handler | Reward/Impl/{InitReward,StartEpoch,SubmitBid,SettleEpoch,ClaimQuote}Dsl.lean and their Audit files | Reward swap, after w-frame and w-init-reward |
| `Reward/Proofs/RewardLedgerClaimPre.lean` | 706 | goes | proofs that speak only of the old handler | Reward/Impl/{InitReward,StartEpoch,SubmitBid,SettleEpoch,ClaimQuote}Dsl.lean and their Audit files | Reward swap, after w-frame and w-init-reward |
| `Verify/PromiseCompanionFootprints.lean` | 701 | goes, sentence first | sentence about several programs, stated on the old handlers of Limit + OracleAmm | the same sentence on the new handlers, or a sentence of the new Audit files that implies it | the last of Limit + OracleAmm; INVARIANTS.md rows LimitMatcher,OracleAmmMatcher,text |
| `Matchers/Proofs/Common.lean` | 695 | changes | shared by the three matchers, names their old offsets | itself, on the records | the last of PropAmm, OracleAmm, Limit |
| `Incentives/Proofs/IncentivesClaimFwdPrefix.lean` | 692 | goes | proofs that speak only of the old handler | the 14 declared handlers (Incentives/Impl/*.lean) and Incentives/Audit | incentives-swap, deletes this file already |
| `Core/Proofs/RiskInstances.lean` | 690 | goes | proofs that speak only of the old handler | Core/Impl/{Portfolio*,Settle,Takeover,Claim,ClearPositionDsl,Resolve,...}.lean and Core/Audit/{Portfolio,Positions,ClearPosition,Resolve,...} | core-landing |
| `Verify/PromiseCoreWaveHandlersLiqFee.lean` | 688 | goes | support that only old proofs use | nothing; the new proofs do not use it | with its last old user: LiquidateDslHelpers, PromiseCoreWaveHandlersLiq |
| `Core/Proofs/LiquidateDslMode1Aux.lean` | 679 | goes | proofs that speak only of the old handler | Core/Impl/{Portfolio*,Settle,Takeover,Claim,ClearPositionDsl,Resolve,...}.lean and Core/Audit/{Portfolio,Positions,ClearPosition,Resolve,...} | core-landing |
| `Reward/Proofs/RewardCrossNVCommit.lean` | 679 | goes | proofs that speak only of the old handler | Reward/Impl/{InitReward,StartEpoch,SubmitBid,SettleEpoch,ClaimQuote}Dsl.lean and their Audit files | Reward swap, after w-frame and w-init-reward |
| `Verify/AbstractVaultSpecsFinalize.lean` | 677 | goes | proofs that speak of the old handlers of Core | the new proofs | the last of Core |
| `Core/Proofs/LiquidateDslNVMode0ArmA.lean` | 672 | goes | proofs that speak only of the old handler | Core/Impl/{Portfolio*,Settle,Takeover,Claim,ClearPositionDsl,Resolve,...}.lean and Core/Audit/{Portfolio,Positions,ClearPosition,Resolve,...} | core-landing |
| `Core/Proofs/LiquidateDslNVSettle.lean` | 671 | goes | proofs that speak only of the old handler | Core/Impl/{Portfolio*,Settle,Takeover,Claim,ClearPositionDsl,Resolve,...}.lean and Core/Audit/{Portfolio,Positions,ClearPosition,Resolve,...} | core-landing |
| `Core/Proofs/Core.lean` | 665 | mixed | has the proofs of finished Op 14, which use Verify files that go; new ones with its new handler; those of Op 22 go | Core/Impl/{Portfolio*,Settle,Takeover,Claim,ClearPositionDsl,Resolve,...}.lean and Core/Audit/{Portfolio,Positions,ClearPosition,Resolve,...} | core-landing |
| `Reward/Proofs/RewardStartFundedFwd.lean` | 659 | goes | proofs that speak only of the old handler | Reward/Impl/{InitReward,StartEpoch,SubmitBid,SettleEpoch,ClaimQuote}Dsl.lean and their Audit files | Reward swap, after w-frame and w-init-reward |
| `Verify/CreateMarketDslSpec.lean` | 659 | goes | proofs that speak of the old handlers of Core | the new proofs | the last of Core |
| `Verify/Promise6ProgCompanionKit.lean` | 659 | goes | support that only old proofs use | nothing; the new proofs do not use it | with its last old user: Promise6ProgCompanionSteps, Promise6ProgGovIncSteps, PromiseMasterIndex |
| `Vault/Audit/Vault.lean` | 657 | goes | promises stated about the old handler | Vault/Impl/Vault{Init,Deposit,Withdraw,Queue,Pause,SetMatcher}.lean, Vault/Audit/{Queue,Requests,Pause,Reopen,Payout,SetVaultMatcher} | Vault swap, in one push with Core (vault-v3-pause, w185-vaultinit) |
| `Vault/Proofs/VaultDslEq.lean` | 656 | goes | proves the handler equal to its text before the DSL | Vault/Impl/Vault{Init,Deposit,Withdraw,Queue,Pause,SetMatcher}.lean, Vault/Audit/{Queue,Requests,Pause,Reopen,Payout,SetVaultMatcher} | Vault swap, in one push with Core (vault-v3-pause, w185-vaultinit) |
| `Core/Proofs/RiskTradeInstances.lean` | 655 | goes | proofs that speak only of the old handler | Core/Impl/{Portfolio*,Settle,Takeover,Claim,ClearPositionDsl,Resolve,...}.lean and Core/Audit/{Portfolio,Positions,ClearPosition,Resolve,...} | core-landing |
| `Verify/Simd0460Safety.lean` | 655 | goes, sentence first | sentence about several programs, stated on the old handlers of Core + Insurance + Reward + Vault | the same sentence on the new handlers, or a sentence of the new Audit files that implies it | the last of Core + Insurance + Reward + Vault; INVARIANTS.md rows text |
| `Core/Proofs/TradeOpenGuards.lean` | 652 | goes | proofs that speak only of the old handler | Core/Impl/{Portfolio*,Settle,Takeover,Claim,ClearPositionDsl,Resolve,...}.lean and Core/Audit/{Portfolio,Positions,ClearPosition,Resolve,...} | core-landing |
| `Vault/Proofs/VaultSpotCpiBase.lean` | 649 | goes | proofs that speak only of the old handler | Vault/Impl/Vault{Init,Deposit,Withdraw,Queue,Pause,SetMatcher}.lean, Vault/Audit/{Queue,Requests,Pause,Reopen,Payout,SetVaultMatcher} | Vault swap, in one push with Core (vault-v3-pause, w185-vaultinit) |
| `Reward/Proofs/RewardClaimLivenessPrep.lean` | 644 | goes | proofs that speak only of the old handler | Reward/Impl/{InitReward,StartEpoch,SubmitBid,SettleEpoch,ClaimQuote}Dsl.lean and their Audit files | Reward swap, after w-frame and w-init-reward |
| `Reward/Proofs/RewardCrossExec.lean` | 642 | goes | proofs that speak only of the old handler | Reward/Impl/{InitReward,StartEpoch,SubmitBid,SettleEpoch,ClaimQuote}Dsl.lean and their Audit files | Reward swap, after w-frame and w-init-reward |
| `Reward/Proofs/RewardLedger.lean` | 641 | goes | proofs that speak only of the old handler | Reward/Impl/{InitReward,StartEpoch,SubmitBid,SettleEpoch,ClaimQuote}Dsl.lean and their Audit files | Reward swap, after w-frame and w-init-reward |
| `Audit/ProgramInstancesIncentives.lean` | 640 | goes | promises stated about the old handler | the 14 declared handlers (Incentives/Impl/*.lean) and Incentives/Audit | incentives-swap, deletes this file already |
| `Core/Proofs/LiquidateDslNVMode0Arms.lean` | 636 | goes | proofs that speak only of the old handler | Core/Impl/{Portfolio*,Settle,Takeover,Claim,ClearPositionDsl,Resolve,...}.lean and Core/Audit/{Portfolio,Positions,ClearPosition,Resolve,...} | core-landing |
| `Core/Proofs/LiquidateDslNVMode0Helpers.lean` | 635 | goes | proofs that speak only of the old handler | Core/Impl/{Portfolio*,Settle,Takeover,Claim,ClearPositionDsl,Resolve,...}.lean and Core/Audit/{Portfolio,Positions,ClearPosition,Resolve,...} | core-landing |
| `Reward/Proofs/RewardCrossPrep.lean` | 634 | goes | proofs that speak only of the old handler | Reward/Impl/{InitReward,StartEpoch,SubmitBid,SettleEpoch,ClaimQuote}Dsl.lean and their Audit files | Reward swap, after w-frame and w-init-reward |
| `Reward/Proofs/RewardCrossNVCore.lean` | 627 | goes | proofs that speak only of the old handler | Reward/Impl/{InitReward,StartEpoch,SubmitBid,SettleEpoch,ClaimQuote}Dsl.lean and their Audit files | Reward swap, after w-frame and w-init-reward |
| `Reward/Proofs/RewardCrossLifecycleNV.lean` | 625 | goes | proofs that speak only of the old handler | Reward/Impl/{InitReward,StartEpoch,SubmitBid,SettleEpoch,ClaimQuote}Dsl.lean and their Audit files | Reward swap, after w-frame and w-init-reward |
| `Verify/TypedToken2022Guard.lean` | 619 | goes | support that only old proofs use | nothing; the new proofs do not use it | with its last old user: AbstractInsuranceSpecsModel, AbstractSimpleSpecs, TypedChainComposition |
| `Core/Proofs/VaultPayoutsNV.lean` | 612 | goes | proofs that speak only of the old handler | Core/Impl/{Portfolio*,Settle,Takeover,Claim,ClearPositionDsl,Resolve,...}.lean and Core/Audit/{Portfolio,Positions,ClearPosition,Resolve,...} | core-landing |
| `Reward/Proofs/RewardHelpers.lean` | 612 | goes | proofs that speak only of the old handler | Reward/Impl/{InitReward,StartEpoch,SubmitBid,SettleEpoch,ClaimQuote}Dsl.lean and their Audit files | Reward swap, after w-frame and w-init-reward |
| `Reward/Proofs/RewardGenesisLifecycleNV.lean` | 610 | goes | proofs that speak only of the old handler | Reward/Impl/{InitReward,StartEpoch,SubmitBid,SettleEpoch,ClaimQuote}Dsl.lean and their Audit files | Reward swap, after w-frame and w-init-reward |
| `Insurance/Proofs/InsuranceCpiNVWdr.lean` | 606 | mixed | the example of an unknown opcode stays; the rest goes | Insurance/Impl/{InitPool,Deposit,Withdraw,Close,Request,Cancel,Forfeit}Dsl.lean and their Audit files | w272-pool: Op 3 is done, the handlers of Ops 0 and 2 are written, not proved |
| `Insurance/Proofs/RealCorePidSlot.lean` | 604 | goes | proofs that speak only of the old handler | Insurance/Impl/{InitPool,Deposit,Withdraw,Close,Request,Cancel,Forfeit}Dsl.lean and their Audit files | w272-pool: Op 3 is done, the handlers of Ops 0 and 2 are written, not proved |
| `Core/Proofs/LiquidateDslNVMode1Arms.lean` | 603 | goes | proofs that speak only of the old handler | Core/Impl/{Portfolio*,Settle,Takeover,Claim,ClearPositionDsl,Resolve,...}.lean and Core/Audit/{Portfolio,Positions,ClearPosition,Resolve,...} | core-landing |
| `Audit/ExitStepProofs.lean` | 602 | goes | support that only old proofs use | nothing; the new proofs do not use it | with its last old user: ExitStepCorollaries, ExitStepInstances |
| `Verify/Ripsolve.lean` | 599 | decide | tactic; besides itself 17 files use it, 4 of them *DslEq files that go | lean-svm, if it stays | decide |
| `Governance/Proofs/GovernanceOp4CastVote.lean` | 598 | goes | proofs that speak only of the old handler | Governance/Impl/{OpenRealm,Lock,Propose,Vote,Decide,Close}.lean and Governance/Audit | w143-gov-vote |
| `Incentives/Proofs/IncentivesHelpers.lean` | 598 | goes | proofs that speak only of the old handler | the 14 declared handlers (Incentives/Impl/*.lean) and Incentives/Audit | incentives-swap, deletes this file already |
| `Insurance/Proofs/InsuranceOp0Cpi.lean` | 598 | goes | proofs that speak only of the old handler | Insurance/Impl/{InitPool,Deposit,Withdraw,Close,Request,Cancel,Forfeit}Dsl.lean and their Audit files | w272-pool: Op 3 is done, the handlers of Ops 0 and 2 are written, not proved |
| `Verify/CoreGenesisTraceExtraWitness.lean` | 598 | goes, sentence first | sentence about several programs, stated on the old handlers of Core | the same sentence on the new handlers, or a sentence of the new Audit files that implies it | the last of Core; INVARIANTS.md rows 1c |
| `Core/Proofs/LiquidateDslPostFacts.lean` | 596 | goes | proofs that speak only of the old handler | Core/Impl/{Portfolio*,Settle,Takeover,Claim,ClearPositionDsl,Resolve,...}.lean and Core/Audit/{Portfolio,Positions,ClearPosition,Resolve,...} | core-landing |
| `Oracles/Proofs/EwmaOracleInitPda.lean` | 595 | goes | proofs that speak only of the old handler | EwmaInitPlan.lean is the start; Op 0 has no declared handler yet | EwmaOracle Op 0: NO LANDING YET |
| `Incentives/Proofs/IncentivesEpochInvOp4.lean` | 592 | goes | proofs that speak only of the old handler | the 14 declared handlers (Incentives/Impl/*.lean) and Incentives/Audit | incentives-swap, deletes this file already |
| `Insurance/Proofs/RealCoreTyped.lean` | 591 | goes | proofs that speak only of the old handler | Insurance/Impl/{InitPool,Deposit,Withdraw,Close,Request,Cancel,Forfeit}Dsl.lean and their Audit files | w272-pool: Op 3 is done, the handlers of Ops 0 and 2 are written, not proved |
| `OracleAmmMatcher.lean` | 589 | goes | old handler form: hand-written SolanaM around Query stages (VerifiedPostStage, CpiUpdate2, *HandlerEv/NEv) | OracleAmm{Create,AddPlan,Stored}.lean is the first half of Init; Ops 2, 3, 4 have nothing | OracleAmm: NO LANDING YET |
| `Verify/PromiseCrossProgramAudit.lean` | 588 | goes, sentence first | sentence about several programs, stated on the old handlers of Core + Insurance | the same sentence on the new handlers, or a sentence of the new Audit files that implies it | the last of Core + Insurance; INVARIANTS.md rows 24,text |
| `Reward/Proofs/RewardCrossGuards.lean` | 585 | goes | proofs that speak only of the old handler | Reward/Impl/{InitReward,StartEpoch,SubmitBid,SettleEpoch,ClaimQuote}Dsl.lean and their Audit files | Reward swap, after w-frame and w-init-reward |
| `Core/Proofs/LedgerC13.lean` | 580 | goes | proofs that speak only of the old handler | Core/Impl/{Portfolio*,Settle,Takeover,Claim,ClearPositionDsl,Resolve,...}.lean and Core/Audit/{Portfolio,Positions,ClearPosition,Resolve,...} | core-landing |
| `Insurance/Proofs/InsuranceExitPayStub.lean` | 580 | goes | proofs that speak only of the old handler | Insurance/Impl/{InitPool,Deposit,Withdraw,Close,Request,Cancel,Forfeit}Dsl.lean and their Audit files | w272-pool: Op 3 is done, the handlers of Ops 0 and 2 are written, not proved |
| `Verify/AbstractInsuranceSpecsModel.lean` | 579 | goes | proofs that speak of the old handlers of Insurance | the new proofs | the last of Insurance |
| `Core/Proofs/LiquidateDslNVHealthyReject.lean` | 575 | goes | proofs that speak only of the old handler | Core/Impl/{Portfolio*,Settle,Takeover,Claim,ClearPositionDsl,Resolve,...}.lean and Core/Audit/{Portfolio,Positions,ClearPosition,Resolve,...} | core-landing |
| `Governance/Proofs/GovernanceEscrowBytes.lean` | 575 | changes | final form or thin module, but the records or the entry change | itself | w143-gov-vote |
| `Core/Proofs/LiquidateDslNVPrefix.lean` | 574 | goes | proofs that speak only of the old handler | Core/Impl/{Portfolio*,Settle,Takeover,Claim,ClearPositionDsl,Resolve,...}.lean and Core/Audit/{Portfolio,Positions,ClearPosition,Resolve,...} | core-landing |
| `Verify/Promise6ProgCompanionSteps.lean` | 574 | goes | proofs that speak of the old handlers of Insurance + Reward + Vault | the new proofs | the last of Insurance + Reward + Vault |
| `Core/Proofs/LiquidateDslNVRejCross.lean` | 572 | goes | proofs that speak only of the old handler | Core/Impl/{Portfolio*,Settle,Takeover,Claim,ClearPositionDsl,Resolve,...}.lean and Core/Audit/{Portfolio,Positions,ClearPosition,Resolve,...} | core-landing |
| `Core/Proofs/BufferAndIns.lean` | 571 | goes | proofs that speak only of the old handler | Core/Impl/{Portfolio*,Settle,Takeover,Claim,ClearPositionDsl,Resolve,...}.lean and Core/Audit/{Portfolio,Positions,ClearPosition,Resolve,...} | core-landing |
| `Insurance/Proofs/InsuranceExitFwdKit.lean` | 571 | goes | proofs that speak only of the old handler | Insurance/Impl/{InitPool,Deposit,Withdraw,Close,Request,Cancel,Forfeit}Dsl.lean and their Audit files | w272-pool: Op 3 is done, the handlers of Ops 0 and 2 are written, not proved |
| `Reward/Proofs/RewardFwdUtil.lean` | 569 | goes | proofs that speak only of the old handler | Reward/Impl/{InitReward,StartEpoch,SubmitBid,SettleEpoch,ClaimQuote}Dsl.lean and their Audit files | Reward swap, after w-frame and w-init-reward |
| `Governance/Proofs/GovernanceOpsClose.lean` | 564 | goes | proofs that speak only of the old handler | Governance/Impl/{OpenRealm,Lock,Propose,Vote,Decide,Close}.lean and Governance/Audit | w143-gov-vote |
| `Insurance/Proofs/InsuranceInitPoolRefine.lean` | 563 | goes | proofs that speak only of the old handler | Insurance/Impl/{InitPool,Deposit,Withdraw,Close,Request,Cancel,Forfeit}Dsl.lean and their Audit files | w272-pool: Op 3 is done, the handlers of Ops 0 and 2 are written, not proved |
| `Oracles/Audit/OracleAdapter.lean` | 562 | goes | promises stated about the old handler | Oracle/Impl/Adapter{Init,Crank,Record}Dsl.lean, Oracle/Records.lean, Oracle/Impl/Scale.lean | port-oracles-ewma |
| `Reward/Impl/RewardDsl.lean` | 562 | goes | old handler form: hand-written SolanaM around Query stages (VerifiedPostStage, CpiUpdate2, *HandlerEv/NEv) | Reward/Impl/{InitReward,StartEpoch,SubmitBid,SettleEpoch,ClaimQuote}Dsl.lean and their Audit files | Reward swap, after w-frame and w-init-reward |
| `Vault/CrossAudit.lean` | 561 | goes | proofs that speak only of the old handler | Vault/Impl/Vault{Init,Deposit,Withdraw,Queue,Pause,SetMatcher}.lean, Vault/Audit/{Queue,Requests,Pause,Reopen,Payout,SetVaultMatcher} | Vault swap, in one push with Core (vault-v3-pause, w185-vaultinit) |
| `Verify/PromiseCoreKernelFootprints.lean` | 558 | goes | proofs that speak of the old handlers of Core | the new proofs | the last of Core |
| `Verify/Simd0460DslSafety.lean` | 555 | goes, sentence first | sentence about several programs, stated on the old handlers of Core | the same sentence on the new handlers, or a sentence of the new Audit files that implies it | the last of Core; INVARIANTS.md rows text |
| `Insurance/Proofs/InsuranceOpFrames.lean` | 554 | goes | proofs that speak only of the old handler | Insurance/Impl/{InitPool,Deposit,Withdraw,Close,Request,Cancel,Forfeit}Dsl.lean and their Audit files | w272-pool: Op 3 is done, the handlers of Ops 0 and 2 are written, not proved |
| `Core/Proofs/LiquidateDslTrailMkt.lean` | 550 | goes | proofs that speak only of the old handler | Core/Impl/{Portfolio*,Settle,Takeover,Claim,ClearPositionDsl,Resolve,...}.lean and Core/Audit/{Portfolio,Positions,ClearPosition,Resolve,...} | core-landing |
| `Audit/ExitStep.lean` | 548 | goes | support that only old proofs use | nothing; the new proofs do not use it | with its last old user: ExitStepShort, ExitStepToken2022, OpOutcome |
| `Audit/ExitStepInstances.lean` | 545 | goes, sentence first | sentence about several programs, stated on the old handlers of Core | the same sentence on the new handlers, or a sentence of the new Audit files that implies it | the last of Core |
| `Core/Proofs/TradeMatcherQuotes.lean` | 543 | goes | proofs that speak only of the old handler | Core/Impl/{Portfolio*,Settle,Takeover,Claim,ClearPositionDsl,Resolve,...}.lean and Core/Audit/{Portfolio,Positions,ClearPosition,Resolve,...} | core-landing |
| `Verify/LedgerTraceInitDexAccounting.lean` | 541 | goes | proofs that speak of the old handlers of Core | the new proofs | the last of Core |
| `Audit/ProgramInstancesMatchers.lean` | 527 | goes, sentence first | sentence about several programs, stated on the old handlers of Limit + PropAmm | the same sentence on the new handlers, or a sentence of the new Audit files that implies it | the last of Limit + PropAmm |
| `Core/Proofs/Deposit.lean` | 525 | changes | final form or thin module, but the records or the entry change | itself | core-landing |
| `Core/Audit/LiquidateDsl.lean` | 521 | goes | promises stated about the old handler | Core/Impl/{Portfolio*,Settle,Takeover,Claim,ClearPositionDsl,Resolve,...}.lean and Core/Audit/{Portfolio,Positions,ClearPosition,Resolve,...} | core-landing |
| `Reward/Proofs/RewardCrossLifecycleSetup.lean` | 517 | goes | proofs that speak only of the old handler | Reward/Impl/{InitReward,StartEpoch,SubmitBid,SettleEpoch,ClaimQuote}Dsl.lean and their Audit files | Reward swap, after w-frame and w-init-reward |
| `Insurance/Proofs/InsuranceCpiClean.lean` | 514 | goes | proofs that speak only of the old handler | Insurance/Impl/{InitPool,Deposit,Withdraw,Close,Request,Cancel,Forfeit}Dsl.lean and their Audit files | w272-pool: Op 3 is done, the handlers of Ops 0 and 2 are written, not proved |
| `Audit/ExitStepQueueChains.lean` | 512 | goes, sentence first | sentence about several programs, stated on the old handlers of Insurance + Vault | the same sentence on the new handlers, or a sentence of the new Audit files that implies it | the last of Insurance + Vault |
| `Reward/Proofs/RewardCrossClaimFwd.lean` | 512 | goes | proofs that speak only of the old handler | Reward/Impl/{InitReward,StartEpoch,SubmitBid,SettleEpoch,ClaimQuote}Dsl.lean and their Audit files | Reward swap, after w-frame and w-init-reward |
| `Core/Proofs/LiquidateDslNVMode1ExecGen.lean` | 510 | goes | proofs that speak only of the old handler | Core/Impl/{Portfolio*,Settle,Takeover,Claim,ClearPositionDsl,Resolve,...}.lean and Core/Audit/{Portfolio,Positions,ClearPosition,Resolve,...} | core-landing |
| `Oracles/Proofs/OracleAdapterCrankFrame.lean` | 505 | goes | proofs that speak only of the old handler | Oracle/Impl/Adapter{Init,Crank,Record}Dsl.lean, Oracle/Records.lean, Oracle/Impl/Scale.lean | port-oracles-ewma |
| `Verify/PromiseLinkedCoreCpi.lean` | 504 | goes, sentence first | sentence about several programs, stated on the old handlers of Core | the same sentence on the new handlers, or a sentence of the new Audit files that implies it | the last of Core; INVARIANTS.md rows 18,19,text |
| `Oracles/Proofs/OraclesCpiFrame.lean` | 499 | goes | proofs that speak only of the old handler | Oracle/Impl/Adapter{Init,Crank,Record}Dsl.lean, Oracle/Records.lean, Oracle/Impl/Scale.lean | port-oracles-ewma |
| `Audit/ProgramInstancesOracle.lean` | 495 | goes, sentence first | sentence about several programs, stated on the old handlers of Adapter + Ewma init | the same sentence on the new handlers, or a sentence of the new Audit files that implies it | the last of Adapter + Ewma init |
| `Vault/Audit/VaultCpi.lean` | 495 | goes | promises stated about the old handler | Vault/Impl/Vault{Init,Deposit,Withdraw,Queue,Pause,SetMatcher}.lean, Vault/Audit/{Queue,Requests,Pause,Reopen,Payout,SetVaultMatcher} | Vault swap, in one push with Core (vault-v3-pause, w185-vaultinit) |
| `Governance/Proofs/GovernanceHelpers.lean` | 491 | goes | proofs that speak only of the old handler | Governance/Impl/{OpenRealm,Lock,Propose,Vote,Decide,Close}.lean and Governance/Audit | w143-gov-vote |
| `Matchers/Proofs/MatcherSvm.lean` | 491 | goes | proofs that speak only of the old handler | MatcherInit.lean for Op 0; Ops 1 and 2 have nothing | PropAmm: NO LANDING YET |
| `Reward/Proofs/RewardLedgerInit.lean` | 486 | goes | proofs that speak only of the old handler | Reward/Impl/{InitReward,StartEpoch,SubmitBid,SettleEpoch,ClaimQuote}Dsl.lean and their Audit files | Reward swap, after w-frame and w-init-reward |
| `Verify/Promise6ProgGovIncSteps.lean` | 486 | goes | proofs that speak of the old handlers of Governance + Incentives | the new proofs | the last of Governance + Incentives |
| `Core/Proofs/SimpleOpsDsl.lean` | 484 | goes | proofs that speak only of the old handler | Core/Impl/{Portfolio*,Settle,Takeover,Claim,ClearPositionDsl,Resolve,...}.lean and Core/Audit/{Portfolio,Positions,ClearPosition,Resolve,...} | core-landing |
| `Reward/Proofs/RewardCrossNV.lean` | 481 | goes | proofs that speak only of the old handler | Reward/Impl/{InitReward,StartEpoch,SubmitBid,SettleEpoch,ClaimQuote}Dsl.lean and their Audit files | Reward swap, after w-frame and w-init-reward |
| `Core/Proofs/Pots.lean` | 476 | changes | final form or thin module, but the records or the entry change | itself | core-landing |
| `Insurance/Audit/InsuranceCpi.lean` | 475 | mixed | 17 final-form files use its words, partly the old run words (runInsCpi, insCpiOk): move what is needed; its promises about Op 2 go | Insurance/Impl/{InitPool,Deposit,Withdraw,Close,Request,Cancel,Forfeit}Dsl.lean and their Audit files | w272-pool: Op 3 is done, the handlers of Ops 0 and 2 are written, not proved |
| `Vault/Impl/VaultDsl.lean` | 474 | goes | old handler form: hand-written SolanaM around Query stages (VerifiedPostStage, CpiUpdate2, *HandlerEv/NEv) | Vault/Impl/Vault{Init,Deposit,Withdraw,Queue,Pause,SetMatcher}.lean, Vault/Audit/{Queue,Requests,Pause,Reopen,Payout,SetVaultMatcher} | Vault swap, in one push with Core (vault-v3-pause, w185-vaultinit) |
| `Core/Proofs/Cash.lean` | 468 | changes | final form or thin module, but the records or the entry change | itself | core-landing |
| `Layout.lean` | 468 | changes | offset namespaces DexOff/MktOff/PflOff/LegOff and their rfl lemmas (about 190 of 468 lines), EvtTag (21), fields without a reader | Core/Records.lean | core-landing |
| `Reward/Proofs/RewardCrossFwd.lean` | 467 | goes | proofs that speak only of the old handler | Reward/Impl/{InitReward,StartEpoch,SubmitBid,SettleEpoch,ClaimQuote}Dsl.lean and their Audit files | Reward swap, after w-frame and w-init-reward |
| `Matchers/Impl/OracleAmmDsl.lean` | 465 | goes | old handler form: hand-written SolanaM around Query stages (VerifiedPostStage, CpiUpdate2, *HandlerEv/NEv) | OracleAmm{Create,AddPlan,Stored}.lean is the first half of Init; Ops 2, 3, 4 have nothing | OracleAmm: NO LANDING YET |
| `Reward/Audit/RewardLiveness.lean` | 463 | goes | promises stated about the old handler | Reward/Impl/{InitReward,StartEpoch,SubmitBid,SettleEpoch,ClaimQuote}Dsl.lean and their Audit files | Reward swap, after w-frame and w-init-reward |
| `IncentivesModule.lean` | 460 | changes | final form or thin module, but the records or the entry change | itself | incentives-swap, deletes this file already |
| `Verify/PromiseCoreWaveHandlers.lean` | 455 | goes | support that only old proofs use | nothing; the new proofs do not use it | with Core |
| `Vault/Proofs/VaultSpotFrames.lean` | 452 | goes | proofs that speak only of the old handler | Vault/Impl/Vault{Init,Deposit,Withdraw,Queue,Pause,SetMatcher}.lean, Vault/Audit/{Queue,Requests,Pause,Reopen,Payout,SetVaultMatcher} | Vault swap, in one push with Core (vault-v3-pause, w185-vaultinit) |
| `Core/Audit/Ledger.lean` | 451 | goes | promises stated about the old handler | Core/Impl/{Portfolio*,Settle,Takeover,Claim,ClearPositionDsl,Resolve,...}.lean and Core/Audit/{Portfolio,Positions,ClearPosition,Resolve,...} | core-landing |
| `Core/Proofs/TradeAndLiqHelpers.lean` | 451 | goes | proofs that speak only of the old handler | Core/Impl/{Portfolio*,Settle,Takeover,Claim,ClearPositionDsl,Resolve,...}.lean and Core/Audit/{Portfolio,Positions,ClearPosition,Resolve,...} | core-landing |
| `Core/Proofs/LiquidateDslNVMode1FeeGen.lean` | 448 | goes | proofs that speak only of the old handler | Core/Impl/{Portfolio*,Settle,Takeover,Claim,ClearPositionDsl,Resolve,...}.lean and Core/Audit/{Portfolio,Positions,ClearPosition,Resolve,...} | core-landing |
| `Oracles/Proofs/EwmaDslEq.lean` | 446 | goes | proves the handler equal to its text before the DSL | EwmaInitPlan.lean is the start; Op 0 has no declared handler yet | EwmaOracle Op 0: NO LANDING YET |
| `Incentives/Proofs/IncentivesPdaBind.lean` | 444 | goes | proofs that speak only of the old handler | the 14 declared handlers (Incentives/Impl/*.lean) and Incentives/Audit | incentives-swap, deletes this file already |
| `Core/Proofs/LiquidateDslNVMode1FullGlue.lean` | 443 | goes | proofs that speak only of the old handler | Core/Impl/{Portfolio*,Settle,Takeover,Claim,ClearPositionDsl,Resolve,...}.lean and Core/Audit/{Portfolio,Positions,ClearPosition,Resolve,...} | core-landing |
| `Audit/ExitStepVaultScan.lean` | 434 | goes, sentence first | sentence about several programs, stated on the old handlers of Core + Vault | the same sentence on the new handlers, or a sentence of the new Audit files that implies it | the last of Core + Vault |
| `Audit/ExitStepReadback.lean` | 431 | goes, sentence first | sentence about several programs, stated on the old handlers of Insurance + Vault | the same sentence on the new handlers, or a sentence of the new Audit files that implies it | the last of Insurance + Vault |
| `Insurance/Proofs/RealCoreStage.lean` | 430 | goes | proofs that speak only of the old handler | Insurance/Impl/{InitPool,Deposit,Withdraw,Close,Request,Cancel,Forfeit}Dsl.lean and their Audit files | w272-pool: Op 3 is done, the handlers of Ops 0 and 2 are written, not proved |
| `Verify/LedgerTraceNonNative.lean` | 428 | goes | support that only old proofs use | nothing; the new proofs do not use it | with its last old user: LedgerTraceOpAccounting, PromiseMasterIndex |
| `Matchers/Proofs/OracleAmmMatcherRef.lean` | 427 | goes | proofs that speak only of the old handler | OracleAmm{Create,AddPlan,Stored}.lean is the first half of Init; Ops 2, 3, 4 have nothing | OracleAmm: NO LANDING YET |
| `Reward/Proofs/RewardGenesisSetup.lean` | 427 | goes | proofs that speak only of the old handler | Reward/Impl/{InitReward,StartEpoch,SubmitBid,SettleEpoch,ClaimQuote}Dsl.lean and their Audit files | Reward swap, after w-frame and w-init-reward |
| `Verify/CoreGenesisTraceOp23Witness.lean` | 427 | goes, sentence first | sentence about several programs, stated on the old handlers of Core | the same sentence on the new handlers, or a sentence of the new Audit files that implies it | the last of Core; INVARIANTS.md rows 1c |
| `Audit/ExitStepVaultRequest.lean` | 424 | goes, sentence first | sentence about several programs, stated on the old handlers of Vault | the same sentence on the new handlers, or a sentence of the new Audit files that implies it | the last of Vault |
| `Matchers/Audit/LimitMatcher.lean` | 422 | goes | promises stated about the old handler | Percolator/LimitBook* and Matchers/Audit/LimitBook.lean | limit-277, deletes this file already |
| `Verify/PromiseCoreWaveHandlersVault.lean` | 417 | goes | support that only old proofs use | nothing; the new proofs do not use it | with Core |
| `Matchers/Impl/OracleAmmBase.lean` | 415 | goes | offset namespaces and constants that a record replaces | OracleAmm{Create,AddPlan,Stored}.lean is the first half of Init; Ops 2, 3, 4 have nothing | OracleAmm: NO LANDING YET |
| `Verify/LedgerTraceSplTransferWitness.lean` | 409 | goes | support that only old proofs use | nothing; the new proofs do not use it | with its last old user: PromiseMasterIndex |
| `Matchers/Impl/Common.lean` | 404 | changes | shared by the three matchers, names their old offsets | itself, on the records | the last of PropAmm, OracleAmm, Limit |
| `Core/Proofs/InitPortfolio.lean` | 403 | changes | final form or thin module, but the records or the entry change | itself | core-landing |
| `Verify/Promise6ProgRg.lean` | 402 | goes, sentence first | sentence about several programs, stated on the old handlers of Core + Governance + Incentives + Insurance + Limit + OracleAmm + Reward + Vault | the same sentence on the new handlers, or a sentence of the new Audit files that implies it | the last of Core + Governance + Incentives + Insurance + Limit + OracleAmm + Reward + Vault; INVARIANTS.md rows 24,text |
| `Reward/CrossAudit.lean` | 401 | changes | tests or promises on the old wire format and layouts; to be rewritten, not deleted | the same file on the new program | Reward swap, after w-frame and w-init-reward |
| `Oracles/Audit/EwmaOracle.lean` | 398 | mixed | example runs of Ops 1 and 2 and the refusal of unknown opcodes: restate them, they use the old run words (runEwma, ewmaOk); the promises of Op 0 and the second view of the config (EwmaView) go | EwmaInitPlan.lean is the start; Op 0 has no declared handler yet | EwmaOracle Op 0: NO LANDING YET |
| `Verify/ClaimResolvedFwdSpec.lean` | 397 | goes | proofs that speak of the old handlers of Core | the new proofs | the last of Core |
| `Insurance/Impl/InsuranceDsl.lean` | 395 | goes | old handler form: hand-written SolanaM around Query stages (VerifiedPostStage, CpiUpdate2, *HandlerEv/NEv) | Insurance/Impl/{InitPool,Deposit,Withdraw,Close,Request,Cancel,Forfeit}Dsl.lean and their Audit files | w272-pool: Op 3 is done, the handlers of Ops 0 and 2 are written, not proved |
| `Insurance/Proofs/InsuranceCpiNVCore.lean` | 395 | goes | proofs that speak only of the old handler | Insurance/Impl/{InitPool,Deposit,Withdraw,Close,Request,Cancel,Forfeit}Dsl.lean and their Audit files | w272-pool: Op 3 is done, the handlers of Ops 0 and 2 are written, not proved |
| `Verify/Promise6ProgGovIncExtra.lean` | 395 | goes | proofs that speak of the old handlers of Incentives | the new proofs | the last of Incentives |
| `Oracles/Proofs/EwmaPythNV.lean` | 388 | mixed | example runs of Ops 1 and 2: restate, they use the old run words | EwmaInitPlan.lean is the start; Op 0 has no declared handler yet | EwmaOracle Op 0: NO LANDING YET |
| `Core/Proofs/LiquidateDslNVMode1Run.lean` | 386 | goes | proofs that speak only of the old handler | Core/Impl/{Portfolio*,Settle,Takeover,Claim,ClearPositionDsl,Resolve,...}.lean and Core/Audit/{Portfolio,Positions,ClearPosition,Resolve,...} | core-landing |
| `Core/Proofs/LiquidateDslBufIns.lean` | 382 | goes | proofs that speak only of the old handler | Core/Impl/{Portfolio*,Settle,Takeover,Claim,ClearPositionDsl,Resolve,...}.lean and Core/Audit/{Portfolio,Positions,ClearPosition,Resolve,...} | core-landing |
| `Matchers/Impl/LimitMatcherBase.lean` | 378 | goes | offset namespaces and constants that a record replaces | Percolator/LimitBook* and Matchers/Audit/LimitBook.lean | limit-277, deletes this file already |
| `Verify/PromiseCertifiedForward.lean` | 370 | changes |  |  |  |
| `Verify/AbstractToken2022VaultCpiTypes.lean` | 369 | goes | support that only old proofs use | nothing; the new proofs do not use it | with its last old user: AbstractToken2022VaultCpi |
| `Audit/Program.lean` | 367 | goes | framework (ProgramContract) that only the ProgramInstances* files use | a history sentence per program in its Audit folder | the last ProgramInstances* file |
| `Audit/ProgramInstances.lean` | 367 | goes, sentence first | sentence about several programs, stated on the old handlers of Governance | the same sentence on the new handlers, or a sentence of the new Audit files that implies it | the last of Governance |
| `Incentives/Proofs/IncentivesCloseCheckpoint.lean` | 367 | goes | proofs that speak only of the old handler | the 14 declared handlers (Incentives/Impl/*.lean) and Incentives/Audit | incentives-swap, deletes this file already |
| `Matchers/Proofs/FootKit.lean` | 367 | goes | support that only old proofs use | nothing; the new proofs do not use it | with its last old user: LimitMatcherFillSvm, SvmKit |
| `Reward/Proofs/RewardCrossUtil.lean` | 366 | goes | proofs that speak only of the old handler | Reward/Impl/{InitReward,StartEpoch,SubmitBid,SettleEpoch,ClaimQuote}Dsl.lean and their Audit files | Reward swap, after w-frame and w-init-reward |
| `Matchers/Impl/LimitMatcherDsl.lean` | 363 | goes | old handler form: hand-written SolanaM around Query stages (VerifiedPostStage, CpiUpdate2, *HandlerEv/NEv) | Percolator/LimitBook* and Matchers/Audit/LimitBook.lean | limit-277, deletes this file already |
| `Reward/Proofs/RewardCrossNVCommitHelpers.lean` | 361 | goes | proofs that speak only of the old handler | Reward/Impl/{InitReward,StartEpoch,SubmitBid,SettleEpoch,ClaimQuote}Dsl.lean and their Audit files | Reward swap, after w-frame and w-init-reward |
| `Core/Audit/TradeAndLiq.lean` | 358 | goes | promises stated about the old handler | Core/Impl/{Portfolio*,Settle,Takeover,Claim,ClearPositionDsl,Resolve,...}.lean and Core/Audit/{Portfolio,Positions,ClearPosition,Resolve,...} | core-landing |
| `Verify/Ripsolve/Leaves.lean` | 355 | decide | tactic; besides itself 17 files use it, 4 of them *DslEq files that go | lean-svm, if it stays | decide |
| `LimitMatcher.lean` | 340 | goes | old handler form: hand-written SolanaM around Query stages (VerifiedPostStage, CpiUpdate2, *HandlerEv/NEv) | Percolator/LimitBook* and Matchers/Audit/LimitBook.lean | limit-277, deletes this file already |
| `Verify/PromiseRewardAndOracles.lean` | 340 | goes, sentence first | sentence about several programs, stated on the old handlers of Adapter + Limit + PropAmm + Reward | the same sentence on the new handlers, or a sentence of the new Audit files that implies it | the last of Adapter + Limit + PropAmm + Reward; INVARIANTS.md rows text |
| `Reward/Audit/Reward.lean` | 338 | goes | promises stated about the old handler | Reward/Impl/{InitReward,StartEpoch,SubmitBid,SettleEpoch,ClaimQuote}Dsl.lean and their Audit files | Reward swap, after w-frame and w-init-reward |
| `Verify/ClearDeadLegFwdSpec.lean` | 335 | goes | proofs that speak of the old handlers of Core | the new proofs | the last of Core |
| `Insurance/Abi/Insurance.lean` | 332 | changes | tests or promises on the old wire format and layouts; to be rewritten, not deleted | the same file on the new program | w272-pool: Op 3 is done, the handlers of Ops 0 and 2 are written, not proved |
| `Core/Proofs/LiquidateDslNVFix.lean` | 329 | goes | proofs that speak only of the old handler | Core/Impl/{Portfolio*,Settle,Takeover,Claim,ClearPositionDsl,Resolve,...}.lean and Core/Audit/{Portfolio,Positions,ClearPosition,Resolve,...} | core-landing |
| `Insurance/Proofs/InsuranceDelayedExitFwd.lean` | 328 | goes | proofs that speak only of the old handler | Insurance/Impl/{InitPool,Deposit,Withdraw,Close,Request,Cancel,Forfeit}Dsl.lean and their Audit files | w272-pool: Op 3 is done, the handlers of Ops 0 and 2 are written, not proved |
| `Matcher.lean` | 328 | mixed | the entry of Op 0 and the dispatch stay; Ops 1 and 2 go | MatcherInit.lean for Op 0; Ops 1 and 2 have nothing | PropAmm: NO LANDING YET |
| `Verify/CoreGenesisLedgerTrace.lean` | 328 | goes, sentence first | sentence about several programs, stated on the old handlers of Core | the same sentence on the new handlers, or a sentence of the new Audit files that implies it | the last of Core; INVARIANTS.md rows 1c,3 |
| `Insurance/Proofs/InsuranceLedgerKit.lean` | 326 | goes | proofs that speak only of the old handler | Insurance/Impl/{InitPool,Deposit,Withdraw,Close,Request,Cancel,Forfeit}Dsl.lean and their Audit files | w272-pool: Op 3 is done, the handlers of Ops 0 and 2 are written, not proved |
| `Reward/Proofs/RewardSubmitBidPrep.lean` | 325 | goes | proofs that speak only of the old handler | Reward/Impl/{InitReward,StartEpoch,SubmitBid,SettleEpoch,ClaimQuote}Dsl.lean and their Audit files | Reward swap, after w-frame and w-init-reward |
| `Vault/Proofs/VaultWitnessOp29.lean` | 324 | goes | proofs that speak only of the old handler | Vault/Impl/Vault{Init,Deposit,Withdraw,Queue,Pause,SetMatcher}.lean, Vault/Audit/{Queue,Requests,Pause,Reopen,Payout,SetVaultMatcher} | Vault swap, in one push with Core (vault-v3-pause, w185-vaultinit) |
| `Verify/PromiseCrossProgram6.lean` | 323 | decide | a Nat model of Percolator, written by hand; no theorem ties it to the program (gaps G2, G4, G10) | promises over histories of real transactions | decide; INVARIANTS.md rows 24 |
| `Core/Impl/TradeMatcherDsl.lean` | 318 | goes | old handler form: hand-written SolanaM around Query stages (VerifiedPostStage, CpiUpdate2, *HandlerEv/NEv) | Core/Impl/{Portfolio*,Settle,Takeover,Claim,ClearPositionDsl,Resolve,...}.lean and Core/Audit/{Portfolio,Positions,ClearPosition,Resolve,...} | core-landing |
| `Insurance/Audit/Insurance.lean` | 317 | mixed | 25 final-form files use its views and words, partly the old run words (runIns, insOk): move what is needed; its promises about Ops 0 and 3 go | Insurance/Impl/{InitPool,Deposit,Withdraw,Close,Request,Cancel,Forfeit}Dsl.lean and their Audit files | w272-pool: Op 3 is done, the handlers of Ops 0 and 2 are written, not proved |
| `Verify/AbstractWorld.lean` | 314 | decide | a Nat model of Percolator, written by hand; no theorem ties it to the program (gaps G2, G4, G10) | promises over histories of real transactions | decide; INVARIANTS.md rows - |
| `Oracles/Proofs/EwmaOracleNV.lean` | 311 | mixed | example runs of Ops 1 and 2: restate; those of Op 0 go | EwmaInitPlan.lean is the start; Op 0 has no declared handler yet | EwmaOracle Op 0: NO LANDING YET |
| `Governance/Proofs/OldLockFacts.lean` | 308 | goes | carries a new promise over to the old model (runGov/govOk, old crank step) | Governance/Impl/{OpenRealm,Lock,Propose,Vote,Decide,Close}.lean and Governance/Audit | w143-gov-vote |
| `Reward/Proofs/RewardCrossNVSetup.lean` | 308 | goes | proofs that speak only of the old handler | Reward/Impl/{InitReward,StartEpoch,SubmitBid,SettleEpoch,ClaimQuote}Dsl.lean and their Audit files | Reward swap, after w-frame and w-init-reward |
| `Incentives/Abi/Incentives.lean` | 307 | goes | proofs that speak only of the old handler | the 14 declared handlers (Incentives/Impl/*.lean) and Incentives/Audit | incentives-swap, deletes this file already |
| `Verify/TypedMatcherSpecs.lean` | 306 | goes, sentence first | sentence about several programs, stated on the old handlers of PropAmm | the same sentence on the new handlers, or a sentence of the new Audit files that implies it | the last of PropAmm; INVARIANTS.md rows Matcher |
| `Matchers/Audit/OracleAmmMatcher.lean` | 305 | goes | promises stated about the old handler | OracleAmm{Create,AddPlan,Stored}.lean is the first half of Init; Ops 2, 3, 4 have nothing | OracleAmm: NO LANDING YET |
| `Core/Audit/WindDown.lean` | 304 | goes | promises stated about the old handler | Core/Impl/{Portfolio*,Settle,Takeover,Claim,ClearPositionDsl,Resolve,...}.lean and Core/Audit/{Portfolio,Positions,ClearPosition,Resolve,...} | core-landing |
| `Audit/ExitStepSolvency.lean` | 300 | goes, sentence first | sentence about several programs, stated on the old handlers of Core | the same sentence on the new handlers, or a sentence of the new Audit files that implies it | the last of Core |
| `Matchers/Proofs/LimitMatcherDslBytes.lean` | 299 | goes | proofs that speak only of the old handler | Percolator/LimitBook* and Matchers/Audit/LimitBook.lean | limit-277, deletes this file already |
| `Matchers/Proofs/LimitMatcherDslEqInit.lean` | 296 | goes | proves the handler equal to its text before the DSL | Percolator/LimitBook* and Matchers/Audit/LimitBook.lean | limit-277, deletes this file already |
| `Audit/ExitStepQueueInstances.lean` | 294 | goes, sentence first | sentence about several programs, stated on the old handlers of Insurance + Vault | the same sentence on the new handlers, or a sentence of the new Audit files that implies it | the last of Insurance + Vault |
| `Reward/Audit/RewardInitBid.lean` | 294 | goes | promises stated about the old handler | Reward/Impl/{InitReward,StartEpoch,SubmitBid,SettleEpoch,ClaimQuote}Dsl.lean and their Audit files | Reward swap, after w-frame and w-init-reward |
| `Verify/PromiseLpExitGame.lean` | 294 | decide | a Nat model of Percolator, written by hand; no theorem ties it to the program (gaps G2, G4, G10) | promises over histories of real transactions | decide; INVARIANTS.md rows 23 |
| `Core/Proofs/OpOutcomeInstances.lean` | 290 | goes | proofs that speak only of the old handler | Core/Impl/{Portfolio*,Settle,Takeover,Claim,ClearPositionDsl,Resolve,...}.lean and Core/Audit/{Portfolio,Positions,ClearPosition,Resolve,...} | core-landing |
| `Insurance/Proofs/InsuranceCoreDistinct.lean` | 290 | goes | proofs that speak only of the old handler | Insurance/Impl/{InitPool,Deposit,Withdraw,Close,Request,Cancel,Forfeit}Dsl.lean and their Audit files | w272-pool: Op 3 is done, the handlers of Ops 0 and 2 are written, not proved |
| `Reward/Abi/Reward.lean` | 289 | changes | tests or promises on the old wire format and layouts; to be rewritten, not deleted | the same file on the new program | Reward swap, after w-frame and w-init-reward |
| `Verify/PromiseCoreOutageWindDown.lean` | 288 | goes, sentence first | sentence about several programs, stated on the old handlers of Core | the same sentence on the new handlers, or a sentence of the new Audit files that implies it | the last of Core; INVARIANTS.md rows 16,5,8,text |
| `Reward/Proofs/RewardSettleFwdNV.lean` | 287 | goes | proofs that speak only of the old handler | Reward/Impl/{InitReward,StartEpoch,SubmitBid,SettleEpoch,ClaimQuote}Dsl.lean and their Audit files | Reward swap, after w-frame and w-init-reward |
| `Verify/DepositTx.lean` | 286 | goes | proofs that speak of the old handlers of Insurance | the new proofs | the last of Insurance |
| `Verify/Promise6ProgLinkedWitness.lean` | 286 | goes, sentence first | sentence about several programs, stated on the old handlers of Core + Governance + Incentives + Insurance + Limit + OracleAmm + Reward + Vault | the same sentence on the new handlers, or a sentence of the new Audit files that implies it | the last of Core + Governance + Incentives + Insurance + Limit + OracleAmm + Reward + Vault; INVARIANTS.md rows 24,text |
| `Core/Audit/Risk.lean` | 285 | goes | promises stated about the old handler | Core/Impl/{Portfolio*,Settle,Takeover,Claim,ClearPositionDsl,Resolve,...}.lean and Core/Audit/{Portfolio,Positions,ClearPosition,Resolve,...} | core-landing |
| `Core/Proofs/LiquidateDslNVPortFwd.lean` | 285 | goes | proofs that speak only of the old handler | Core/Impl/{Portfolio*,Settle,Takeover,Claim,ClearPositionDsl,Resolve,...}.lean and Core/Audit/{Portfolio,Positions,ClearPosition,Resolve,...} | core-landing |
| `Verify/PromiseVaultLp.lean` | 281 | goes, sentence first | sentence about several programs, stated on the old handlers of OracleAmm + Vault | the same sentence on the new handlers, or a sentence of the new Audit files that implies it | the last of OracleAmm + Vault; INVARIANTS.md rows 20,21,22,23 |
| `Verify/Promise6ProgCompanionCpi.lean` | 280 | goes, sentence first | sentence about several programs, stated on the old handlers of Core + Governance + Incentives + Insurance + Limit + OracleAmm + Reward + Vault | the same sentence on the new handlers, or a sentence of the new Audit files that implies it | the last of Core + Governance + Incentives + Insurance + Limit + OracleAmm + Reward + Vault; INVARIANTS.md rows 24,text |
| `Verify/PromiseCoreWorld.lean` | 279 | decide | a Nat model of Percolator, written by hand; no theorem ties it to the program (gaps G2, G4, G10) | promises over histories of real transactions | decide; INVARIANTS.md rows text |
| `Verify/PromiseWindDown.lean` | 279 | goes | proofs that speak of the old handlers of Core | the new proofs | the last of Core |
| `Matchers/Abi/OracleAmmMatcher.lean` | 274 | changes | tests or promises on the old wire format and layouts; to be rewritten, not deleted | the same file on the new program | Matchers |
| `Core/Impl/LiquidateDsl.lean` | 273 | goes | old handler form: hand-written SolanaM around Query stages (VerifiedPostStage, CpiUpdate2, *HandlerEv/NEv) | Core/Impl/{Portfolio*,Settle,Takeover,Claim,ClearPositionDsl,Resolve,...}.lean and Core/Audit/{Portfolio,Positions,ClearPosition,Resolve,...} | core-landing |
| `Insurance/Abi/InsuranceCpi.lean` | 273 | changes | tests or promises on the old wire format and layouts; to be rewritten, not deleted | the same file on the new program | w272-pool: Op 3 is done, the handlers of Ops 0 and 2 are written, not proved |
| `Core/Impl/AdminOpsDsl.lean` | 272 | goes | old handler form: hand-written SolanaM around Query stages (VerifiedPostStage, CpiUpdate2, *HandlerEv/NEv) | Core/Impl/{Portfolio*,Settle,Takeover,Claim,ClearPositionDsl,Resolve,...}.lean and Core/Audit/{Portfolio,Positions,ClearPosition,Resolve,...} | core-landing |
| `Matchers/Proofs/LimitMatcherDslEq.lean` | 272 | goes | proves the handler equal to its text before the DSL | Percolator/LimitBook* and Matchers/Audit/LimitBook.lean | limit-277, deletes this file already |
| `Core/Audit/AdminAndOracle.lean` | 271 | goes | promises stated about the old handler | Core/Impl/{Portfolio*,Settle,Takeover,Claim,ClearPositionDsl,Resolve,...}.lean and Core/Audit/{Portfolio,Positions,ClearPosition,Resolve,...} | core-landing |
| `Oracles/Proofs/OraclesPythNV.lean` | 267 | goes | proofs that speak only of the old handler | Oracle/Impl/Adapter{Init,Crank,Record}Dsl.lean, Oracle/Records.lean, Oracle/Impl/Scale.lean | port-oracles-ewma |
| `Core/Proofs/DepositWorks.lean` | 266 | changes | final form or thin module, but the records or the entry change | itself | core-landing |
| `Oracle/Impl/AdapterDsl.lean` | 264 | goes | old handler form: hand-written SolanaM around Query stages (VerifiedPostStage, CpiUpdate2, *HandlerEv/NEv) | Oracle/Impl/Adapter{Init,Crank,Record}Dsl.lean, Oracle/Records.lean, Oracle/Impl/Scale.lean | port-oracles-ewma |
| `Reward/Proofs/RewardCrossStart.lean` | 264 | goes | proofs that speak only of the old handler | Reward/Impl/{InitReward,StartEpoch,SubmitBid,SettleEpoch,ClaimQuote}Dsl.lean and their Audit files | Reward swap, after w-frame and w-init-reward |
| `Verify/TypedInsCpiForward.lean` | 264 | goes | proofs that speak of the old handlers of Insurance | the new proofs | the last of Insurance |
| `Core/Impl/InitOpsDsl.lean` | 263 | goes | old handler form: hand-written SolanaM around Query stages (VerifiedPostStage, CpiUpdate2, *HandlerEv/NEv) | Core/Impl/{Portfolio*,Settle,Takeover,Claim,ClearPositionDsl,Resolve,...}.lean and Core/Audit/{Portfolio,Positions,ClearPosition,Resolve,...} | core-landing |
| `Verify/PromiseCoreMultiDex.lean` | 261 | decide | a Nat model of Percolator, written by hand; no theorem ties it to the program (gaps G2, G4, G10) | promises over histories of real transactions | decide; INVARIANTS.md rows 17,text |
| `Core/Audit/Withdraw.lean` | 257 | changes | final form or thin module, but the records or the entry change | itself | core-landing |
| `Incentives/Proofs/IncentivesAdminNV.lean` | 257 | goes | proofs that speak only of the old handler | the 14 declared handlers (Incentives/Impl/*.lean) and Incentives/Audit | incentives-swap, deletes this file already |
| `Incentives/Impl/ApplyDsl.lean` | 256 | goes | old handler form: hand-written SolanaM around Query stages (VerifiedPostStage, CpiUpdate2, *HandlerEv/NEv) | the 14 declared handlers (Incentives/Impl/*.lean) and Incentives/Audit | incentives-swap, deletes this file already |
| `Audit/ProgramInstancesOracleAmm.lean` | 255 | goes, sentence first | sentence about several programs, stated on the old handlers of OracleAmm | the same sentence on the new handlers, or a sentence of the new Audit files that implies it | the last of OracleAmm |
| `Audit/ExitStepCorollaries.lean` | 253 | goes | support that only old proofs use | nothing; the new proofs do not use it | with its last old user: ExitStepChain, ExitStepQueueInstances, ExitStepSolvency |
| `Oracles/Abi/EwmaOracle.lean` | 252 | changes | tests or promises on the old wire format and layouts; to be rewritten, not deleted | the same file on the new program | port-oracles-ewma |
| `Matchers/Proofs/OracleAmmMatcherNV.lean` | 251 | goes | proofs that speak only of the old handler | OracleAmm{Create,AddPlan,Stored}.lean is the first half of Init; Ops 2, 3, 4 have nothing | OracleAmm: NO LANDING YET |
| `Matchers/Proofs/MatcherDslEq.lean` | 249 | goes | proves the handler equal to its text before the DSL | MatcherInit.lean for Op 0; Ops 1 and 2 have nothing | PropAmm: NO LANDING YET |
| `Verify/PromiseVaultWithdrawStack.lean` | 249 | goes | proofs that speak of the old handlers of Vault | the new proofs | the last of Vault |
| `Matchers/Proofs/LimitMatcherDslClear.lean` | 247 | goes | proofs that speak only of the old handler | Percolator/LimitBook* and Matchers/Audit/LimitBook.lean | limit-277, deletes this file already |
| `Core/Audit/Vocabulary.lean` | 246 | changes | final form or thin module, but the records or the entry change | itself | core-landing |
| `Governance/Proofs/GovernanceNV.lean` | 244 | changes | final form or thin module, but the records or the entry change | itself | w143-gov-vote |
| `Verify/AbstractExitGame.lean` | 244 | decide | a Nat model of Percolator, written by hand; no theorem ties it to the program (gaps G2, G4, G10) | promises over histories of real transactions | decide; INVARIANTS.md rows - |
| `Matchers/Proofs/OracleAmmQuoteNV.lean` | 242 | goes | proofs that speak only of the old handler | OracleAmm{Create,AddPlan,Stored}.lean is the first half of Init; Ops 2, 3, 4 have nothing | OracleAmm: NO LANDING YET |
| `Audit/ProgramInstancesGovWitness.lean` | 241 | goes, sentence first | sentence about several programs, stated on the old handlers of Governance | the same sentence on the new handlers, or a sentence of the new Audit files that implies it | the last of Governance |
| `Reward/Proofs/RewardStartTailSpec.lean` | 241 | goes | proofs that speak only of the old handler | Reward/Impl/{InitReward,StartEpoch,SubmitBid,SettleEpoch,ClaimQuote}Dsl.lean and their Audit files | Reward swap, after w-frame and w-init-reward |
| `Verify/PromiseInsuranceLp.lean` | 241 | goes, sentence first | sentence about several programs, stated on the old handlers of Insurance | the same sentence on the new handlers, or a sentence of the new Audit files that implies it | the last of Insurance; INVARIANTS.md rows 18,19,23,text |
| `Verify/TypedVaultCpiForward.lean` | 241 | goes | proofs that speak of the old handlers of Vault | the new proofs | the last of Vault |
| `Core/Impl/TradeDsl.lean` | 239 | goes | old handler form: hand-written SolanaM around Query stages (VerifiedPostStage, CpiUpdate2, *HandlerEv/NEv) | Core/Impl/{Portfolio*,Settle,Takeover,Claim,ClearPositionDsl,Resolve,...}.lean and Core/Audit/{Portfolio,Positions,ClearPosition,Resolve,...} | core-landing |
| `Core/Proofs/LiquidateDslPreFacts.lean` | 236 | goes | proofs that speak only of the old handler | Core/Impl/{Portfolio*,Settle,Takeover,Claim,ClearPositionDsl,Resolve,...}.lean and Core/Audit/{Portfolio,Positions,ClearPosition,Resolve,...} | core-landing |
| `Incentives/Proofs/IncentivesAdminArmsNV.lean` | 231 | goes | proofs that speak only of the old handler | the 14 declared handlers (Incentives/Impl/*.lean) and Incentives/Audit | incentives-swap, deletes this file already |
| `Incentives/Impl/ClaimDsl.lean` | 228 | goes | old handler form: hand-written SolanaM around Query stages (VerifiedPostStage, CpiUpdate2, *HandlerEv/NEv) | the 14 declared handlers (Incentives/Impl/*.lean) and Incentives/Audit | incentives-swap, deletes this file already |
| `Audit/ExitStepToken2022.lean` | 227 | goes | support that only old proofs use | nothing; the new proofs do not use it | with its last old user: ExitStepToken2022Instances |
| `Core/Proofs/LiquidateDslNVMode1FeeAux.lean` | 225 | goes | proofs that speak only of the old handler | Core/Impl/{Portfolio*,Settle,Takeover,Claim,ClearPositionDsl,Resolve,...}.lean and Core/Audit/{Portfolio,Positions,ClearPosition,Resolve,...} | core-landing |
| `Core/Proofs/OpOutcome.lean` | 222 | goes | proofs that speak only of the old handler | Core/Impl/{Portfolio*,Settle,Takeover,Claim,ClearPositionDsl,Resolve,...}.lean and Core/Audit/{Portfolio,Positions,ClearPosition,Resolve,...} | core-landing |
| `Core/Proofs/LiquidateDslNVFixM1.lean` | 221 | goes | proofs that speak only of the old handler | Core/Impl/{Portfolio*,Settle,Takeover,Claim,ClearPositionDsl,Resolve,...}.lean and Core/Audit/{Portfolio,Positions,ClearPosition,Resolve,...} | core-landing |
| `Verify/PromiseIncentiveClaim.lean` | 221 | goes | proofs that speak only of the old handler | the 14 declared handlers (Incentives/Impl/*.lean) and Incentives/Audit | incentives-swap, deletes this file already |
| `Verify/PromiseCoreConservation.lean` | 219 | decide | a Nat model of Percolator, written by hand; no theorem ties it to the program (gaps G2, G4, G10) | promises over histories of real transactions | decide; INVARIANTS.md rows 1,2,3,text |
| `Core/Proofs/LiquidateDslNVFixM0.lean` | 218 | goes | proofs that speak only of the old handler | Core/Impl/{Portfolio*,Settle,Takeover,Claim,ClearPositionDsl,Resolve,...}.lean and Core/Audit/{Portfolio,Positions,ClearPosition,Resolve,...} | core-landing |
| `Core/Proofs/CashFrame.lean` | 217 | changes | final form or thin module, but the records or the entry change | itself | core-landing |
| `Matchers/Abi/LimitMatcher.lean` | 216 | changes | tests or promises on the old wire format and layouts; to be rewritten, not deleted | the same file on the new program | Matchers |
| `Matchers/Proofs/LimitMatcherDslRef.lean` | 216 | goes | proofs that speak only of the old handler | Percolator/LimitBook* and Matchers/Audit/LimitBook.lean | limit-277, deletes this file already |
| `Incentives/Proofs/IncentivesLiveCap.lean` | 212 | goes | proofs that speak only of the old handler | the 14 declared handlers (Incentives/Impl/*.lean) and Incentives/Audit | incentives-swap, deletes this file already |
| `Reward/Proofs/RewardClaimLivenessNV.lean` | 211 | goes | proofs that speak only of the old handler | Reward/Impl/{InitReward,StartEpoch,SubmitBid,SettleEpoch,ClaimQuote}Dsl.lean and their Audit files | Reward swap, after w-frame and w-init-reward |
| `Core/Proofs/BufferAndInsSafety.lean` | 207 | goes | proofs that speak only of the old handler | Core/Impl/{Portfolio*,Settle,Takeover,Claim,ClearPositionDsl,Resolve,...}.lean and Core/Audit/{Portfolio,Positions,ClearPosition,Resolve,...} | core-landing |
| `Core/Abi/TradeAndLiq.lean` | 206 | changes | tests or promises on the old wire format and layouts; to be rewritten, not deleted | the same file on the new program | core-landing |
| `Core/Abi/AdminAndOracle.lean` | 205 | changes | tests or promises on the old wire format and layouts; to be rewritten, not deleted | the same file on the new program | core-landing |
| `Core/Audit/BufferAndIns.lean` | 204 | goes | promises stated about the old handler | Core/Impl/{Portfolio*,Settle,Takeover,Claim,ClearPositionDsl,Resolve,...}.lean and Core/Audit/{Portfolio,Positions,ClearPosition,Resolve,...} | core-landing |
| `Verify/PromiseCoreCustodyNi.lean` | 204 | decide | a Nat model of Percolator, written by hand; no theorem ties it to the program (gaps G2, G4, G10) | promises over histories of real transactions | decide; INVARIANTS.md rows 15,4,5,text |
| `Oracles/Abi/OracleAdapter.lean` | 203 | changes | tests or promises on the old wire format and layouts; to be rewritten, not deleted | the same file on the new program | port-oracles-ewma |
| `Insurance/Proofs/InsuranceDslEq.lean` | 202 | goes | proves the handler equal to its text before the DSL | Insurance/Impl/{InitPool,Deposit,Withdraw,Close,Request,Cancel,Forfeit}Dsl.lean and their Audit files | w272-pool: Op 3 is done, the handlers of Ops 0 and 2 are written, not proved |
| `Matchers/Audit/Matcher.lean` | 201 | mixed | the promises of Op 0 stay; those of Ops 1 and 2 go | MatcherInit.lean for Op 0; Ops 1 and 2 have nothing | PropAmm: NO LANDING YET |
| `Vault/Audit/VaultSpotEquity.lean` | 201 | goes | promises stated about the old handler | Vault/Impl/Vault{Init,Deposit,Withdraw,Queue,Pause,SetMatcher}.lean, Vault/Audit/{Queue,Requests,Pause,Reopen,Payout,SetVaultMatcher} | Vault swap, in one push with Core (vault-v3-pause, w185-vaultinit) |
| `Verify/CoreGenesisTraceExtraFix.lean` | 196 | goes | support that only old proofs use | nothing; the new proofs do not use it | with its last old user: CoreGenesisTraceExtraWitness, CoreGenesisTraceOp23Witness |
| `Verify/AbstractRelyGuarantee.lean` | 195 | decide | a Nat model of Percolator, written by hand; no theorem ties it to the program (gaps G2, G4, G10) | promises over histories of real transactions | decide; INVARIANTS.md rows - |
| `Incentives/Impl/VetoDsl.lean` | 193 | goes | old handler form: hand-written SolanaM around Query stages (VerifiedPostStage, CpiUpdate2, *HandlerEv/NEv) | the 14 declared handlers (Incentives/Impl/*.lean) and Incentives/Audit | incentives-swap, deletes this file already |
| `Vault/Impl/VaultGuardsDsl.lean` | 193 | goes | old handler form: hand-written SolanaM around Query stages (VerifiedPostStage, CpiUpdate2, *HandlerEv/NEv) | Vault/Impl/Vault{Init,Deposit,Withdraw,Queue,Pause,SetMatcher}.lean, Vault/Audit/{Queue,Requests,Pause,Reopen,Payout,SetVaultMatcher} | Vault swap, in one push with Core (vault-v3-pause, w185-vaultinit) |
| `Core/Impl/SimpleOpsDsl.lean` | 192 | goes | old handler form: hand-written SolanaM around Query stages (VerifiedPostStage, CpiUpdate2, *HandlerEv/NEv) | Core/Impl/{Portfolio*,Settle,Takeover,Claim,ClearPositionDsl,Resolve,...}.lean and Core/Audit/{Portfolio,Positions,ClearPosition,Resolve,...} | core-landing |
| `Verify/RiskTradeArith.lean` | 192 | goes | support that only old proofs use | nothing; the new proofs do not use it | with its last old user: RiskTradeInstances, TypedHygieneCheck |
| `Verify/Ripsolve/Step.lean` | 189 | decide | tactic; besides itself 17 files use it, 4 of them *DslEq files that go | lean-svm, if it stays | decide |
| `Matchers/Proofs/LimitMatcherNV.lean` | 187 | goes | proofs that speak only of the old handler | Percolator/LimitBook* and Matchers/Audit/LimitBook.lean | limit-277, deletes this file already |
| `Insurance/Impl/Helpers.lean` | 184 | mixed | 10 final-form files use its helpers; the two address formats go | Insurance/Impl/{InitPool,Deposit,Withdraw,Close,Request,Cancel,Forfeit}Dsl.lean and their Audit files | w272-pool: Op 3 is done, the handlers of Ops 0 and 2 are written, not proved |
| `Audit/CrossProgramCustody.lean` | 183 | goes, sentence first | sentence about several programs, stated on the old handlers of Core + Insurance | the same sentence on the new handlers, or a sentence of the new Audit files that implies it | the last of Core + Insurance; INVARIANTS.md rows 24,text |
| `Matchers/Proofs/OracleAmmMatcherDslEq.lean` | 183 | goes | proves the handler equal to its text before the DSL | OracleAmm{Create,AddPlan,Stored}.lean is the first half of Init; Ops 2, 3, 4 have nothing | OracleAmm: NO LANDING YET |
| `Reward/Proofs/RewardLedgerStartFunded.lean` | 181 | goes | proofs that speak only of the old handler | Reward/Impl/{InitReward,StartEpoch,SubmitBid,SettleEpoch,ClaimQuote}Dsl.lean and their Audit files | Reward swap, after w-frame and w-init-reward |
| `Verify/PromiseGovernanceAndIncentives.lean` | 176 | goes, sentence first | sentence about several programs, stated on the old handlers of Governance + Incentives | the same sentence on the new handlers, or a sentence of the new Audit files that implies it | the last of Governance + Incentives; INVARIANTS.md rows text |
| `Incentives/Impl/IncentivesDsl.lean` | 174 | goes | old handler form: hand-written SolanaM around Query stages (VerifiedPostStage, CpiUpdate2, *HandlerEv/NEv) | the 14 declared handlers (Incentives/Impl/*.lean) and Incentives/Audit | incentives-swap, deletes this file already |
| `Audit/ExitStepShort.lean` | 173 | goes | support that only old proofs use | nothing; the new proofs do not use it | with its last old user: ExitStepProofs, OpOutcomeBridge, RiskInstances |
| `Incentives/Impl/SubmitDsl.lean` | 173 | goes | old handler form: hand-written SolanaM around Query stages (VerifiedPostStage, CpiUpdate2, *HandlerEv/NEv) | the 14 declared handlers (Incentives/Impl/*.lean) and Incentives/Audit | incentives-swap, deletes this file already |
| `Core/Proofs/ExitStepToken2022Instances.lean` | 172 | goes | proofs that speak only of the old handler | Core/Impl/{Portfolio*,Settle,Takeover,Claim,ClearPositionDsl,Resolve,...}.lean and Core/Audit/{Portfolio,Positions,ClearPosition,Resolve,...} | core-landing |
| `Governance/Impl/GovDsl.lean` | 172 | goes | old handler form: hand-written SolanaM around Query stages (VerifiedPostStage, CpiUpdate2, *HandlerEv/NEv) | Governance/Impl/{OpenRealm,Lock,Propose,Vote,Decide,Close}.lean and Governance/Audit | w143-gov-vote |
| `InsuranceModule.lean` | 172 | changes | final form or thin module, but the records or the entry change | itself | w272-pool: Op 3 is done, the handlers of Ops 0 and 2 are written, not proved |
| `Core/Impl/Withdraw.lean` | 171 | changes | final form or thin module, but the records or the entry change | itself | core-landing |
| `Core/Proofs/LiquidateDslNVFixRej.lean` | 171 | goes | proofs that speak only of the old handler | Core/Impl/{Portfolio*,Settle,Takeover,Claim,ClearPositionDsl,Resolve,...}.lean and Core/Audit/{Portfolio,Positions,ClearPosition,Resolve,...} | core-landing |
| `Core/Abi/Core.lean` | 169 | changes | tests or promises on the old wire format and layouts; to be rewritten, not deleted | the same file on the new program | core-landing |
| `Core/Audit/Deposit.lean` | 169 | changes | final form or thin module, but the records or the entry change | itself | core-landing |
| `Core/Proofs/TradeMatcherHeader.lean` | 169 | goes | proofs that speak only of the old handler | Core/Impl/{Portfolio*,Settle,Takeover,Claim,ClearPositionDsl,Resolve,...}.lean and Core/Audit/{Portfolio,Positions,ClearPosition,Resolve,...} | core-landing |
| `Audit/ProgramInstancesMatchersWitness.lean` | 168 | goes, sentence first | sentence about several programs, stated on the old handlers of PropAmm | the same sentence on the new handlers, or a sentence of the new Audit files that implies it | the last of PropAmm |
| `Governance/Proofs/OldSteps.lean` | 168 | goes | carries a new promise over to the old model (runGov/govOk, old crank step) | Governance/Impl/{OpenRealm,Lock,Propose,Vote,Decide,Close}.lean and Governance/Audit | w143-gov-vote |
| `Incentives/Impl/Layout.lean` | 168 | goes | offset namespaces and constants that a record replaces | the 14 declared handlers (Incentives/Impl/*.lean) and Incentives/Audit | incentives-swap, deletes this file already |
| `Insurance/Proofs/InsuranceOwnerFrame.lean` | 167 | goes | proofs that speak only of the old handler | Insurance/Impl/{InitPool,Deposit,Withdraw,Close,Request,Cancel,Forfeit}Dsl.lean and their Audit files | w272-pool: Op 3 is done, the handlers of Ops 0 and 2 are written, not proved |
| `Matchers/Impl/MatcherDsl.lean` | 166 | goes | old handler form: hand-written SolanaM around Query stages (VerifiedPostStage, CpiUpdate2, *HandlerEv/NEv) | MatcherInit.lean for Op 0; Ops 1 and 2 have nothing | PropAmm: NO LANDING YET |
| `Oracles/Proofs/OracleAdapterNV.lean` | 166 | goes | proofs that speak only of the old handler | Oracle/Impl/Adapter{Init,Crank,Record}Dsl.lean, Oracle/Records.lean, Oracle/Impl/Scale.lean | port-oracles-ewma |
| `Vault/Proofs/VaultSpotEquityNV.lean` | 166 | goes | proofs that speak only of the old handler | Vault/Impl/Vault{Init,Deposit,Withdraw,Queue,Pause,SetMatcher}.lean, Vault/Audit/{Queue,Requests,Pause,Reopen,Payout,SetVaultMatcher} | Vault swap, in one push with Core (vault-v3-pause, w185-vaultinit) |
| `Core/Proofs/LedgerC14.lean` | 165 | goes | proofs that speak only of the old handler | Core/Impl/{Portfolio*,Settle,Takeover,Claim,ClearPositionDsl,Resolve,...}.lean and Core/Audit/{Portfolio,Positions,ClearPosition,Resolve,...} | core-landing |
| `Incentives/Proofs/IncentivesOp2NV.lean` | 163 | goes | proofs that speak only of the old handler | the 14 declared handlers (Incentives/Impl/*.lean) and Incentives/Audit | incentives-swap, deletes this file already |
| `Verify/PromiseCoreFlatExit.lean` | 162 | goes, sentence first | sentence about several programs, stated on the old handlers of Core | the same sentence on the new handlers, or a sentence of the new Audit files that implies it | the last of Core; INVARIANTS.md rows 1c,6 |
| `Governance/Proofs/OldCloseFacts.lean` | 161 | goes | carries a new promise over to the old model (runGov/govOk, old crank step) | Governance/Impl/{OpenRealm,Lock,Propose,Vote,Decide,Close}.lean and Governance/Audit | w143-gov-vote |
| `Core/Proofs/LegacyTrade.lean` | 158 | goes | the text of Ops 10 and 11 before the DSL; not deployed, only a reference for proofs | Core/Impl/{Portfolio*,Settle,Takeover,Claim,ClearPositionDsl,Resolve,...}.lean and Core/Audit/{Portfolio,Positions,ClearPosition,Resolve,...} | core-landing |
| `Governance/Proofs/OldWords.lean` | 158 | goes | carries a new promise over to the old model (runGov/govOk, old crank step) | Governance/Impl/{OpenRealm,Lock,Propose,Vote,Decide,Close}.lean and Governance/Audit | w143-gov-vote |
| `Core/Audit/Pots.lean` | 157 | changes | final form or thin module, but the records or the entry change | itself | core-landing |
| `Core/Abi/BufferAndIns.lean` | 155 | changes | tests or promises on the old wire format and layouts; to be rewritten, not deleted | the same file on the new program | core-landing |
| `Core/Audit/Core.lean` | 155 | mixed | has the promises of finished Op 14: to be restated on the new form (now over RefinesEv and LocalTxSetup); those of Op 22 go | Core/Impl/{Portfolio*,Settle,Takeover,Claim,ClearPositionDsl,Resolve,...}.lean and Core/Audit/{Portfolio,Positions,ClearPosition,Resolve,...} | core-landing |
| `Matchers/Proofs/LimitMatcherFokTwap.lean` | 154 | goes | proofs that speak only of the old handler | Percolator/LimitBook* and Matchers/Audit/LimitBook.lean | limit-277, deletes this file already |
| `Verify/ResolvedClaims.lean` | 151 | goes | proofs that speak of the old handlers of Core | the new proofs | the last of Core |
| `Core/Proofs/OpOutcomeBridge.lean` | 147 | goes | proofs that speak only of the old handler | Core/Impl/{Portfolio*,Settle,Takeover,Claim,ClearPositionDsl,Resolve,...}.lean and Core/Audit/{Portfolio,Positions,ClearPosition,Resolve,...} | core-landing |
| `Matchers/Audit/Common.lean` | 147 | changes | shared by the three matchers, names their old offsets | itself, on the records | the last of PropAmm, OracleAmm, Limit |
| `Insurance/CrossAudit.lean` | 145 | changes | tests or promises on the old wire format and layouts; to be rewritten, not deleted | the same file on the new program | w272-pool: Op 3 is done, the handlers of Ops 0 and 2 are written, not proved |
| `Verify/TypedToken2022InitFixture.lean` | 144 | goes | proofs that speak of the old handlers of Core | the new proofs | the last of Core |
| `Audit/ExitStepWitnesses.lean` | 143 | goes, sentence first | sentence about several programs, stated on the old handlers of Insurance + Vault | the same sentence on the new handlers, or a sentence of the new Audit files that implies it | the last of Insurance + Vault |
| `Verify/HandlerExternal.lean` | 142 | goes | support that only old proofs use | nothing; the new proofs do not use it | with its last old user: Promise6ProgGovIncSteps |
| `Verify/RiskArith.lean` | 142 | goes | proofs that speak of the old handlers of Core | the new proofs | the last of Core |
| `Incentives/Proofs/OldNames.lean` | 137 | goes | old theorem names on new sentences | the 14 declared handlers (Incentives/Impl/*.lean) and Incentives/Audit | incentives-swap, deletes this file already |
| `Core/Impl/Cash.lean` | 134 | changes | final form or thin module, but the records or the entry change | itself | core-landing |
| `Matchers/Abi/Matcher.lean` | 134 | changes | tests or promises on the old wire format and layouts; to be rewritten, not deleted | the same file on the new program | Matchers |
| `Core/Proofs/ClearDeadLegHeader.lean` | 132 | goes | proofs that speak only of the old handler | Core/Impl/{Portfolio*,Settle,Takeover,Claim,ClearPositionDsl,Resolve,...}.lean and Core/Audit/{Portfolio,Positions,ClearPosition,Resolve,...} | core-landing |
| `Matchers/Proofs/SvmKit.lean` | 129 | goes | support that only old proofs use | nothing; the new proofs do not use it | with its last old user: LimitMatcherSvm, OracleAmmMatcherSvm |
| `Core/SimpleOps.lean` | 128 | mixed | has the entry of Op 14, which takes the clock from Core/Kernels.lean; the entries of the other Ops go | Core/Impl/{Portfolio*,Settle,Takeover,Claim,ClearPositionDsl,Resolve,...}.lean and Core/Audit/{Portfolio,Positions,ClearPosition,Resolve,...} | core-landing |
| `Incentives/Impl/InitDsl.lean` | 128 | goes | old handler form: hand-written SolanaM around Query stages (VerifiedPostStage, CpiUpdate2, *HandlerEv/NEv) | the 14 declared handlers (Incentives/Impl/*.lean) and Incentives/Audit | incentives-swap, deletes this file already |
| `Core/Abi/WindDown.lean` | 127 | changes | tests or promises on the old wire format and layouts; to be rewritten, not deleted | the same file on the new program | core-landing |
| `Matchers/Proofs/MatcherNV.lean` | 127 | mixed | the example of Op 0 stays; those of Ops 1 and 2 go | MatcherInit.lean for Op 0; Ops 1 and 2 have nothing | PropAmm: NO LANDING YET |
| `Vault/Impl/Layout.lean` | 127 | goes | offset namespaces and constants that a record replaces | Vault/Impl/Vault{Init,Deposit,Withdraw,Queue,Pause,SetMatcher}.lean, Vault/Audit/{Queue,Requests,Pause,Reopen,Payout,SetVaultMatcher} | Vault swap, in one push with Core (vault-v3-pause, w185-vaultinit) |
| `Core/Proofs/LiquidateDslHealthyReject.lean` | 125 | goes | proofs that speak only of the old handler | Core/Impl/{Portfolio*,Settle,Takeover,Claim,ClearPositionDsl,Resolve,...}.lean and Core/Audit/{Portfolio,Positions,ClearPosition,Resolve,...} | core-landing |
| `Verify/PromiseInsBufWithdrawFwd.lean` | 124 | goes, sentence first | sentence about the old Withdraw of the Insurance module | a sentence on the new Op 2 | w272-pool; INVARIANTS.md InsuranceModule |
| `Verify/PureTradeCore.lean` | 123 | decide | a Nat model of Percolator, written by hand; no theorem ties it to the program (gaps G2, G4, G10) | promises over histories of real transactions | decide; INVARIANTS.md rows - |
| `Verify/OracleAmmExit.lean` | 120 | goes | proofs that speak of the old handlers of OracleAmm | the new proofs | the last of OracleAmm |
| `Reward/Impl/Layout.lean` | 113 | goes | offset namespaces and constants that a record replaces | Reward/Impl/{InitReward,StartEpoch,SubmitBid,SettleEpoch,ClaimQuote}Dsl.lean and their Audit files | Reward swap, after w-frame and w-init-reward |
| `Insurance/Proofs/InsuranceDispatch.lean` | 112 | mixed | the refusal of unknown opcodes stays; the rest goes | Insurance/Impl/{InitPool,Deposit,Withdraw,Close,Request,Cancel,Forfeit}Dsl.lean and their Audit files | w272-pool: Op 3 is done, the handlers of Ops 0 and 2 are written, not proved. New for unknown opcodes: `Insurance/Proofs/RecordRun.opcode_of_ok` (w185-insall 52e3cdab; 7 and 8 are opcodes now). Goes only with the closure of the protected `PromiseInsBuf*` |
| `Core/Abi/Fixtures.lean` | 109 | changes | tests or promises on the old wire format and layouts; to be rewritten, not deleted | the same file on the new program | core-landing |
| `Core/Impl/Core.lean` | 109 | mixed | has the deployed handler of Op 14, still a VerifiedHandlerEv: needs a new handler, on no branch yet; the two of Op 22 go | Core/Impl/{Portfolio*,Settle,Takeover,Claim,ClearPositionDsl,Resolve,...}.lean and Core/Audit/{Portfolio,Positions,ClearPosition,Resolve,...} | core-landing |
| `Core/TradeAndLiqOps.lean` | 109 | goes | old handler form: hand-written SolanaM around Query stages (VerifiedPostStage, CpiUpdate2, *HandlerEv/NEv) | Core/Impl/{Portfolio*,Settle,Takeover,Claim,ClearPositionDsl,Resolve,...}.lean and Core/Audit/{Portfolio,Positions,ClearPosition,Resolve,...} | core-landing |
| `Core/Proofs/LiquidateDslNVMode0.lean` | 108 | goes | proofs that speak only of the old handler | Core/Impl/{Portfolio*,Settle,Takeover,Claim,ClearPositionDsl,Resolve,...}.lean and Core/Audit/{Portfolio,Positions,ClearPosition,Resolve,...} | core-landing |
| `Core/Proofs/DepositMoney.lean` | 107 | changes | final form or thin module, but the records or the entry change | itself | core-landing |
| `Governance/Proofs/OldDecideFacts.lean` | 107 | goes | carries a new promise over to the old model (runGov/govOk, old crank step) | Governance/Impl/{OpenRealm,Lock,Propose,Vote,Decide,Close}.lean and Governance/Audit | w143-gov-vote |
| `Verify/AbstractInsuranceSpecsTrace.lean` | 105 | goes | proofs that speak of the old handlers of Insurance | the new proofs | the last of Insurance |
| `Audit/ProgramInstancesMatchersCpiWitness.lean` | 104 | goes, sentence first | sentence about several programs, stated on the old handlers of Limit + OracleAmm + PropAmm | the same sentence on the new handlers, or a sentence of the new Audit files that implies it | the last of Limit + OracleAmm + PropAmm |
| `Core/Impl/VaultPayoutsDsl.lean` | 104 | goes | old handler form: hand-written SolanaM around Query stages (VerifiedPostStage, CpiUpdate2, *HandlerEv/NEv) | Core/Impl/{Portfolio*,Settle,Takeover,Claim,ClearPositionDsl,Resolve,...}.lean and Core/Audit/{Portfolio,Positions,ClearPosition,Resolve,...} | core-landing |
| `Core/VaultOps.lean` | 102 | goes | old handler form: hand-written SolanaM around Query stages (VerifiedPostStage, CpiUpdate2, *HandlerEv/NEv) | Core/Impl/{Portfolio*,Settle,Takeover,Claim,ClearPositionDsl,Resolve,...}.lean and Core/Audit/{Portfolio,Positions,ClearPosition,Resolve,...} | core-landing |
| `Verify/ClosedAccount.lean` | 102 | goes | support that only old proofs use | nothing; the new proofs do not use it | with its last old user: AbstractIncentivesSpecs, AbstractInsuranceSpecsModel, AbstractSimpleSpecs |
| `Governance/Proofs/Helpers.lean` | 100 | changes | final form or thin module, but the records or the entry change | itself | w143-gov-vote |
| `Oracles/Proofs/EwmaOracleCrank.lean` | 100 | mixed | the refusal of unknown opcodes stays; two helpers for old proofs go | EwmaInitPlan.lean is the start; Op 0 has no declared handler yet | EwmaOracle Op 0: NO LANDING YET |
| `Incentives/Impl/DslKit.lean` | 98 | goes | old handler form: hand-written SolanaM around Query stages (VerifiedPostStage, CpiUpdate2, *HandlerEv/NEv) | the 14 declared handlers (Incentives/Impl/*.lean) and Incentives/Audit | incentives-swap, deletes this file already |
| `Reward/Audit/RewardBase.lean` | 98 | goes | promises stated about the old handler | Reward/Impl/{InitReward,StartEpoch,SubmitBid,SettleEpoch,ClaimQuote}Dsl.lean and their Audit files | Reward swap, after w-frame and w-init-reward |
| `Audit/ExitStepChain.lean` | 90 | goes | support that only old proofs use | nothing; the new proofs do not use it | with its last old user: ExitStepQueueChains |
| `Governance/Proofs/OldRealmFacts.lean` | 89 | goes | carries a new promise over to the old model (runGov/govOk, old crank step) | Governance/Impl/{OpenRealm,Lock,Propose,Vote,Decide,Close}.lean and Governance/Audit | w143-gov-vote |
| `Insurance/Impl/Layout.lean` | 89 | mixed | 28 final-form files use its constants; the offsets go | Insurance/Impl/{InitPool,Deposit,Withdraw,Close,Request,Cancel,Forfeit}Dsl.lean and their Audit files | w272-pool: Op 3 is done, the handlers of Ops 0 and 2 are written, not proved |
| `Oracles/Proofs/AdapterStepOld.lean` | 86 | goes | carries a new promise over to the old model (runGov/govOk, old crank step) | Oracle/Impl/Adapter{Init,Crank,Record}Dsl.lean, Oracle/Records.lean, Oracle/Impl/Scale.lean | port-oracles-ewma |
| `Verify/InsMinShares.lean` | 86 | goes | proofs that speak of the old handlers of Insurance | the new proofs | the last of Insurance |
| `Verify/PromiseDelayedExitFwdKit.lean` | 83 | goes | support that only old proofs use | nothing; the new proofs do not use it | with its last old user: InsuranceContract, InsuranceWithdraw, PromiseInsBufDelayedExitFwd |
| `Core/Proofs/Money.lean` | 82 | changes | final form or thin module, but the records or the entry change | itself | core-landing |
| `Insurance/Impl/Queries.lean` | 81 | goes | old handler form: hand-written SolanaM around Query stages (VerifiedPostStage, CpiUpdate2, *HandlerEv/NEv) | Insurance/Impl/{InitPool,Deposit,Withdraw,Close,Request,Cancel,Forfeit}Dsl.lean and their Audit files | w272-pool: Op 3 is done, the handlers of Ops 0 and 2 are written, not proved |
| `Core/Audit/InitPortfolio.lean` | 80 | changes | final form or thin module, but the records or the entry change | itself | core-landing |
| `TypedAccounts.lean` | 78 | goes | old handler form: hand-written SolanaM around Query stages (VerifiedPostStage, CpiUpdate2, *HandlerEv/NEv) | Core/Impl/{Portfolio*,Settle,Takeover,Claim,ClearPositionDsl,Resolve,...}.lean and Core/Audit/{Portfolio,Positions,ClearPosition,Resolve,...} | core-landing |
| `Verify/InsPoolRuns.lean` | 78 | goes | proofs that speak of the old handlers of Insurance | the new proofs | the last of Insurance |
| `Governance/Proofs/Governance.lean` | 73 | changes | final form or thin module, but the records or the entry change | itself | w143-gov-vote |
| `Verify/InsPoolNav.lean` | 67 | goes | proofs that speak of the old handlers of Insurance | the new proofs | the last of Insurance |
| `Core/Dispatch.lean` | 66 | mixed | the if-chain goes, a table takes its place | Core/Impl/{Portfolio*,Settle,Takeover,Claim,ClearPositionDsl,Resolve,...}.lean and Core/Audit/{Portfolio,Positions,ClearPosition,Resolve,...} | core-landing |
| `Core/Check.lean` | 62 | changes | tests or promises on the old wire format and layouts; to be rewritten, not deleted | the same file on the new program | core-landing |
| `Core/Proofs/LedgerStep0Kernel.lean` | 62 | goes | proofs that speak only of the old handler | Core/Impl/{Portfolio*,Settle,Takeover,Claim,ClearPositionDsl,Resolve,...}.lean and Core/Audit/{Portfolio,Positions,ClearPosition,Resolve,...} | core-landing |
| `Core/Audit/PotsExact.lean` | 56 | changes | final form or thin module, but the records or the entry change | itself | core-landing |
| `EwmaOracle.lean` | 56 | changes | final form or thin module, but the records or the entry change | itself | EwmaOracle Op 0: NO LANDING YET |
| `Reward/Proofs/Reward.lean` | 55 | goes | proofs that speak only of the old handler | Reward/Impl/{InitReward,StartEpoch,SubmitBid,SettleEpoch,ClaimQuote}Dsl.lean and their Audit files | Reward swap, after w-frame and w-init-reward |
| `Verify/Ripsolve/Statement.lean` | 54 | decide | tactic; besides itself 17 files use it, 4 of them *DslEq files that go | lean-svm, if it stays | decide |
| `Verify/PromiseCoreMatcherFootprints.lean` | 52 | goes | support that only old proofs use | nothing; the new proofs do not use it | with its last old user: PromiseCoreWaveHandlersTradeMatcher |
| `Oracles/Proofs/ChainlinkBounds.lean` | 46 | goes | proofs that speak only of the old handler | Oracle/Impl/Adapter{Init,Crank,Record}Dsl.lean, Oracle/Records.lean, Oracle/Impl/Scale.lean | port-oracles-ewma |
| `Verify/VaultAmmExitTrigger.lean` | 44 | goes | proofs that speak of the old handlers of Vault | the new proofs | the last of Vault |
| `Insurance/Proofs/InsuranceCpiComplete.lean` | 43 | goes | proofs that speak only of the old handler | Insurance/Impl/{InitPool,Deposit,Withdraw,Close,Request,Cancel,Forfeit}Dsl.lean and their Audit files | w272-pool: Op 3 is done, the handlers of Ops 0 and 2 are written, not proved |
| `Verify/VaultRedemptions.lean` | 43 | goes | proofs that speak of the old handlers of Vault | the new proofs | the last of Vault |
| `Core/Audit/Money.lean` | 42 | changes | final form or thin module, but the records or the entry change | itself | core-landing |
| `Verify/ClaimHaircut.lean` | 41 | goes | proofs that speak of the old handlers of Core | the new proofs | the last of Core |
| `Matchers/Proofs/MatchersAll.lean` | 39 | changes | shared by the three matchers, names their old offsets | itself, on the records | the last of PropAmm, OracleAmm, Limit |
| `Matchers/Proofs/LimitMatcherDslEqCancel.lean` | 33 | goes | proves the handler equal to its text before the DSL | Percolator/LimitBook* and Matchers/Audit/LimitBook.lean | limit-277, deletes this file already |
| `Vault/Audit/VaultAll.lean` | 29 | goes | promises stated about the old handler | Vault/Impl/Vault{Init,Deposit,Withdraw,Queue,Pause,SetMatcher}.lean, Vault/Audit/{Queue,Requests,Pause,Reopen,Payout,SetVaultMatcher} | Vault swap, in one push with Core (vault-v3-pause, w185-vaultinit) |
| `Governance/Proofs/GovernanceKernelWitnesses.lean` | 27 | changes | final form or thin module, but the records or the entry change | itself | w143-gov-vote |
| `Reward/Proofs/RewardCross.lean` | 27 | goes | proofs that speak only of the old handler | Reward/Impl/{InitReward,StartEpoch,SubmitBid,SettleEpoch,ClaimQuote}Dsl.lean and their Audit files | Reward swap, after w-frame and w-init-reward |
| `Core/Proofs/TradeAndLiq.lean` | 26 | goes | proofs that speak only of the old handler | Core/Impl/{Portfolio*,Settle,Takeover,Claim,ClearPositionDsl,Resolve,...}.lean and Core/Audit/{Portfolio,Positions,ClearPosition,Resolve,...} | core-landing |
| `Incentives/Proofs/Incentives.lean` | 26 | goes | proofs that speak only of the old handler | the 14 declared handlers (Incentives/Impl/*.lean) and Incentives/Audit | incentives-swap, deletes this file already |
| `Insurance/Proofs/InsuranceOp2NVFix.lean` | 25 | goes | proofs that speak only of the old handler | Insurance/Impl/{InitPool,Deposit,Withdraw,Close,Request,Cancel,Forfeit}Dsl.lean and their Audit files | w272-pool: Op 3 is done, the handlers of Ops 0 and 2 are written, not proved. New witness: `Withdraw.Works` (w272), not there yet. Goes only with the closure of `PromiseInsBuf*` |
| `Incentives/Proofs/IncentivesClaimNV.lean` | 24 | goes | proofs that speak only of the old handler | the 14 declared handlers (Incentives/Impl/*.lean) and Incentives/Audit | incentives-swap, deletes this file already |
| `Insurance/Proofs/InsuranceOp0NV.lean` | 22 | goes | proofs that speak only of the old handler | Insurance/Impl/{InitPool,Deposit,Withdraw,Close,Request,Cancel,Forfeit}Dsl.lean and their Audit files | w272-pool: Op 3 is done, the handlers of Ops 0 and 2 are written, not proved. New witness: `InitInsurance.Works`, `InitBuffer.Works`, text only (w185-insall, `wip-w185/InsuranceInitPool.lean`). Goes only with the closure of `PromiseInsBuf*` |
| `Verify/ResolveWinnerHaircut.lean` | 22 | goes | proofs that speak of the old handlers of Core | the new proofs | the last of Core |
| `Matchers/Audit/MatchersAll.lean` | 21 | changes | shared by the three matchers, names their old offsets | itself, on the records | the last of PropAmm, OracleAmm, Limit |
| `Verify/InsFirstDeposit.lean` | 20 | goes | proofs that speak of the old handlers of Insurance | the new proofs | the last of Insurance |
| `Oracles/Audit/OraclesAll.lean` | 18 | mixed | the list of all oracle promises: stays, with new entries | Oracle/Impl/Adapter{Init,Crank,Record}Dsl.lean, Oracle/Records.lean, Oracle/Impl/Scale.lean | port-oracles-ewma |
| `Verify/RewardResolvedDrain.lean` | 18 | goes | proofs that speak of the old handlers of Reward | the new proofs | the last of Reward |
| `Matchers/Proofs/LimitMatcherDslRefine.lean` | 12 | goes | proofs that speak only of the old handler | Percolator/LimitBook* and Matchers/Audit/LimitBook.lean | limit-277, deletes this file already |
| `Core/Proofs/Ledger.lean` | 11 | goes | proofs that speak only of the old handler | Core/Impl/{Portfolio*,Settle,Takeover,Claim,ClearPositionDsl,Resolve,...}.lean and Core/Audit/{Portfolio,Positions,ClearPosition,Resolve,...} | core-landing |
| `Verify/AdlDustBoundary.lean` | 11 | decide | a Nat model of Percolator, written by hand; no theorem ties it to the program (gaps G2, G4, G10) | promises over histories of real transactions | decide; INVARIANTS.md rows - |
| `Vault/Proofs/VaultCpi.lean` | 10 | goes | proofs that speak only of the old handler | Vault/Impl/Vault{Init,Deposit,Withdraw,Queue,Pause,SetMatcher}.lean, Vault/Audit/{Queue,Requests,Pause,Reopen,Payout,SetVaultMatcher} | Vault swap, in one push with Core (vault-v3-pause, w185-vaultinit) |

## Files that stay as they are

- `Percolator`: AuditChecker (612), EvilMatcher (94), GovernanceModule (275)
- `Percolator.lean`: Percolator (267)
- `Percolator/AuditCheckerNeg/Audit`: Bad (35)
- `Percolator/AuditCheckerNeg/Proofs`: Secret (14)
- `Percolator/Core`: Records (97)
- `Percolator/Core/Proofs`: Records (119)
- `Percolator/Governance/Abi`: Governance (370)
- `Percolator/Governance/Audit`: Close (70), Decide (88), Governance (141), Lock (107), OpenRealm (66), Propose (60)
- `Percolator/Governance/Impl`: Close (76), Decide (106), Handlers (113), Layout (113), Lock (144), OpenRealm (85), Propose (78)
- `Percolator/Governance/Proofs`: Close (250), Decide (327), Lock (334), LockPromises (198), LockWorks (337), OpenRealm (232), Propose (261)
- `Percolator/Incentives`: Records (109)
- `Percolator/Incentives/Audit`: AddFirst (63), AddTarget (73), ApplyRate (84), ApplyWeight (95), Calls (45), Claim (79), CloseApplied (35), CloseCheckpoint (40), History (161), HistoryShares (28), Init (54), Kinds (27), OpenCheckpoint (44), OpenPool (57), Submit (84), Veto (110), Vocabulary (99)
- `Percolator/Incentives/Impl`: AddFirst (92), AddTarget (103), ApplyRate (92), ApplyWeight (108), Claim (97), Close (81), Dispatch (39), Errors (27), Init (77), OpenCheckpoint (80), OpenPool (91), Submit (105), Veto (157)
- `Percolator/Incentives/Proofs`: AddFirst (206), AddFirstWorks (203), AddTarget (263), AddTargetWorks (206), Addresses (120), AddressesOps (360), Applied (453), ApplyRate (250), ApplyRateWorks (237), ApplyWeight (354), ApplyWeightWorks (305), Calls (174), Checkpoints (483), Claim (153), ClaimAllowed (279), ClaimRun (216), Claims (168), CloseApplied (163), CloseAppliedWorks (157), CloseCheckpoint (300), CloseCheckpointWorks (191), CoreRely (390), Epoch (238), EpochInv (230), EpochOps (678), EpochStep (721), History (143), HistoryShares (189), HistoryStep (91), Init (276), Kinds (37), Names (113), OpenCheckpoint (156), OpenCheckpointWorks (131), OpenPool (122), OpenPoolRun (135), OpenPoolWorks (138), Payer (81), Pools (294), Ran (79), Records (21), Schedule (390), Shared (139), Short (631), Submit (431), SubmitWorks (216), Twice (370), Unknown (48), VetoAdd (395), VetoAddEffect (141), VetoAddWorks (279), VetoRate (198), VetoRateWorks (254), VetoWeight (310), VetoWeightEffect (186), VetoWeightWorks (233)
- `Percolator/Insurance/Audit`: InsuranceCancel (68), InsuranceDeposit (175), InsuranceForfeit (110), InsuranceRequest (92), InsuranceStart (43)
- `Percolator/Insurance/Impl`: CancelDsl (41), DepositDsl (143), ForfeitDsl (75), Records (44), RequestDsl (87)
- `Percolator/Insurance/Proofs`: CancelPromises (196), CancelRun (69), CancelWitness (51), DepositBooks (348), DepositFrame (518), DepositLinked (98), DepositMeaning (106), DepositOthers (340), DepositPayment (273), DepositPromises (161), DepositRun (149), DepositStages (179), DepositWitness (238), DepositWorks (148), EarningStarts (262), ExitFrames (305), ForfeitPromises (408), ForfeitRun (191), ForfeitWitness (93), RecordRun (298), Records (48), RequestPromises (292), RequestRun (173), RequestWitness (81)
- `Percolator/Matchers/Audit`: OracleAmmAdd (58), OracleAmmParams (36), PropAmmInit (67)
- `Percolator/Matchers/Impl`: MatcherInit (94), OracleAmmAddPlan (134), OracleAmmCreate (140), OracleAmmStored (31)
- `Percolator/Matchers/Proofs`: OracleAmmAdd (94), OracleAmmParams (47), PropAmmInit (164), PropAmmInitViews (227)
- `Percolator/Oracle/Impl`: AdapterCrankDsl (144), AdapterCrankPlan (118), AdapterRead (124), AdapterRecordDsl (139), AdapterRecordPlan (73), EwmaInitPlan (71), Feed (119)
- `Percolator/Oracles/Audit`: AdapterCrank (148), AdapterCrankProgram (88), AdapterRead (115), AdapterRecord (84), AdapterRecordProgram (85), EwmaCrank (127), EwmaCrankProgram (162), EwmaInit (47), EwmaLatch (39), EwmaSettle (172)
- `Percolator/Oracles/Proofs`: AdapterCrank (602), AdapterCrankProgram (140), AdapterRead (399), AdapterReadU128 (348), AdapterRecord (67), AdapterRecordImpl (36), AdapterRecordProgram (305), EwmaCrankPlan (426), EwmaCrankProgram (391), EwmaInit (95), EwmaLatch (190), EwmaPost (427), EwmaSettle (390), EwmaSettleWorks (220)
- `Percolator/Reward/Audit`: ClaimQuote (126), Records (53), SettleEpoch (145), SubmitBid (163)
- `Percolator/Reward/Impl`: ClaimQuoteDsl (103), Module (29), SettleEpochDsl (122), SubmitBidDsl (124)
- `Percolator/Reward/Proofs`: ClaimQuoteChecks (68), ClaimQuotePromises (300), ClaimQuoteRun (201), ClaimQuoteWitness (80), ScalarFacts (38), SettleEpochChecks (191), SettleEpochPromises (364), SettleEpochRun (195), SettleEpochWitness (95), SubmitBidChecks (95), SubmitBidPromises (389), SubmitBidRun (193), SubmitBidWitness (127), SubmitBidWorks (292), SubmitBidWrites (115)
- `Percolator/Vault`: Records (62)
- `Percolator/Vault/Audit`: Pause (157), Payout (90), Queue (215), Reopen (146), Requests (164), SetVaultMatcher (102)
- `Percolator/Vault/Impl`: VaultDispatch (23), VaultPause (198), VaultPayout (50), VaultQueue (176), VaultSetMatcher (126), VaultSpecs (28)
- `Percolator/Vault/Proofs`: BookedFacts (115), PausePromises (384), PayoutPromises (335), QueueFresh (195), QueuePromises (438), QueueWords (119), QueueWorks (551), Records (61), ReopenPromises (366), ReopenWorks (338), RequestsPromises (455), RequestsRead (141), RequestsWorks (185), SetMatcherPromises (391), SetVaultMatcher (69), VaultDispatchRun (29), VaultPauseRun (171), VaultQueueRecord (278), VaultQueueRun (112)
- `Percolator/Verify`: HygieneCheck (1), PromiseMasterIndex (103), TypedCertifiedElfNonVacuity (234), TypedCertifiedIndex (180), TypedHygieneCheck (251)
- `scripts`: DispatchStatements (54)
