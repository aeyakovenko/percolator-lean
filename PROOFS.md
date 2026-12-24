# `percolator-lean` Verification & TCB Reference

This is the canonical map of the proof stack in this checkout: what each file proves, about which object
(compiled Lean handler, abstract model, or certified ELF), under which hypotheses, and what is **not** proved.
The user-facing summary is [`README.md`](README.md), the threat model is [`INVARIANTS.md`](INVARIANTS.md), the
Core audit guide is [`AUDIT.md`](AUDIT.md) and the wire reference is
[`ARCHITECTURE.md`](ARCHITECTURE.md).

**Research software. No independent production audit is claimed.**

## 1. How to read a theorem name here

Every statement in this repository is one of five kinds. The kind decides how much a reader may conclude.

| Kind | Object it talks about | What it lets you conclude |
|---|---|---|
| **Compiled (backward)** | A Lean handler or kernel run on `SvmState`: `handler input s = .ok () t → …` | A transaction that **succeeded** passed the listed guards and made the listed writes. It does not say a transaction succeeds. |
| **Compiled (forward)** | Same object, `premises → handler … = .ok …` | The run succeeds from the stated premises. Only a few of these remain (§4.6). |
| **Model** | A small `Nat`/`Int` state machine written for auditing (`CoreWorld`, `Percolator6World`, `Lp`, `Trader`, …) | A property of the model. It transfers to compiled code only through a refinement that is proved or assumed separately. |
| **Conditional bridge** | A theorem with a named hypothesis (`RefinesStep`, `CoreRely`, `CheckedArtifact`, …) | The conclusion, **if** somebody supplies the hypothesis. Section 8 lists which hypotheses nobody supplies yet. |
| **Witness** | A closed concrete instance | The statement family is inhabited. It is one case, not a general result. |

"Compiled" means the Lean program executed in the pinned `lean-svm` runtime model. It is not a claim about
deployed bytes. Section 5 covers the ELF boundary.

## 2. Axioms and toolchain

| | Value | Where |
|---|---|---|
| Allowed axioms | `propext`, `Classical.choice`, `Quot.sound` | the audit in `TypedHygieneCheck` |
| Lean toolchain | `leanprover/lean4:v4.36.0` | [`lean-toolchain`](lean-toolchain) |

The pinned compiler and runtime model is **`lean-svm` revision `3b6a6e2f50d8d032d5454d576581fc10a0bb4371`**
([`lakefile.toml`](lakefile.toml), [`lake-manifest.json`](lake-manifest.json)).

**The smaller stack also proves less.** The legacy stack contained constructive byte-level traces
and forward-existence witnesses on compiled code. Most of them are gone and are not re-proved in the new stack.
Section 8 lists the remaining gaps. The current stack shares one custody invariant across token
programs and derives the Core market field proofs from the 21 handler proofs. Core dispatch uses one
list of live operations. Lean checks that folding over it gives the actual dispatcher after parsing.
The vault queue uses the same account footprint for request and cancellation. Both results include
the committed receipt, a compiled program step and the corresponding change in pending shares.

For the proof boundary, follow the statement of each theorem. How much there is to read per program is in [OPS.md](OPS.md).

## 3. The four-layer architecture

`Percolator/Verify/` has four layers, the hygiene driver
[`TypedHygieneCheck`](Percolator/Verify/TypedHygieneCheck.lean) (it imports the proof index and the SDK audit) and
its one-line alias [`HygieneCheck`](Percolator/Verify/HygieneCheck.lean).

| Layer | Contents | Kind |
|---|---|---|
| **0. Compiled handler & kernel specs** | Specs of the Lean handlers and kernels of Core and the ten companions, plus the generic frameworks | Compiled (backward), a few forward, generic lemmas |
| **1. Certified ELF bridges** | One leaf per `--certify` ELF target, the index and non-vacuity witnesses | Conditional bridge |
| **2. Core user promises** | `CoreWorld` model promises, compiled Core summaries, compiled backward safety (`#200`), two write-frame files (`#139`, `#178` / `#182`), forward existence of Core Ops 7, 10, 13, 14, 16, 17, 19 and of the mode-1 reduce-only `Trade` (`#199`), the eight files that prove `WaveHandlers` (`#200` G1) and the 21-opcode field frames (`#139`, `#178` / `#182`) | Model, conditional bridge, compiled (backward and forward), witness |
| **3. Companion & 6-program promises** | LP exit games, companion promise bundles, `Percolator6World`, the compiled `#200` / `#176` / `#206` / `#220` Stage 1 files (backward safety, footprints, the eight-program rely-guarantee assembly, certified Core traces) | Model, compiled (backward and forward), conditional bridge, witness |

The ten cursor-based companions declare their opcode tables locally. The SDK's
[`checked_dispatch`](https://github.com/aeyakovenko/lean-svm/blob/3b6a6e2f50d8d032d5454d576581fc10a0bb4371/LeanSVM/Verify/CheckedDispatch.lean#L403) checks the dispatch equation and specializes the
replay theorem to each pinned size and digest. Eight tables use an upper bound for rejection.
The two oracle adapters retain their explicit checks for unsupported opcodes.

The [build](scripts/build-and-test.sh) runs the [dispatch audit](scripts/DispatchStatements.lean).
To run it separately after building Percolator, use `lake env lean scripts/DispatchStatements.lean`.
It prints both the declared and expanded types for the 28 generated statements below, nine
Core certificate theorems and five Core routing theorems. The expansion shows each opcode
table, ELF size and SHA-256 digest. The audit also prints Core's dispatcher with numeric
opcodes and checks the declaration counts.

| Theorem type | Count | What the theorem proves |
| --- | ---: | --- |
| `Dispatches` | 10 | Given the opcode in the input, the dispatcher runs exactly the handler selected by the local table or its fallback. |
| `CursorReplayChainCommit` | 10 | Given a full cursor replay certificate, matching size and digest, source correspondence and runtime obligations, the checked execution agrees with the source commit. The theorem does not construct the certificate. |
| `RejectsFrom` | 8 | Given a checked artifact and runtime obligations, an opcode at or above the threshold returns the specified nonzero error and leaves the state unchanged. |

The pinned SDK no longer ships the comparison between the legacy whole-private host guarantee
and the dirty-set guarantee. Do not treat either one as implying the other here. The artifact
pins alone do not establish whole-private output separation for any program.

The module graph is acyclic. One cross-layer dependency merits attention: Layer 1 [`TypedCertifiedCore`](Percolator/Verify/TypedCertifiedCore.lean) imports Layer 2
[`PromiseCoreWaveHandlersLiq`](Percolator/Verify/PromiseCoreWaveHandlersLiq.lean) so its certified Core step theorems
supply `core_wave_handlers` directly with no `WaveHandlers` premise (`#219` Cut 2). The single entry point
for an auditor is [`PromiseMasterIndex`](Percolator/Verify/PromiseMasterIndex.lean), which imports every promise file and proves
[`master_promise_layers_inhabited`](Percolator/Verify/PromiseMasterIndex.lean#L59) (three of the model layers are
inhabited at once).

### 3.1 Layer 0 file list

| Group | Subject |
|---|---|
| `AbstractKernelSpecs*` | Core kernels: settle, firewall, realize, sync, margin math, leg loops |
| [`AbstractSimpleSpecs`](Percolator/Verify/AbstractSimpleSpecs.lean) | Core Ops 0, 2, 4, 5, 14, 16, 19, 22 |
| `AbstractVaultSpecs*` | Core Ops 6, 7, 8, 9, 21, 24, 25 |
| [`AbstractTradeAndLiqSpecs`](Percolator/Verify/AbstractTradeAndLiqSpecs.lean) | Core Ops 10, 11, 12, 13, 17, 23, and the netted-trade (mode 4) kit |
| `AbstractToken2022VaultCpi*` | Token-2022 `TransferChecked` commit and frames |
| [`AbstractCompanionSuite`](Percolator/Verify/AbstractCompanionSuite.lean) | LimitMatcher checks |
| `AbstractGovernanceSpecs*` | GovernanceModule |
| [`AbstractIncentivesSpecs`](Percolator/Verify/AbstractIncentivesSpecs.lean) | IncentivesModule |
| [`TypedChainComposition`](Percolator/Verify/TypedChainComposition.lean) | `TypedWorld`, `WaveHandlers`, chain theorems over `WaveHandlers` |
| [`TypedRewardModuleSpecs`](Percolator/Verify/TypedRewardModuleSpecs.lean) | RewardModule |
| [`TypedToken2022Guard`](Percolator/Verify/TypedToken2022Guard.lean) | Token-2022 CPI guards |
| [`TypedEwmaAndOcoSpecs`](Percolator/Verify/TypedEwmaAndOcoSpecs.lean) | EwmaOracle, LimitMatcher OCO |
| [`TypedCompanionFixes`](Percolator/Verify/TypedCompanionFixes.lean) | Companion regression fixes |
| [`TypedMatcherSpecs`](Percolator/Verify/PromisePropAmm.lean) | Matcher |
| [`AbstractCensorshipBounds`](Percolator/Verify/AbstractCensorshipBounds.lean) | Oracle-censorship window arithmetic |
| [`AbstractWorld`](Percolator/Verify/AbstractWorld.lean) | `AbstractWorld`, `AbsRel`, `RefinesStep`, `Stutter`, `sim_lifts_inv_stutter` |
| [`AbstractExitGame`](Percolator/Verify/AbstractExitGame.lean) | Generic `Game` / `Contract` / `ValueContract` |
| [`TypedAdlSafety`](Percolator/Verify/TypedAdlSafety.lean) | ADL arithmetic model |
| [`TypedOracleAdapterSpecs`](Percolator/Verify/TypedOracleAdapterSpecs.lean) | OracleAdapter and Core Op 4 clamp |
| [`AbstractRelyGuarantee`](Percolator/Verify/AbstractRelyGuarantee.lean) | Generic `RGModule` composition |
| [`TypedToken2022InitFixture`](Percolator/Verify/TypedToken2022InitFixture.lean) | Support: concrete KYC-mint `InitDex` fixture |

The last row supports initialization.
The multi-file groups are `AbstractKernelSpecsCtx` + `AbstractKernelSpecs` + `AbstractKernelSpecsMode0` +
`AbstractKernelSpecsMode0Settle`, `AbstractVaultSpecsFinalize` +
`AbstractVaultSpecsCollateral`, `AbstractToken2022VaultCpiTypes` + `AbstractToken2022VaultCpi`,
and `AbstractGovernanceSpecsCore` + `AbstractGovernanceSpecs`.

### 3.2 Layers 1 to 3 file list

| Layer | File |
|---|---|
| 1 | [`TypedCertifiedElfNonVacuity`](Percolator/Verify/TypedCertifiedElfNonVacuity.lean) |
| 1 | [`TypedCertifiedIndex`](Percolator/Verify/TypedCertifiedIndex.lean) |
| 1 | [`TypedCertifiedCore`](Percolator/Verify/TypedCertifiedCore.lean) |
| 1 | [`TypedCertifiedInsuranceModule`](Percolator/Verify/TypedCertifiedInsuranceModule.lean) |
| 1 | [`TypedCertifiedRewardModule`](Percolator/Verify/TypedCertifiedRewardModule.lean) |
| 1 | [`TypedCertifiedGovernanceModule`](Percolator/Verify/TypedCertifiedGovernanceModule.lean) |
| 1 | [`TypedCertifiedIncentivesModule`](Percolator/Verify/TypedCertifiedIncentivesModule.lean) |
| 1 | [`TypedCertifiedOracleAdapter`](Percolator/Verify/TypedCertifiedOracleAdapter.lean) |
| 1 | [`TypedCertifiedEwmaOracle`](Percolator/Verify/TypedCertifiedEwmaOracle.lean) |
| 1 | [`TypedCertifiedMatcher`](Percolator/Verify/TypedCertifiedMatcher.lean) |
| 1 | [`TypedCertifiedLimitMatcher`](Percolator/Verify/TypedCertifiedLimitMatcher.lean) |
| 1 | [`TypedCertifiedEvilMatcher`](Percolator/Verify/TypedCertifiedEvilMatcher.lean) |
| 2 | [`PromiseCoreWorld`](Percolator/Verify/PromiseCoreWorld.lean) |
| 2 | [`PromiseCoreConservation`](Percolator/Verify/PromiseCoreConservation.lean) |
| 2 | [`PromiseCoreCustodyNi`](Percolator/Verify/PromiseCoreCustodyNi.lean) |
| 2 | [`PromiseCoreFlatExit`](Percolator/Verify/PromiseCoreFlatExit.lean) |
| 2 | [`PromiseCoreOutageWindDown`](Percolator/Verify/PromiseCoreOutageWindDown.lean) |
| 2 | [`PromiseCoreLiqAndAdl`](Percolator/Verify/PromiseCoreLiqAndAdl.lean) |
| 2 | [`PromiseCoreMultiDex`](Percolator/Verify/PromiseCoreMultiDex.lean) |
| 2 | [`PromiseCoreCompiledBridge`](Percolator/Verify/PromiseCoreCompiledBridge.lean) |
| 2 | [`PromiseCoreBackwardSafety`](Percolator/Verify/PromiseCoreBackwardSafety.lean) |
| 2 | [`PromiseWindDown`](Percolator/Verify/PromiseWindDown.lean) |
| 2 | [`RefineWindDown`](Percolator/Verify/RefineWindDown.lean) |
| 2 | [`PromiseCoreWindDownFwd`](Percolator/Verify/PromiseCoreWindDownFwd.lean) |
| 2 | [`PromiseCoreCranksFwd`](Percolator/Verify/PromiseCoreCranksFwd.lean) |
| 2 | [`PromiseCoreDebitFwd`](Percolator/Verify/PromiseCoreDebitFwd.lean) |
| 2 | [`PromiseCoreFlatWithdrawFwd`](Percolator/Verify/PromiseCoreFlatWithdrawFwd.lean) |
| 2 | [`PromiseCoreKernelFootprints`](Percolator/Verify/PromiseCoreKernelFootprints.lean) |
| 2 | [`PromiseCoreMatcherFootprints`](Percolator/Verify/PromiseCoreMatcherFootprints.lean) |
| 2 | [`PromiseCoreKernelFwd`](Percolator/Verify/PromiseCoreKernelFwd.lean) |
| 2 | [`PromiseCoreTradeFwd`](Percolator/Verify/PromiseCoreTradeFwd.lean) |
| 2 | [`PromiseCoreWaveHandlers`](Percolator/Verify/PromiseCoreWaveHandlers.lean) |
| 2 | [`PromiseCoreWaveHandlersVault`](Percolator/Verify/PromiseCoreWaveHandlersVault.lean) |
| 2 | [`PromiseCoreWaveHandlersSimple`](Percolator/Verify/PromiseCoreWaveHandlersSimple.lean) |
| 2 | [`PromiseCoreWaveHandlersTrade`](Percolator/Verify/PromiseCoreWaveHandlersTrade.lean) |
| 2 | [`PromiseCoreWaveHandlersTradeCore`](Percolator/Verify/PromiseCoreWaveHandlersTradeCore.lean) |
| 2 | [`PromiseCoreWaveHandlersTradeMatcher`](Percolator/Verify/PromiseCoreWaveHandlersTradeMatcher.lean) |
| 2 | [`PromiseCoreWaveHandlersLiqFee`](Percolator/Verify/PromiseCoreWaveHandlersLiqFee.lean) |
| 2 | [`PromiseCoreWaveHandlersLiq`](Percolator/Verify/PromiseCoreWaveHandlersLiq.lean) |
| 3 | [`PromiseLpExitGame`](Percolator/Verify/PromiseLpExitGame.lean) |
| 3 | [`PromiseGovIncRewardFwd`](Percolator/Verify/PromiseGovIncRewardFwd.lean) |
| 3 | [`PromiseGovernanceAndIncentives`](Percolator/Verify/PromiseGovernanceAndIncentives.lean) |
| 3 | [`PromiseRewardAndOracles`](Percolator/Verify/PromiseRewardAndOracles.lean) |
| 3 | [`PromiseCrossProgram6`](Percolator/Verify/PromiseCrossProgram6.lean) |
| 3 | [`PromiseCompBackwardSafety`](Percolator/Verify/PromiseCompBackwardSafety.lean) |
| 3 | [`PromiseCertifiedForward`](Percolator/Verify/PromiseCertifiedForward.lean) |
| 3 | [`PromiseToken2022Trace`](Percolator/Verify/PromiseToken2022Trace.lean) |
| 3 | [`PromiseLinkedCoreCpi`](Percolator/Verify/PromiseLinkedCoreCpi.lean) |
| 3 | [`PromiseCompanionFootprints`](Percolator/Verify/PromiseCompanionFootprints.lean) |
| 3 | [`Promise6ProgRg`](Percolator/Verify/Promise6ProgRg.lean) |
| 3 | [`PromiseRewardClaimFwd`](Percolator/Verify/PromiseRewardClaimFwd.lean) |
| 3 | [`PromiseMasterIndex`](Percolator/Verify/PromiseMasterIndex.lean) |

## 4. Layer 0: compiled handler and kernel specs

Unless a row says otherwise, every theorem in this section is **compiled (backward)**: it starts from a
successful run of the named Lean handler and derives guards and effects. The exceptions are Op 10 and Op 11: their
specs start from a run of the old text `handleRefreshLeg` / `handleTrade` in
[`LegacyTrade`](Percolator/Core/Proofs/LegacyTrade.lean), which is not deployed.
[`handleRefreshLegDsl_iff_old`](Percolator/Verify/TypedRefreshDslBridge.lean#L1646) and
[`handleTradeDsl_iff_old`](Percolator/Verify/TypedTradeDslBridge.lean#L323) carry them to the deployed handlers, for
input at `ACC_MEM_LO` with the memory of a serialized transaction within `AgaveTxBounds` (Op 10 also needs at least
one instruction byte and the initial stack pointer).

### 4.1 Core: all 21 live opcodes

| Op | Handler | Backward spec |
|---:|---|---|
| 0 | `handleInitDex` | [`handleInitDex_spec`](Percolator/Verify/AbstractSimpleSpecs.lean#L2962) |
| 2 | `handleCreateMarket` | [`handleCreateMarket_spec`](Percolator/Verify/AbstractSimpleSpecs.lean#L3061) |
| 4 | `handleUpdateOracle` | [`handleUpdateOracle_spec`](Percolator/Verify/AbstractSimpleSpecs.lean#L2441), [`core_op4_oracle_auth_and_clamp`](Percolator/Verify/TypedOracleAdapterSpecs.lean#L222) |
| 5 | `handleInitPortfolio` | [`handleInitPortfolio_spec`](Percolator/Verify/AbstractSimpleSpecs.lean#L809) |
| 6 | `handleDepositCollateral` | [`handleDepositCollateral_spec`](Percolator/Verify/AbstractVaultSpecsCollateral.lean#L1524) |
| 7 | `handleWithdrawCollateral` | [`handleWithdrawCollateral_spec`](Percolator/Verify/AbstractVaultSpecsCollateral.lean#L1823) |
| 8 | `handleDepositInsurance` | [`handleDepositInsurance_gen_noWrap`](Percolator/Verify/AbstractVaultSpecsCollateral.lean#L1394) |
| 9 | `handleWithdrawInsurance` | [`handleWithdrawInsurance_gen`](Percolator/Verify/AbstractVaultSpecsCollateral.lean#L1398) |
| 10 | `handleRefreshLegDsl` | [`handleRefreshLeg_spec`](Percolator/Verify/AbstractTradeAndLiqSpecs.lean#L906), [`handleRefreshLegDsl_iff_old`](Percolator/Verify/TypedRefreshDslBridge.lean#L1646) |
| 11 | `handleTradeDsl` | [`handleTrade_spec`](Percolator/Verify/AbstractTradeAndLiqSpecs.lean#L371), [`handleTradeDsl_iff_old`](Percolator/Verify/TypedTradeDslBridge.lean#L323) |
| 12 | `handleLiquidate` | [`handleLiquidate_spec`](Percolator/Verify/AbstractTradeAndLiqSpecs.lean#L732) |
| 13 | `handleClearDeadLeg` | [`handleClearDeadLeg_spec`](Percolator/Verify/AbstractTradeAndLiqSpecs.lean#L960) |
| 14 | `handleStartWindDown` | [`handleStartWindDown_spec`](Percolator/Verify/AbstractSimpleSpecs.lean#L429) |
| 16 | `handleResolveMarket` | [`handleResolveMarket_spec`](Percolator/Verify/AbstractSimpleSpecs.lean#L2002) |
| 17 | `handleClaimResolved` | [`handleClaimResolved_spec`](Percolator/Verify/AbstractTradeAndLiqSpecs.lean#L843) |
| 19 | `handleCloseAccount` | [`handleCloseAccount_spec`](Percolator/Verify/AbstractSimpleSpecs.lean#L2732) |
| 21 | `handleClaimReward` | [`handleClaimReward_complete`](Percolator/Verify/AbstractVaultSpecsCollateral.lean#L1417) |
| 22 | `handleSetPortfolioMatcher` | [`handleSetPortfolioMatcher_spec`](Percolator/Verify/AbstractSimpleSpecs.lean#L1080) |
| 23 | `tradeWithMatcherEntry` | [`tradeWithMatcherEntry_auth_spec`](Percolator/Verify/AbstractTradeAndLiqSpecs.lean#L1243) (guards), [`settleOffersLoopDsl_spec`](Percolator/Verify/AbstractTradeAndLiqSpecs.lean#L1199) (settlement loop), [`tradeWithMatcherAuthSolvencyAndFrame_proved`](Percolator/Core/Proofs/TradeMatcher.lean#L1201) (whole handler) |
| 24 | `handleDepositBuffer` | [`handleDepositBuffer_gen`](Percolator/Verify/AbstractVaultSpecsCollateral.lean#L1405) |
| 25 | `handleWithdrawBuffer` | [`handleWithdrawBuffer_gen`](Percolator/Verify/AbstractVaultSpecsCollateral.lean#L1414) |

Dispatcher structure: [`dispatch_cases`](Percolator/Verify/TypedChainComposition.lean#L137) splits a successful
`Core.dispatch` into the 21 opcode/handler pairs,
[`dispatch_invalid_opcodes_err`](Percolator/Verify/TypedChainComposition.lean#L91) rejects the dead opcodes and
[`dispatch_empty_ix_err`](Percolator/Verify/TypedChainComposition.lean#L109) rejects empty instruction data.

**What these specs do not give.** They are per-handler statements about the bytes each handler reads and
writes. The per-opcode invariant-preservation interface `WaveHandlers` (§4.3) is assembled from them in Layer 2
(§6.7), not here, and they do not prove that a transaction succeeds.

### 4.2 Core kernels (`Percolator.Core.Kernels.Specs`, `532` audited theorems)

| Kernel | Spec |
|---|---|
| `settleAndRefreshLeg` | [`settleAndRefreshLeg_spec`](Percolator/Verify/AbstractKernelSpecs.lean#L1099), [`settleAndRefreshLeg_core`](Percolator/Verify/AbstractKernelSpecs.lean#L1035) |
| `settleFirewallLoss` | [`settleFirewallLoss_spec`](Percolator/Verify/AbstractKernelSpecs.lean#L831), [`firewall_outcome`](Percolator/Verify/AbstractKernelSpecs.lean#L794) |
| `realizeWinnerPnl`, `realizeFrontedPnl` | [`realizeWinnerPnl_spec`](Percolator/Verify/AbstractKernelSpecs.lean#L389), [`realizeFrontedPnl_spec`](Percolator/Verify/AbstractKernelSpecs.lean#L254) |
| `writeOffShortfall` | [`writeOffShortfall_spec`](Percolator/Verify/AbstractKernelSpecs.lean#L417) |
| `creditMarketFromLoser` | [`creditMarketFromLoser_spec`](Percolator/Verify/AbstractKernelSpecsCtx.lean#L318) |
| `syncLegMargins` | [`syncLegMargins_spec`](Percolator/Verify/AbstractKernelSpecs.lean#L528), [`syncLegMargins_sums`](Percolator/Verify/AbstractKernelSpecs.lean#L630) |
| Margin math | [`computeMarginReq_spec`](Percolator/Verify/AbstractKernelSpecsCtx.lean#L620), [`computeMarginWithAdlFloor_spec`](Percolator/Verify/AbstractKernelSpecsCtx.lean#L631), [`mulDiv64CeilSat_spec`](Percolator/Verify/AbstractKernelSpecsCtx.lean#L589) |
| ADL scale | [`deriveAdlU64_spec`](Percolator/Verify/AbstractKernelSpecsCtx.lean#L635), [`proportionalRawRedU64_spec`](Percolator/Verify/AbstractKernelSpecsCtx.lean#L666), [`postAdlRawAddU64_spec`](Percolator/Verify/AbstractKernelSpecsCtx.lean#L677) |
| Leg loops | [`findLegLoop_spec`](Percolator/Verify/AbstractKernelSpecsCtx.lean#L766), [`checkAllLegsFreshLoop_spec`](Percolator/Verify/AbstractKernelSpecsCtx.lean#L865), [`freeLegIfEmpty_spec`](Percolator/Verify/AbstractKernelSpecsCtx.lean#L829) |
| Effective quantity, close cap | [`effQtyCeil_spec`](Percolator/Verify/AbstractKernelSpecsCtx.lean#L722), [`legCloseCap_spec`](Percolator/Verify/AbstractKernelSpecsCtx.lean#L727), [`sideCapAndRedU64_spec`](Percolator/Verify/AbstractCensorshipBounds.lean#L235) |
| Freshness | [`verifyLegFreshAgainstMkt_spec`](Percolator/Verify/AbstractKernelSpecs.lean#L20) |

### 4.3 Core chain composition over `WaveHandlers`

[`TypedChainComposition`](Percolator/Verify/TypedChainComposition.lean) defines the trusted world record
[`TypedWorld`](Percolator/Verify/TypedChainComposition.lean#L259), the compiled trace relation and the interface
[`WaveHandlers`](Percolator/Verify/TypedChainComposition.lean#L385): one `HandlerPres w op` obligation for each of the
21 live opcodes, saying that a successful handler run preserves the global invariant `w.Inv`.

Given `H : WaveHandlers w`, these hold for every compiled trace from an invariant state:

- [`typedChainTrace_preserves_globalInv`](Percolator/Verify/TypedChainComposition.lean#L609): `w.Inv` and frozen
  authorities.
- [`typedChainTrace_vault_never_insolvent`](Percolator/Verify/TypedChainComposition.lean#L619):
  `liabilities = vaultBal ≤ splBal`.
- [`typedChainTrace_no_unauthorized_outflow`](Percolator/Verify/TypedChainComposition.lean#L624): the SPL vault balance
  falls only on opcodes `7, 9, 12, 21, 25`.
- [`typedChainTrace_bounty_not_claimable`](Percolator/Verify/TypedChainComposition.lean#L659): the closed inflow/outflow
  ledger.
- [`programAgaveTrace_preserves_globalInv`](Percolator/Verify/TypedChainComposition.lean#L613): the same for Agave
  traces, additionally under [`VaultScopedTrace`](Percolator/Verify/TypedChainComposition.lean#L563). That predicate
  asks for seed-domain coverage only on successful outflow dispatches, not on every step: tick and external steps
  carry no scope premise, and a program step's `TxVaultScope` binds only when the dispatch returns `.ok` on an outflow
  opcode (`TypedChainComposition.lean:340-348,536-547`). On a matcher step it also asks that the matcher's CPI
  handler satisfies `Token2022NoOwnerEscalation` (the `matcherTx` case of
  [`VaultScopedStep`](Percolator/Verify/TypedChainComposition.lean#L538)).

**`WaveHandlers w` is proved for every `TypedWorld`** by
[`core_wave_handlers`](Percolator/Verify/PromiseCoreWaveHandlersLiq.lean#L1420) (§6.7), with no hypothesis: all 21
`HandlerPres` obligations hold. This closes gap **G1** of earlier revisions. The theorems of this subsection still take
`H : WaveHandlers w` as an argument, because this file only defines the interface and is imported by the files that
prove it. Downstream trace theorems supply `core_wave_handlers w` directly and take no `WaveHandlers` premise:
[`core_compiled_trace_preserves_globalInv`](Percolator/Verify/PromiseCoreWaveHandlersLiq.lean#L1517),
[`core_compiled_trace_no_unauthorized_outflow`](Percolator/Verify/PromiseCoreWaveHandlersLiq.lean#L1536),
[`two_dex_solvency_compose`](Percolator/Verify/PromiseCoreMultiDex.lean#L169),
[`compiled_trace_abstract_solvency`](Percolator/Verify/PromiseCoreCompiledBridge.lean#L86),
[`compiled_trace_vault_no_delegate`](Percolator/Verify/PromiseCoreCompiledBridge.lean#L329),
[`compiled_trace_backs_five_buckets`](Percolator/Verify/PromiseCoreFlatExit.lean#L132),
[`certified_core_chain_step_preserves_globalInv`](Percolator/Verify/TypedCertifiedCore.lean#L71),
[`certified_core_full_cursor_replay_chain_step`](Percolator/Verify/TypedCertifiedCore.lean#L105), and on the
checked Core ELF [`certified_core_trace_preserves_globalInv`](Percolator/Verify/PromiseCertifiedForward.lean#L344)
and [`certified_core_trace_no_unauthorized_outflow`](Percolator/Verify/PromiseCertifiedForward.lean#L352) (§7.4).

Discharging `WaveHandlers` removes no other premise. A `HandlerPres` obligation is itself conditional on
`AgaveTxBounds`, `w.Inv c`, `CpiPolicyAgave`, `Token2022NoOwnerEscalation`, the signer policy `ExtendedSignerOk`
and `VaultSeedScope`, the trace relations carry those per step, and the fields of `TypedWorld` (off-curve vault
PDA, scoped seed uniqueness, signer policy) stay assumptions (§9).

`TypedChainComposition` also keeps conditional no-saturation arithmetic
([`typedChainTrace_noSatLoss_discharge`](Percolator/Verify/TypedChainComposition.lean#L829)) and a late-depositor
insurance floor ([`typedChainTrace_late_depositor_ins_floor`](Percolator/Verify/TypedChainComposition.lean#L734)), both
under their own explicit premises. Those premises include the per-handler hypotheses `HandlerInsDeposit` and
`HandlerKRate`, which are not discharged either.

### 4.4 Generic frameworks

| File | What it provides |
|---|---|
| [`AbstractWorld`](Percolator/Verify/AbstractWorld.lean) | Typed view `abstractOf` of an `AccountDb`, the relation [`AbsRel`](Percolator/Verify/AbstractWorld.lean#L50) (total: [`AbsRel.total`](Percolator/Verify/AbstractWorld.lean#L141), functional: [`AbsRel.unique`](Percolator/Verify/AbstractWorld.lean#L73)), [`RefinesStep`](Percolator/Verify/AbstractWorld.lean#L242), [`Stutter`](Percolator/Verify/AbstractWorld.lean#L284) / [`RefinesStutterStep`](Percolator/Verify/AbstractWorld.lean#L287) and the transport lemmas [`sim_lifts_inv`](Percolator/Verify/AbstractWorld.lean#L273), [`sim_lifts_inv_stutter`](Percolator/Verify/AbstractWorld.lean#L291) |
| [`AbstractRelyGuarantee`](Percolator/Verify/AbstractRelyGuarantee.lean) | [`RGModule`](Percolator/Verify/AbstractRelyGuarantee.lean#L34), two-module and n-module composition ([`rg_parallel_compose`](Percolator/Verify/AbstractRelyGuarantee.lean#L65), [`rg_n_compose`](Percolator/Verify/AbstractRelyGuarantee.lean#L115)) and the conditional compiled lifts [`rg_lifts_multi_compiled`](Percolator/Verify/AbstractRelyGuarantee.lean#L171), [`rg_lifts_multi_compiled_stutter`](Percolator/Verify/AbstractRelyGuarantee.lean#L182) |
| [`AbstractExitGame`](Percolator/Verify/AbstractExitGame.lean) | Alternating owner/environment [`Game`](Percolator/Verify/AbstractExitGame.lean#L53) with [`Contract`](Percolator/Verify/AbstractExitGame.lean#L69) (bounded exit: [`bound`](Percolator/Verify/AbstractExitGame.lean#L99)) and [`ValueContract`](Percolator/Verify/AbstractExitGame.lean#L186) (value floor: [`valued_play_floor`](Percolator/Verify/AbstractExitGame.lean#L192)) |
| [`AbstractCensorshipBounds`](Percolator/Verify/AbstractCensorshipBounds.lean) | Window survival arithmetic [`window_survival`](Percolator/Verify/AbstractCensorshipBounds.lean#L124), tied to the compiled oracle clamp by [`compiled_handleUpdateOracle_is_reach_step`](Percolator/Verify/AbstractCensorshipBounds.lean#L201) |
| [`TypedAdlSafety`](Percolator/Verify/TypedAdlSafety.lean) | ADL arithmetic: [`rawB_le_thousand_eff`](Percolator/Verify/TypedAdlSafety.lean#L68), [`reduced_adl_five_move_keeper_firewall_unconditional`](Percolator/Verify/TypedAdlSafety.lean#L160) (arithmetic over a model, not a chain theorem) |

### 4.5 Companion programs

| Program | Representative backward specs |
|---|---|
| InsuranceModule | [`Deposit.OnlyAndAlwaysIfAllowed`](Percolator/Insurance/Audit/InsuranceDeposit.lean#L97), [`Withdraw.OnlyAndAlwaysIfAllowed`](Percolator/Insurance/Audit/InsuranceWithdraw.lean#L128), [`Withdraw.ThePayoutArrives`](Percolator/Insurance/Audit/InsuranceWithdraw.lean#L194), [`Request.IsQueued`](Percolator/Insurance/Audit/InsuranceRequest.lean#L56), [`NobodyEarnsEarlier`](Percolator/Insurance/Audit/InsuranceEarning.lean#L44) (all pages: §7.5) |
| RewardModule | [`rewardModule_init_pins_authorities`](Percolator/Verify/TypedRewardModuleSpecs.lean#L156), [`rewardModule_startEpoch_requires_vault_owner`](Percolator/Verify/TypedRewardModuleSpecs.lean#L770), [`rewardModule_deposit_claim_conserved`](Percolator/Verify/TypedRewardModuleSpecs.lean#L50), [`rewardModule_token2022_rejects_unsafe_extensions`](Percolator/Verify/TypedCompanionFixes.lean#L147) |
| GovernanceModule | [`LockCoins.Effect`](Percolator/Governance/Audit/Lock.lean), [`Vote.OnlyIf`, `Vote.Effect`](Percolator/Governance/Audit/Vote.lean), [`UnlockCoins.Effect`](Percolator/Governance/Audit/Lock.lean), [`UnlockCoins.Works`](Percolator/Governance/Audit/Lock.lean), [`gov_no_mint_authority_or_treasury`](Percolator/Verify/AbstractGovernanceSpecs.lean#L89), [`OpenRealm.WhoCan`, `OpenRealm.Effect`](Percolator/Governance/Audit/OpenRealm.lean) |
| IncentivesModule | [`Claim.OnlyIf`, `Claim.Works`, `Claim.Effect`](Percolator/Incentives/Audit/Claim.lean), [`OpenPool.OnlyIf`, `OpenPool.Effect`](Percolator/Incentives/Audit/OpenPool.lean), [`PoolsKept`, `ClaimsWithinSchedule`, `NoApplyTwice`](Percolator/Incentives/Audit/History.lean), [`incentives_claimEpoch_strictly_bounded`](Percolator/Verify/AbstractIncentivesSpecs.lean#L39) |
| OracleAdapter | [`oracleAdapter_crank_respects_pin_and_auth`](Percolator/Verify/TypedOracleAdapterSpecs.lean#L359), [`oracleAdapter_init_pins_feed_and_market`](Percolator/Verify/TypedOracleAdapterSpecs.lean#L442) |
| EwmaOracle | [`ewmaOracle_crank_price_clamp_and_horizon`](Percolator/Verify/TypedEwmaAndOcoSpecs.lean#L52), [`ewmaOracle_terminal_monotonic`](Percolator/Verify/TypedEwmaAndOcoSpecs.lean#L66) |
| Matcher | [`matcher_init_pins_authorities`](Percolator/Verify/PromisePropAmm.lean#L244), [`matcher_match_return_header_and_bounds`](Percolator/Verify/PromisePropAmm.lean#L101) |
| LimitMatcher | [`limitMatcher_place_requires_owner_signer`](Percolator/Verify/AbstractCompanionSuite.lean#L37), [`limitMatcher_trigger_price_sound`](Percolator/Verify/AbstractCompanionSuite.lean#L51), [`limitMatcher_oco_cancel_clears_slot`](Percolator/Verify/TypedEwmaAndOcoSpecs.lean#L154) |
| Core matcher interface | [`matcherHeader_valid`](Percolator/Verify/AbstractTradeAndLiqSpecs.lean#L31), [`matcherLeg_valid`](Percolator/Verify/AbstractTradeAndLiqSpecs.lean#L37), [`invokeMatcher_bundle_frame`](Percolator/Verify/PromiseCoreWaveHandlersTradeMatcher.lean#L690), [`dispatch_tradeWithMatcher_auth_spec`](Percolator/Verify/AbstractTradeAndLiqSpecs.lean#L1449) |
| Token-2022 | [`handleInitDex_rejects_accounting_extensions`](Percolator/Verify/AbstractSimpleSpecs.lean#L3075), [`handleInitDex_rejects_permanentDelegate`](Percolator/Verify/AbstractSimpleSpecs.lean#L3100), [`handleInitDex_accepts_kyc_extension`](Percolator/Verify/AbstractSimpleSpecs.lean#L3120), [`tokenTransferChecked_token2022_commit`](Percolator/Verify/AbstractToken2022VaultCpi.lean#L1205), [`tokenTransferCheckedSigned_token2022_commit`](Percolator/Verify/AbstractToken2022VaultCpi.lean#L1219) |

**Scope notes on these specs** (carried over from before the reduction; the theorems are unchanged):

- **Handlers with no backward spec theorem in this stack.** `RewardModule`: `SettleEpoch` (and `StartEpoch` only through its tail computation). Its certified leaf covers opcode routing only. The
  Limit book's six calls have their own sentences in [`LimitBook`](Percolator/Matchers/Audit/LimitBook.lean), `InitBook`
  and `CancelAll` included.
- **IncentivesModule.** One declared handler per opcode, each proved against its promises in
  [`Incentives/Audit`](Percolator/Incentives/AUDIT.md); the certified leaf lifts the claim statement.
- **EwmaOracle init.** [`Audit/EwmaInit.lean`](Percolator/Oracles/Audit/EwmaInit.lean): an Init succeeds exactly
  when allowed, and writes the whole record. No instruction checks who owns a feed account.
  Crank and settlement are stated in
  [`Audit/EwmaCrank.lean`](Percolator/Oracles/Audit/EwmaCrank.lean), [`Audit/EwmaSettle.lean`](Percolator/Oracles/Audit/EwmaSettle.lean)
  and [`Audit/EwmaLatch.lean`](Percolator/Oracles/Audit/EwmaLatch.lean); a settle price is final over every history
  ([`ewmaOracle_terminal_monotonic`](Percolator/Verify/TypedEwmaAndOcoSpecs.lean#L66)).
- **RewardModule claim.** [`rewardModule_deposit_claim_conserved`](Percolator/Verify/TypedRewardModuleSpecs.lean#L50) states the bid and claim
  checks on the parsed accounts. A claim requires the settled epoch and a receipt bound to the signing
  bidder, configuration, epoch key and epoch ID. The quote vault key must match the configuration.
  Conservation applies to the payout formulas. Committed balances require a separate proof.
- **Matcher.** `Matcher` has no caller check. The discount theorems in [`TypedCompanionFixes`](Percolator/Verify/TypedCompanionFixes.lean) are arithmetic
  mirrors of the on-chain scan.
- **OracleAdapter hybrid horizon** ([`oracleAdapter_hybrid_ah_horizon_bounded`](Percolator/Verify/TypedCompanionFixes.lean#L28)) is
  helper-level: it is not linked to Core's `lastOracleSlot` or to wind-down.
- **LimitMatcher OCO.** [`limitMatcher_oco_fill_cancels_sibling`](Percolator/Verify/TypedEwmaAndOcoSpecs.lean#L165) only shows that an
  inactive slot does not fill. For the linked write, see [`limitMatcher_oco_fill_decrement`](Percolator/Verify/PromiseLimitBook.lean#L209).

### 4.6 The forward (existence) results that remain

Forward results conclude that a run **succeeds**. Most of the ones in this stack are local: helper kernels,
CPI marshalling stages and concrete fixtures. Eleven whole-transaction results on compiled `dispatch` (Core Ops 7,
10, 11, 13, 14, 16, 17 and 19, Governance Op 2, InsuranceModule Ops 4 and 5), each
restricted as stated, are listed at the end of this section. The local ones include:

- [`test92_handleInitDex_committed_exists`](Percolator/Verify/TypedToken2022InitFixture.lean#L103): the whole `handleInitDex` handler
  succeeds and commits on **one concrete** safe KYC Token-2022 mint fixture, while [`permanentDelegate_handleInitDex_rejected`](Percolator/Verify/TypedToken2022InitFixture.lean#L133) proves rejection of a `PermanentDelegate` mint even under `allowFreeze = 1`.
- [`transferChecked_token2022_syscall_exists`](Percolator/Verify/TypedToken2022Guard.lean#L126) and
  [`initializeAccount3_token2022_syscall_exists`](Percolator/Verify/TypedToken2022Guard.lean#L116): the guarded
  Token-2022 syscalls exist.
- [`rewardModule_maxEpochPot_at_maxRate`](Percolator/Verify/TypedCompanionFixes.lean#L67),
  [`startEpochTail_terminal_succeeds`](Percolator/Verify/TypedRewardModuleSpecs.lean#L447),
  [`startEpochTail_terminal_dust_succeeds`](Percolator/Verify/TypedRewardModuleSpecs.lean#L550),
  [`rewardModule_startEpoch_recreated_clears`](Percolator/Verify/TypedRewardModuleSpecs.lean#L833), and
  [`rewardModule_startEpoch_recreated_submin_clears`](Percolator/Verify/TypedRewardModuleSpecs.lean#L886): RewardModule pot-cap,
  start-epoch tail, and handler-level zero-CPI mismatched-market drain for both `< minBatchQuote` and
  `≥ minBatchQuote`.

Twelve whole-transaction forward results on compiled `dispatch` sit above Layer 0: Core `StartWindDown`,
`ResolveMarket` (only with `totalPosPnl ≠ 0`) and `CloseAccount` (§6.3), the Core mode-1 reduce-only `Trade`,
partial or full on each side (§6.5), Core `RefreshLeg` (one-byte form), `ClearDeadLeg` (zero open interest),
`ClaimResolved` (`posPnl < totalPosPnl`) and a flat `WithdrawCollateral` on classic SPL Token (§6.6), the Governance
`LockVoteCoins` and `UnlockVoteCoins` (§7.4), InsuranceModule `RequestWithdraw` and `CancelWithdraw` for insurance and buffer
pools (§7.5). Two further proofs cover conditional handler execution. Insurance and buffer withdrawals prove a committed market debit and a matching classic SPL credit under the linked Core, account, PDA and token checks in §6.9 of PROOFS.md. `ClaimQuote` requires signed transfer checks. That claim proof stops before ledger commit.
Section 6.5 also has forward
lemmas for the leg, reduce, spread and IM-gate kernels. There is still **no forward theorem** for a Core withdrawal
from a portfolio with an active leg or on Token-2022, an opening or ADL-reduced trade, an off-mark reduce whose
payer keeps an open leg, a liquidation, a composed wind-down sequence or an unconditional Core payout. See **G3** in §8.

### 4.7 Statement changes under the Agave CPI model

The pinned `lean-svm` revision `3b6a6e2f50d8d032d5454d576581fc10a0bb4371` carries the Agave CPI model of upstream
`#80`, which this stack was migrated to at an earlier pin. No statement that was in this stack changed in the move
from that pin to the current one. The runtime matches every instruction meta against the caller's serialized account
slot, checks write privilege against the table pinned at transaction entry, gives the callee one write window
per distinct account, and lets an external transaction use an SPL close authority.

Both privilege checks have a fallback, which matters for the specs stated over a bare `SvmState`. When an invocation
carries no caller-slot table (`inv.callerSlots` is empty), each meta is resolved against the staged account infos
instead (`cpiPrivilegesValid`, `LeanSVM/Runtime.lean:517-527`). When the pinned table has no entry for an account
(`callerSlotPrivileges` returns `none` for its lamports pointer and for its key pointer), the caller's privileges are
read from the serialized header bytes (`cpiCallerPrivileges`, `LeanSVM/Runtime.lean:458-465`). The escalation check
still runs in both cases.

The statements in the table below gained a premise or clause that a reader of the headline theorems has to know
about. Each one is a named clause or hypothesis. The internal lemmas that thread these facts changed with them
and are listed after the table.

| Statement | Change | Reason |
|---|---|---|
| [`TypedChainGlobalInvAt`](Percolator/Verify/TypedChainComposition.lean#L220), [`TypedChainGlobalInvAtFor`](Percolator/Verify/TypedChainComposition.lean#L846) | New clause `vA.splCloseAuthOpt = 0`: the vault token account has no close authority. | Upstream `AgaveExternalEffects` keeps an SPL account's mint, owner, delegate and close-authority fields across an external transaction, and keeps its balance **non-decreasing** (`a.splAmount ≤ a'.splAmount`; the balance is not preserved, so an unsolicited SPL transfer into the account is allowed), only if that transaction can sign for neither its owner, its delegate nor its close authority. [`stepFacts_of_external`](Percolator/Verify/TypedChainComposition.lean#L486) uses the clause and re-establishes it. The clause is part of `w.Inv`: the initial state must satisfy it and every `HandlerPres` obligation of `WaveHandlers` (gap **G1**) must preserve it. |
| [`Token2022SyscallGuards`](Percolator/Verify/TypedToken2022Guard.lean#L84) | `pinned` reads memory (`cpiAccountInfosValid s.mem inv`); `lengths`, `noWrap` and `budget` range over `cpiActiveInfos s.mem inv`. | These fields are the hypotheses of the forward syscall lemmas of §4.6 and restate the runtime's own checks, which now run on the deduplicated infos. |

The Token-2022 vault theorems listed in §4.5 did not change. They are stated on a serialized `TxSlotBundle`, so
[`mirrorExecTransferChecked_ext_frame`](Percolator/Verify/AbstractToken2022VaultCpi.lean#L294) derives the slot
match from the transaction itself: `CallerSlotCert` from `callerSlotCert_of_serialized`, moved to the CPI state by
`CallerSlotCert.of_mem_eq` (`LeanSVM.Verify.CpiCallerTransport`).
[`MirrorTransferPrep.activeOf`](https://github.com/aeyakovenko/lean-svm/blob/3b6a6e2f50d8d032d5454d576581fc10a0bb4371/LeanSVM/Verify/Token2022Transfer.lean#L362) shows that a writable
staged slot stays in the callee's write windows when infos are deduplicated. The one fact threaded for this is that
`callerSlotOrigDataLens` still equals its entry value.
[`VaultSigner`](Percolator/Verify/AbstractToken2022VaultCpi.lean#L122) carries it next to the privilege table, and
it holds by `rfl` at transaction entry.

Internal signatures that changed for the threading, none of them a headline:

- `mirrorExecTransferChecked_ext_frame`: its last conjunct, the PDA-signature conclusion for a non-signer
  authority, sits under the new antecedent `sA.callerSlotOrigDataLens = b.sPre.callerSlotOrigDataLens`. Resolving
  the authority meta needs the caller-slot match, and the bundle yields that match only while the length table
  is the entry table. `tokenTransferCheckedSigned_tok22_frame` discharges the antecedent from its new `hLens`
  hypothesis and `signed_prep_sA`.
- `VaultSigner` (new `lens` argument), `MirrorTransferPrep` (`hPrepLens`), `signed_prep_sA`, `withdraw_fresh`,
  `marketWithdraw_tok22_res` and `withdrawCollateral_tok22_res` carry the length-table equality.
  `transfer_effect_signed` accepts a `VaultSigner` for any `lens`: the SPL Token v1 path does not read it.
- `Token2022TransferRun` and `Token2022TransferRunDirty` take the full `decode` argument list.
- The SDK [`CfgEq`](https://github.com/aeyakovenko/lean-svm/blob/3b6a6e2f50d8d032d5454d576581fc10a0bb4371/LeanSVM/Verify/TxCpiFrameAuto.lean#L42)
  tracks `callerSlotPrivileges`.
- Premises that were never used are gone, with no premise added: the slot-distinctness hypotheses of
  `mirrorExecTransferChecked_ext_frame`, `tokenTransferChecked_tok22_frame`,
  `tokenTransferCheckedSigned_tok22_frame` and `marketWithdraw_tok22_res`, the `fwCpi` frame of
  `marketWithdraw_tok22_res` and the policy hypotheses of `tokenInitializeAccount3_tok22_frame`.

**One word changed outside 64 bits.** [`legAdlDustNat`](Percolator/Core/Audit/Vocabulary.lean#L134) now states the
rounding rule itself instead of calling the kernel. For a quantity of `2^64` or more the old definition used the
remainder modulo `2^64`, so there the two differ. No promise changes: they use the word only through
[`legMarginNat`](Percolator/Core/Audit/Vocabulary.lean#L138), whose quantity is never more than the leg's own 64-bit
`rawBasis`, so `legMarginNat` is the same function for every input.

## 5. Layer 1: certified ELF bridges

### 5.1 Certification & TCB Boundary

`scripts/build-and-test.sh` compiles 11 ELFs with `lean-svm build … --certify`: the 10 targets below plus
`noop.so` from `Examples.Noop`, which has no leaf here. `--certify` makes the pinned compiler run its lowering,
optimization, refinement and emitted-ELF validators during the build. Layer 1 states, in Lean, what a certified
artifact would imply for each program.

**The vocabulary.** All of these are defined in the pinned `lean-svm`, not in this repository.

- `ProgramMachine` is the sBPF machine semantics an ELF runs on in the model.
- `StrictElfArtifact env entry opts sz hex` is the older artifact record. It carries a proof that strict
  certified compilation of the Lean entrypoint `entry` in environment `env` produced the ELF. **No current
  leaf takes a `StrictElfArtifact` parameter**; the name survives only in leaf docstrings.
- `CheckedArtifact sz hex` is its environment-independent replacement: a compile result whose lowering,
  optimization, machine and image validators all returned `true`, whose ELF has byte size `sz` and whose
  SHA-256 digest is fixed. **It does not itself say which Lean program the ELF was compiled from.** That link
  is the separate premise `SourceCorrespondenceOn`.
- `FullCursorReplayCertificate` (cursor-scratch ABI, 9 targets) and `FullReplayCertificate` (direct ABI,
  `EvilMatcher`) are replayable certificates that yield a `CheckedArtifact` (`toCheckedArtifact`). **They do
  not by themselves give the machine run.** The bridge theorems
  [`checkedCursor_halts_of_spec`](https://github.com/aeyakovenko/lean-svm/blob/3b6a6e2f50d8d032d5454d576581fc10a0bb4371/LeanSVM/Verify/CheckedDispatch.lean#L252) and
  [`checkedArtifact_halts_of_spec`](https://github.com/aeyakovenko/lean-svm/blob/3b6a6e2f50d8d032d5454d576581fc10a0bb4371/LeanSVM/Verify/CheckedDispatch.lean#L230) still take separate source, input and runtime
  obligations as hypotheses. Cursor-scratch ABI: `SourceCorrespondenceOn`, the per-input runtime preconditions
  `CursorRuntimeInput` (input contract, stack pointer, private region, rodata mirror, CPI privacy) and the
  per-input source-level obligations `CursorSourceObligations`. Direct ABI: `SourceCorrespondenceOn`,
  `RuntimeInputContract` with the stack-pointer and private-region equations, `RodataMirror`,
  `HostRespectsPrivate` and the lowering `RefinementConditions`.

**History.** The leaves already took `CheckedArtifact` in the parent of the reduction commit (`3cd058ee`,
from `#169`). The reduction did not introduce `CheckedArtifact`; in Layer 1 it changed only the companion
leaves described below.

**What the bridges prove.** Each leaf proves its handler properties and unknown-opcode
rejection. The shared [`certified_chain_txn_commit`](Percolator/Verify/PromiseCertifiedForward.lean#L100)
takes a target and its pinned size and digest. Each cursor companion keeps its own
`…_full_cursor_replay_chain_commit` specialization for the replay certificate. For EvilMatcher use the direct replay theorem
`certified_evilMatcher_full_replay_chain_commit`. Core also provides
`certified_core_full_cursor_replay_chain_step` under the transaction bounds, signer policy,
CPI and Token-2022 guards, and vault scope.

**What stays a parameter.** `art`, `obs`, the replay certificate and its source, input and runtime obligations
are universally quantified in every leaf. The 9 cursor-scratch leaves take `SourceCorrespondenceOn`,
`CursorRuntimeInput` and `CursorSourceObligations`. The direct-ABI `EvilMatcher` leaf has no cursor obligations:
it takes `DirectRuntimeObligations`, and its replay lemma takes a `FullReplayCertificate` with
`SourceCorrespondenceOn` and `RuntimeInputContract`. **No concrete `CheckedArtifact` or replay
certificate for any of the 10 Percolator programs is constructed in Lean.** The only closed instances are the
toy programs in [`TypedCertifiedElfNonVacuity`](Percolator/Verify/TypedCertifiedElfNonVacuity.lean)
([`cursor_strict_discharge_nonvacuous`](Percolator/Verify/TypedCertifiedElfNonVacuity.lean#L198),
[`direct_strict_discharge_nonvacuous`](Percolator/Verify/TypedCertifiedElfNonVacuity.lean#L172),
[`helperCall_serializeTxWithCpiSp_satisfiable`](Percolator/Verify/TypedCertifiedElfNonVacuity.lean#L128)). All 10 bridges are therefore
conditional (gap **G6**).

**The four companion leaves changed meaning.** In the legacy stack `InsuranceModule`,
`RewardModule`, `GovernanceModule` and `IncentivesModule` lifted byte-level forward-existence witnesses
(a named operation runs to completion on the ELF). They now lift **backward soundness specs**
`certified_<mod>_<op>_sound`: if the Lean handler succeeded, the artifact halts with code `0` in an agreeing
state and the lifted Layer 0 statement holds. They no longer show that any operation can succeed.

**ELF agreement lifts the underlying spec; it does not strengthen it.** Each `_sound` theorem conjoins the
machine outcome with the literal type of one Layer 0 theorem, so it is exactly as strong as that theorem:

| Leaf | What the lifted Layer 0 statement actually establishes |
|---|---|
| `GovernanceModule` | The promises of `Governance/Audit/`, one theorem for each of the ten ops: if the deployed program succeeds, the call was allowed and changed exactly what its `Effect` says. |
| `IncentivesModule` | A committed `Claim` satisfies `Claim.OnlyIf` and has its effect (`claim_of_run`): checks on the accounts before, and the records, the minted amount and the marked checkpoint after. |
| `InsuranceModule` | If the deployed program succeeds in a withdrawal, the call was allowed and has all the effects of the page `InsuranceWithdraw`. |
| `RewardModule` | Init checks, and bid/claim checks on parsed accounts (§4.5). |

| Target | ELF | `expectedElfSize` | Leaf | Operation-level theorems (all conditional on `art`, `obs`) |
|---|---|---:|---|---|
| `Core` | `percolator.so` | `136,128` | [`TypedCertifiedCore`](Percolator/Verify/TypedCertifiedCore.lean) | [`certified_core_refines_dispatch_ok`](Percolator/Verify/TypedCertifiedCore.lean#L154), [`certified_core_chain_step_preserves_globalInv`](Percolator/Verify/TypedCertifiedCore.lean#L71) (no `WaveHandlers` premise: `core_wave_handlers` is supplied internally, as in `certified_core_trace_*` in `PromiseCertifiedForward`) |
| `InsuranceModule` | `insurance_module.so` | `46,640` | [`TypedCertifiedInsuranceModule`](Percolator/Verify/TypedCertifiedInsuranceModule.lean) | [`certified_insuranceModule_withdraw_sound`](Percolator/Verify/TypedCertifiedInsuranceModule.lean#L53) |
| `RewardModule` | `reward_module.so` | `38,136` | [`TypedCertifiedRewardModule`](Percolator/Verify/TypedCertifiedRewardModule.lean) | [`certified_rewardModule_init_sound`](Percolator/Verify/TypedCertifiedRewardModule.lean#L29), [`certified_rewardModule_startEpoch_sound`](Percolator/Verify/TypedCertifiedRewardModule.lean#L37), [`rewardModule_entrypoint_startEpoch_requires_vault_owner`](Percolator/Verify/TypedCertifiedRewardModule.lean#L45), [`certified_rewardModule_submitBid_sound`](Percolator/Verify/TypedCertifiedRewardModule.lean#L54), [`certified_rewardModule_claimQuote_sound`](Percolator/Verify/TypedCertifiedRewardModule.lean#L62) |
| `GovernanceModule` | `governance_module.so` | `30,688` | [`TypedCertifiedGovernanceModule`](Percolator/Verify/TypedCertifiedGovernanceModule.lean) | [`certified_governanceModule_castVote_sound`](Percolator/Verify/TypedCertifiedGovernanceModule.lean#L78), [`certified_governanceModule_close_record_sound`](Percolator/Verify/TypedCertifiedGovernanceModule.lean#L87), [`certified_governanceModule_lock_sound`](Percolator/Verify/TypedCertifiedGovernanceModule.lean#L40), [`certified_governanceModule_unlock_sound`](Percolator/Verify/TypedCertifiedGovernanceModule.lean#L47), [`certified_governanceModule_openRealm_sound`](Percolator/Verify/TypedCertifiedGovernanceModule.lean#L32), [`certified_governanceModule_propose_sound`](Percolator/Verify/TypedCertifiedGovernanceModule.lean#L69), [`certified_governanceModule_finalize_sound`](Percolator/Verify/TypedCertifiedGovernanceModule.lean#L94), [`certified_governanceModule_veto_sound`](Percolator/Verify/TypedCertifiedGovernanceModule.lean#L103), [`certified_governanceModule_close_escrow_sound`](Percolator/Verify/TypedCertifiedGovernanceModule.lean#L55), [`certified_governanceModule_close_proposal_sound`](Percolator/Verify/TypedCertifiedGovernanceModule.lean#L62) |
| `IncentivesModule` | `incentives_module.so` | `66,976` | [`TypedCertifiedIncentivesModule`](Percolator/Verify/TypedCertifiedIncentivesModule.lean) | [`certified_incentivesModule_claimEpoch_sound`](Percolator/Verify/TypedCertifiedIncentivesModule.lean#L71) |
| `OracleAdapter` | `oracle_adapter.so` | `25,216` | [`TypedCertifiedOracleAdapter`](Percolator/Verify/TypedCertifiedOracleAdapter.lean) | [`certified_oracleAdapter_init_sound`](Percolator/Verify/TypedCertifiedOracleAdapter.lean#L34), [`certified_oracleAdapter_crank_sound`](Percolator/Verify/TypedCertifiedOracleAdapter.lean#L24) |
| `EwmaOracle` | `ewma_oracle.so` | `72,936` | [`TypedCertifiedEwmaOracle`](Percolator/Verify/TypedCertifiedEwmaOracle.lean) | [`certified_ewmaOracle_init_sound`](Percolator/Verify/TypedCertifiedEwmaOracle.lean#L28), [`certified_ewmaOracle_crank_sound`](Percolator/Verify/TypedCertifiedEwmaOracle.lean#L40) |
| `PropAmm` | `matcher.so` | `13,656` | [`TypedCertifiedMatcher`](Percolator/Verify/TypedCertifiedMatcher.lean) | [`certified_matcher_config_requires_authority`](Percolator/Verify/TypedCertifiedMatcher.lean#L26), [`certified_matcher_quote_bounds`](Percolator/Verify/TypedCertifiedMatcher.lean#L39) |
| `LimitMatcher` | `limit_matcher.so` | `25,960` | [`TypedCertifiedLimitMatcher`](Percolator/Verify/TypedCertifiedLimitMatcher.lean) | [`certified_limitMatcher_cancel_clears_slot`](Percolator/Verify/TypedCertifiedLimitMatcher.lean#L26) |
| `EvilMatcher` | `evil_matcher.so` (test fixture) | `1,776` | [`TypedCertifiedEvilMatcher`](Percolator/Verify/TypedCertifiedEvilMatcher.lean) | [`certified_evilMatcher_refines_runEntry`](Percolator/Verify/TypedCertifiedEvilMatcher.lean#L27), [`certified_evilMatcher_unknown_attackMode_rejects`](Percolator/Verify/TypedCertifiedEvilMatcher.lean#L36) (direct ABI) |

Every leaf also has `…_unknown_opcode_rejects` and the two commit lemmas. Sizes and digests are pinned in
[`TypedCertifiedIndex`](Percolator/Verify/TypedCertifiedIndex.lean) and proved equal to the leaf constants by
[`certifiedTarget_leaf_size_parity`](Percolator/Verify/TypedCertifiedIndex.lean#L136) and
[`certifiedTarget_leaf_digest_parity`](Percolator/Verify/TypedCertifiedIndex.lean#L150). `python3 -B scripts/check_certified_artifacts.py`
re-checks that parity from source and compares the `.so` files it finds in `build/` with the pinned size and
digest; `--check-build-dir build` also fails when one of the 10 is missing.

**Outside the model entirely:** the Agave loader, interpreter and JIT, and every deployment fact: that the
bytes on chain are these ELFs, that each program's upgrade authority has been removed, and the quote mint's
freeze and Token-2022 policy.

## 6. Layer 2: Core user promises

### 6.1 The `CoreWorld` model (four files)

[`PromiseCoreWorld`](Percolator/Verify/PromiseCoreWorld.lean) defines a readable ledger model of Core: the state [`CoreWorld`](Percolator/Verify/PromiseCoreWorld.lean#L65), 21
broad actions [`CoreAction`](Percolator/Verify/PromiseCoreWorld.lean#L132) (one per opcode family plus `externalNoise`) and the step relation
[`CoreStep`](Percolator/Verify/PromiseCoreWorld.lean#L160).

**Read these four modelling choices before any theorem below.**

1. **It is an abstract protocol model, not the compiled program.** Nothing in this stack proves that compiled
   `Core.dispatch` refines `CoreStep`.
2. **Prices, funding indices and PnL formulas are not modelled.** Every re-mark of a leg is the
   nondeterministic [`SettleOk`](Percolator/Verify/PromiseCoreWorld.lean#L111): any outcome that conserves value between that one portfolio
   and the pools is allowed. The model says where value may move, not how much.
3. **Pools are global, not per market.** `insurancePool`, `bankruptcyBuffer`, `payoutPot` and `feePool` are
   single numbers for the whole DEX. The compiled program keeps them per market. Per-market isolation of pools
   is not expressible in this model.
4. **Conservation is an inequality.** [`FiveBucketConserved`](Percolator/Verify/PromiseCoreWorld.lean#L86) is
   `vaultBalance ≥ totalUserCash + insurancePool + bankruptcyBuffer + payoutPot + feePool`. Donations make it
   strict.

| Promise (model) | Theorem | Statement in one line |
|---|---|---|
| Five-bucket conservation | [`core_five_bucket_conservation`](Percolator/Verify/PromiseCoreConservation.lean#L128) | Holds at every state reachable from [`GenesisCoreWorld`](Percolator/Verify/PromiseCoreWorld.lean#L241) |
| Solvency | [`core_solvency_from_genesis`](Percolator/Verify/PromiseCoreConservation.lean#L132) | The vault covers total user cash and each user's cash |
| Vault debit restriction | [`core_vault_debits_restricted`](Percolator/Verify/PromiseCoreConservation.lean#L142) | A step that lowers the vault is one of the five outflow actions |
| Frozen rules and authorities | [`core_rules_and_authorities_frozen`](Percolator/Verify/PromiseCoreConservation.lean#L208) | Existing markets keep their rules and four authority keys |
| Owner-scoped non-interference | [`other_users_cannot_reduce_flat_cash`](Percolator/Verify/PromiseCoreCustodyNi.lean#L133) | Any history `u` did not sign leaves a flat `u` flat with at least the same cash |
| One unsigned action | [`hostile_counterparty_cannot_unilaterally_modify_flat`](Percolator/Verify/PromiseCoreCustodyNi.lean#L50) | Cannot open, close, reprice or debit a flat portfolio |
| Trade consent | [`trade_requires_signature_or_opt_in`](Percolator/Verify/PromiseCoreCustodyNi.lean#L103) | A trade changes `u` only if `u` signed or delegated a matcher |
| Withdrawal signature | [`withdrawal_requires_owner_signature`](Percolator/Verify/PromiseCoreCustodyNi.lean#L148) | A successful withdraw from `u` was signed by `u` |
| Sibling-market isolation | [`hostile_sibling_cannot_touch_locked_mm`](Percolator/Verify/PromiseCoreCustodyNi.lean#L178) | An action on market `m₂` leaves every leg's `lockedMm` on `m₁ ≠ m₂` |
| Flat-cash exit | [`flat_cash_unconditional_exit`](Percolator/Verify/PromiseCoreFlatExit.lean#L66) | A reachable flat user with cash has one signed withdraw paying all of it, with no oracle premise |
| Exit after others act | [`flat_cash_after_other_user_history`](Percolator/Verify/PromiseCoreFlatExit.lean#L73) | The exit still exists and pays at least the starting cash |

Witnesses: [`genesis_deposit_trade_withdraw`](Percolator/Verify/PromiseCoreWorld.lean#L259) (a concrete init, deposit,
trade, withdraw history) and [`outage_exit_witness`](Percolator/Verify/PromiseCoreFlatExit.lean#L90) (a reachable state
where the only market's oracle is stale and the flat user still exits with `100`).

Sibling isolation covers `lockedMm` only, and only in the model above. Shared free cash can still be consumed by a loss
on another market. On compiled code, a successful Core Op 12 leaves every other leg of the liquidated
portfolio unchanged, `lockedMm` included ([`LiquidateKeepsOtherLegs`](Percolator/Core/Audit/LiquidateDsl.lean), `#366`).

**The bridge to compiled code is conditional.**
[`flat_exit_lifts_to_compiled`](Percolator/Verify/PromiseCoreFlatExit.lean#L119) takes a relation
`R : AccountDb → CoreWorld → Prop` and the hypothesis `RefinesStep R (compiled Core step) CoreTrace`. From them it
concludes that the model state related to the end of a compiled trace satisfies the invariant and has the model exit.
**No `R` is constructed and the hypothesis is not discharged** (gap **G2**). Even with it, the conclusion is the
existence of a model step, not of a successful compiled `handleWithdrawCollateral` run.

Two grounding lemmas tie the model's shape to compiled facts:

- [`compiled_withdraw_guards_match_model`](Percolator/Verify/PromiseCoreFlatExit.lean#L144) (compiled, backward, under
  transaction bounds, the CPI policy and `pid ≠ splToken2022ProgId`): a successful `handleWithdrawCollateral` had the
  owner's signature, a positive amount within capital and `totalIm ≤ capital − amount + totalLockedMm`.
- [`compiled_trace_backs_five_buckets`](Percolator/Verify/PromiseCoreFlatExit.lean#L132): along a vault-scoped Agave
  trace the SPL balance covers the five `Dex` buckets, with no `WaveHandlers` premise (`core_wave_handlers tw` is
  supplied internally, §6.7).

### 6.2 Outage, liquidation, multi-DEX and compiled summaries (four files)

**[`PromiseCoreOutageWindDown`](Percolator/Verify/PromiseCoreOutageWindDown.lean).** Sections 1 to 4 are a one-trader lifecycle model
([`Trader`](Percolator/Verify/PromiseCoreOutageWindDown.lean#L36), [`Step`](Percolator/Verify/PromiseCoreOutageWindDown.lean#L46)) in `Nat` arithmetic.

| Promise | Theorem | Kind |
|---|---|---|
| Permissionless progress | [`outage_winddown_permissionless_progress`](Percolator/Verify/PromiseCoreOutageWindDown.lean#L159) | Model |
| Bounded exit game (ends resolved, claimed and **flat**, `legs = 0`, within `legs + 2` cranks, payout floor) | [`winddown_bounded_exit_game`](Percolator/Verify/PromiseCoreOutageWindDown.lean#L173), [`exit_value_cases`](Percolator/Verify/PromiseCoreOutageWindDown.lean#L191) | Model, instance of [`AbstractExitGame`](Percolator/Verify/AbstractExitGame.lean) |
| Resolved with open legs is neither invariant nor goal | [`resolved_with_open_legs_excluded`](Percolator/Verify/PromiseCoreOutageWindDown.lean#L184) | Model (regression theorem) |
| `K = 4` censorship window, `m ≤ 200` bps | [`censorship_window_health_preservation`](Percolator/Verify/PromiseCoreOutageWindDown.lean#L230) | Arithmetic over the compiled clamp rule |
| Wind-down needs a stale oracle | [`compiled_startWindDown_needs_stale_oracle`](Percolator/Verify/PromiseCoreOutageWindDown.lean#L247) | Compiled (backward) |
| Withdraw needs the owner | [`compiled_withdraw_needs_owner_signature`](Percolator/Verify/PromiseCoreOutageWindDown.lean#L263) | Compiled (backward) |
| Model payout equals compiled claim formula | [`payout_matches_compiled_claim`](Percolator/Verify/PromiseCoreOutageWindDown.lean#L239) | Definitional link |

Flatness is part of the definitions: [`Inv`](Percolator/Verify/PromiseCoreOutageWindDown.lean#L69) requires `legs = 0` (and `num ≤ den`) of every
resolved state, and [`Goal`](Percolator/Verify/PromiseCoreOutageWindDown.lean#L71) is `phase = resolved ∧ pnl = 0 ∧ legs = 0`. "Resolved with settled
PnL" therefore cannot stand in for a flat exit; `resolved_with_open_legs_excluded` records that.

The censorship bound is for a position with `1000` bps maintenance margin and a `50` bps liquidation fee, over
one four-slot window after a gap of at least two slots. It is not a bound for other parameters or longer
windows. **That a third party can actually run the whole crank sequence on compiled code is a model statement.**
A successful compiled `StartWindDown` and a successful compiled `ResolveMarket` (with unclaimed winner PnL) now
exist as separate forward theorems (§6.3). `ClearDeadLeg` and `ClaimResolved` have none, and the cranks are not
composed into a sequence (gap **G3**).

**[`PromiseCoreLiqAndAdl`](Percolator/Verify/PromiseCoreLiqAndAdl.lean).**

| Promise | Theorem | Kind |
|---|---|---|
| A successful liquidation settled the leg its own `findLegLoop` selected ([`Selected`](Percolator/Verify/PromiseCoreLiqAndAdl.lean#L45)), with the flag `mode == 0` read from its own instruction data, and passed the guard | [`compiled_liquidate_passes_guard`](Percolator/Verify/PromiseCoreLiqAndAdl.lean#L52) | Compiled (backward), symbolic execution of `handleLiquidate` |
| Healthy portfolio immunity | [`healthy_position_immune_to_liquidation`](Percolator/Verify/PromiseCoreLiqAndAdl.lean#L109) | Compiled: if settling the selected leg with the instruction's `mode == 0` flag at the sampled clock leaves zero shortfall and portfolio-wide maintenance coverage (`capital + Σ_k (lockedMm_k + creditedLegPnl_k) >= totalMm`), and the leg is not a Mode 1 near-bankrupt leg (own equity below half its own MM, `#366`), `handleLiquidate` cannot return `.ok` |
| Waterfall conservation | [`liquidation_waterfall_conserves_value`](Percolator/Verify/PromiseCoreLiqAndAdl.lean#L166) | Generic arithmetic over [`waterfall`](Percolator/Verify/PromiseCoreLiqAndAdl.lean#L155) |
| Firewall exhausts equity first | [`compiled_firewall_exhausts_equity_first`](Percolator/Verify/PromiseCoreLiqAndAdl.lean#L180) | Compiled kernel |
| Buffer absorbs shortfall | [`compiled_buffer_absorbs_shortfall`](Percolator/Verify/PromiseCoreLiqAndAdl.lean#L194) | Compiled kernel |
| ADL scale monotone and bounded | [`adl_scale_monotone_and_bounded`](Percolator/Verify/PromiseCoreLiqAndAdl.lean#L229) | Arithmetic over the `TypedAdlSafety` model |
| Dust-leg boundary | [`dust_leg_keeps_exposure_and_deletion_inflates`](Percolator/Verify/PromiseCoreLiqAndAdl.lean#L255) | Generic arithmetic |
| Reduce-only never increases risk | [`reduce_only_never_increases_risk`](Percolator/Verify/PromiseCoreLiqAndAdl.lean#L278), [`compiled_close_strictly_reduces_position`](Percolator/Verify/PromiseCoreLiqAndAdl.lean#L298) | Arithmetic, plus compiled close kernel |

Both theorems bind the **exact** leg index `i` that `findLegLoop` returns for the market's id (found, below
`MAX_LEGS`) and the **exact** bankruptcy flag `(if slice.len > 1 then parsed.readU8 (slice.ptr + 1) else 0) == 0`;
neither is a free variable any more. Health in the immunity theorem is portfolio-wide: "no target shortfall and
`totalMm ≤ capital + Σ_k (lockedMm_k + creditedLegPnl_k)`" across all active legs **after** the handler's own
settlement at its own clock sample (not health at an earlier price). Core also refuses a Mode 1 takeover of a leg
that covers its own margin while another open leg is under margin (`#338`). Mode 1 also takes over, even from a
healthy portfolio, a leg whose own equity is below half its own maintenance margin (`#366`). Both are stated in
[`Core/Audit/LiquidateDsl.lean`](Percolator/Core/Audit/LiquidateDsl.lean). The
generic `waterfall` has an insurance tier; the compiled bankruptcy path draws nothing directly from insurance,
so that tier is zero there (stated in the source next to `compiled_buffer_absorbs_shortfall`).

**[`PromiseCoreMultiDex`](Percolator/Verify/PromiseCoreMultiDex.lean).**

| Promise | Theorem | Kind |
|---|---|---|
| Read-only accounts are untouched by a commit | [`dexStep_frame`](Percolator/Verify/PromiseCoreMultiDex.lean#L55) | Derived from `commitTx_readOnly_eq` in the runtime model |
| Disjoint-DEX isolation | [`multi_dex_disjoint_isolation`](Percolator/Verify/PromiseCoreMultiDex.lean#L87) | Frame theorem, assumes each step's writable metas stay inside the DEX's key domain |
| Parallel composition | [`multi_dex_parallel_compose`](Percolator/Verify/PromiseCoreMultiDex.lean#L142) | `RGModule` composition |
| Two-DEX solvency | [`two_dex_solvency_compose`](Percolator/Verify/PromiseCoreMultiDex.lean#L169) | Takes no `WaveHandlers` premise (`core_wave_handlers` is supplied internally, §6.7) |
| Frozen loader authority stays frozen | [`frozen_upgrade_authority_preserved`](Percolator/Verify/PromiseCoreMultiDex.lean#L231) | Model of the loader rule [`loaderAuthorized`](Percolator/Verify/PromiseCoreMultiDex.lean#L196) |

`loaderAuthorized` restates the BPF Upgradeable Loader authority rule. It is not verified loader code. Whether
a deployed ProgramData account is frozen to begin with is an operational check (**G9**).

**[`PromiseCoreCompiledBridge`](Percolator/Verify/PromiseCoreCompiledBridge.lean).**

- [`absRel_total_unique`](Percolator/Verify/PromiseCoreCompiledBridge.lean#L25) and
  [`absRel_refines_image`](Percolator/Verify/PromiseCoreCompiledBridge.lean#L36): every compiled step relation refines
  its own abstract image. This is generic and proves nothing about a hand-written model such as `CoreWorld`.
- Compiled (backward) summaries, each conditional on a successful run (init, oracle and trade also on `AgaveTxBounds`;
  deposit and withdraw also on `CpiPolicyAgave` and `pid ≠ splToken2022ProgId`):
  [`initDex_summary`](Percolator/Verify/PromiseCoreCompiledBridge.lean#L205),
  [`updateOracle_summary`](Percolator/Verify/PromiseCoreCompiledBridge.lean#L213),
  [`trade_summary`](Percolator/Verify/PromiseCoreCompiledBridge.lean#L224),
  [`depositCollateral_summary`](Percolator/Verify/PromiseCoreCompiledBridge.lean#L239),
  [`withdrawCollateral_summary`](Percolator/Verify/PromiseCoreCompiledBridge.lean#L249),
  [`liquidate_summary`](Percolator/Verify/PromiseCoreCompiledBridge.lean#L272),
  [`collateral_mint_freeze_guard`](Percolator/Verify/PromiseCoreCompiledBridge.lean#L311).
- **`trade_summary` is the direct trade, opcode `11`** (`handleTradeDsl`; opcode `10` is `handleRefreshLegDsl`). It
  establishes that the accounts supplied in the two authority slots (`ownerL`, `ownerS`) both signed and that
  the two portfolio keys are distinct. It does **not** establish that those signers equal the owners stored in
  the portfolios: `handleTrade_spec` does not export that equality. Its run is one of the old text `handleTrade`, which
  is not deployed. [`handleTradeDsl_iff_old`](Percolator/Verify/TypedTradeDslBridge.lean#L323) carries it to the
  deployed `handleTradeDsl` under the premises it already has: a serialized transaction within `AgaveTxBounds`.
- **`liquidate_summary` is read off the successful run**, through the one shared symbolic execution
  [`handleLiquidate_spec`](Percolator/Verify/AbstractTradeAndLiqSpecs.lean#L732) (also the source of
  `compiled_liquidate_passes_guard`). It chains `unpack → getClockSlot → findLegLoop → settleAndRefreshLeg →`
  [`liqFreshState`](Percolator/Verify/AbstractTradeAndLiqSpecs.lean#L411) and the liquidatable guard directly from
  `run`: the parsed accounts, the clock sample `slot`, the leg index `i` found for the market, the state `settled` after
  that leg is settled (mode from instruction byte 1), the freshness loop succeeding on `fresh = liqFreshState settled …`
  (so, given the portfolio frame and `StackRoom fresh 192`, every active non-flat leg was refreshed at `slot`), and "a
  shortfall, or portfolio equity below total cached MM, or (Mode 1, `#366`) the target leg's capital + lock + PnL below
  half its own cached MM". The trailing-account cursor and count in the
  loop context are pinned: they are the outputs of [`liqTrail`](Percolator/Verify/AbstractTradeAndLiqSpecs.lean#L395),
  the handler's own trailing-account block, on the instruction's account count and mode. **Not in `liquidate_summary`
  yet:** the fee cap, the fee transfer and any description of `post`. The fee cap remains only in
  [`handleLiquidate_spec`](Percolator/Verify/AbstractTradeAndLiqSpecs.lean#L732), which pins neither `maxFee` nor the
  transfer states.
- With no `WaveHandlers` premise (`core_wave_handlers tw` supplied internally, §6.7):
  [`compiled_trace_abstract_solvency`](Percolator/Verify/PromiseCoreCompiledBridge.lean#L86) and
  [`compiled_trace_vault_no_delegate`](Percolator/Verify/PromiseCoreCompiledBridge.lean#L329).
- Witness: [`absRel_witness`](Percolator/Verify/PromiseCoreCompiledBridge.lean#L347).

**Funded sibling credit (`#342`, Ops 11 / 23 only).** The kernel gate
[`requireTradeIm`](Percolator/Core/Kernels.lean#L615) keeps the freshness and `lockedMm >= cachedMm` checks, and may
cover a shortfall of `capital + totalLockedMm` below `totalIm` with the funded pro-rata share of sibling gains.
[`fundedLegPnl_le`](Percolator/Verify/AbstractTradeAndLiqSpecs.lean#L176) bounds that share by the leg's `posPnl`,
[`fundedLegPnl_le_pool`](Percolator/Verify/AbstractTradeAndLiqSpecs.lean#L205) by the market's `realizedPool`, and
[`creditedLegPnl_stale`](Percolator/Verify/AbstractTradeAndLiqSpecs.lean#L234) gives zero for a stale, wind-down or
resolved market. The transaction-level statements conclude only the looser
[`pflTradeImOk`](Percolator/Core/Audit/TradeAndLiq.lean#L89) (all pending `posPnl`): the funded, sibling-only limits
are kernel facts. Withdrawals (Op 7) are unchanged.

### 6.3 Compiled backward safety and forward cranks (two files, `#200`)

These two files are about the compiled Core handlers, not about `CoreWorld`. They add three backward facts and
narrow gap **G3** for three opcodes. They do not discharge **G2**.

**[`PromiseCoreBackwardSafety`](Percolator/Verify/PromiseCoreBackwardSafety.lean)** reads one fact out of one run each,
on the netted-trade kit of [`AbstractTradeAndLiqSpecs`](Percolator/Verify/AbstractTradeAndLiqSpecs.lean)
([`tradeCore_handOffImCheck`](Percolator/Verify/AbstractTradeAndLiqSpecs.lean#L993),
[`TradeImOk`](Percolator/Verify/AbstractTradeAndLiqSpecs.lean#L160),
[`Pair`](Percolator/Verify/AbstractTradeAndLiqSpecs.lean#L1044),
[`tradeStage`](Percolator/Verify/AbstractTradeAndLiqSpecs.lean#L1140)):

| Fact | Theorem | Assumed, and what is not concluded |
|---|---|---|
| **Netted trade, opcode 11 with mode byte 4.** A residual that is opened passes opening-trade margin on both portfolios. A hand-off that uses up the rest passes it on its receiver. Since `#342` this is [`TradeImOk`](Percolator/Verify/AbstractTradeAndLiqSpecs.lean#L160): `totalIm <= capital + totalLockedMm + pending posPnl`, not the strict `capital + totalLockedMm` bound | [`handleTrade_bothIm`](Percolator/Verify/PromiseCoreBackwardSafety.lean#L148), through [`tradeNettedCore_flip_bothIm`](Percolator/Verify/PromiseCoreBackwardSafety.lean#L93) and the rule [`NettedFlipIm`](Percolator/Verify/PromiseCoreBackwardSafety.lean#L80) | The run is one of the old text `handleTrade`, which is not deployed. [`handleTradeDsl_iff_old`](Percolator/Verify/TypedTradeDslBridge.lean#L323) carries the result to the deployed `handleTradeDsl` only for input at `ACC_MEM_LO` with the memory of a serialized transaction within `AgaveTxBounds`; the theorem itself allows any input. The layout [`Pair`](Percolator/Verify/AbstractTradeAndLiqSpecs.lean#L1044) of the two portfolios is a hypothesis. An IM check writes stack scratch, so the inequality checked first is concluded at `post` only under `StackRoom` of 320 bytes at the later check ([`BothIm`](Percolator/Verify/PromiseCoreBackwardSafety.lean#L36), [`HandOffIm`](Percolator/Verify/PromiseCoreBackwardSafety.lean#L56)). Opcode 23 is not covered |
| **Liquidation does not loop.** A second `Liquidate` on a leg that carries [`SettledHealthy`](Percolator/Verify/PromiseCoreBackwardSafety.lean#L187) fails | [`handleLiquidate_partial_second_errors_of_post`](Percolator/Verify/PromiseCoreBackwardSafety.lean#L696) | `SettledHealthy` is a **hypothesis** about the state the second attempt runs on. It is not derived from the post-state of a first liquidation |
| **Winner payout, no double claim (`#202`).** `ClaimResolved` credits exactly `resolvedPayout` (`posPnl * resolvedNum / resolvedDen`) to the capital read at `post`, through the final dust sweep. At `post` the claimed leg `i` has `posPnl = 0` and `resolvedPayout = 0` | [`handleClaimResolved_exact_payout`](Percolator/Verify/PromiseCoreBackwardSafety.lean#L858) | Layout `PFrame` and 8 bytes of stack at the parsed state are hypotheses. Both `#202` conjuncts come from [`handleClaimResolved_spec`](Percolator/Verify/AbstractTradeAndLiqSpecs.lean#L843), where [`sweepResolvedDust_preserves_pfl`](Percolator/Verify/AbstractTradeAndLiqSpecs.lean#L423) keeps the header and all 8 legs. They are facts about `post` of this one run: no second `ClaimResolved` run is modelled |

**Op 14 contract.** Start with [`permissionless`](Percolator/Verify/PromiseWindDown.lean#L248).
An active, live market with a stale oracle can enter wind-down without any signature.
The [wind-down action](Percolator/Core/SimpleOps.lean) supplies the code and the functional contract.
[`allowed`](Percolator/Verify/PromiseWindDown.lean#L20) reduces its two queries to permission, layout and staleness.
The [SDK verifier](https://github.com/aeyakovenko/lean-svm/blob/3b6a6e2f50d8d032d5454d576581fc10a0bb4371/LeanSVM/Verify/QueryByte.lean) proves the checks on both sides of the clock
read and the single status-byte update.
[`windDown_refines`](Percolator/Verify/RefineWindDown.lean#L101) proves that serialized `Core.dispatch` succeeds exactly when the contract
is enabled, for any writable flags and signer list. It requires `LocalTxSetup` with at least
one account and distinct keys, a nonempty
instruction and the wind-down tag. It proves equality of the entire committed account database,
including padding, rollback on failure and removal of a writable zero-lamport account.
The [SDK store proof](https://github.com/aeyakovenko/lean-svm/blob/3b6a6e2f50d8d032d5454d576581fc10a0bb4371/LeanSVM/Verify/HandlerStore.lean) supplies the serialized bytes.
The [SDK transaction proof](https://github.com/aeyakovenko/lean-svm/blob/3b6a6e2f50d8d032d5454d576581fc10a0bb4371/LeanSVM/Verify/HandlerContract.lean) handles commit and rejection.
This result concerns the Lean entrypoint. The certified binary has separate replay requirements.

**[`PromiseCoreWindDownFwd`](Percolator/Verify/PromiseCoreWindDownFwd.lean)** is forward. Over any chain and any
`LocalTxSetup`, with premises only about the account database, the instruction bytes, the meta list and the signer list,
compiled `Core.dispatch` returns `.ok` and the committed accounts are described.

| Opcode | Theorem | Premises | Conclusion | Not proved |
|---|---|---|---|---|
| 14 `StartWindDown` | [`op14_startWindDown_constructive`](Percolator/Verify/RefineWindDown.lean#L111) | Program-owned active market with `lastOracleSlot + maxStaleness < slot`. Funded writable slots. Empty signer list | `.ok`, a `ProgramAgaveStep`, and the committed market differs only in `status = STATUS_WINDDOWN` ([`permissionless`](Percolator/Verify/PromiseWindDown.lean#L248)) | — |
| 16 `ResolveMarket` | [`op16_resolveMarket_constructive`](Percolator/Verify/PromiseCoreWindDownFwd.lean#L416) | Program-owned DEX and a wind-down market linked to it with zero open interest, raw basis and active legs, and **`totalPosPnl ≠ 0`**. Funded writable slots. Empty signer list | An `ExitStep` that writes only the market, whose record becomes [`resolved`](Percolator/Verify/PromiseCoreWindDownFwd.lean#L339) | The `totalPosPnl = 0` branch, which also runs the dust and orphan sweep of `sweepResolvedDust` |
| 19 `CloseAccount` | [`op19_closeAccount_constructive`](Percolator/Verify/PromiseCoreWindDownFwd.lean#L54) | Flat portfolio with zero capital and zero margin totals, its stored owner signs, a distinct writable recipient, no lamport overflow | `.ok`, a `ProgramAgaveStep`, commit deletes the portfolio and adds its balance to the recipient | The owner-as-recipient form is out of scope (`LocalTxSetup` requires distinct keys) |

Each theorem is instantiated on a concrete chain:
[`startWindDown_witness`](Percolator/Verify/PromiseCoreWindDownFwd.lean#L289),
[`closeAccount_witness`](Percolator/Verify/PromiseCoreWindDownFwd.lean#L309) and
[`resolveMarket_witness`](Percolator/Verify/PromiseCoreWindDownFwd.lean#L746). The three theorems share one routing
lemma, [`dispatch_route`](Percolator/Verify/RefineWindDown.lean#L31).

**Still open for Core in G3 after §6.5 and §6.6:** liquidation, a withdrawal from a portfolio with an active leg, an
opening trade, and Ops 14 and 16 are not composed into a wind-down sequence.

### 6.4 Core write footprints: oracle-field frame and buffer provenance (two files plus `WaveHandlers`, `#139`, `#178` / `#182`)

These files bound what a successful compiled `Core.dispatch` can write to a `Market` account (`#203` ask 3 folded
earlier leaves into `PromiseCoreKernelFootprints` and `PromiseCoreMatcherFootprints`, and `#219` Cut 1 derived all
21/21 handler-level and dispatch-level field frames directly from `WaveHandlers` in `PromiseCoreWaveHandlersLiq`,
deleting `PromiseCoreFullFrame`). Every statement is a frame fact read out of one successful run. None says anything
about the values written, and none discharges **G2**.

**Kernel walls and prep loop.**
[`PromiseCoreKernelFootprints`](Percolator/Verify/PromiseCoreKernelFootprints.lean) bounds each settlement kernel,
`tradeCore` (modes 0 to 3) and `tradeNettedCore` by a write wall above the caller's stack pointer and a stack budget.
The market part of a wall is [`SolventW`](Percolator/Verify/PromiseCoreKernelFootprints.lean#L51) (outside `buffer`,
`cumBadDebtPaid`, and the four oracle fields) or [`BankruptW`](Percolator/Verify/PromiseCoreKernelFootprints.lean#L54)
(adding `buffer` and `cumBadDebtPaid`, still outside the four oracle fields). The `TradeWithMatcher` prep loop stays
inside its wall and yields `EntM` ([`prep_mkt`](Percolator/Verify/PromiseCoreKernelFootprints.lean#L433)). A wall is an
upper bound on the written bytes, not the exact field list; placement inside serialized slots happens in
`PromiseCoreWaveHandlers*`.

**Op 23.** The matcher CPI leaves the caller's stack and the data of every account except the matcher context
unchanged for an **arbitrary** CPI handler
([`invokeMatcher_bundle_frame`](Percolator/Verify/PromiseCoreWaveHandlersTradeMatcher.lean#L690)).
[`PromiseCoreMatcherFootprints`](Percolator/Verify/PromiseCoreMatcherFootprints.lean) provides the shared
post-prep slot bundle frame and header preservation lemma
[`prep_slots`](Percolator/Verify/PromiseCoreMatcherFootprints.lean#L28) consumed by
[`twm_mid`](Percolator/Verify/PromiseCoreWaveHandlersTradeMatcher.lean#L934).

**Headlines (21 of 21 opcodes).** In [`PromiseCoreWaveHandlersLiq`](Percolator/Verify/PromiseCoreWaveHandlersLiq.lean),
[`core_handler_kept`](Percolator/Verify/PromiseCoreWaveHandlersLiq.lean#L1416) combines all 21 `HandlerKept w o`
obligations (derived alongside `StepFacts` in the `WaveHandlers` step proofs), and
[`core_dispatch_market_fields_kept`](Percolator/Verify/PromiseCoreWaveHandlersLiq.lean#L1457) lifts them through
`Core.dispatch`: for a serialized transaction on which `Core.dispatch` succeeds and a `w.progId`-owned `Market`
account at key `k` that exists before it ([`IsMktAcct`](Percolator/Verify/TypedChainComposition.lean#L163)), the
account remains `IsMktAcct` with the fields `opKept ix o` unchanged, or (only when `ix[0] = 19`, `CloseAccount`)
may be retired (`byteArrayRead ix 0 = 19 ∧ IsRetiredAcct w.progId a'`).

| Fields kept | Theorem (21 of 21 opcodes) | Opcodes where the field may change |
|---|---|---|
| `markPrice`, `lastOracleSlot`, `kLong`, `kShort` (`#139`) | [`core_dispatch_oracle_field_frame_21`](Percolator/Verify/PromiseCoreWaveHandlersLiq.lean#L1482) | 4 (`UpdateOracle`); **`Liquidate` covered in both modes** |
| `cumBadDebtPaid` (`#178` / `#182`) | [`core_dispatch_nonbankrupt_preserves_cumBadDebtPaid_21`](Percolator/Verify/PromiseCoreWaveHandlersLiq.lean#L1495) | 13 (`ClearDeadLeg`) and mode-0 `Liquidate` (`ix[1] ≠ 1`); **mode-1 `Liquidate` takeover covered** |
| `buffer` (`#178` / `#182`) | [`core_dispatch_nonbankrupt_preserves_buffer_21`](Percolator/Verify/PromiseCoreWaveHandlersLiq.lean#L1507) | 13, 16, 17, 24, 25 and mode-0 `Liquidate` (`ix[1] ≠ 1`); **mode-1 `Liquidate` takeover covered** |

- All 21 opcodes are covered: `Liquidate` (opcode 12) is covered in both modes for the oracle fields, and in mode 1
  (takeover, `ix[1] = 1`) for `cumBadDebtPaid` and `buffer`. Nothing is proved about a mode-0 `Liquidate` or opcode 13
  keeping `cumBadDebtPaid` or `buffer` when no shortfall arises, nor about the values written on excluded opcodes.
- Assumed: the `HandlerPres` premises with `TxVaultScope` (`AgaveTxBounds`, `w.Inv c`, `CpiPolicyAgave w.progId hCpi`,
  `Token2022NoOwnerEscalation w.progId hCpi`, `ExtendedSignerOk` and `w.TxVaultScope`), so these 21-opcode headlines
  assume a `TypedWorld` satisfying `w.Inv c` (unlike the removed 20-opcode wall headlines).
- Each kept field is a typed `Market` projection (`markPrice`, `lastOracleSlot`, `kLong`, `kShort`, `cumBadDebtPaid`,
  `buffer`). Accounts created by the transaction are not covered; for every opcode `ix[0] ≠ 19` retirement is ruled out
  and `IsMktAcct w.progId a'` holds unconditionally.

### 6.5 Core kernel forward layer and the reduce-only `Trade` (two files, `#199`)

These two files are forward: they conclude that compiled code **succeeds** (`#203` ask 2 folded the earlier five
leaves into them and extended the close from full to partial reduces).

[`PromiseCoreKernelFwd`](Percolator/Verify/PromiseCoreKernelFwd.lean) proves success of the leg kernels from typed
premises, each with its typed post-state, write footprint and stack bound:
[`freeLegIfEmpty_fwd`](Percolator/Verify/PromiseCoreKernelFwd.lean#L59),
[`syncLegMargins_fwd`](Percolator/Verify/PromiseCoreKernelFwd.lean#L215) (side conditions
[`SyncFits`](Percolator/Verify/PromiseCoreKernelFwd.lean#L82)),
[`settleAndRefreshLeg_fwd`](Percolator/Verify/PromiseCoreKernelFwd.lean#L251) (a settled leg),
[`debitLegRaw_fwd`](Percolator/Verify/PromiseCoreKernelFwd.lean#L355),
[`findLegLoop_fwd`](Percolator/Verify/PromiseCoreKernelFwd.lean#L698) (first hit),
[`bilateralReduceCore_fwd`](Percolator/Verify/PromiseCoreKernelFwd.lean#L623) (a reduce by `0 < qty ≤ rawBasis` on each
side, partial or full, on unreduced sides),
[`deriveAdl_fwd`](Percolator/Verify/PromiseCoreKernelFwd.lean#L894) (any `(oi, raw)`, including ADL-reduced sides),
[`bilateralReduceCore_full_close_fwd`](Percolator/Verify/PromiseCoreKernelFwd.lean#L1037) and
[`bilateralReduceCore_full_close_sweeps_zero_cap`](Percolator/Verify/PromiseCoreKernelFwd.lean#L1127) (`#236`/`#237`:
full close on either side with no `oi = raw` or counterparty-remainder `legCloseCap > 0` premise, auto-sweeping a
0-cap counterparty residual to `rawBasis = 0`, `side = SIDE_FLAT`, `lockedMm = 0` and `rawBasisShort - LS.rawBasis` in
the same instruction; instantiated on `(4,4,1)` vs `(4,6,3)` at `qty = 1` in
[`witness_236_adl_full_close`](Percolator/Verify/PromiseCoreKernelFwd.lean#L1174)),
[`applyExecSpread_fwd`](Percolator/Verify/PromiseCoreKernelFwd.lean#L740)
(the unclamped spread, both directions) and [`payer_gate`](Percolator/Verify/PromiseCoreKernelFwd.lean#L861) (the IM
gate of a payer with no open slot). [`handleTrade_wire`](Percolator/Verify/PromiseCoreTradeFwd.lean#L115) shows that a
six-account mode-1 `Trade` meeting [`TradeWire`](Percolator/Verify/PromiseCoreTradeFwd.lean#L85) passes every account,
signer, owner, magic and link check and reaches `tradeCore` in a
[`Staged`](Percolator/Verify/PromiseCoreTradeFwd.lean#L38) state.

**Headline.** [`core_dispatch_bilateral_reduce_close_exists`](Percolator/Verify/PromiseCoreTradeFwd.lean#L403): over any
chain and `LocalTxSetup` of the six `Trade` accounts meeting `TradeWire` and
[`ReduceHyps`](Percolator/Verify/PromiseCoreTradeFwd.lean#L234), compiled `Core.dispatch` returns `.ok`, the transaction
is an `ExitStep` confined to the DEX, the market and the two portfolios, and the committed market is
[`bilatMkt`](Percolator/Verify/PromiseCoreKernelFwd.lean#L619) (each side loses `qty`, `activeLegs` drops by one per leg
closed in full). The run's post-state is [`Reduced`](Percolator/Verify/PromiseCoreTradeFwd.lean#L260): each leg slot is
zeroed iff it was closed in full and is its exact reduced record otherwise, and both headers are exact, spread included.
No premise is an execution fact. The execution price may differ from the mark, which is the off-mark close of `#199`:
[`partial_witness`](Percolator/Verify/PromiseCoreTradeFwd.lean#L484) instantiates every premise on a concrete chain (a
partial off-mark reduce). The kernel step is
[`tradeCore_close_fwd`](Percolator/Verify/PromiseCoreTradeFwd.lean#L277).

- Scope, all premises of `TradeWire` and `ReduceHyps`: mode byte `1`, exactly six accounts, an 18-byte instruction,
  both legs the first match of the market and settled (`entryK = k`, `posPnl = 0`), unreduced sides
  (`oi = rawBasis`, no ADL), `0 < qty ≤ rawBasis` on each side, and the `SyncFits` no-wrap bounds.
- **Off the mark the spread payer's own leg must be closed in full**
  ([`PayerOk`](Percolator/Verify/PromiseCoreTradeFwd.lean#L225)), while the receiver may close partially. An off-mark
  reduce whose payer keeps an open leg is **not proved**.
- **Not proved:** whole-dispatch ADL-reduced trades (the kernel step `bilateralReduceCore` with either side closing in
  full IS proved above), unsettled legs, the clamped spread, an opening trade, modes 0, 2, 3 and 4, and
  `TradeWithMatcher` (23).
- The portfolios are not read back from the committed chain. `Reduced` is a statement about the run's post-state.

### 6.6 Core leg cranks and the flat withdrawal, forward (two files, `#200` G3)

Both files are forward, over any chain and `LocalTxSetup`, with premises only about chain account bytes, the
instruction bytes, the meta list and the signer policy. Each conclusion is an `ExitStep` of `Core.dispatch` plus
records of the **committed** chain.

**[`PromiseCoreCranksFwd`](Percolator/Verify/PromiseCoreCranksFwd.lean)**, on the shared account prefix
[`CrankWire`](Percolator/Verify/PromiseCoreCranksFwd.lean#L88) (DEX, market and portfolio writable, owners, sizes,
magics, DEX links, and leg slot `i` the first active slot of the market):

| Opcode | Theorem | Scope | Not proved |
|---|---|---|---|
| 10 `RefreshLeg` | [`op10_refreshLeg_constructive`](Percolator/Verify/PromiseCoreCranksFwd.lean#L541) | A settled leg (`posPnl = 0`, `entryK` at the side index when open) of an active or wind-down market. The header margins are re-derived and a releasable flat leg is zeroed | The two-byte instruction (explicit flag `0`, bankrupt probe `2`). Only the one-byte form is proved |
| 13 `ClearDeadLeg` | [`op13_clearDeadLeg_constructive`](Percolator/Verify/PromiseCoreCranksFwd.lean#L471) | A settled open leg whose side has **zero open interest**, in an active or wind-down market. The leg's whole lock returns to capital and the slot is zeroed | The zero-`legCloseCap` branch with open interest left, a wind-down side with open interest left, an unsettled leg |
| 17 `ClaimResolved` | [`op17_claimResolved_constructive`](Percolator/Verify/PromiseCoreCranksFwd.lean#L608) | A flat winner (`posPnl > 0`) of a resolved market under [`ClaimFits`](Percolator/Verify/PromiseCoreCranksFwd.lean#L593): the payout is funded and fits, and **strictly `posPnl < totalPosPnl`**. `capital` gains exactly `resolvedPayout` | The claim with `posPnl = totalPosPnl`, which runs the dust sweep |

[`refresh_witness`](Percolator/Verify/PromiseCoreCranksFwd.lean#L784),
[`clear_witness`](Percolator/Verify/PromiseCoreCranksFwd.lean#L792) and
[`claim_witness`](Percolator/Verify/PromiseCoreCranksFwd.lean#L801) instantiate all premises on concrete chains.

**[`PromiseCoreFlatWithdrawFwd`](Percolator/Verify/PromiseCoreFlatWithdrawFwd.lean).**
[`op7_flat_withdraw_exists`](Percolator/Verify/PromiseCoreFlatWithdrawFwd.lean#L608): under
[`FlatReady`](Percolator/Verify/PromiseCoreFlatWithdrawFwd.lean#L44), `Core.dispatch` on `WithdrawCollateral` (opcode 7)
commits an `ExitStep`. The portfolio `capital` and the `Dex` `totalCapital` and `vaultBalance` drop by `amt`, the vault
token account pays exactly `amt` to the destination token account, and every key outside `[dex, pfl, destTok, vault]`
keeps its account. [`op7_flat_withdraw_witness`](Percolator/Verify/PromiseCoreFlatWithdrawFwd.lean#L673) is one concrete
chain.

- **Flat only**: seven accounts with no trailing market accounts, so `active = 0` in all eight leg slots. A
  withdrawal from a portfolio with an active leg has no forward theorem.
- **Classic SPL Token only.** The Token-2022 arm is not covered.
- Premises besides `0 < amt ≤ capital`: the handler's margin guard `totalIm ≤ capital - amt + totalLockedMm`
  (wrapping `UInt64` arithmetic, as compiled), `amt ≤ vaultBalance`, `amt ≤ totalCapital` and
  `capital - amt + totalLockedMm < 2^64`.
- Nothing proves that `destTok` is owned by `owner`: the handler does not check it. Only the five listed words are
  pinned. The other bytes of the four dirty accounts are not described.

### 6.7 `WaveHandlers`: all 21 handler obligations (eight files, `#200` G1)

[`core_wave_handlers`](Percolator/Verify/PromiseCoreWaveHandlersLiq.lean#L1420) proves `WaveHandlers w` for **every**
`TypedWorld`, with no hypothesis: each of the 21 compiled Core handlers satisfies `HandlerPres`, that is, from `w.Inv c`
a successful run on a serialized transaction commits to a chain with `w.Inv`, `w.Frozen` and the vault ledger
inequalities of `StepFacts`. Along the same symbolic executions, the eight handler modules also establish `HandlerKept`
for the 21-opcode field frames (§6.4).

| Family | Opcodes | Theorem | File |
|---|---|---|---|
| `simple` | 0, 2, 4, 5, 14, 16, 19, 22 | [`nonVault_handlerBoth`](Percolator/Verify/PromiseCoreWaveHandlersLiq.lean#L1403) | [`PromiseCoreWaveHandlersSimple`](Percolator/Verify/PromiseCoreWaveHandlersSimple.lean) |
| `vault` | 6, 7, 8, 9, 21, 24, 25 | [`vaultOpsKept`](Percolator/Verify/PromiseCoreWaveHandlersVault.lean#L403) | [`PromiseCoreWaveHandlersVault`](Percolator/Verify/PromiseCoreWaveHandlersVault.lean) |
| `trade` | 10, 17 | [`refreshLeg_both`](Percolator/Verify/PromiseCoreWaveHandlersTrade.lean#L752), [`claimResolved_both`](Percolator/Verify/PromiseCoreWaveHandlersTrade.lean#L1259) | [`PromiseCoreWaveHandlersTrade`](Percolator/Verify/PromiseCoreWaveHandlersTrade.lean) |
| `trade` | 13 | [`clearDeadLeg_both`](Percolator/Verify/PromiseCoreWaveHandlersTrade.lean#L1507) | same |
| `trade` | 11 (`Trade`, modes 0 to 4) | [`trade_both`](Percolator/Verify/PromiseCoreWaveHandlersTradeCore.lean#L932) | [`PromiseCoreWaveHandlersTradeCore`](Percolator/Verify/PromiseCoreWaveHandlersTradeCore.lean) |
| `trade` | 23 (`TradeWithMatcher`) | [`tradeWithMatcher_both`](Percolator/Verify/PromiseCoreWaveHandlersTradeMatcher.lean#L1278) | [`PromiseCoreWaveHandlersTradeMatcher`](Percolator/Verify/PromiseCoreWaveHandlersTradeMatcher.lean) |
| `trade` | 12 (`Liquidate`, mode 0 with zero fee and mode 1 with zero or positive fee, SPL Token v1 or Token-2022) | [`liquidate_both`](Percolator/Verify/PromiseCoreWaveHandlersLiq.lean#L1373) | [`PromiseCoreWaveHandlersLiq`](Percolator/Verify/PromiseCoreWaveHandlersLiq.lean) on [`PromiseCoreWaveHandlersLiqFee`](Percolator/Verify/PromiseCoreWaveHandlersLiqFee.lean) |
| all | 21 of 21 | [`core_handler_kept`](Percolator/Verify/PromiseCoreWaveHandlersLiq.lean#L1416), [`core_wave_handlers`](Percolator/Verify/PromiseCoreWaveHandlersLiq.lean#L1420) | [`PromiseCoreWaveHandlersLiq`](Percolator/Verify/PromiseCoreWaveHandlersLiq.lean) |

How the pieces fit:

- [`PromiseCoreWaveHandlers`](Percolator/Verify/PromiseCoreWaveHandlers.lean) holds the commit kit
  ([`stepFacts_core`](Percolator/Verify/PromiseCoreWaveHandlers.lean#L212): a committed run satisfies `StepKept` when
  every account outside a dirty key set keeps owner and bytes and each dirty key has a `DirtyOK` certificate, paired
  with `MktsRel` inside `StepBoth` / `HandlerBoth`) and the foreign-account frame
  [`core_dispatch_foreign_kept`](Percolator/Verify/PromiseCoreWaveHandlers.lean#L426).
- [`PromiseCoreWaveHandlersTrade`](Percolator/Verify/PromiseCoreWaveHandlersTrade.lean) has the three-account commit
  lift [`dmpStep`](Percolator/Verify/PromiseCoreWaveHandlersTrade.lean#L444), the dex and market clause
  [`DM`](Percolator/Verify/PromiseCoreWaveHandlersTrade.lean#L158) (carrying `keptOf`, `InsRel`, `BufRel` and DEX
  bucket changes) and the shared ledger tail
  [`commit_quad_tail`](Percolator/Verify/PromiseCoreWaveHandlersTrade.lean#L204).
- [`PromiseCoreWaveHandlersTradeCore`](Percolator/Verify/PromiseCoreWaveHandlersTradeCore.lean) defines the trade
  relation [`TR`](Percolator/Verify/PromiseCoreWaveHandlersTradeCore.lean#L70) (dex and market clauses, each portfolio
  keeps its header identity and carries `totalLockedMm = Σ legLock`), proves that `tradeCore` in modes 0 to 3 and
  `tradeNettedCore` keep it ([`tradeCore_pres`](Percolator/Verify/PromiseCoreWaveHandlersTradeCore.lean#L589),
  [`tradeNettedCore_pres`](Percolator/Verify/PromiseCoreWaveHandlersTradeCore.lean#L614)), and lifts it through
  `commitTx` for a dex, a market and two portfolio slots of any bundle
  ([`quadStep_of_slots`](Percolator/Verify/PromiseCoreWaveHandlersTradeCore.lean#L702), used by opcodes 11 and 12).
- [`PromiseCoreWaveHandlersTradeMatcher`](Percolator/Verify/PromiseCoreWaveHandlersTradeMatcher.lean) runs the handler
  through the matcher CPI ([`twm_mid`](Percolator/Verify/PromiseCoreWaveHandlersTradeMatcher.lean#L934), sharing
  `prep_slots` of §6.4), keeps `TR` across the settle loop for every offered market
  ([`settle_rel`](Percolator/Verify/PromiseCoreWaveHandlersTradeMatcher.lean#L110),
  [`tail_rel`](Percolator/Verify/PromiseCoreWaveHandlersTradeMatcher.lean#L293)) and commits with
  [`matcherStep`](Percolator/Verify/PromiseCoreWaveHandlersTradeMatcher.lean#L228). The matcher-context slot is fully
  dirty: it is shown not program-owned, not the vault token account, and too short for or without the magic of a program
  record.
- [`PromiseCoreWaveHandlersLiq`](Percolator/Verify/PromiseCoreWaveHandlersLiq.lean) executes `handleLiquidate` once for
  both modes ([`liq_body`](Percolator/Verify/PromiseCoreWaveHandlersLiq.lean#L604),
  [`liq_takeover`](Percolator/Verify/PromiseCoreWaveHandlersLiq.lean#L1143)). The fee paths commit through
  [`liq_fee_commit`](Percolator/Verify/PromiseCoreWaveHandlersLiqFee.lean#L429): for SPL Token v1 the balances move by
  the fee and a debit of the tracked vault forces slot 0 to be the tracked dex, for Token-2022 the vault slot is
  Token-2022-owned and therefore not the tracked SPL v1 vault.

Corollaries with the `WaveHandlers` premise discharged internally: in
[`PromiseCoreWaveHandlersLiq`](Percolator/Verify/PromiseCoreWaveHandlersLiq.lean),
[`core_compiled_trace_preserves_globalInv`](Percolator/Verify/PromiseCoreWaveHandlersLiq.lean#L1517) and
[`core_compiled_trace_no_unauthorized_outflow`](Percolator/Verify/PromiseCoreWaveHandlersLiq.lean#L1536); in
[`PromiseCoreMultiDex`](Percolator/Verify/PromiseCoreMultiDex.lean),
[`two_dex_solvency_compose`](Percolator/Verify/PromiseCoreMultiDex.lean#L169) (§6.2); in
[`PromiseCoreCompiledBridge`](Percolator/Verify/PromiseCoreCompiledBridge.lean) and
[`PromiseCoreFlatExit`](Percolator/Verify/PromiseCoreFlatExit.lean), the `WaveHandlers`-free trace theorems of §4.3;
and the compiled six-program and certified Core traces of §7.4.

What this does **not** give:

- `HandlerPres` is a **backward** statement about successful runs. It says nothing about which transactions
  succeed (**G3**), and it is not a refinement of `CoreStep` (**G2**).
- Its own premises remain: `AgaveTxBounds`, `CpiPolicyAgave`, `Token2022NoOwnerEscalation`, `ExtendedSignerOk` and
  `VaultSeedScope`, and the `TypedWorld` assumptions of §9.
- `w.Inv` is the invariant of `TypedChainComposition`: `DexBucketsConserved`, an initialized SPL Token v1 vault
  account with the dex's mint, the vault PDA as owner, no delegate and no close authority whose amount covers the
  ledger `vaultBalance`, `MktGlobalInv` for every market and `PflMmExact` for every portfolio of the dex. It contains
  no price-dependent solvency claim.
- For `Liquidate`, no fact about slot 8 (the liquidator's owner) is derived: its signer and owner checks are stepped
  over, `StepFacts` does not depend on them.
- Opcode 12 is covered in the field frames of §6.4 in both modes for the four oracle fields, and in mode 1 (takeover)
  for `cumBadDebtPaid` and `buffer`.
- The Token-2022 trace interface `Token2022HandlerPres` (**G11**) is a different obligation and stays open.

### 6.8 A market's insurance and buffer

`PromiseCoreMktInsLaw` derived how each Core opcode may change a market's insurance and buffer, and share conservation
over histories from it. It was stated on the old Insurance ledger and went with the old Insurance proofs (`#272`). What
Core promises about a market's insurance and buffer is on Core's own pages ([`Core/Audit`](Percolator/Core/Audit)). The
value of a share over a history is not proved again yet (§7.5).
### 6.9 Linked insurance and buffer debits

[`insurance_draw`](Percolator/Verify/PromiseCoreDebitFwd.lean#L50) and [`buffer_draw`](Percolator/Verify/PromiseCoreDebitFwd.lean#L51) check by definitional equality that
Core opcodes 9 and 25 share the same computation. [`reaches_transfer`](Percolator/Verify/PromiseCoreDebitFwd.lean#L272) checks the
signer, accounts, authorities and positive amount. All three debit guards are on the Core entry state.
The proof shows that each earlier write preserves the later reads, the mint decimals and the vault bump.
[`dispatch_paid`](Percolator/Verify/PromiseCoreDebitFwd.lean#L421) runs the [signed classic SPL transfer](https://github.com/aeyakovenko/lean-svm/blob/3b6a6e2f50d8d032d5454d576581fc10a0bb4371/LeanSVM/Verify/ConstructiveAuto.lean)
with the vault PDA as both source and authority. [`invoke`](Percolator/Verify/PromiseCoreDebitFwd.lean#L959) proves that the caller
gets success, valid writeback and zero additional data allocation. The [SDK frame proof](https://github.com/aeyakovenko/lean-svm/blob/3b6a6e2f50d8d032d5454d576581fc10a0bb4371/LeanSVM/Verify/CpiSlotEffect.lean)
uses the refreshed memory after the transfer for the final direct-write check.
The [callee layout](https://github.com/aeyakovenko/lean-svm/blob/3b6a6e2f50d8d032d5454d576581fc10a0bb4371/LeanSVM/Verify/CalleeEntry.lean) comes from the actual nested invocation. The SDK
[recovers the caller certificates](https://github.com/aeyakovenko/lean-svm/blob/3b6a6e2f50d8d032d5454d576581fc10a0bb4371/LeanSVM/Verify/CalleeSlots.lean) for source, mint and destination
from resolution and the existing slot checks. These supply the uniqueness and original
data lengths needed to carry the checks across the three debit writes.

[`linked_core_cash`](Percolator/Verify/PromiseLinkedCoreCpi.lean#L302) reads the four cash changes out of a linked call.

### 6.10 Checked contracts

For fixed-size accounts, the [SDK bridge](https://github.com/aeyakovenko/lean-svm/blob/3b6a6e2f50d8d032d5454d576581fc10a0bb4371/LeanSVM/Verify/HandlerCertified.lean) derives the commit
bounds from the initial layout and the validated contract. Both checked ABIs cover successful
commit and nonzero rejection at the actual entry stack. Every halting execution has the success
bit and persistent accounts used in the transaction trace. This requires a checked artifact,
runtime obligations for the serialized input, and an aligned stack pointer with 41 bytes
evidence remains separate.

## 7. Layer 3: companion and six-program promises

### 7.1 LP exit games, vault and insurance

**[`PromiseLpExitGame`](Percolator/Verify/PromiseLpExitGame.lean)** is a small model of one LP leaving a share pool through the queued-exit path
([`Lp`](Percolator/Verify/PromiseLpExitGame.lean#L69), [`attempt`](Percolator/Verify/PromiseLpExitGame.lean#L87)). It now separates **two relies on everybody else, with
two guarantees**:

| Rely | Clauses | Theorem | Guarantee |
|---|---|---|---|
| Progress rely [`ProgressEnv`](Percolator/Verify/PromiseLpExitGame.lean#L99) | (1) nobody else changes this LP's receipt; (2) the timer never moves backwards; (3) nobody adds open initial margin (the matcher is armed reduce-only); (4) nobody burns below this LP's shares. `cash` and `front` are unconstrained | [`queued_exit_bounded_under_losses`](Percolator/Verify/PromiseLpExitGame.lean#L284) | Starting from `.idle`, every play of at least `delay + 3` owner attempts ends withdrawn, within that many charged attempts, paying **at most** the request-time cap (an already-queued state with timer `wait` needs `wait + 1` when `im = 0`, or `wait + 2` when `im > 0`, its `rank`). **No payout floor is claimed** |
| Value rely [`ValueEnv`](Percolator/Verify/PromiseLpExitGame.lean#L108), an alias of [`Env`](Percolator/Verify/PromiseLpExitGame.lean#L105) | `ProgressEnv` plus (5) no dilution: `cash` per share never falls | [`queued_exit_bounded_and_fair`](Percolator/Verify/PromiseLpExitGame.lean#L272) | The same bounded exit, **and** the payout is at least the starting pro-rata cash claim |

Realized trading losses and insurance fronting draws are admissible moves of the progress rely
([`progressEnv_of_loss`](Percolator/Verify/PromiseLpExitGame.lean#L188)): the exit stays bounded under them, but a loss can shrink the payout,
down to zero. They are excluded by clause 5, so the value floor holds only when no such loss occurs. The
bounded-exit contract is proved once for any rely at least as strong as `ProgressEnv`
([`contractOf`](Percolator/Verify/PromiseLpExitGame.lean#L194)) and never uses no-dilution. In both games the model's `derisk` attempt sets open
margin to zero: **that a reducing fill is available is assumed, not proved** (it needs a willing counterparty).

**Insurance.** The promises about the insurance and buffer pools are on their own pages, see §7.5.
### 7.2 Governance, incentives, reward, oracles and matchers

[`PromiseGovernanceAndIncentives`](Percolator/Verify/PromiseGovernanceAndIncentives.lean) and [`PromiseRewardAndOracles`](Percolator/Verify/PromiseRewardAndOracles.lean) are **bundles**. Each promise is one
theorem whose statement is the literal conjunction of Layer 0 theorems, so auditing a bundle means reading the
conjunct list in its docstring. Every conjunct that names a handler is a backward spec.

| Bundle | Where | Contents |
|---|---|---|
| [`gov_lock_vote_unlock_promise`](Percolator/Verify/PromiseGovernanceAndIncentives.lean#L150) | Governance | Lock, vote, unlock, close specs plus the escrow exit game [`gov_vote_then_full_exit`](Percolator/Verify/PromiseGovernanceAndIncentives.lean#L96); the only **token** CPIs are the lock and unlock transfers |
| [`gov_vote_weight_and_veto_sound`](Percolator/Verify/PromiseGovernanceAndIncentives.lean#L157) | Governance | Vote weight, strict majority, veto threshold |
| [`gov_record_lifecycle_sound`](Percolator/Verify/PromiseGovernanceAndIncentives.lean#L163) | Governance | A vote makes its record at the one address of proposal and voter and calls only the System program; a record cannot be closed while one can still vote |
| [`inc_registry_claim_conserved`](Percolator/Verify/PromiseGovernanceAndIncentives.lean#L170) | Incentives | Issuance caps, receipts, timelocked governance application |
| [reward_module_user_promises](Percolator/Verify/PromiseRewardAndOracles.lean#L26) | RewardModule | Init pins, bid cap, bid/claim checks on parsed accounts, payout arithmetic, Token-2022 extension rejection |
| [oracle_adapter_clamp_promises](Percolator/Verify/PromiseRewardAndOracles.lean#L37) | OracleAdapter | Core Op 4 authority and clamp, adapter pins and staleness |
| [ewma_oracle_clamp_promises](Percolator/Verify/PromiseRewardAndOracles.lean#L45) | EwmaOracle | Step bound, init pre-state checks, after-hours band |
| [matcher_user_promises](Percolator/Verify/PromiseRewardAndOracles.lean#L57) | Matcher | Authority, quote bounds, discount arithmetic |
| [limit_matcher_user_promises](Percolator/Verify/PromiseRewardAndOracles.lean#L63) | LimitMatcher | Owner control, trigger direction, OCO cancel and linked fill decrement |

Scope notes that the bundles themselves state:

- **Governance unlock liveness is a model statement.** [`govExit`](Percolator/Verify/PromiseGovernanceAndIncentives.lean#L45) is an exit
  game on the escrow ledger. `gov_vote_then_full_exit` connects three steps: a vote
  [`Voted`](Percolator/Verify/PromiseGovernanceAndIncentives.lean#L30) `votingEnd s t`, which now requires `s.slot < votingEnd` (the compiled vote
  guard) and so leaves the escrow locked (`t.slot < t.unlockSlot`); an explicit wait
  [`AdvanceSlot`](Percolator/Verify/PromiseGovernanceAndIncentives.lean#L36) `t u` with `u.slot ≥ t.unlockSlot` and nothing else changed; then the
  zero-fee exit of the full principal from `u`. The wait is strictly necessary (`t.slot < u.slot` is a
  conclusion). What the compiled unlock does, and that it
  always works when the lock is over, is [`UnlockCoins.Effect`](Percolator/Governance/Audit/Lock.lean) and
  [`UnlockCoins.Works`](Percolator/Governance/Audit/Lock.lean), and for the whole stake after a wait
  [`gov_staked_voter_exits_after_lock`](Percolator/Verify/PromiseGovIncRewardFwd.lean#L81) (§7.4). They are not linked to this model.
- **"Only token CPIs."** `gov_no_mint_authority_or_treasury` says that init, proposal creation and
  finalization are CPI-free. A lock and an unlock make exactly one call, a transfer by SPL Token
  ([`OneTransfer`](Percolator/Governance/Audit/Lock.lean)). A vote calls only the System program
  ([`Vote.Effect`](Percolator/Governance/Audit/Vote.lean)).
- **Reward claims.** The authorization checks follow the parsed accounts. The pool bound is arithmetic.
- **EwmaOracle.** The init conjunct checks the pre-state only.
- **Incentives "conservation" is an issuance cap.** Rewards are minted against a schedule, not paid from a
  pre-funded pool.
- **OCO partner decrement.** [`limitMatcher_oco_fill_decrement`](Percolator/Verify/PromiseLimitBook.lean#L209)
  derives the exact saturating subtraction from the final quote, for every offer that a successful
  `FillOrders` call answers. The linked order must be another live order of the same market. A partner
  that is used up is deactivated and both links are cleared.
- **Core funding.** [`core_dispatch_funding_cap`](Percolator/Verify/PromiseCoreWaveHandlersSimple.lean#L1041)
  reads price, sign and magnitude at instruction offsets 1, 9 and 10. The nonempty-market bound is
  `distance + magnitude ≤ floor(oldPrice × effectiveBps / 10000)`. The independent
  [`fundingLimit`](Percolator/Verify/AbstractSimpleSpecs.lean#L2203)
  uses the packed rate and elapsed slots capped at ten eight-hour windows. The proof permits
  a flat market to reset only with zero funding. Neither bound establishes feed accuracy.
- Witness: [`gov_exit_witness`](Percolator/Verify/PromiseGovernanceAndIncentives.lean#L120) contains the exact hypotheses of `gov_vote_then_full_exit`
  (so it is not vacuous) and shows that a late vote is refused and that a just-voted escrow is still locked.
- Witness: [`companion_kernels_witness`](Percolator/Verify/PromiseRewardAndOracles.lean#L84) evaluates the pure kernels on concrete values.

### 7.3 Six-program composition

[`PromiseCrossProgram6`](Percolator/Verify/PromiseCrossProgram6.lean) defines one ledger [`Percolator6World`](Percolator/Verify/PromiseCrossProgram6.lean#L26) and six step relations.
The six modules are **Core, the vault, InsuranceModule, RewardModule, GovernanceModule, and
OracleAdapter together with the matchers** (one module). IncentivesModule is not one of the six. The vault is a
module of the model only: its program is not on `main`
([#409](https://github.com/aeyakovenko/percolator-lean/issues/409)).

| Result | Theorem | Kind |
|---|---|---|
| All 30 ordered pairs are rely-guarantee compatible | [`percolator6_pairwise_compatible`](Percolator/Verify/PromiseCrossProgram6.lean#L218) | Model |
| Global safety over any interleaving | [`percolator6_global_safety`](Percolator/Verify/PromiseCrossProgram6.lean#L251) | Model, [`GlobalSafe`](Percolator/Verify/PromiseCrossProgram6.lean#L225) |
| No identity steps | [`percolator6_no_identity_step`](Percolator/Verify/PromiseCrossProgram6.lean#L284) | Model: every step of every module changes state |
| Ten-step trace through all six programs | [`percolator6_trace_witness`](Percolator/Verify/PromiseCrossProgram6.lean#L306) | Witness |
| Generic compiled lifts | [`percolator6_compiled_safety`](Percolator/Verify/PromiseCrossProgram6.lean#L259), [`percolator6_compiled_safety_star`](Percolator/Verify/PromiseCrossProgram6.lean#L268) | **Conditional** on six [`RefinesStutterStep`](Percolator/Verify/AbstractWorld.lean#L287) or [`RefinesStep`](Percolator/Verify/AbstractWorld.lean#L242) (`Star`) hypotheses (`#218` / `#220`), not discharged for the compiled programs (gap **G2**) |

`Percolator6World` is a ledger of 28 natural numbers. Each step is a concrete, amount-/signer-bounded ledger delta with
its guard (ZERO `coreRebalance`, `#220` Stage 1: `userDeposit`, `userWithdraw`, `insDeposit`, `insWithdraw`,
`depositBuffer`, `withdrawBuffer`, `liqFee`, `claimReward`, `chargeFee`, `front`, `repay`, `settlePayout`,
`settleLoser`, `badDebtCover`, `sweepDustToIns`, `sweepDustToFee`, `sweepOrphanIns`, `sweepOrphanBufToFee`,
`sweepOrphanBufToIns`, `tick`, `vaultTradePnl`, plus `VaultStep.cancel`, `InsStep.cancel`), while preserving
`percolator6_no_identity_step`.
**`percolator6_compiled_safety_star` needs one multi-step forward simulation `RefinesStep … (Star …)` per program,
from the compiled program to its model step** (each concrete step maps to zero, one, or finitely many exact model
steps; `percolator6_compiled_safety` keeps the 1-or-0 `RefinesStutterStep` /
[`rg_lifts_multi_compiled_stutter`](Percolator/Verify/AbstractRelyGuarantee.lean#L182) combinator from `#218`).
No file discharges this simulation for the compiled programs any more: `Promise6ProgCompiledRefinement` stood on the old
Insurance proofs and went with them (`#272`, gap **G2**).
### 7.4 Compiled `#200` / `#176` files

These files state run, frame, footprint and invariant-preservation facts. `CoreWorld` refinement stays open (**G2**).
Each file header states what it leaves open.
**Companion backward safety (`#200` items 1, 2, 14):
[`PromiseCompBackwardSafety`](Percolator/Verify/PromiseCompBackwardSafety.lean).** Each theorem reads a fact out of one
successful run. Accounts are the handler's own parse and cursor chain. No layout or CPI-contract premise is taken.

| Fact | Theorem | Premise besides the run |
|---|---|---|
| LimitMatcher `CancelAll` needs the book owner's signature | [`limitMatcher_cancelAll_requires_owner_signer`](Percolator/Verify/PromiseCompBackwardSafety.lean#L13) | None |

**Governance forward exit (`#200` G3):** [`UnlockCoins.Works`](Percolator/Governance/Audit/Lock.lean) says that the owner of an escrow can
always take out any part of its coins when the lock is over, with the accounts and the balances that SPL Token asks
for (`SplTransferFacts`), and [`UnlockCoins.Effect`](Percolator/Governance/Audit/Lock.lean) says what that instruction did.
[`LockCoins.Works`](Percolator/Governance/Audit/Lock.lean) is the same for a lock.
[`gov_staked_voter_exits_after_lock`](Percolator/Verify/PromiseGovIncRewardFwd.lean#L81)
derives the exit of a staked voter from them: wait until the lock is over, then one transaction that only the owner
signs pays the whole stake. The accounts and balances are the premise [`UnlockReady`](Percolator/Verify/PromiseGovIncRewardFwd.lean#L37).

- Nothing proves that the token account that receives the coins is owned by the escrow owner, who chose it and signed.
- Governance Ops 4 and 7 and RewardModule Ops 2 and 3 remain open here.

**Claim dispatch under classic SPL checks (G3).** The result below starts from serialized input with authorization,
account layout, stack and arithmetic premises. The runtime checks apply at the constructed invocation state.
Deriving all those checks from the original accounts and proving ledger commit remain open.

- Incentives Op 3 has whole-operation promises instead: [`Claim.Works`](Percolator/Incentives/Audit/Claim.lean) says that
  an allowed claim succeeds.
- RewardModule Op 4. [`claim_reaches_transfer`](Percolator/Verify/PromiseRewardClaimFwd.lean#L315) reaches the transfer for a positive quote,
  updates the counters including final-claim dust, closes the receipt and refunds its rent.
  [`paying_claim`](Percolator/Verify/PromiseRewardClaimFwd.lean#L442) uses the SDK's transfer inputs and PDA derivation at that state to prove dispatch,
  preservation of those writes, the log and both token balance changes relative to the original input.

**Forward certified-ELF headlines (`#200` item 15, `#206` G6 lift):
[`PromiseCertifiedForward`](Percolator/Verify/PromiseCertifiedForward.lean).**
[`routes_dispatch_ok`](Percolator/Verify/PromiseCertifiedForward.lean#L89) shows that a success of any handler the
target routes to ([`Routes`](Percolator/Verify/PromiseCertifiedForward.lean#L49)) is a success of the target's
`dispatch`. The routes are Core's 21 `LiveOp`s, the 59 companion opcode rows of
[`table`](Percolator/Verify/PromiseCertifiedForward.lean#L37) and `EvilMatcher.handleEvil`: 50 opcode routes over 9
dispatching programs. [`companion_table`](Percolator/Verify/PromiseCertifiedForward.lean#L57)
checks unique opcodes and definitional equality to each companion dispatcher.
[`dispatch_iff_routes`](Percolator/Verify/PromiseCertifiedForward.lean#L67) proves the converse for all 10 targets.
Every successful dispatch has a listed handler with the same post-state. Seven lifts take a
**handler success** to the
checked ELF, which halts with return code `0`, never traps, is deterministic and agrees with the handler post-state on
account memory and host observation ([`certified_handler_forward`](Percolator/Verify/PromiseCertifiedForward.lean#L110),
[`certified_handler_forward_direct`](Percolator/Verify/PromiseCertifiedForward.lean#L119)) or commits exactly its
`commitTx` image ([`certified_handler_forward_commit`](Percolator/Verify/PromiseCertifiedForward.lean#L137),
[`certified_handler_forward_canonical_commit`](Percolator/Verify/PromiseCertifiedForward.lean#L161),
[`certified_handler_forward_replay_commit`](Percolator/Verify/PromiseCertifiedForward.lean#L185),
[`certified_handler_forward_direct_commit`](Percolator/Verify/PromiseCertifiedForward.lean#L213),
[`certified_handler_forward_direct_replay_commit`](Percolator/Verify/PromiseCertifiedForward.lean#L231)).
Section 3 lifts these to protocol traces of the checked Core ELF with **no `WaveHandlers` premise**:
[`CertifiedCoreExec`](Percolator/Verify/PromiseCertifiedForward.lean#L272) bundles a halting, fault-free run of the
checked Core ELF with the assumed cursor-scratch runtime obligations, `StackSpAccAgreement`, `CommitSlotsInAccMem`,
and the transaction-level `typed_of_exec` premises (`AgaveTxBounds`, `CpiPolicyAgave`, `Token2022NoOwnerEscalation`,
`ExtendedSignerOk`, `w.TxVaultScope`). By determinism,
[`certified_core_exec_commit`](Percolator/Verify/PromiseCertifiedForward.lean#L289) identifies the committed chain with
`executeChainTxnWithCpi`, lifting to [`certified_core_exec_typed_step`](Percolator/Verify/PromiseCertifiedForward.lean#L304)
and [`certified_core_exec_6prog_step`](Percolator/Verify/PromiseCertifiedForward.lean#L312). Over any
[`CertifiedCoreTrace`](Percolator/Verify/PromiseCertifiedForward.lean#L320) of checked Core ELF runs and idle steps,
[`certified_core_trace_preserves_globalInv`](Percolator/Verify/PromiseCertifiedForward.lean#L344) and
[`certified_core_trace_no_unauthorized_outflow`](Percolator/Verify/PromiseCertifiedForward.lean#L352) derive `w.Inv`,
frozen authorities and rules, and the five-opcode outflow restriction unconditionally (`core_wave_handlers` of §6.7 is
instantiated internally).

- Every lift starts from a handler success. This file restores no forward-existence theorem.
- The `CheckedArtifact` (or replay certificate with `SourceCorrespondenceOn`), the per-input runtime obligations,
  `CommitSlotsInAccMem` and, for the canonical-stack lift, `StackSpAccAgreement` are hypotheses. None is
  constructed (gap **G6**).

**Token-2022 custody along traces (`#180`, `#200`, `#250`):
[`PromiseToken2022Trace`](Percolator/Verify/PromiseToken2022Trace.lean).** Idle steps keep the Token-2022 invariant
([`tick_preserves`](Percolator/Verify/PromiseToken2022Trace.lean#L71),
[`foreign_preserves`](Percolator/Verify/PromiseToken2022Trace.lean#L87),
[`issuer_preserves`](Percolator/Verify/PromiseToken2022Trace.lean#L94)). In strict mode (`allowKyc = false`) an accepted
collateral mint has no freeze authority and is either a base 82-byte mint or carries none of the 13 denied
extensions ([`collateral_mint_custody_safe`](Percolator/Verify/PromiseToken2022Trace.lean#L109)); in KYC mode
(`allowKyc = true`) `PermanentDelegate` (`ty = 12`) is still unconditionally rejected
([`collateral_mint_kyc_rejects_permanentDelegate`](Percolator/Verify/PromiseToken2022Trace.lean#L126)). The two
`TransferChecked` helpers commit the exact debit, credit, sum, and verbatim TLV bytes `165..size-1` on both 165-byte
base accounts and real 170-byte `ImmutableOwner` ATAs for distinct non-duplicate source/destination slots
(`hSrcDst : src ≠ dst`, from which `hDistinct : b.key src ≠ b.key dst` is derived via `nd`)
([`tokenTransferChecked_token2022_exact_delta`](Percolator/Verify/PromiseToken2022Trace.lean#L207),
[`tokenTransferChecked_token2022_exact_delta_and_tlv`](Percolator/Verify/PromiseToken2022Trace.lean#L200),
[`tokenTransferCheckedSigned_token2022_exact_delta`](Percolator/Verify/PromiseToken2022Trace.lean#L222),
[`tokenTransferCheckedSigned_token2022_exact_delta_and_tlv`](Percolator/Verify/PromiseToken2022Trace.lean#L214)), with
concrete 170-byte `ImmutableOwner` ATA deposit/withdraw witnesses
([`ata170_deposit_cpi_witness`](Percolator/Verify/PromiseToken2022Trace.lean#L434),
[`ata170_withdraw_cpi_witness`](Percolator/Verify/PromiseToken2022Trace.lean#L491)) and honest rejection witnesses for
unsupported `CpiGuard` (`ty = 11`) and `MemoTransfer` (`ty = 8`) accounts
([`ata170_cpiguard_and_memotransfer_reverts`](Percolator/Verify/PromiseToken2022Trace.lean#L550)).
[`Token2022Trace`](Percolator/Verify/PromiseToken2022Trace.lean#L262) embeds in the compiled `ProgramAgaveTrace`
([`Token2022Trace.toAgave`](Percolator/Verify/PromiseToken2022Trace.lean#L267)), and the invariant and custody hold at
the end of every such trace ([`token2022_trace_preserves_globalInv`](Percolator/Verify/PromiseToken2022Trace.lean#L294),
[`token2022_trace_custody`](Percolator/Verify/PromiseToken2022Trace.lean#L314)).

- **The invariant and custody trace theorems (`token2022_trace_preserves_globalInv`, `token2022_trace_custody`) are relative to [`Token2022HandlerPres`](Percolator/Verify/PromiseToken2022Trace.lean#L236)**,
  per-opcode preservation by successful handler runs inside a caller-chosen scope (`Token2022Trace.toAgave` needs no preservation hypothesis). `Token2022HandlerPres` is not discharged (gap **G11**).
  The witness [`witness_trace`](Percolator/Verify/PromiseToken2022Trace.lean#L348) uses the empty scope, where the
  interface is trivial.
- [`IssuerRule`](Percolator/Verify/PromiseToken2022Trace.lean#L67) is a model of the external Token-2022 program on the
  vault token account. It has no permanent-delegate debit (matching the unconditional `PermanentDelegate` rejection at
  `InitDex`), while the link between `IssuerRule` and the mint guard remains a modeling boundary.

**Linked CPI into compiled Core (`#176`): [`PromiseLinkedCoreCpi`](Percolator/Verify/PromiseLinkedCoreCpi.lean).** Every
theorem assumes the registry runs `Core.dispatch` for the invoked program id (`reg pid = some Core.dispatch`).

| Item | Theorem | Extra premise |
|---|---|---|
| A successful CPI ran `Core.dispatch` on the marshalled callee state, the handler named by the caller's opcode byte ran, and the proposed caller memory is the committed writeback of that run | [`linked_core_cpi_run`](Percolator/Verify/PromiseLinkedCoreCpi.lean#L87), [`linked_core_cpi_handler`](Percolator/Verify/PromiseLinkedCoreCpi.lean#L128) | None |
| For `WithdrawInsurance` (9) and `WithdrawBuffer` (25) the amount is at most the cash word of the caller's market account | [`linked_core_withdraw_allowed`](Percolator/Verify/PromiseLinkedCoreCpi.lean#L169) | The layout premises of the call, see the statement |
| Caller words of a writable account before and after the CPI are the callee's words before and after `Core.dispatch` | [`linked_core_slot_words`](Percolator/Verify/PromiseLinkedCoreCpi.lean#L190) | `CpiSlotsGeom` and distinct resolved keys |
| Caller bytes outside the writable account infos are unchanged | [`linked_core_cpi_frame`](Percolator/Verify/PromiseLinkedCoreCpi.lean#L208) | None |

- No theorem constructs a successful CPI. At depth `d = 0` the nested handler rejects every CPI, so the statements
  hold vacuously for the six transfer opcodes there.
- [`linked_core_cash`](Percolator/Verify/PromiseLinkedCoreCpi.lean#L302) proves the four cash changes for opcodes
  8, 9, 24 and 25. The amount is positive, arithmetic is checked, and fronted insurance and status survive.
  It assumes a nonwrapping nine-byte instruction, distinct resolved keys, slot geometry, a writable market
  of sufficient size, Core distinct from Token-2022 and `CpiPolicyAgave` for the nested handler.
  [`linked_core_cash_writeback`](Percolator/Verify/PromiseLinkedCoreCpi.lean#L459) proves the result on the caller side
  of the signed invocation when that info was passed and is Core-owned. [`CashEffect.commit`](Percolator/Verify/PromiseLinkedCoreCpi.lean#L496)
  lifts this to the live account selected by the transaction, via [`commitEffect`](https://github.com/aeyakovenko/lean-svm/blob/3b6a6e2f50d8d032d5454d576581fc10a0bb4371/LeanSVM/Verify/CpiSlotEffect.lean#L654).
  The slot must be canonical and writable with enough data. The caller must preserve market data
  outside that CPI, retain the owner and length, and finish with nonzero lamports.
  The universal CPI contracts quantify over arbitrary caller memory
  without those layout guarantees. Collateral operations 6 and 7 have the dispatch and frame guarantees.

**Companion write footprints (`#176`):
[`PromiseCompanionFootprints`](Percolator/Verify/PromiseCompanionFootprints.lean).** The first part builds the
`OwnData` / `HandlerFoot` kit on top of `LeanSVM.Verify.TxCpiFrameAuto.ActFrame` (`rec_close` and `foot_go`):
[`OwnData`](Percolator/Verify/PromiseCompanionFootprints.lean#L30),
[`HandlerFoot`](Percolator/Verify/PromiseCompanionFootprints.lean#L188), and the lift through `commitTx`
([`HandlerFoot.kept`](Percolator/Verify/PromiseCompanionFootprints.lean#L231),
[`HandlerFoot.txPreserves`](Percolator/Verify/PromiseCompanionFootprints.lean#L247),
[`HandlerFoot.exec`](Percolator/Verify/PromiseCompanionFootprints.lean#L251)). `LimitMatcher` has no footprint theorem: its six declared handlers give
[`limitMatcher_exec_foreign_kept`](Percolator/Matchers/Proofs/LimitExternal.lean#L160) (every pre-existing account owned by another program is equal
before and after a top-level transaction) and [`limitMatcher_external`](Percolator/Matchers/Proofs/LimitExternal.lean#L152). The generic CPI write wall at the
`sysInvokeSignedC` level, for an **arbitrary** CPI handler, lives in `LeanSVM.Verify.TxCpiWallAuto`:
`LeanSVM.Verify.TxCpiWallAuto.cpi_wall` (every byte a successful CPI changes lies in the
window of an active, pointer-pinned, callee-writable account info),
`LeanSVM.Verify.TxCpiWallAuto.cpi_wall_direct` (with no linked callee, a changed byte lies
in a writable info's lamports cell or in the window of a writable info owned by the callee) and
`LeanSVM.Verify.TxCpiWallAuto.cpi_keeps_meta`.

- `HandlerFootLam` lets a close write the owner and length of the program's own slots, if each such slot keeps its owner or
  ends without data.
- `OwnData` has no CPI write window, so a `HandlerFoot` / `HandlerFootLam` holds for non-Core-CPI companion ops only.
  Under `CpiPolicyNested`, every `GovernanceModule` op has `CoreRely` by
  [`Governance/Proofs/CoreRely`](Percolator/Governance/Proofs/CoreRely.lean) and every `IncentivesModule` op by
  [`Incentives/Proofs/CoreRely`](Percolator/Incentives/Proofs/CoreRely.lean). For the ops of `InsuranceModule` no file
  derives it at present. Opcodes that call other programs do not have `HandlerFoot` (`cpi_wall` is the CPI ingredient
  only).
- `cpi_wall_direct` is a statement per changed byte. That an info owned by anyone else gets at most its lamports
  cell changed also needs its cells to be disjoint from every other active info's window, which is not proved.
- Accounts absent before the transaction are not covered
  ([`ForeignKept`](Percolator/Verify/PromiseCompanionFootprints.lean#L194)).
- A footprint is a frame fact. It is not a refinement of the `Percolator6World` matcher step.

**Compiled rely-guarantee assembly (`#176`): [`Promise6ProgRg`](Percolator/Verify/Promise6ProgRg.lean).**
[`CompiledPercolator6Trace`](Percolator/Verify/Promise6ProgRg.lean#L246) is an arbitrary interleaving of transactions,
each `executeChainTxnWithCpi` of a real compiled entrypoint: `Core.dispatch`, `LimitBook.entry`
and the four CPI-bearing modules `InsuranceModule`, `IncentivesModule`,
`GovernanceModule` and `RewardModule` ([`Prog`](Percolator/Verify/Promise6ProgRg.lean#L124), six programs.
`OracleAdapter` and `EwmaOracle` are not included). No constructor is a stub or a modelled step.

| Result | Theorem | What is assumed |
|---|---|---|
| Along any such trace from an invariant state, `w.Inv` holds at the end and Core's authorities and rules stay frozen | [`compiled_6prog_trace_preserves_core_inv`](Percolator/Verify/Promise6ProgRg.lean#L271) | The per-step premises of the trace (below). No `WaveHandlers` hypothesis: Core steps use `core_wave_handlers` (§6.7) |
| At the end the five buckets equal the ledger vault balance, the vault token account backs it, and every logged step that debited the vault token account is a `Core.dispatch` transaction | [`compiled_6prog_trace_vault_custody`](Percolator/Verify/Promise6ProgRg.lean#L278) | Same |
| Each Limit matcher transaction is an `AgaveExternalIxStep`, successful or reverted, for any CPI handler | [`limitMatcher_external`](Percolator/Matchers/Proofs/LimitExternal.lean#L152) | `AgaveTxBounds`, and a program id that is not the System program and not SPL Token v1 |
| The trace relation is inhabited for every schedule of the six programs | [`witness_trace`](Percolator/Verify/Promise6ProgRg.lean#L358), [`witness_end`](Percolator/Verify/Promise6ProgRg.lean#L365) on [`witness_inv`](Percolator/Verify/Promise6ProgRg.lean#L298) | Closed |

- **Unconditional on Core and on the Limit matcher; Agave owner check (`AgaveNoCoreCpi`) on `companionNonCpi` and
  `CoreRely` on the legacy `.companion` path.** A Core step carries the
  premises of `typed_of_exec` (`AgaveTxBounds`, the CPI policy, the Token-2022 guard, the signer policy and the vault
  seed scope). A matcher step carries `AgaveTxBounds` and a program id that is not Core's, the System program or SPL
  Token v1. For the four CPI-bearing companion programs, `CompiledPercolator6Step.companionNonCpi` takes the Agave
  owner-check premise [`AgaveNoCoreCpi`](Percolator/Verify/Promise6ProgRg.lean#L166) and derives
  [`CoreRely`](Percolator/Verify/Promise6ProgRg.lean#L147) once via
  [`agaveOwnerCheck_implies_coreRely`](Percolator/Verify/Promise6ProgRg.lean#L171). The `CompiledPercolator6Step.companion` constructor takes `CoreRely` itself. It is implied by every
  `AgaveExternalIxStep` of another program
  ([`coreRely_of_external`](Percolator/Verify/Promise6ProgRg.lean#L157)) and by every step that keeps the account map
  ([`coreRely_of_accts_eq`](Percolator/Verify/Promise6ProgRg.lean#L150)).
- **Not covered:** a companion transaction whose CPI mutates Core account data fails `CoreRely`.
- The `Promise6ProgRg` witness uses transactions with no accounts, which commit nothing (showing joint satisfiability).
- This is an invariant-preservation result. `CoreWorld` refinement remains open (**G2**).
### 7.5 Insurance: every operation on its own page (`#272`)

All nine opcodes of `InsuranceModule` are declared handlers. [`InsurancePromises`](Percolator/Insurance/Audit/InsuranceAll.lean#L16) is the list of their promises, one short page for
each operation, and [`insurance_promises`](Percolator/Insurance/Proofs/InsuranceAll.lean#L11) proves it. The sentences are about one instruction or two
of the program, on any chain, with any signers and data, and with any called program that obeys the runtime rules. Three are about
any history: the receipts of a pool together never hold more than its shares
([`SharesAreCovered`](Percolator/Insurance/Audit/InsuranceHistory.lean#L24)), a receipt stays as it is as long as its owner signs nothing
([`MyReceiptStaysMine`](Percolator/Insurance/Audit/InsuranceHistory.lean#L34)), and a pool is never closed and keeps its rules
([`PoolRulesStay`](Percolator/Insurance/Audit/InsuranceHistory.lean#L43)).

| Operation | Page |
|---|---|
| `InitPool` (0 insurance, 7 buffer) | [`InsuranceInitPool`](Percolator/Insurance/Audit/InsuranceInitPool.lean) |
| `Deposit` (1) | [`InsuranceDeposit`](Percolator/Insurance/Audit/InsuranceDeposit.lean) |
| `Withdraw` (2 insurance, 8 buffer) | [`InsuranceWithdraw`](Percolator/Insurance/Audit/InsuranceWithdraw.lean) |
| `CloseReceipt` (3) | [`InsuranceClose`](Percolator/Insurance/Audit/InsuranceClose.lean) |
| `RequestWithdraw` (4) | [`InsuranceRequest`](Percolator/Insurance/Audit/InsuranceRequest.lean) |
| `CancelWithdraw` (5) | [`InsuranceCancel`](Percolator/Insurance/Audit/InsuranceCancel.lean) |
| `Forfeit` (6) | [`InsuranceForfeit`](Percolator/Insurance/Audit/InsuranceForfeit.lean) |
| Since when shares earn, all operations | [`InsuranceEarning`](Percolator/Insurance/Audit/InsuranceEarning.lean) |
| Over any history | [`InsuranceHistory`](Percolator/Insurance/Audit/InsuranceHistory.lean) |

**Not proved on the new handlers yet.** The old proofs said these things about the old handlers and went with them:

- That the real Core accepts every payout that is allowed. [`Withdraw.OnlyAndAlwaysIfAllowed`](Percolator/Insurance/Audit/InsuranceWithdraw.lean#L128) takes Core's
  answer as a condition. When a withdrawal succeeds with the real Core, the money arrives
  ([`Withdraw.ThePayoutArrives`](Percolator/Insurance/Audit/InsuranceWithdraw.lean#L194)).
- What a share is worth over a whole history of transactions, with Core's own steps between them. One withdrawal and one
  deposit: [`Withdraw.OthersDoNotLose`](Percolator/Insurance/Audit/InsuranceWithdraw.lean#L161), [`Deposit.OnlyRoundingIsLost`](Percolator/Insurance/Audit/InsuranceDeposit.lean#L128).
- Cancel, request, wait, withdraw and close as one history. Request and withdraw together:
  [`Withdraw.ARequestLeadsOut`](Percolator/Insurance/Audit/InsuranceWithdraw.lean#L210).
**Bytes behind an account's data decide nothing (`#235`).** [`IgnoresBehind`](Percolator/Verify/IgnoresBehind.lean) has
one line for every operation that runs a lean-svm `Handler`: whatever lies in the free bytes behind the data of the
accounts, the operation is refused with the same error or writes the same values. It follows from the `Bounded` theorem
of each operation by `LeanSVM.Verify.Handler.behind_ignored`. Without a line: Core's refresh (10), trades (11, 23),
closing broke positions (12) and takeover (15), which go over a list of passed markets. A read whose result is dropped
is not excluded, and the calls after the writes are not covered.

**SIMD-0460 strict `data_len` read safety and growth-reserve poisoning invariance (`#235`).** Built directly on
`LeanSVM.Verify.Simd0460` and `LeanSVM.Verify.Simd0460Bridge` in
[`Simd0460DslSafety`](Percolator/Verify/Simd0460DslSafety.lean) and
[`Simd0460Safety`](Percolator/Verify/Simd0460Safety.lean) (imported by
[`PromiseMasterIndex`](Percolator/Verify/PromiseMasterIndex.lean)) across three distinct layers:
1. **Direct `VerifiedHandlerEv` SDK bridges** (`VerifiedHandlerEv.simd0460_read_safe` proving `Bounded`,
   `AccountRegion.load = true`, and `GrowthReserveIndependent`, plus `VerifiedHandlerEv.strictDataReadSafe_of_strictQuery`
   proving unconditional `StrictDataReadSafe` under `Simd0460.StrictM` on every `serializeTx`, including short accounts)
   for 7 Core `VerifiedHandlerEv` handlers (Ops 0/4/5/14/22), plus two specialized Op 2 `StrictQuery`
   proofs (`createMarketValidateHandler` under `ix.size < 2 ^ 64` and `createMarketInitHandler` under `81 ≤ ix.size` and
   post-validation exact `Dex.size`, completing all 9/9 Core `VerifiedHandlerEv` handlers):
   [`startWindDown_simd0460_read_safe`](Percolator/Verify/Simd0460DslSafety.lean#L126) /
   [`startWindDown_strictDataReadSafe`](Percolator/Verify/Simd0460DslSafety.lean#L129) (Core Op 14),
   [`clearMatcher_simd0460_read_safe`](Percolator/Verify/Simd0460DslSafety.lean#L163) /
   [`clearMatcher_strictDataReadSafe`](Percolator/Verify/Simd0460DslSafety.lean#L166) (Core Op 22 clear),
   [`bindMatcher_simd0460_read_safe`](Percolator/Verify/Simd0460DslSafety.lean#L201) /
   [`bindMatcher_strictDataReadSafe`](Percolator/Verify/Simd0460DslSafety.lean#L204) (Core Op 22 bind),
   [`updateOracle_simd0460_read_safe`](Percolator/Verify/Simd0460DslSafety.lean#L261) /
   [`updateOracle_strictDataReadSafe`](Percolator/Verify/Simd0460DslSafety.lean#L264) (Core Op 4),
   [`initPortfolio_simd0460_read_safe`](Percolator/Verify/Simd0460DslSafety.lean#L298) /
   [`initPortfolio_strictDataReadSafe`](Percolator/Verify/Simd0460DslSafety.lean#L301) (Core Op 5),
   [`initDexCheck_simd0460_read_safe`](Percolator/Verify/Simd0460DslSafety.lean#L339) /
   [`initDexCheck_strictDataReadSafe`](Percolator/Verify/Simd0460DslSafety.lean#L342) (Core Op 0 check),
   [`initDexWrite_simd0460_read_safe`](Percolator/Verify/Simd0460DslSafety.lean#L360) /
   [`initDexWrite_strictDataReadSafe`](Percolator/Verify/Simd0460DslSafety.lean#L367) (Core Op 0 write),
   [`createMarketValidateStrictRead_toQuery`](Percolator/Verify/Simd0460DslSafety.lean#L399) /
   [`createMarketValidate_simd0460_read_safe`](Percolator/Verify/Simd0460DslSafety.lean#L435) /
   [`createMarketValidate_strictDataReadSafe`](Percolator/Verify/Simd0460DslSafety.lean#L449) (Core Op 2 validate, under
   `ix.size < 2 ^ 64` discharged by `TxSlotBundle`),
   [`createMarketInitStrictRead_toQuery`](Percolator/Verify/Simd0460DslSafety.lean#L498) /
   [`createMarketInit_strictDataReadSafe`](Percolator/Verify/Simd0460DslSafety.lean#L513) (Core Op 2 stage-2 init, under
   the post-validation `Dex.size` length precondition discharged by `createMarketValidateHandler`).
2. **Direct `Query.Bounded` growth-reserve poisoning invariance over `serializeTx`** (`poisonSlotGrowthReserve` over
   `[dataPtr + dataLen, dataPtr + dataLen + 10240)`) via
   [`growthReserve_poison_invariant`](Percolator/Verify/Simd0460Safety.lean#L61) for Core Ops 6/7/8/9/16/17/19/21/24/25
   ([`resolveMarket_growthReserve_invariant`](Percolator/Verify/Simd0460Safety.lean#L129),
   [`claimPayout_growthReserve_invariant`](Percolator/Verify/Simd0460Safety.lean#L138),
   [`closeAccount_growthReserve_invariant`](Percolator/Verify/Simd0460Safety.lean#L147),
   [`withdrawCollateral_growthReserve_invariant`](Percolator/Verify/Simd0460Safety.lean#L156),
   [`depositCollateral_growthReserve_invariant`](Percolator/Verify/Simd0460Safety.lean#L165),
   [`depositInsurance_growthReserve_invariant`](Percolator/Verify/Simd0460Safety.lean#L177),
   [`depositBuffer_growthReserve_invariant`](Percolator/Verify/Simd0460Safety.lean#L189),
   [`withdrawInsurance_growthReserve_invariant`](Percolator/Verify/Simd0460Safety.lean#L201),
   [`withdrawBuffer_growthReserve_invariant`](Percolator/Verify/Simd0460Safety.lean#L213),
   [`claimReward_growthReserve_invariant`](Percolator/Verify/Simd0460Safety.lean#L225)), Governance Ops 5 and 10
   ([`finalizeProposal_growthReserve_invariant`](Percolator/Verify/Simd0460Safety.lean#L237),
   [`vetoProposal_growthReserve_invariant`](Percolator/Verify/Simd0460Safety.lean#L246)), Insurance Ops 2, 3, 4
   (`Withdraw`, `CloseReceipt`, `RequestWithdraw`:
   [`insuranceWithdraw_growthReserve_invariant`](Percolator/Verify/Simd0460Safety.lean#L255),
   [`insuranceRequest_growthReserve_invariant`](Percolator/Verify/Simd0460Safety.lean#L265),
   [`insuranceClose_growthReserve_invariant`](Percolator/Verify/Simd0460Safety.lean#L274)).
3. **Standalone `Simd0460.StrictM` guard-pattern models** (mirroring each `#235` site's exact `dataLen` check and read
   offset/width rather than proving direct `SolanaM → StrictM` compiler correspondence):
   [`core_op19_closeAccount_strictDataReadSafe`](Percolator/Verify/Simd0460Safety.lean#L299),
   [`reward_op2_submitBid_targetEscrow_strictDataReadSafe`](Percolator/Verify/Simd0460Safety.lean#L356), and
   [`insurance_pool_strictDataReadSafe`](Percolator/Verify/Simd0460Safety.lean#L370) (`dataLen` at least the size of a pool),
   paired with concrete distinguishing witness
   [`simd0460_unguarded_faults_guarded_safe`](Percolator/Verify/Simd0460Safety.lean#L410) (unguarded loads past
   `dataLen = 7` produce `.err .accessViolation`, while guarded Percolator checks return clean `.err (.programError ...)`
   on 7B accounts and `.ok` on 165B accounts).
In Core debit forward execution, [`linked_paid_exact`](Percolator/Verify/PromiseCoreDebitFwd.lean#L841) exposes the
exact pre-SPL debit state [`debitStaged`](Percolator/Verify/PromiseCoreDebitFwd.lean#L483) and `(vault, dest)` SPL
balance write footprint, while [`coreDebitContract`](Percolator/Verify/PromiseCoreDebitFwd.lean#L1002),
[`coreDebitContract_enabled_iff_splTransfer`](Percolator/Verify/PromiseCoreDebitFwd.lean#L1035),
[`coreDebitContract_apply_effects`](Percolator/Verify/PromiseCoreDebitFwd.lean#L1182), and
[`linked_core_debit_realizes_contract`](Percolator/Verify/PromiseCoreDebitFwd.lean#L1250) express Core Op 9
(`WithdrawInsurance`) and Op 25 (`WithdrawBuffer`) directly as a `#232` `Contract` (over the canonical
[`coreDebitScope`](Percolator/Verify/PromiseCoreDebitFwd.lean#L996) and actual callee mint slot 4) realized byte-for-byte by `Core.dispatch` (with full frame preservation for untouched callee
slots and accounts) and linked to `CPI.splTokenTransferV1` via `Contract.splTokenTransferV1_ok_iff_splTransfer` with
zero `CoreRely`.

### Account lifetimes

The [SDK CPI proof](https://github.com/aeyakovenko/lean-svm/blob/3b6a6e2f50d8d032d5454d576581fc10a0bb4371/LeanSVM/Verify/CpiFunding.lean) reads the account header and native token fields
through the serialized slots and resolved account table (requiring distinct keys).
The [SDK header proof](https://github.com/aeyakovenko/lean-svm/blob/3b6a6e2f50d8d032d5454d576581fc10a0bb4371/LeanSVM/Verify/CpiHeader.lean) carries account survival, owner and size
from the callee commit through the proposal and the signed writeback.

The [SDK account checks](https://github.com/aeyakovenko/lean-svm/blob/3b6a6e2f50d8d032d5454d576581fc10a0bb4371/LeanSVM/Verify/ExitInput.lean) split receipt validation into two parts.
`OwnedRecord` checks program ownership, exact size and discriminator. `ExitInput` adds the
signer and the receipt’s parent and owner keys. Vault request, cancellation and payment
use both parts, as do insurance and buffer request and payment. Insurance cancellation
takes only the receipt and signer, so its proof checks the receipt without requiring a pool.

[`reaped_trace_safety`](Percolator/Verify/PromiseCoreCompiledBridge.lean#L109)
keeps the market ID and frozen fields during the first lifetime, or identifies a deletion or
retirement in the trace. Each step uses SDK `commitTx`, which deletes a writable account
when its final balance is zero. The trace uses that result for the next transaction.
[The funding rules](https://github.com/aeyakovenko/lean-svm/blob/3b6a6e2f50d8d032d5454d576581fc10a0bb4371/LeanSVM/Verify/ExitViewAuto.lean) require nonzero starting lamports for existing
writable accounts and a positive reserve above the token amount for writable native SPL accounts.
[The SPL transfer proof](https://github.com/aeyakovenko/lean-svm/blob/3b6a6e2f50d8d032d5454d576581fc10a0bb4371/LeanSVM/Verify/SplTransferAuto.lean) derives the final balances for distinct keys.
The Core proof derives continued DEX and token vault custody from these inputs.

[`LedgerTrace.safety`](Percolator/Verify/PromiseCoreCompiledBridge.lean#L189) starts with one funded ledger.
[`LedgerTrace.typed`](Percolator/Verify/PromiseCoreCompiledBridge.lean#L146) supplies the funding premise at each
handler. The [SDK funding proof](https://github.com/aeyakovenko/lean-svm/blob/3b6a6e2f50d8d032d5454d576581fc10a0bb4371/LeanSVM/Verify/AccountFunding.lean) deletes zero balances at external
commit and derives native backing for non-SPL external programs from ownership and zero assignment.
[`LedgerTrace.handler`](Percolator/Verify/PromiseCoreCompiledBridge.lean#L169) covers eleven [`DirectOp`](Percolator/Verify/PromiseCoreWaveHandlers.lean#L116)
handlers plus all seven classic SPL vault operations. For direct writes the
[SDK account frame](https://github.com/aeyakovenko/lean-svm/blob/3b6a6e2f50d8d032d5454d576581fc10a0bb4371/LeanSVM/Verify/AccountFunding.lean) proves that an untouched account or refund
recipient cannot lose lamports. [`HandlerBoth.accounting`](Percolator/Verify/PromiseCoreWaveHandlers.lean#L139) derives native
backing from this frame and the types of the accounts rewritten by Core.
[`vaultOps_accounting`](Percolator/Verify/PromiseCoreWaveHandlersVault.lean#L407) derives native backing
from the actual debit and credit, read back after commit. The excess of lamports over tokens
is identical before and after each transfer. The remaining Core op classes and external SPL steps
are discharged on non-native / classic-SPL paths (`#229`, `#247`) with zero post-state `NativeAccounting`,
post-commit owner, or external SPL `token` premise (wrapped-SOL native SPL mints with `splIsNative ≠ 0`
remain explicitly out of scope for the non-native trace, matching `SplTokenSpecs`):
* **Op 0 (`InitDex`):** [`initDex_accounting_default`](Percolator/Verify/LedgerTraceInitDexAccounting.lean#L371)
  and [`initDex_accounting_nonNative`](Percolator/Verify/LedgerTraceInitDexAccounting.lean#L531) discharge
  `NativeAccounting` under `defaultCpiHandler` unconditionally for non-native mints (`slotKey ms 2 ≠ nativeMintPubkey`),
  and for native mints when `0 < rentExemptMinBalance c.rent 165 < 2 ^ 64`.
* **Op 12 (`Liquidate`), Op 23 (`TradeWithMatcher`), and Token-2022 vault ops:**
  [`liquidate_accounting`](Percolator/Verify/LedgerTraceOpAccounting.lean#L51) discharges Op 12 unconditionally
  across all modes (Mode 0, Mode 1 zero-fee, and Mode 1 positive-fee on BOTH classic SPL and Token-2022, using
  `tokenTransferCheckedSigned_tok22_frame` + `ForeignLamLe` lamport preservation with zero `NonNativeSplLedger`
  premise);
  [`tradeWithMatcher_accounting`](Percolator/Verify/LedgerTraceOpAccounting.lean#L390) discharges Op 23 under
  `CpiPolicyAgave` whenever **either** pre-state `matcherCtx` (slot 5) has at least one nonzero byte (`CpiPolicyAgave`
  model rule, zero extra CPI hypothesis; the first disjunct holds under the pinned `CpiPolicyAgave` model (`ChainExt.lean:684` checks `memAllZero` against CPI-entry memory), whereas real Agave checks zeroed data at `assign` time after deserialization (a callee could zero the data, then `assign`), so it is a model-level guarantee, not an unconditional real-Agave runtime rule.) **or** extra non-Agave hypothesis
  [`MatcherCtxZeroAtExit`](Percolator/Verify/PromiseCoreWaveHandlersTradeMatcher.lean#L438) holds (deriving a
  nonzero post-CPI byte from `MAGIC_MRET`, hence `a'.owner = mc.owner ≠ splTokenProgId` and `¬ NativeAccount a'`;
  Agave alone does not guarantee zero data at CPI exit if a callee reassigns a zeroed account and then CPIs the new
  owner to write nonzero bytes);
  [`token2022_vaultOps_accounting`](Percolator/Verify/LedgerTraceOpAccounting.lean#L641) discharges all 7 Token-2022
  `TokenOp`s under `Token2022NoOwnerEscalation` with **zero** `NonNativeSplLedger` and zero post-commit owner
  assumption by splitting on the mutually exclusive pre-state owner of each transfer slot (`AbstractToken2022VaultCpi`
  `PostGen`): slots originally owned by `splToken2022ProgId` keep `a'.owner = splToken2022ProgId ≠ splTokenProgId`
  (`PostGen.tok22OwnerEq`), while slots originally NOT owned by `splToken2022ProgId` preserve `a'.owner = a.owner`,
  `a'.data = a.data`, and `a.lamports.toNat ≤ a'.lamports.toNat` (`PostGen.tok22KeepLam`), preserving non-interference
  on a classic-SPL tracked DEX; and
  [`ledgerTrace_handler_extended`](Percolator/Verify/LedgerTraceOpAccounting.lean#L793) lifts all 21 Core `LiveOp`s
  onto `LedgerTrace`.
* **External SPL `TransferChecked` vs arbitrary external SPL steps:**
  [`external_nonNative_splTransfer_discharges_token`](Percolator/Verify/LedgerTraceNonNative.lean#L176) and
  [`ledgerTrace_externalNonNativeSplTransfer`](Percolator/Verify/LedgerTraceNonNative.lean#L420) discharge
  `AgaveExternalIxStep splTokenProgId`, `NativeAccounting`, and initialized-SPL lamport survival directly from
  `SplTokenSpecs.tokenTransferChecked_ok` for non-native owner-signed classic SPL **`TransferChecked` only**
  (`splIsNative = 0`). Raw SPL `Transfer`, wrapped-SOL native SPL transfers, and arbitrary non-`TransferChecked`
  external SPL transactions remain explicitly on raw `LedgerTrace.external` with its `token` premise.
* **Unified multi-step C13 Genesis-to-trace & Audit C13/C14/P6 lift:**
  In `Percolator/Core/Audit/`, [`CoreAuditReachable`](Percolator/Core/Audit/Ledger.lean#L184) defines the multi-step
  Audit reachability inductive from Genesis `InitDex` carrying `auditLedgerFunds` with zero per-step `VaultLive`,
  [`CoreBucketVaultLedger`](Percolator/Core/Audit/Ledger.lean#L248) and
  [`PflMarginHeaderLedger`](Percolator/Core/Audit/Ledger.lean#L341) cover both single steps and all
  `CoreAuditReachable` chains (proved by [`core_step_preserves_ledger_withCpi`](Percolator/Core/Proofs/LedgerC13.lean#L177)
  and [`coreAuditReachable_inv`](Percolator/Core/Proofs/LedgerC13.lean#L462)),
  [`WithdrawCollateralIMAtCurrentMarks`](Percolator/Core/Audit/Withdraw.lean#L204) exports `pAcct` owner/size/magic/dex
  facts alongside C14 [`pflTotalsExact`](Percolator/Core/Audit/Withdraw.lean#L177), and
  [`WithdrawCollateralIMReachable`](Percolator/Core/Audit/Ledger.lean#L411) (proved by
  [`withdrawCollateralIMReachable_proved`](Percolator/Core/Proofs/LedgerC14.lean#L151)) composes C14 directly into
  Op 7 unconditionally on `CoreAuditReachable` states.
  Besides Core transactions, `CoreAuditReachable` follows any other program's instruction under the runtime
  rules (`otherProgram`) and any SPL Token instruction under `splTokenLamportRule`, an assumption about the deployed
  token program (`splToken`). Not covered: freeze of the vault (`allowFreeze = 1`), Core entered by CPI, CPIs that
  write accounts the outer program does not own, and a Token-2022 `InitDex` of another DEX.
  In `Percolator/Verify/`, [`CorePostGenesisTrace`](Percolator/Verify/CoreGenesisLedgerTrace.lean#L142) merges
  non-native and post-Genesis traces with zero per-step `VaultLive`, `NativeAccounting`, `NonNativeSplLedger`, or
  post-commit owner premises:
  [`CorePostGenesisTrace.coreDispatchRollback`](Percolator/Verify/CoreGenesisLedgerTrace.lean#L185) lifts failing or
  dead-opcode `runCoreWithCpi` rollbacks unconditionally;
  [`CorePostGenesisTrace.coreDispatch`](Percolator/Verify/CoreGenesisLedgerTrace.lean#L205) lifts succeeding
  `runCoreWithCpi` transactions subject to the dispatched opcode's vault seed scope and eligibility (`hLiveOk`);
  [`CorePostGenesisTrace.safety_nonNative`](Percolator/Verify/CoreGenesisLedgerTrace.lean#L283) proves trace safety
  from `LiveLedger c1`, `NonNativeSplLedger c1`, and `w.Inv c1`; and
  [`coreGenesisTrace_safety`](Percolator/Verify/CoreGenesisLedgerTrace.lean#L311) proves multi-step C13 safety from
  Genesis `InitDex` ([`CoreGenesisInit`](Percolator/Verify/CoreGenesisLedgerTrace.lean#L50): one-time non-native mint
  + `noPreMktPfl`, `noFreshWrt`, and post-Genesis `adminNotCore`) + initial `LedgerFunds c0` (classic SPL scope).
  Concrete end-to-end witnesses over REAL compiled `Percolator.Core.dispatch`:
  [`coreGenesisTrace_5step_witness`](Percolator/Verify/CoreGenesisTraceWitness.lean#L381),
  [`corePostGenesisTrace_active_leg_witness`](Percolator/Verify/CoreGenesisTraceWitness.lean#L673),
  [`corePostGenesisTrace_splTransfer_concrete_witness`](Percolator/Verify/LedgerTraceSplTransferWitness.lean#L299),
  [`coreGenesisTrace_externalNonSpl_witness`](Percolator/Verify/CoreGenesisTraceExtraWitness.lean#L179),
  [`corePostGenesisTrace_op12_liquidate_witness`](Percolator/Verify/CoreGenesisTraceExtraWitness.lean#L355),
  [`corePostGenesisTrace_op23_matcher_witness`](Percolator/Verify/CoreGenesisTraceOp23Witness.lean#L353), and
  [`corePostGenesisTrace_token2022_witness`](Percolator/Verify/CoreGenesisTraceExtraWitness.lean#L514).
Wrapped-SOL native SPL external transfers and arbitrary non-`TransferChecked` external SPL instructions still take
the explicit `NativeAccounting` / `token` premises on raw `LedgerTrace`.
[`close_reaped`](Percolator/Verify/PromiseCoreCompiledBridge.lean#L93) proves a successful serialized Op 19 removes the source
and adds its balance to the destination, even if the destination is the signing authority.
Neither theorem establishes
strictly increasing market IDs on recreation or full Agave transaction equivalence.

## 8. Known proof gaps

These are deferred to post-reduction gap work. None of them is hidden behind a passing build: each is either a
named hypothesis of a theorem above or a statement that does not exist.

| Id | Gap | Where it shows up |
|---|---|---|
| **G1** | **Discharged.** `core_wave_handlers` (§6.7) proves `WaveHandlers w` for every `TypedWorld`: all 21 `HandlerPres` obligations. Downstream Core and certified-Core trace theorems supply it internally and carry **no** `H : WaveHandlers …` hypothesis (`core_compiled_trace_preserves_globalInv`, `core_compiled_trace_no_unauthorized_outflow`, `two_dex_solvency_compose`, `compiled_trace_backs_five_buckets`, `compiled_trace_abstract_solvency`, `compiled_trace_vault_no_delegate`, `certified_core_chain_step_preserves_globalInv`, `certified_core_full_cursor_replay_chain_step`, `certified_core_trace_preserves_globalInv`, `certified_core_trace_no_unauthorized_outflow`, `compiled_6prog_trace_preserves_core_inv`, `compiled_6prog_trace_vault_custody`). Only the generic Layer 0 `typedChainTrace_*` / `programAgaveTrace_*` trace combinators retain `H : WaveHandlers …`. The per-step premises of `HandlerPres` and the `TypedWorld` assumptions (§9) remain | `typedChainTrace_*`, `programAgaveTrace_*` |
| **G2** | **`CoreWorld` `RefinesStep` is undischarged, and the compiled six-program refinement is gone for now.** Compiled `Core.dispatch` is not shown to refine `CoreWorld` (`flat_exit_lifts_to_compiled`), so `CoreWorld` model promises do not transfer to compiled code. The refinement of the six programs into `Percolator6World` (`Promise6ProgCompiledRefinement` and the files on it) stood on the old Insurance proofs and went with them (`#272`). What is proved on compiled code: [`Promise6ProgRg`](Percolator/Verify/Promise6ProgRg.lean) keeps Core's invariant along any interleaving, with `CoreRely` assumed for every other program (§7.4). For a withdrawal of the Insurance program [`Withdraw.ThePayoutArrives`](Percolator/Insurance/Audit/InsuranceWithdraw.lean#L194) says what reaches the real Core. | `flat_exit_lifts_to_compiled`, `CompiledPercolator6Step.companion` |
| **G3** | **No general forward-existence (liveness) theorems on compiled code.** Twelve single transactions have one, each under the restrictions stated where it is listed: Core `StartWindDown`, `ResolveMarket` with `totalPosPnl ≠ 0` and `CloseAccount` (§6.3), the Core mode-1 reduce-only `Trade`, partial or full, with the off-mark payer closing in full (§6.5), Core `RefreshLeg` (one-byte form), `ClearDeadLeg` (zero open interest), `ClaimResolved` (`posPnl < totalPosPnl`) and a flat classic-SPL `WithdrawCollateral` (§6.6), Governance `LockVoteCoins` and `UnlockVoteCoins` (§7.4), InsuranceModule `RequestWithdraw` and `CancelWithdraw` (§7.5). Two further proofs cover conditional handler execution. Insurance and buffer withdrawals prove a committed market debit and a matching classic SPL credit under the linked Core, account, PDA and token checks in §6.9 of PROOFS.md. `ClaimQuote` requires signed transfer checks. That claim proof stops before ledger commit. The remaining local results include helper kernels, CPI stages and concrete fixtures (§4.6). Flat-cash exit with an open leg, every other trade, liquidation, the composed wind-down sequence, and paying LP exits still lack a general committed forward proof. | Layers 2 and 3 exit games; the five companion `certified_<mod>_<op>_sound` leaves |
| **G4** | The reducing-fill step of the LP exit game is assumed, and the payout floor additionally needs the no-dilution rely `ValueEnv`. | `queued_exit_bounded_and_fair` |
| **G5** | **The value of an insurance or buffer share over a history is not proved.** One withdrawal and one deposit do not take from the others, and one withdrawal takes exactly its payout from the market (§7.5). How Core's own steps change a market's insurance and buffer is on Core's pages. Both together over any sequence of transactions is not stated yet: the old theorem was about the old handlers and assumed how Core's calls change the cash. | §7.5 |
| **G6** | No concrete `CheckedArtifact`, `FullCursorReplayCertificate` or `FullReplayCertificate`, and no discharged source (`SourceCorrespondenceOn`), input or runtime obligations (`CertifiedCoreExec` / `CheckedCursorRuntimeObligations`), for any of the 10 Percolator ELFs. Tracked by `#169`. `CertifiedCoreTrace` lifts checked-Core runs unconditionally (`certified_core_trace_*`) once those artifact and per-tx obligations are supplied | All 10 `TypedCertified*` leaves; `CertifiedCoreTrace` (`PromiseCertifiedForward`) |
| **G7** | Proved for successful slot fills with the stated geometry and active partner checks. | `limit_matcher_user_promises` |
| **G8** | Proved for the encoded funding amount on successful Core updates. | `oracle_adapter_clamp_promises` |
| **G9** | Deployed-byte identity and upgrade-authority freeze are operational checks. The loader rule is a model. | `frozen_upgrade_authority_preserved`, §5.1 |
| **G10** | `CoreWorld` abstracts prices, funding and PnL to value-conserving settlements and models pools globally. Price-dependent claims (margin adequacy, per-market pool isolation, PnL solvency) are not expressible in it. | All of §6.1 |
| **G11** | **`Token2022HandlerPres` is undischarged.** No file proves that each Core handler keeps the Token-2022 invariant inside a non-empty scope (`#180`), so the Token-2022 trace theorems are conditional. `IssuerRule` is a model of the external Token-2022 program. | `token2022_trace_preserves_globalInv`, `token2022_trace_custody` |

**Removed with the legacy stack and not re-proved.** The following results existed as byte-level proofs on
compiled code before the reduction. They are absent from this working tree and remain available in git history:

- genesis-based flat-cash exit, owner-scoped non-interference and multi-DEX exit on compiled traces;
- portfolio and market account sums from genesis;
- constructive wind-down sequences (single-leg, losing-leg, mixed, multi-market) and outage exit on compiled
  dispatch;
- constructive multi-leg liquidation, reduce-only matcher/Core execution and open-leg withdrawal witnesses;
- exact per-rule Core theorems (opening spread, fee and margin calculation, combined price/funding budget);
- linked Core CPI end-to-end witnesses for vault and insurance payments, the vault dispatch share-ledger traces,
  withdrawal-queue non-interference, dust settle and sovereign-exit compiled routes;
- RewardModule account-database traces and committed claim liveness;
- Token-2022 chain preservation, scoped history and thaw witnesses;
- governance escrow redemption and incentives notice composition files.

**Restored since** (each with the limits stated where it is listed): `WaveHandlers` for all 21 opcodes and with it
the compiled-trace invariant, authorization and frozen-rule theorems of §4.3 (§6.7). **Partly restored:**
single-transaction forward theorems for Core Ops 7 (flat, classic SPL), 10, 13, 14, 16, 17 and 19 and for Governance
Op 2 instead of the constructive sequences (§6.3, §6.6); the mode-1 reduce-only bilateral close, partial or full,
instead of general reduce-only execution (§6.5); request, cancel and re-request of the insurance and buffer
exit queues. Insurance and buffer exits are on their own pages (§7.5). Token-2022
trace preservation still requires `Token2022HandlerPres`. Linked Core calls have execution and frame facts (§7.4). The market-field write frames of §6.4 cover all 21 opcodes for the
four oracle fields (`Liquidate` in both modes) and all opcodes except `ClearDeadLeg`, buffer-moving opcodes, and mode-0
`Liquidate` for the bad-debt and buffer fields.
The compiled refinement into `Percolator6World` is open again (**G2**). The other items of the list are unchanged.

Earlier known boundaries still apply: there is no whole-trace PnL-solvency theorem, no chain-wide no-saturation
guarantee without raw-basis and keeper-rate hypotheses, and no general unwind progress without supplied
liquidity.

## 9. Trusted computing base

| Item | Status |
|---|---|
| Lean 4 kernel | Trusted. `v4.36.0`. |
| Axioms | `propext`, `Classical.choice`, `Quot.sound` only, checked transitively by the hygiene audit over the two prefixes `Percolator.Verify.` and `Percolator.Core.Kernels.Specs.` |
| `lean-svm` runtime model | Trusted at the pinned revision: `SvmState`, `SolanaM`, account serialization, `commitTx`, CPI model, SPL Token and Token-2022 rules, PDA derivation, `ProgramMachine`. |
| `lean-svm` compiler and `--certify` validators | Trusted to the extent described in §5.1. No Percolator artifact is instantiated in Lean. |
| `TypedWorld` fields | Assumptions: off-curve vault PDA, scoped seed uniqueness, signer policy. |
| Named hypotheses | `RefinesStep`, `RefinesStutterStep`, `Token2022HandlerPres`, `IssuerRule`, `CoreRely` (on CPI-bearing companion steps), CPI contracts, the `ProgressEnv` and `Env` (`ValueEnv`) relies. See §8. `WaveHandlers` is proved (§6.7) |
| Hygiene audit | [`TypedHygieneCheck`](Percolator/Verify/TypedHygieneCheck.lean) also runs a **syntactic** heuristic for vacuous existentials. It is not a semantic non-vacuity proof. |
| Model adequacy | That `CoreWorld`, `Percolator6World`, `Lp`, `Trader` and `Escrow` describe the real protocol is a matter of human review. That is the point of keeping them short. |

## 10. Reproduce

```bash
# Proofs and the hygiene audit (axioms, sorry, theorem counts).
lake build --wfail Percolator Percolator.Verify.TypedHygieneCheck

# Every module is imported, and the certified index matches the 10 leaves.
python3 -B scripts/check_orphans.py
python3 -B scripts/check_certified_artifacts.py --no-build-dir

# Documentation anchors, declaration labels and compiler pins.
python3 -B scripts/check_docs.py

# Compile and --certify the 11 ELFs, then run the LiteSVM suites and Rust tests.
./scripts/build-and-test.sh
```

The three Python checks read source text only. They do not run Lean, the compiler or any test.
