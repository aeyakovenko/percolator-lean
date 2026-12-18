# Human Auditor's Guide to the Typed Core (`percolator-lean` v2)

> **Purpose:** This guide maps every struct, byte offset and instruction handler of the Core on-chain program,
> and every internal kernel that has one, to the statement that specifies it, and says how strong each
> statement is. Kernels without a spec are listed by name in §3. The Core is
> `3,112` lines: [`Layout.lean`](Percolator/Layout.lean) (`468`) plus [`Percolator/Core/`](Percolator/Core/) (`2,644`).
>
> **What the proofs give you, and what they do not.** For each of the 21 live handlers there is a
> **backward spec**: *a successful run passed these guards and made these writes*. Whole-trace invariants of the
> compiled Core take the interface `WaveHandlers`, which `core_wave_handlers` proves for all 21 handlers (§4), and
> [`core_dispatch_mktInsStepLaw`](Percolator/Verify/PromiseCoreMktInsLaw.lean#L199) and
> [`core_dispatch_mktBufStepLaw`](Percolator/Verify/PromiseCoreMktInsLaw.lean#L218) prove `MktInsStepLaw` and
> `MktBufStepLaw` across all 21 opcodes. `WaveHandlers` covers the SPL v1 Core trace invariants; the Token-2022 trace
> theorems are conditional on the separate interface `Token2022HandlerPres` (G11), which is not constructed. User
> promises such as flat-cash exit are proved on an abstract `CoreWorld` model that compiled Core is not yet shown to
> refine (while the 6-program `Percolator6World` compiled refinement in
> [`Promise6ProgCompiledRefinement`](Percolator/Verify/Promise6ProgCompiledRefinement.lean) refines compiled Core 21/21
> via per-opcode `CoreOpSpec` / opcode-indexed `CoreOpStep` (`isTrackedDex`-guarded non-stuttering vault steps,
> `SweepTrace`, residual-only `ClaimResolvedCoreStep` with `fromIns = 0`, `CoreOpTrace`, `s.vNav = 0` with zero
> `coreRebalance` and zero `lowerVNav`), plus companion traces under `CoreRely` on the five CPI companions — `#220`
> Stage 1; Stage 2 `CoreRely` removal remains open). See [`PROOFS.md` §8](PROOFS.md#8-known-proof-gaps).
>
> **No proof bodies need to be read.** The Lean 4 kernel (`leanprover/lean4:v4.36.0`) and
> [`TypedHygieneCheck`](Percolator/Verify/TypedHygieneCheck.lean) check every proof on `lake build`, reject `sorry` and reject axioms outside
> `[propext, Classical.choice, Quot.sound]`. What a human must read is the **statements**, including every
> hypothesis.

---

## 1. What a Human Auditor Actually Has to Read

Assuming trust in the Lean 4 kernel and the pinned `lean-svm` runtime model
(`9e1783a9c25614d741b40a6c4f2e46fe8cba2805`), the audit surface is the on-chain source plus the statements of
the theorems below.

| Step | Files | LOC | What to check |
|---|---|---:|---|
| **A. Core on-chain program** | [`Layout.lean`](Percolator/Layout.lean) (`468`), [`Core/Kernels.lean`](Percolator/Core/Kernels.lean) (`1,195`), [`Core/SimpleOps.lean`](Percolator/Core/SimpleOps.lean) (`366`), [`Core/VaultOps.lean`](Percolator/Core/VaultOps.lean) (`274`), [`Core/TradeAndLiqOps.lean`](Percolator/Core/TradeAndLiqOps.lean) (`745`), [`Core/Dispatch.lean`](Percolator/Core/Dispatch.lean) (`64`) | `3,112` | The program itself. |
| **B. Core model and its promises** | [`PromiseCoreWorld`](Percolator/Verify/PromiseCoreWorld.lean), [`PromiseCoreConservation`](Percolator/Verify/PromiseCoreConservation.lean), [`PromiseCoreCustodyNi`](Percolator/Verify/PromiseCoreCustodyNi.lean), [`PromiseCoreFlatExit`](Percolator/Verify/PromiseCoreFlatExit.lean) | `863` | That [`CoreStep`](Percolator/Verify/PromiseCoreWorld.lean#L160) is a faithful abstraction of the handlers in A. **This is a human judgement: no refinement proof exists yet.** Then read the promise statements. |
| **C. Compiled Core promises** | [`PromiseCoreOutageWindDown`](Percolator/Verify/PromiseCoreOutageWindDown.lean), [`PromiseCoreLiqAndAdl`](Percolator/Verify/PromiseCoreLiqAndAdl.lean), [`PromiseCoreMultiDex`](Percolator/Verify/PromiseCoreMultiDex.lean), [`PromiseCoreCompiledBridge`](Percolator/Verify/PromiseCoreCompiledBridge.lean) | `1,048` | Statements about the real handlers, each marked compiled, arithmetic or model in its docstring. |
| **D. Handler and kernel specs** | `AbstractSimpleSpecs`, `AbstractVaultSpecs*`, `AbstractTradeAndLiqSpecs`, `AbstractKernelSpecs*` | `4,797` | Per-handler and per-kernel backward specs (§3, §4). |
| **E. Chain composition** | [`TypedChainComposition`](Percolator/Verify/TypedChainComposition.lean), `PromiseCoreWaveHandlers*` (`8` files), [`PromiseCoreMktInsLaw`](Percolator/Verify/PromiseCoreMktInsLaw.lean) | `859` + `6,450` + `421` | [`TypedWorld`](Percolator/Verify/TypedChainComposition.lean#L242) (the assumption record), [`WaveHandlers`](Percolator/Verify/TypedChainComposition.lean#L373) (the per-handler interface), its proof [`core_wave_handlers`](Percolator/Verify/PromiseCoreWaveHandlersLiq.lean#L1054), the 21-opcode field frames (`#139`, `#178` / `#182`), [`core_dispatch_mktInsStepLaw`](Percolator/Verify/PromiseCoreMktInsLaw.lean#L199), [`core_dispatch_mktBufStepLaw`](Percolator/Verify/PromiseCoreMktInsLaw.lean#L218), and the trace theorems. |
| **F. Certified ELF leaf** | [`TypedCertifiedCore`](Percolator/Verify/TypedCertifiedCore.lean), [`TypedCertifiedElfBridge`](Percolator/Verify/TypedCertifiedElfBridge.lean) | `502` | What a certified `percolator.so` would imply (§6). |
| **G. Runtime model** | pinned `lean-svm` | — | Trusted. |

The ten companion programs are outside the Core's trust base: Core holds no companion key. Their specs are
listed in [`PROOFS.md` §4.5](PROOFS.md#45-companion-programs).

---

## 2. `Layout.lean` Struct-by-Struct Map


All four on-chain account structures are zero-copy fixed-size byte buffers declared with `svm_struct` in [`Layout.lean`](Percolator/Layout.lean), validated at compile time by [`layout_sizes_valid`](Percolator/Layout.lean#L402) (`by decide`), and tied to the typed offsets by the `*_offsets_rfl` theorems.

> **Precision Note:** Each `Portfolio` (`976` B) consists of a `144`-byte header plus `8` (`MAX_LEGS`) ×
> `104`-byte `Leg` slots (`PflOff.legStride = 104`, `144 + 8 × 104 = 976`, `LegOff.lockedMm (96) + 8 = 104`).

### 2.1 `Dex` (`DexOff`, `136` B, magic `"PDEX"` `0x58454450`, version `2`)
* [`Layout.lean#L113-L128` (`Dex`)](Percolator/Layout.lean#L113-L128) (`svm_struct Dex`) · ABI parity: [`dex_offsets_rfl`](Percolator/Layout.lean#L339) (`rfl`)
* Invariants: the 5-bucket identity `C + I + R + F + B = V ≤ vaultTok.splAmount` is part of
  [`TypedChainGlobalInvAt`](Percolator/Verify/TypedChainComposition.lean#L208). Its preservation along compiled traces
  is [`typedChainTrace_vault_never_insolvent`](Percolator/Verify/TypedChainComposition.lean#L622), which takes
  `WaveHandlers` (proved, §4). Birth-frozen `quoteMint` / `vaultPda` are stated by
  [`AuthFrozen`](Percolator/Verify/TypedChainComposition.lean#L213).

| Offset | Size | Field | Description |
|---:|---:|---|---|
| `0` | `4` | `magic` | `"PDEX"` (`0x58454450`) |
| `4` | `1` | `version` | `2` |
| `5` | `1` | `vaultBump` | PDA bump for `vaultPda` (`TAG_DEX_VAULT = "dvlt"`) |
| `6` | `1` | `decimals` | SPL quote mint decimals |
| `7` | `1` | `allowFreeze` | `0` forbid freeze authority; `1` allow |
| `8` | `32` | `quoteMint` | Birth-frozen quote SPL mint |
| `40` | `32` | `vaultPda` | Birth-frozen vault token account owner PDA |
| `72` | `8` | `nextMarketId` | Monotonic market ID counter |
| `80` | `8` | `nextPortfolioId` | Monotonic portfolio ID counter |
| `88` | `8` | `vaultBalance` | `V` — tracked vault balance |
| `96` | `8` | `totalCapital` | `C_tot` — sum of portfolio `capital + totalLockedMm` |
| `104` | `8` | `totalInsurance` | `I_tot` — sum of market `insurance` |
| `112` | `8` | `totalResidual` | `R_tot` — sum of market `realizedPool` |
| `120` | `8` | `totalRewards` | `F_tot` — sum of market `rewardAccrued` |
| `128` | `8` | `totalBuffer` | `B_tot` — sum of market `buffer` (`C+I+R+F+B = V`) |

### 2.2 `Market` (`MktOff`, `464` B, magic `"MKTP"` `0x50544B4D`)
* [`Layout.lean#L132-L176` (`Market`)](Percolator/Layout.lean#L132-L176) (`svm_struct Market`) · ABI parity: [`market_offsets_rfl`](Percolator/Layout.lean#L351) (`rfl`)
* Invariants: [`MktGlobalInv`](Percolator/Verify/TypedChainComposition.lean#L175) (ADL indices `≤ ADL_ONE`,
  `maxFrontBps ≤ 10_000`, PotMutex `realizedPool = 0 ∨ insFronted = 0`, `maxFrontBps = 0 → insFronted = 0`, and
  `resolvedNum ≤ resolvedDen` once `status = RESOLVED`; it states nothing about the `cumFronted` / `cumRepaid`
  counters); birth-frozen rule fields via [`mktFrozenFields`](Percolator/Verify/TypedChainComposition.lean#L196) /
  [`AuthFrozen`](Percolator/Verify/TypedChainComposition.lean#L213). Both are preserved on compiled traces through
  `WaveHandlers` (proved, §4). The SDK commit retains zero-lamport accounts. For deletion between
  transactions, use [`reaped_trace_safety`](Percolator/Verify/PromiseCoreCompiledBridge.lean#L116).
  It requires the DEX and its vault to survive. A retired or deleted market key can be reused.
  Per-kernel effects are in the `AbstractKernelSpecs*` files (§3).

| Offset | Size | Field | Description |
|---:|---:|---|---|
| `0` | `4` | `magic` | `"MKTP"` (`0x50544B4D`) |
| `4` | `1` | `status` | `0=ACTIVE`, `1=WINDDOWN`, `2=RESOLVED`, `3=TOMBSTONED` *(byte 5 reserved 0)* |
| `6` | `2` | `maxFrontBps` | Birth-frozen cap (`0..10000`) on `I_m` fronting |
| `8` | `8` | `marketId` | Unique market ID (`< nextMarketId`) |
| `16` | `32` | `dex` | Owning `Dex` pubkey |
| `48` | `32` | `oracleAuth` | Authorized oracle signer/program |
| `80` | `8` | `markPrice` | Latest mark price (`E6`) |
| `88` | `8` | `lastOracleSlot` | Last oracle update slot |
| `96` | `8` | `windDownSlot` | Legacy reserved zero (`Layout.lean` field retained in ABI; unused by `Core`) |
| `104` | `8` | `exitWindow` | Legacy reserved zero (`Layout.lean` field retained in ABI; unused by `Core`, wind-down `ClearDeadLeg` has no wait) |
| `112` | `8` | `maxStaleness` | Max oracle age (`≤ 9_000` slots) *(bytes 120..127 reserved 0)* |
| `128` | `8` | `imBps` | Initial margin (bps) |
| `136` | `8` | `mmBps` | Maintenance margin (bps) |
| `144` | `8` | `liqFeeBps` | Liquidation fee cap (bps) |
| `152` | `8` | `tradeFeeBps` | Trade fee (bps, 100% routed to `rewardAccrued`) |
| `160` | `8` | `maxMoveBps` | Per-oracle-update price clamp (bps) |
| `168` | `8` | `maxOi` | Open interest cap (`≤ MAX_OI`) |
| `176` | `8` | `realizedPool` | `R_m` — isolated market loser backing |
| `184` | `8` | `insurance` | `I_m` — isolated market insurance |
| `192` | `8` | `totalPosPnl` | `P^+_m` — total unclaimed positive PnL |
| `200` | `8` | `totalInsShares` | Reserved zero (LP shares live in `InsuranceModule`) |
| `208` | `8` | `oiLong` | Effective long OI |
| `216` | `8` | `oiShort` | Effective short OI |
| `224` | `8` | `rawBasisLong` | Raw long basis sum across legs |
| `232` | `8` | `rawBasisShort` | Raw short basis sum across legs |
| `240` | `8` | `adlLong` | Derived long ADL factor (scale `10^9`) |
| `248` | `8` | `adlShort` | Derived short ADL factor (scale `10^9`) |
| `256` | `8` | `kLong` | Cumulative long PnL/funding index (biased `K_ZERO = 2^62`) |
| `264` | `8` | `kShort` | Cumulative short PnL/funding index (biased `K_ZERO = 2^62`) |
| `272` | `8` | `resolvedNum` | Terminal pro-rata payout numerator |
| `280` | `8` | `resolvedDen` | Terminal pro-rata payout denominator |
| `288` | `8` | `activeLegs` | Count of active open legs on this market |
| `296` | `8` | `minMm` | Mandatory nonzero MM floor |
| `304` | `8` | `rewardAccrued` | `F_m` — accrued trade fees (`rewardRecipient`-only) |
| `312` | `32` | `rewardRecipient` | Birth-frozen reward authority |
| `344` | `8` | `fundingCfg` | Packed immutable funding config (`baseInt\|deadband\|max8h\|decay`) |
| `352` | `8` | `premiumEwma` | Perp-vs-spot premium EWMA (biased `PREM_ZERO = 2^62`) |
| `360` | `8` | `insFronted` | Active USDC fronted from `I_m` (repaid senior to `R_m`) |
| `368` | `32` | `insuranceAuth` | Birth-frozen `I_m` withdraw authority (`0` = donate-only) |
| `400` | `8` | `buffer` | `B_m` — isolated bad-debt buffer cash |
| `408` | `32` | `bufferAuth` | Birth-frozen buffer withdraw authority (`0` = donate-only) |
| `440` | `8` | `cumFronted` | Monotonic counter of USDC fronted from `I_m` |
| `448` | `8` | `cumRepaid` | Monotonic counter of USDC repaid to `insFronted` |
| `456` | `8` | `cumBadDebtPaid` | Monotonic counter of bad debt paid from `buffer` |

### 2.3 `Portfolio` Header (`PflOff`, `144` B header + `8 × 104` B legs = `976` B, `"PFLO"` `0x4F4C4650`)
* [`Layout.lean#L179-L189` (`PortfolioHeader`)](Percolator/Layout.lean#L179-L189) (`svm_struct PortfolioHeader`), [`portfolioLayout`](Percolator/Layout.lean#L208) · ABI parity: [`portfolio_offsets_rfl`](Percolator/Layout.lean#L379) (`rfl`), [`portfolioLayout_totalSize`](Percolator/Layout.lean#L398)
* Invariants: [`PflMmExact`](Percolator/Verify/TypedChainComposition.lean#L171) (`totalLockedMm` equals the per-leg sum)
  and the compiled kernel fact [`syncLegMargins_sums`](Percolator/Verify/AbstractKernelSpecs.lean#L612) (a margin
  sync keeps `totalMm`, `totalIm` and `totalLockedMm` equal to their per-leg sums).

| Offset | Size | Field | Description |
|---:|---:|---|---|
| `0` | `4` | `magic` | `"PFLO"` (`0x4F4C4650`) |
| `4` | `1` | `legCount` | Active leg count (`0..8`) *(bytes 5..7 reserved 0)* |
| `8` | `8` | `portfolioId` | Monotonic portfolio ID |
| `16` | `8` | `totalLockedMm` | Sum of active legs' isolated `lockedMm` |
| `24` | `32` | `dex` | Owning `Dex` pubkey |
| `56` | `32` | `owner` | Owner pubkey |
| `88` | `8` | `capital` | Free shared cross-margin collateral |
| `96` | `8` | `totalMm` | Sum of active legs' `cachedMm` |
| `104` | `8` | `totalIm` | Sum of active legs' `cachedIm` |
| `112` | `32` | `matcherCtx` | Optional CPI-out matcher context (`0` = disabled) |

### 2.4 `Leg` (`LegOff`, `104` B = `PflOff.legStride`, 8 slots at `144 + i * 104`)
* [`Layout.lean#L192-L205` (`Leg`)](Percolator/Layout.lean#L192-L205) (`svm_struct Leg`) · sizes: [`layout_sizes_valid`](Percolator/Layout.lean#L402) (`by decide`)
* Invariants: leg-slot frames [`legSlotFrame`](Percolator/Verify/AbstractKernelSpecsCtx.lean#L838) and
  [`Ctx.other_leg`](Percolator/Verify/AbstractKernelSpecsCtx.lean#L249) (a write to one leg slot leaves the other slots
  unchanged), and slot release [`freeLegIfEmpty_spec`](Percolator/Verify/AbstractKernelSpecsCtx.lean#L874).

| Offset | Size | Field | Description |
|---:|---:|---|---|
| `0` | `1` | `active` | `0=empty`, `1=active` |
| `1` | `1` | `side` | `0=flat`, `1=long`, `2=short` |
| `2` | `1` | `bankruptMark` | `1` iff stamped by permissionless bankrupt probe |
| `3` | `1` | `postOracle` | `1` iff `syncLegMargins` ran at `mkt.lastOracleSlot == curSlot` *(bytes 4..7 reserved 0)* |
| `8` | `8` | `marketId` | Market ID |
| `16` | `32` | `market` | Market pubkey |
| `48` | `8` | `rawBasis` | Pre-ADL raw basis quantity |
| `56` | `8` | `entryK` | Last settled cumulative `k` |
| `64` | `8` | `posPnl` | Unclaimed positive PnL claimable on `R_m` |
| `72` | `8` | `cachedMm` | Latest MM requirement for this leg |
| `80` | `8` | `cachedIm` | Latest IM requirement for this leg |
| `88` | `8` | `lastRefreshSlot` | Same-slot refresh witness |
| `96` | `8` | `lockedMm` | Isolated per-leg MM firewall |


---

---

## 3. Typed Core Internal Kernel Table

Kernel specs are **compiled**: they execute the Lean kernel symbolically on `SvmState`. Most are backward
(`kernel … = .ok r s' → …`). They live in the namespace `Percolator.Core.Kernels.Specs` (`529` audited
theorems).

| Core kernel | Source | Spec |
|---|---|---|
| `settleAndRefreshLeg` | [`settleAndRefreshLeg`](Percolator/Core/Kernels.lean#L794) | [`settleAndRefreshLeg_spec`](Percolator/Verify/AbstractKernelSpecs.lean#L1060), [`settleAndRefreshLeg_core`](Percolator/Verify/AbstractKernelSpecs.lean#L998) |
| `settleFirewallLoss` | [`settleFirewallLoss`](Percolator/Core/Kernels.lean#L761) | [`settleFirewallLoss_spec`](Percolator/Verify/AbstractKernelSpecs.lean#L813), [`compiled_firewall_exhausts_equity_first`](Percolator/Verify/PromiseCoreLiqAndAdl.lean#L130) |
| `realizeWinnerPnl`, `realizeFrontedPnl` | [`realizeWinnerPnl`](Percolator/Core/Kernels.lean#L655) | [`realizeWinnerPnl_spec`](Percolator/Verify/AbstractKernelSpecs.lean#L388), [`realizeFrontedPnl_spec`](Percolator/Verify/AbstractKernelSpecs.lean#L253) |
| `writeOffShortfall` | [`writeOffShortfall`](Percolator/Core/Kernels.lean#L698) | [`writeOffShortfall_spec`](Percolator/Verify/AbstractKernelSpecs.lean#L416), [`compiled_buffer_absorbs_shortfall`](Percolator/Verify/PromiseCoreLiqAndAdl.lean#L144) |
| `creditMarketFromLoser` | [`creditMarketFromLoser`](Percolator/Core/Kernels.lean#L612) | [`creditMarketFromLoser_spec`](Percolator/Verify/AbstractKernelSpecsCtx.lean#L318) |
| `syncLegMargins` | [`syncLegMargins`](Percolator/Core/Kernels.lean#L560) | [`syncLegMargins_spec`](Percolator/Verify/AbstractKernelSpecs.lean#L510), [`syncLegMargins_sums`](Percolator/Verify/AbstractKernelSpecs.lean#L612) |
| `computeMarginReq`, `computeMarginWithFloor`, `computeMarginWithAdlFloor` | [`computeMarginReq`](Percolator/Core/Kernels.lean#L273) | [`computeMarginReq_spec`](Percolator/Verify/AbstractKernelSpecsCtx.lean#L618), [`computeMarginWithFloor_spec`](Percolator/Verify/AbstractKernelSpecsCtx.lean#L624), [`computeMarginWithAdlFloor_spec`](Percolator/Verify/AbstractKernelSpecsCtx.lean#L635) |
| `mulDiv64Sat`, `mulDiv64CeilSat`, `creditSatGain` | [`mulDiv64CeilSat`](Percolator/Core/Kernels.lean#L226) | [`mulDiv64Sat_spec`](Percolator/Verify/AbstractKernelSpecsCtx.lean#L569), [`mulDiv64CeilSat_spec`](Percolator/Verify/AbstractKernelSpecsCtx.lean#L587), [`creditSatGain_spec`](Percolator/Verify/AbstractKernelSpecs.lean#L826) |
| `deriveAdlU64`, `proportionalRawRedU64`, `postAdlRawAddU64`, `proportionalOiForRawU64` | [`deriveAdlU64`](Percolator/Core/Kernels.lean#L485) | [`deriveAdlU64_spec`](Percolator/Verify/AbstractKernelSpecsCtx.lean#L639), [`proportionalRawRedU64_spec`](Percolator/Verify/AbstractKernelSpecsCtx.lean#L670), [`postAdlRawAddU64_spec`](Percolator/Verify/AbstractKernelSpecsCtx.lean#L681), [`proportionalOiForRawU64_spec`](Percolator/Verify/AbstractKernelSpecsCtx.lean#L676) |
| `effQtyCeil`, `legCloseCap`, `legEffectiveQty` | [`effQtyCeil`](Percolator/Core/Kernels.lean#L238) | [`effQtyCeil_spec`](Percolator/Verify/AbstractKernelSpecsCtx.lean#L726), [`legCloseCap_spec`](Percolator/Verify/AbstractKernelSpecsCtx.lean#L731), [`legEffectiveQty_spec`](Percolator/Verify/AbstractKernelSpecsCtx.lean#L743) |
| `sideCapAndRedU64` | [`sideCapAndRedU64`](Percolator/Core/Kernels.lean#L889) | [`sideCapAndRedU64_spec`](Percolator/Verify/AbstractCensorshipBounds.lean#L235), [`compiled_close_strictly_reduces_position`](Percolator/Verify/PromiseCoreLiqAndAdl.lean#L248) |
| `findLegLoop`, `findEmptySlotLoop`, `freeLegIfEmpty`, `checkAllLegsFlatLoop` | [`findLegLoop`](Percolator/Core/Kernels.lean#L170) | [`findLegLoop_spec`](Percolator/Verify/AbstractKernelSpecsCtx.lean#L790), [`findEmptySlotLoop_spec`](Percolator/Verify/AbstractKernelSpecsCtx.lean#L800), [`freeLegIfEmpty_spec`](Percolator/Verify/AbstractKernelSpecsCtx.lean#L874), [`checkAllLegsFlatLoop_spec`](Percolator/Verify/AbstractKernelSpecsCtx.lean#L809) |
| `verifyLegFreshAgainstMkt`, `verifyLegMktFresh`, `checkAllLegsFreshLoop`, `requirePortfolioIm` | [`verifyLegFreshAgainstMkt`](Percolator/Core/Kernels.lean#L297) | [`verifyLegFreshAgainstMkt_spec`](Percolator/Verify/AbstractKernelSpecs.lean#L20), [`verifyLegMktFresh_spec`](Percolator/Verify/AbstractTradeAndLiqSpecs.lean#L75), [`checkAllLegsFreshLoop_spec`](Percolator/Verify/AbstractKernelSpecsCtx.lean#L910), [`requirePortfolioIm_header`](Percolator/Verify/AbstractTradeAndLiqSpecs.lean#L137) |
| `mulHi64`, `satAddGain`, `adlDustMargin`, `activeEffQty` | [`mulHi64`](Percolator/Core/Kernels.lean#L216) | [`mulHi64_spec`](Percolator/Verify/AbstractKernelSpecsCtx.lean#L524), [`satAddGain_toNat`](Percolator/Verify/AbstractKernelSpecs.lean#L823), [`adlDustMargin_toNat`](Percolator/Verify/AbstractKernelSpecsCtx.lean#L632), [`activeEffQty_spec`](Percolator/Verify/AbstractKernelSpecsCtx.lean#L735) |
| `legPtrAt`, `zeroWordsLoop`, `findMktInArrLoop`, `findMktInTrailLoop` | [`legPtrAt`](Percolator/Core/Kernels.lean#L164) | [`legPtrAt_eq`](Percolator/Verify/AbstractKernelSpecsCtx.lean#L232), [`zeroWordsLoop_eq`](Percolator/Verify/AbstractKernelSpecsCtx.lean#L830), [`findMktInArrLoop_pure`](Percolator/Verify/AbstractTradeAndLiqSpecs.lean#L40), [`findMktInTrailLoop_readback`](Percolator/Verify/AbstractTradeAndLiqSpecs.lean#L49) |
| `tradeCore` | [`tradeCore`](Percolator/Core/Kernels.lean#L940) | [`tradeCore_openImChecks`](Percolator/Verify/AbstractTradeAndLiqSpecs.lean#L152) (opening IM checks only) |
| `applySidePay` | [`applySidePay`](Percolator/Core/SimpleOps.lean#L151) | [`applySidePay_usd_roundtrip_bleed_bound`](Percolator/Verify/TypedAdlSafety.lean#L83) (arithmetic) |
| `validateMatcherHeader`, `validateMatcherLeg` | [`validateMatcherHeader`](Percolator/Core/TradeAndLiqOps.lean#L470) | [`matcherHeader_valid`](Percolator/Verify/AbstractTradeAndLiqSpecs.lean#L23), [`matcherLeg_valid`](Percolator/Verify/AbstractTradeAndLiqSpecs.lean#L29) |
| `settleMatcherOffersLoop`, matcher CPI | [`settleMatcherOffersLoop`](Percolator/Core/TradeAndLiqOps.lean#L605) | [`settleMatcherOffersLoop_spec`](Percolator/Verify/AbstractTradeAndLiqSpecs.lean#L707), [`matcherCpi_single_preserves`](Percolator/Verify/AbstractTradeAndLiqSpecs.lean#L487), [`matcherCpi_three_preserves`](Percolator/Verify/AbstractTradeAndLiqSpecs.lean#L497) |

**Kernels with no dedicated spec theorem in this stack:** `bilateralReduceCore`,
`closeSingleLegSide`, `applyExecSpread`, `creditTradeFee`, `creditLegRaw`, `debitLegRaw`, `findOrAllocLegSlot`,
`legCloseCapU64`, `sideCloseCap`, `blendPremium`, `fillPremium`, `updatePremiumEwma`,
`checkSysProg`, `loadOptU8`, `loadOptU64`. The small guard and read helpers `pubkeyIsZero`, `checkTokenProg`,
`checkDexVaultAndMint`, `checkFundingCfg`, `getClockSlot`, `checkOracleFresh` and `sideEffQty` have no
dedicated theorem either; they are unfolded inside the handler specs that run through them. `tradeCore` has
only the opening-margin statement above and the hand-off IM check
[`tradeCore_handOffImCheck`](Percolator/Verify/AbstractTradeAndLiqSpecs.lean#L555). `tradeNettedCore` has only the
flip rule [`tradeNettedCore_flip_bothIm`](Percolator/Verify/PromiseCoreBackwardSafety.lean#L88): under an assumed
portfolio layout, an opened residual passes IM on both portfolios and a hand-off that uses up the rest passes it on its
receiver. `sweepResolvedDust` has only the frame
[`sweepResolvedDust_preserves_pfl`](Percolator/Verify/AbstractTradeAndLiqSpecs.lean#L236) (it keeps the portfolio
header and all 8 legs, which is how [`handleClaimResolved_spec`](Percolator/Verify/AbstractTradeAndLiqSpecs.lean#L361)
reads the claimed leg's `posPnl = 0` and `resolvedPayout = 0` at `post`, `#202`). The legacy
stack carried invariant-preservation frames for most of these; they were removed. An auditor must read these
kernels in source.

---

## 4. All 21 Live Opcodes + Dead Opcodes 1-to-1 Audit Matrix

[`dispatch`](Percolator/Core/Dispatch.lean#L12) routes byte `ix[0]` to the 21 live handlers and rejects dead opcodes
(`1, 3, 15, 18, 20, ≥26`) with `PErr.invalidInstruction` (`123`). [`entrypoint`](Percolator/Core/Dispatch.lean#L61) wraps it with
`SolanaM.runEntry`.

- **Dispatcher structure (proved):** [`dispatch_cases`](Percolator/Verify/TypedChainComposition.lean#L136) splits a
  successful run into the 21 opcode/handler pairs.
  [`dispatch_eq_route`](Percolator/Verify/TypedChainComposition.lean#L83),
  [`dispatch_invalid_opcodes_err`](Percolator/Verify/TypedChainComposition.lean#L90) and
  [`dispatch_empty_ix_err`](Percolator/Verify/TypedChainComposition.lean#L108) cover routing, dead opcodes and empty
  instruction data.
- **Per-handler invariant preservation (`HandlerPres w op`): proved for all 21 opcodes** (`#200` G1).
  [`WaveHandlers`](Percolator/Verify/TypedChainComposition.lean#L373) bundles the 21 obligations and
  [`core_wave_handlers`](Percolator/Verify/PromiseCoreWaveHandlersLiq.lean#L1054) constructs it for every `TypedWorld`,
  from [`simpleOpsPres`](Percolator/Verify/PromiseCoreWaveHandlersSimple.lean#L663) (ops 0, 2, 4, 5, 14, 16, 19, 22),
  [`vaultOpsPres`](Percolator/Verify/PromiseCoreWaveHandlersVault.lean#L414) (ops 6, 7, 8, 9, 21, 24, 25) and
  [`tradeOpsPres`](Percolator/Verify/PromiseCoreWaveHandlersLiq.lean#L1049)
  ([`refreshLeg_both`](Percolator/Verify/PromiseCoreWaveHandlersTrade.lean#L512),
  [`trade_both`](Percolator/Verify/PromiseCoreWaveHandlersTradeCore.lean#L1013),
  [`liquidate_both`](Percolator/Verify/PromiseCoreWaveHandlersLiq.lean#L1025),
  [`clearDeadLeg_both`](Percolator/Verify/PromiseCoreWaveHandlersTrade.lean#L1126),
  [`claimResolved_both`](Percolator/Verify/PromiseCoreWaveHandlersTrade.lean#L956),
  [`tradeWithMatcher_both`](Percolator/Verify/PromiseCoreWaveHandlersTradeMatcher.lean#L638), via `.pres`). Each is a backward
  statement: from `w.Inv c`, a successful run commits to a chain with `w.Inv`, `w.Frozen` and the vault ledger
  inequalities, under `AgaveTxBounds`, `CpiPolicyAgave`, `Token2022NoOwnerEscalation`, the signer policy and
  `VaultSeedScope` ([`PROOFS.md` §6.7](PROOFS.md#67-wavehandlers-all-21-handler-obligations-eight-files-200-g1)).
- **Insurance-step and buffer-step laws `MktInsStepLaw`, `MktBufStepLaw`: proved for all 21 opcodes** (`#206` row E / G5, `#220`).
  [`core_op_mktInsStepLaw`](Percolator/Verify/PromiseCoreMktInsLaw.lean#L190),
  [`core_dispatch_mktInsStepLaw`](Percolator/Verify/PromiseCoreMktInsLaw.lean#L199),
  [`core_op_mktBufStepLaw`](Percolator/Verify/PromiseCoreMktInsLaw.lean#L209) and
  [`core_dispatch_mktBufStepLaw`](Percolator/Verify/PromiseCoreMktInsLaw.lean#L218) derive `MktInsStepLaw w.progId
  signers` and full `MktBufStepLaw w.progId signers` (`BufStatusMono`, `BufResolvedSweep` with
  `bufPreSweep`/`BufResolvedRouting`, insurance/fronted/bad-debt frame on signed buffer withdrawal, and exact
  `cumBadDebtPaid` delta on non-resolution buffer drops) across all 21 live Core opcodes (ops 0, 2, 4, 5, 10–14, 17,
  19, 22, 23 via `HandlerRel` `InsRel` / `BufRel`, 16 via `ResolveRel` / `BufRel`, and the seven vault ops via
  `PostGen`), under the same per-step premises with `TxVaultScope`.
- **Whole-dispatch invariants:**
  [`typedChainTrace_preserves_globalInv`](Percolator/Verify/TypedChainComposition.lean#L612),
  [`typedChainTrace_vault_never_insolvent`](Percolator/Verify/TypedChainComposition.lean#L622) and
  [`typedChainTrace_no_unauthorized_outflow`](Percolator/Verify/TypedChainComposition.lean#L627) take `WaveHandlers` and
  hold on compiled traces once it is passed
  ([`core_compiled_trace_preserves_globalInv`](Percolator/Verify/PromiseCoreWaveHandlersLiq.lean#L1168) and
  [`core_compiled_trace_no_unauthorized_outflow`](Percolator/Verify/PromiseCoreWaveHandlersLiq.lean#L1173) are the first
  and third without the argument); Agave traces also need
  [`VaultScopedTrace`](Percolator/Verify/TypedChainComposition.lean#L566) on outflow opcodes `7, 9, 12, 21, 25`, and on
  every matcher step `Token2022NoOwnerEscalation` for the matcher's CPI handler (the `matcherTx` case of
  [`VaultScopedStep`](Percolator/Verify/TypedChainComposition.lean#L541)).
- **One concrete successful run (Witness):** [`test92_handleInitDex_committed_exists`](Percolator/Verify/TypedToken2022InitFixture.lean#L85-L103)
  and [`test92_handleInitDex_exists`](Percolator/Verify/TypedToken2022InitFixture.lean#L102) show that `handleInitDex` returns `.ok` and commits the
  vault fields on one fixed KYC Token-2022 mint fixture, with [`test92_bounds`](Percolator/Verify/TypedToken2022InitFixture.lean#L90) giving its
  transaction bounds. It is a single closed instance, not a general success theorem.
- **Not proved:** market PnL solvency after every opcode, finite account sums across opcodes, and general
  handler-success theorems for the 21 live handlers. Eight handlers have a single-transaction forward theorem on
  compiled `dispatch`, each under the stated restriction: `StartWindDown`
  ([`op14_startWindDown_constructive`](Percolator/Verify/PromiseCoreWindDownFwd.lean#L60)), `ResolveMarket` only with
  `totalPosPnl ≠ 0` ([`op16_resolveMarket_constructive`](Percolator/Verify/PromiseCoreWindDownFwd.lean#L340)),
  `CloseAccount` ([`op19_closeAccount_constructive`](Percolator/Verify/PromiseCoreWindDownFwd.lean#L133)), `RefreshLeg`
  only in its one-byte form ([`op10_refreshLeg_constructive`](Percolator/Verify/PromiseCoreCranksFwd.lean#L484)),
  `ClearDeadLeg` only on a side with zero open interest
  ([`op13_clearDeadLeg_constructive`](Percolator/Verify/PromiseCoreCranksFwd.lean#L384)), `ClaimResolved` only with
  `posPnl < totalPosPnl` ([`op17_claimResolved_constructive`](Percolator/Verify/PromiseCoreCranksFwd.lean#L545)),
  `WithdrawCollateral` only from a portfolio with no active leg on classic SPL Token
  ([`op7_flat_withdraw_exists`](Percolator/Verify/PromiseCoreFlatWithdrawFwd.lean#L376)), and `Trade` only for the
  mode-1 reduce of both settled legs on unreduced sides, partial or full, with the off-mark spread payer closing in full
  ([`core_dispatch_bilateral_reduce_close_exists`](Percolator/Verify/PromiseCoreTradeFwd.lean#L400)).
- **Write frames over `Core.dispatch` (Compiled, 21 of 21 opcodes; `#139`, `#178` / `#182`):** derived directly from
  `WaveHandlers` (`core_handler_kept`), a successful serialized `Core.dispatch` leaves every existing `Market`
  still a `Market` (`IsMktAcct`) — retirement is ruled out on all 20 opcodes other than 19 (`CloseAccount`) —
  keeping `markPrice`, `lastOracleSlot`, `kLong` and
  `kShort` unless the opcode is 4, including `Liquidate` in both modes
  ([`core_dispatch_oracle_field_frame_21`](Percolator/Verify/PromiseCoreWaveHandlersLiq.lean#L1136)), keeping
  `cumBadDebtPaid` unless it is 13 or a mode-0 `Liquidate` with `ix[1] ≠ 1`
  ([`core_dispatch_nonbankrupt_preserves_cumBadDebtPaid_21`](Percolator/Verify/PromiseCoreWaveHandlersLiq.lean#L1148)),
  and keeping `buffer` unless it is 13, 16, 17, 24, 25 or a mode-0 `Liquidate` with `ix[1] ≠ 1`
  ([`core_dispatch_nonbankrupt_preserves_buffer_21`](Percolator/Verify/PromiseCoreWaveHandlersLiq.lean#L1159));
  mode-1 `Liquidate` takeover is covered in all three. Assumed: `AgaveTxBounds`, `w.Inv c`, `CpiPolicyAgave`,
  `Token2022NoOwnerEscalation`, `ExtendedSignerOk` and `w.TxVaultScope`.

| Op | Handler | Source | Backward spec | User-level summary |
|---:|---|---|---|---|
| **0** | `handleInitDex` | [`handleInitDex`](Percolator/Core/SimpleOps.lean#L21) | [`handleInitDex_spec`](Percolator/Verify/AbstractSimpleSpecs.lean#L807) | [`initDex_summary`](Percolator/Verify/PromiseCoreCompiledBridge.lean#L146); concrete successful fixture [`test92_handleInitDex_committed_exists`](Percolator/Verify/TypedToken2022InitFixture.lean#L85) |
| **2** | `handleCreateMarket` | [`handleCreateMarket`](Percolator/Core/SimpleOps.lean#L67) | [`handleCreateMarket_spec`](Percolator/Verify/AbstractSimpleSpecs.lean#L917) | — |
| **4** | `handleUpdateOracle` | [`handleUpdateOracle`](Percolator/Core/SimpleOps.lean#L179) | [`handleUpdateOracle_spec`](Percolator/Verify/AbstractSimpleSpecs.lean#L515) | [`updateOracle_summary`](Percolator/Verify/PromiseCoreCompiledBridge.lean#L154), [`core_op4_oracle_auth_and_clamp`](Percolator/Verify/TypedOracleAdapterSpecs.lean#L28) |
| **5** | `handleInitPortfolio` | [`handleInitPortfolio`](Percolator/Core/SimpleOps.lean#L261) | [`handleInitPortfolio_spec`](Percolator/Verify/AbstractSimpleSpecs.lean#L188) | — |
| **6** | `handleDepositCollateral` | [`handleDepositCollateral`](Percolator/Core/VaultOps.lean#L36) | [`handleDepositCollateral_spec`](Percolator/Verify/AbstractVaultSpecsCollateral.lean#L282) | [`depositCollateral_summary`](Percolator/Verify/PromiseCoreCompiledBridge.lean#L179) |
| **7** | `handleWithdrawCollateral` | [`handleWithdrawCollateral`](Percolator/Core/VaultOps.lean#L59) | [`handleWithdrawCollateral_spec`](Percolator/Verify/AbstractVaultSpecsCollateral.lean#L381) | [`withdrawCollateral_summary`](Percolator/Verify/PromiseCoreCompiledBridge.lean#L189), [`compiled_withdraw_guards_match_model`](Percolator/Verify/PromiseCoreFlatExit.lean#L144) |
| **8** | `handleDepositInsurance` | [`handleDepositInsurance`](Percolator/Core/VaultOps.lean#L108) | [`handleDepositInsurance_gen_noWrap`](Percolator/Verify/AbstractVaultSpecsCollateral.lean#L189) | — |
| **9** | `handleWithdrawInsurance` | [`handleWithdrawInsurance`](Percolator/Core/VaultOps.lean#L140) | [`handleWithdrawInsurance_gen`](Percolator/Verify/AbstractVaultSpecsCollateral.lean#L192) | — |
| **10** | `handleRefreshLeg` | [`handleRefreshLeg`](Percolator/Core/TradeAndLiqOps.lean#L75) | [`handleRefreshLeg_spec`](Percolator/Verify/AbstractTradeAndLiqSpecs.lean#L410) | — |
| **11** | `handleTrade` | [`handleTrade`](Percolator/Core/TradeAndLiqOps.lean#L123) | [`handleTrade_spec`](Percolator/Verify/AbstractTradeAndLiqSpecs.lean#L184) | [`trade_summary`](Percolator/Verify/PromiseCoreCompiledBridge.lean#L165) |
| **12** | `handleLiquidate` | [`handleLiquidate`](Percolator/Core/TradeAndLiqOps.lean#L186) | [`handleLiquidate_spec`](Percolator/Verify/AbstractTradeAndLiqSpecs.lean#L300) | [`liquidate_summary`](Percolator/Verify/PromiseCoreCompiledBridge.lean#L210), [`healthy_position_immune_to_liquidation`](Percolator/Verify/PromiseCoreLiqAndAdl.lean#L78) |
| **13** | `handleClearDeadLeg` | [`handleClearDeadLeg`](Percolator/Core/TradeAndLiqOps.lean#L382) | [`handleClearDeadLeg_spec`](Percolator/Verify/AbstractTradeAndLiqSpecs.lean#L511) | — |
| **14** | `handleStartWindDown` | [`handleStartWindDown`](Percolator/Core/SimpleOps.lean#L272) | [`handleStartWindDown_spec`](Percolator/Verify/AbstractSimpleSpecs.lean#L123) | [`compiled_startWindDown_needs_stale_oracle`](Percolator/Verify/PromiseCoreOutageWindDown.lean#L247) |
| **16** | `handleResolveMarket` | [`handleResolveMarket`](Percolator/Core/SimpleOps.lean#L287) | [`handleResolveMarket_spec`](Percolator/Verify/AbstractSimpleSpecs.lean#L336) | — |
| **17** | `handleClaimResolved` | [`handleClaimResolved`](Percolator/Core/TradeAndLiqOps.lean#L431) | [`handleClaimResolved_spec`](Percolator/Verify/AbstractTradeAndLiqSpecs.lean#L361) | [`payout_matches_compiled_claim`](Percolator/Verify/PromiseCoreOutageWindDown.lean#L239) |
| **19** | `handleCloseAccount` | [`handleCloseAccount`](Percolator/Core/SimpleOps.lean#L314) | [`handleCloseAccount_spec`](Percolator/Verify/AbstractSimpleSpecs.lean#L609) | — |
| **21** | `handleClaimReward` | [`handleClaimReward`](Percolator/Core/VaultOps.lean#L243) | [`handleClaimReward_complete`](Percolator/Verify/AbstractVaultSpecsCollateral.lean#L210) | — |
| **22** | `handleSetPortfolioMatcher` | [`handleSetPortfolioMatcher`](Percolator/Core/SimpleOps.lean#L353) | [`handleSetPortfolioMatcher_spec`](Percolator/Verify/AbstractSimpleSpecs.lean#L263) | — |
| **23** | `handleTradeWithMatcher` | [`handleTradeWithMatcher`](Percolator/Core/TradeAndLiqOps.lean#L660) | [`handleTradeWithMatcher_spec`](Percolator/Verify/AbstractTradeAndLiqSpecs.lean#L729) | [`handleTradeWithMatcher_auth_spec`](Percolator/Verify/AbstractTradeAndLiqSpecs.lean#L789) |
| **24** | `handleDepositBuffer` | [`handleDepositBuffer`](Percolator/Core/VaultOps.lean#L175) | [`handleDepositBuffer_gen`](Percolator/Verify/AbstractVaultSpecsCollateral.lean#L198) | — |
| **25** | `handleWithdrawBuffer` | [`handleWithdrawBuffer`](Percolator/Core/VaultOps.lean#L208) | [`handleWithdrawBuffer_gen`](Percolator/Verify/AbstractVaultSpecsCollateral.lean#L207) | — |
| **Dead** (`1,3,15,18,20,≥26`) | `SolanaM.fail PErr.invalidInstruction` | [`dispatch`](Percolator/Core/Dispatch.lean#L12) | [`dispatch_invalid_opcodes_err`](Percolator/Verify/TypedChainComposition.lean#L90) | [`certified_core_unknown_opcode_rejects`](Percolator/Verify/TypedCertifiedCore.lean#L166) (conditional on the artifact) |

**How to read two of the summaries.**

- [`trade_summary`](Percolator/Verify/PromiseCoreCompiledBridge.lean#L165) is the direct trade, **opcode 11**. It
  establishes signatures from the accounts supplied in the two authority slots and two distinct portfolio keys. It does
  not establish that those signers equal the owners stored in the portfolios.
- [`liquidate_summary`](Percolator/Verify/PromiseCoreCompiledBridge.lean#L210) chains
  `unpack → getClockSlot → findLegLoop → settleAndRefreshLeg → liqFreshState` and the liquidatable guard
  directly from the successful run, via the one shared execution `handleLiquidate_spec`; the loop context's
  trailing cursor and count are bound to the handler's own `liqTrail` block. The fee cap, the fee transfer and
  `post` are not in it; the fee cap is only
  in `handleLiquidate_spec`, which pins neither `maxFee` nor the transfer states.
  [`healthy_position_immune_to_liquidation`](Percolator/Verify/PromiseCoreLiqAndAdl.lean#L78) binds the exact leg index `findLegLoop`
  selects and the exact `mode == 0` flag read from the instruction.

**Mapping to the Core model.** The 21 broad actions of [`CoreAction`](Percolator/Verify/PromiseCoreWorld.lean#L132) are one per opcode
family plus `externalNoise`. They are not in one-to-one correspondence with the 21 opcodes: for example
`trade` covers Ops 11 and 23, and one compiled transaction may correspond to several model steps. The model
omits prices, funding and PnL formulas and keeps pools global. Checking that each `CoreStep` constructor is a
sound abstraction of its handlers is manual review until the refinement is proved
([`PROOFS.md` gap G2](PROOFS.md#8-known-proof-gaps)).

**Tests.** Runtime coverage is in [`svm-runner/src/main.rs`](svm-runner/src/main.rs) and
[`svm-runner/src/boring_tests.rs`](svm-runner/src/boring_tests.rs) (97 `#[test]` functions, counted from
source, not re-run for this document). Tests are execution evidence, not theorems.

---

## 5. Independent Verification Checklist

1. **Check all Lean proofs and the hygiene audit** (axioms limited to
   `[propext, Classical.choice, Quot.sound]`, no `sorry`):
   ```bash
   lake build --wfail Percolator Percolator.Verify.TypedHygieneCheck
   ```

2. **Check module reachability, the certified index and the documentation** (source-text checks only):
   ```bash
   python3 -B scripts/check_orphans.py
   python3 -B scripts/check_certified_artifacts.py
   python3 -B scripts/check_docs.py
   ```

3. **Compile and `--certify` the typed core** (entry module `Percolator.Core.Dispatch`, entrypoint
   `Percolator.Core.entrypoint`; the ten companions and two fixtures are built the same way in
   [`scripts/build-and-test.sh`](scripts/build-and-test.sh)):
   ```bash
   lake build lean-svm:lean-svm && \
     LEAN_PATH=".lake/packages/lean-svm/.lake/build/lib/lean:.lake/build/lib/lean" \
     .lake/packages/lean-svm/.lake/build/bin/lean-svm build Percolator.Core.Dispatch \
       Percolator.Core.entrypoint -o build/percolator.so --certify
   ```
   This builds `percolator.so` only. Do not follow it with
   `scripts/check_certified_artifacts.py --check-build-dir build`: that option checks **all 12** indexed ELFs
   (not just Core) and reports every absent one as an error, so it fails after a Core-only build. Run it after
   step 4, which builds all of them. To check Core alone, compare `wc -c` and `sha256sum` of
   `build/percolator.so` with the Core entry of the index by hand.
   Expected sizes and SHA-256 digests for the 12 targets are pinned in [`TypedCertifiedIndex`](Percolator/Verify/TypedCertifiedIndex.lean).

4. **Run the full pipeline** (proofs, 13 `--certify` ELFs, LiteSVM suites, `cargo test --release`):
   ```bash
   ./scripts/build-and-test.sh
   # All 12 indexed ELFs now exist: compare each with its pinned size and digest.
   python3 -B scripts/check_certified_artifacts.py --check-build-dir build
   ```

5. **Read the hypotheses.** For every theorem you rely on, check whether it takes `RefinesStep`, `CoreRely`,
   `CheckedArtifact`, a replay certificate with its source, input and runtime obligations, a CPI contract or
   an exit-game rely. Those are not discharged. An argument `H : WaveHandlers w` is supplied by
   `core_wave_handlers w`.

---

## 6. Certification & TCB Boundary

Full detail for all 12 targets: [`PROOFS.md` §5.1](PROOFS.md#51-certification--tcb-boundary). The 12 targets
are `Core`, `PercolatorVault`, `InsuranceModule`, `RewardModule`, `GovernanceModule`, `IncentivesModule`,
`OracleAdapter`, `OracleAmmMatcher`, `EwmaOracle`, `Matcher`, `LimitMatcher` and the test fixture `EvilMatcher`.

**Vocabulary (all defined in the pinned compiler, not here).**

- `ProgramMachine`: the sBPF machine semantics an ELF runs on in the model.
- `StrictElfArtifact`: the older artifact record, indexed by a Lean environment and entrypoint and carrying
  the compile equation. The current Core leaf takes no such parameter; the name survives only in a docstring.
- `CheckedArtifact sz hex`: the environment-independent replacement: validator acceptance plus ELF byte size
  `sz` and SHA-256 digest `hex`. It does not itself say which Lean program the ELF came from. The Core leaf
  already took a `CheckedArtifact` in the parent of the reduction commit (`3cd058ee`, from `#169`); the
  reduction did not introduce it.
- `FullCursorReplayCertificate`: a replayable certificate for the cursor-scratch ABI that yields a
  `CheckedArtifact`. It does not discharge the rest: the replay theorem still takes separate source, input
  and runtime obligations as hypotheses (`SourceCorrespondenceOn`, the per-input runtime preconditions
  `CursorRuntimeInput` and the per-input source-level obligations `CursorSourceObligations`). (`FullReplayCertificate` is the direct-ABI variant used by `EvilMatcher`, with its own input
  and runtime premises.)

**The Core leaf** [`TypedCertifiedCore`](Percolator/Verify/TypedCertifiedCore.lean) pins `percolator.so` at `113,664` bytes and proves, for any
`art : CheckedArtifact expectedElfSize expectedSha256Hex` and per-input `CheckedCursorRuntimeObligations`:

| Theorem | Says |
|---|---|
| [`certified_core_refines_dispatch_ok`](Percolator/Verify/TypedCertifiedCore.lean#L149) | A successful `Core.dispatch` run is matched by a non-trapping, deterministic halting `ProgramMachine` run of the artifact with code `0`, agreeing with the Lean post-state on account memory and host metadata (stack pointer ignored) |
| [`certified_core_refines_dispatch_err`](Percolator/Verify/TypedCertifiedCore.lean#L158) | The same for an error return |
| [`certified_core_unknown_opcode_rejects`](Percolator/Verify/TypedCertifiedCore.lean#L166), [`certified_core_empty_ix_rejects`](Percolator/Verify/TypedCertifiedCore.lean#L177) | Dead opcodes and empty instruction data are rejected by the artifact |
| [`certified_core_chain_txn_commit`](Percolator/Verify/TypedCertifiedCore.lean#L187) | The committed `Chain` state equals the Lean transaction semantics |
| [`certified_core_chain_step_preserves_globalInv`](Percolator/Verify/TypedCertifiedCore.lean#L71) | The global invariant survives the machine step with **no `WaveHandlers` premise** (`PromiseCoreWaveHandlersLiq.core_wave_handlers` is supplied internally), **additionally given** stack-relocation agreement |
| [`certified_core_full_cursor_replay_chain_step`](Percolator/Verify/TypedCertifiedCore.lean#L105) | The invariant-preserving step stated from a `FullCursorReplayCertificate` with **no `WaveHandlers` premise**, **still given** `SourceCorrespondenceOn`, `CursorRuntimeInput`, `CursorSourceObligations` and `StackSpAccAgreement` |

For multi-step Core histories on a checked ELF, [`certified_core_trace_preserves_globalInv`](Percolator/Verify/PromiseCertifiedForward.lean#L353)
and [`certified_core_trace_no_unauthorized_outflow`](Percolator/Verify/PromiseCertifiedForward.lean#L360) likewise take no
`WaveHandlers` premise.

**Still parameters, not discharged (`#169`):** the artifact `art`, the replay certificate together with its source,
input and runtime obligations (`SourceCorrespondenceOn` from Lean `dispatch` to compiler IR, `CursorRuntimeInput`,
`CursorSourceObligations`), the per-input `CheckedCursorRuntimeObligations` and `StackSpAccAgreement`. No concrete
artifact for `percolator.so` is constructed in Lean. Non-vacuity is shown on toy programs only
([`cursor_strict_discharge_nonvacuous`](Percolator/Verify/TypedCertifiedElfNonVacuity.lean#L198),
[`helperCall_serializeTxWithCpiSp_satisfiable`](Percolator/Verify/TypedCertifiedElfNonVacuity.lean#L128)).

**Outside the model:** the Agave loader, interpreter and JIT; that the deployed bytes are this ELF; that the
upgrade authority has been removed; the quote mint's freeze and Token-2022 policy.
