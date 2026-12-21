# ZTS Plan — Issue #262 (`Percolator.Oracles` Audit Hardening)

- **Repo / Branch:** `/home/ubuntu/perc-iss-262` on `iss-262` (from `47ccb3ae`)
- **Hard invariants:** 0 changes to `Percolator/OracleAdapter.lean` and `Percolator/EwmaOracle.lean`; 0 `Core`/`Verify` imports in `Percolator/Oracles/Audit/`; `Audit / Impl < 0.85x` (`1,173L / 1,465L = 0.80x`); pure kernel axioms `[propext, Classical.choice, Quot.sound]`; incremental leaf builds only.

## Bisection

### Half 1 — Adapter Pyth V2 + CPI Target/Metas/Seeds + Crank Post-State/Frame + Loaded Expo -8 / Funding / Hybrid NVs
- **H1a (est. 0.4h / actual ~0.35h):** `Audit/OracleAdapter.lean` shared Pyth V2 view/validity/scaling (`pythScaleOk`, `pythFreshOk`, `pythValidQuote`, `customValidQuote`), non-vacuous `readBasePubId`, `UpdateOracleCpiBound` (target `percProg`, metas, signer PDA seeds), Adapter P3/P4 Pyth V2 + price binding + crank post-state/frame, plus `AdapterCrankPythLoadedNV` & `AdapterCrankHybridNV` specs.
- **H1b (est. 0.6h / actual ~0.55h):** Fresh leaves `Proofs/OraclesPyth.lean` (`767L`), `Proofs/OraclesCpiFrame.lean` (`499L`), `Proofs/OracleAdapterCrankFrame.lean` (`425L`), `Proofs/OraclesPythNV.lean` (`267L`) + generalized `OraclesCpiBound.lean` + wired `OracleAdapterCrank{,Post}.lean` & `OracleAdapterNV.lean` — green `OracleAdapterNV` build.

### Half 2 — EWMA Pyth V2 + Vacuous Arm Fix + CPI/Post-State/Frame + Settling/After-Hours NVs + `AUDIT.md`
- **H2a (est. 0.6h / actual ~0.55h):** `Audit/EwmaOracle.lean` EWMA P3/P4/P5/P6 Pyth V2 validity + `ewmaLiveStepBound` price binding + `#50`/C-1 + vacuous `STATE_LIVE` fix + `UpdateOracleCpiBound` + crank post-state/frame (`STATE_SETTLING` irreversibility) + fresh leaf `Proofs/EwmaPyth.lean` (`764L`) + wired `EwmaOracleCrankPost.lean` / `EwmaOracleSettle.lean`.
- **H2b (est. 0.4h / actual ~0.25h):** Fresh leaf `Proofs/EwmaPythNV.lean` (`389L`: Pyth V2 `expo = -8` loaded crank NV, `STATE_SETTLING` crank NV, `MODE_AFTER_HOURS` fallback NV, Pyth V2 `TriggerSettle` NV) + wired `EwmaOracleNV.lean` + trimmed Audit formatting to `1,173L` (`0.80x`) + fixed `Percolator/Oracles/AUDIT.md` verbatim + all gates green + commit on `iss-262`.

## Progress Log
- [x] H1a: `Audit/OracleAdapter.lean` updated
- [x] H1b: `OraclesPyth.lean` + `OraclesCpiFrame.lean` + `OracleAdapterCrankFrame.lean` + `OracleAdapterCrank/Post` + `OraclesPythNV.lean` + `OracleAdapterNV` green
- [x] H2a: `Audit/EwmaOracle.lean` + `EwmaPyth.lean` + `EwmaOracleCrankPost` + `EwmaOracleSettle` green
- [x] H2b: `EwmaPythNV.lean` + `EwmaOracleNV.lean` (`3038 theorems`) + `AUDIT.md` + all gates green

- [x] **Iss-235 (`#235`):** SIMD-0460 `StrictDataReadSafe` + `GrowthReserveIndependent` (`103` thms across `Simd0460DslSafety.lean` 620L + `Simd0460Safety.lean` 646L) + short-nonzero 258-gate `boring_99` PASS, 0 ELF churn.
