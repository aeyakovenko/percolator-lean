# Zeno Task Scheduler (ZTS) Log — `percolator-lean`

Predicted-versus-actual execution log for tasks scheduled under the Symmetric Zeno Task Scheduler (ZTS).

## Schema

- **Task**: Step ID, issue(s), and goal.
- **First Est.**: Initial total estimate in **agent-hours (`ah`)** (`Half 1 + Half 2`), written down before starting (`1 ah = 60m`).
- **Split**: Bisection into **Half 1** (a real, live simplifying lemma/abstraction — or the riskiest piece as a real lemma spike) and **Half 2** (the rest).
- **Half 1 Actual**: Elapsed agent-hours (`ah` / minutes), commit SHA, and diffstat (`+ins / -del`, net total LOC & Verify LOC delta).
- **Re-est. after H1**: Updated agent-hour estimate for Half 2 (or backward split `H1b`) once Half 1 is on `main`.
- **Half 2 Actual**: Elapsed agent-hours (`ah` / minutes), commit SHA, and diffstat (or pointer to the next step).

## Calibration Summary (2026-12-19)

| Metric | Observation |
|---|---|
| Fixed gate floor per commit | Full `TypedHygieneCheck` + `check_docs` + `check_orphans` + `check_certified_artifacts` + `cargo test` takes `~0.08–0.13 ah` (`5–8m`, improved from `~0.20 ah` after `#120` dynamic work-queue in `ae05eee9`). |
| Typical Half 1 wall time | `0.33–0.75 ah` (`20–45m`, vs initial `0.20–0.25 ah` estimates) — almost every Half 1 cleanly ships and hands Half 2 to a fresh turn. |
| Verify LOC trajectory | Peaked at `50,497` (`caf9b3f7` before `#239` hoist); dropped to `48,424` (`74c779d2`, **`-2,073` below peak**) via SDK hoisting + legacy retirement. |

## Task Log

| Step / Issue | First Est. (ah) | Split (Half 1 \| Half 2) | Half 1 Actual (ah / Time, SHA, Lines) | Re-est. after H1 | Half 2 Actual (ah / Time, SHA, Lines) | Notes |
|---|---|---|---|---|---|---|
| **P6** (`#232`/`#234`/`#235` Op 2 Withdraw) | `0.50 ah` (`0.30 + 0.20`) | **H1:** Migrate Op 2 Withdraw onto `Query.CpiUpdate2` + `withdraw_bounded` \| **H2:** `verify_cpi` + Core Contract | **`1.37 ah`** (82m, `05:12→06:34Z`), `677ca710`, `+1925/-425` (**+1500**) | H2 -> **`0.75 ah`** (paused for `#238` P7 first) | Split across **P8–P9** | First bounded `CpiUpdate2` migration + ELF recert; 39 rows re-pinned, 0 weakened |
| **P7** (`#238` NAV overflow DoS + pin SDK) | `0.42 ah` (`0.23 + 0.18`) | **H1:** Saturate `ins+insFronted` + drop `RequestReady.navFit` + `boring_98` \| **H2:** Pin SDK + Op 3 `Close.runNoClock` | **`0.82 ah`** (49m, `06:34→07:23Z`), `032604b9`, `+607/-193` (**+414**) | H2 -> **`0.42 ah`** (25m, fresh turn P8) | Deferred to **P8** | Closed `#238` in `1.25 ah` from filing; dropped `navFit` premise |
| **P8** (`#232`/`#200` pin SDK + `runNoClock` + minPayout) | `0.42 ah` (`0.20 + 0.22`) | **H1:** Pin SDK `5196e53`, Op 3 `runNoClock`, restore `minPayout` reject, `withdraw_zero_checked` \| **H2:** `CpiUpdate2.verify_cpi` | **`0.65 ah`** (39m, `07:23→08:03Z`), `4255f5c5`, `+146/-116` (**+30**) | H2 -> **`0.75 ah`** (split into P9a + P9b) | Deferred to **P9** | Astra 1st-Pass PASS; restored `#200` `minPayout` row |
| **P9a** (`#228` `withdraw_enabled` + `linked_paid_exact`) | `0.42 ah` (`0.20 + 0.22`) | **H1:** Unfold `withdraw_enabled` (instant+delayed) + `linked_paid_exact` + `satAdd64_toNat` dedup \| **H2:** Full `verify_cpi` instantiation | **`0.85 ah`** (51m, `08:03→08:54Z`), `b07c0209`, `+474/-63` (**+411**) | H2 -> **`0.83 ah`** (50m, fresh turn P9b) | **`1.00 ah`** (60m, `08:54→09:54Z`), `0f6e98dc`, `+3759/-9` (**+3750**) | Astra 1st-Pass PASS on P9a; P9b (`0f6e98dc`) closed `#228` & restored all 10 `#200` Ins/Buf payment rows |
| **P10** (`#120` queue + `#239` retire WithdrawFwd + `#234`) | `0.42 ah` (`0.22 + 0.20`) | **H1:** Dynamic `TypedHygieneCheck` queue + retire `PromiseInsBufWithdrawFwd` + `reaped_market_burn_and_close` \| **H2:** Core Contract + `LedgerTrace` | **`0.33 ah`** (20m, `09:54→10:14Z`), `ae05eee9`, `+576/-1537` (**-961**, Verify **-940**) | H2 -> **`0.42 ah`** (fresh turn P11/P12) | Deferred to **P11–P12** | Closed `#234` & `#120` Part 2; `TypedHygieneCheck` `162s → 100s` |
| **P11** (`#239` `WithdrawEnabled` + `Distinct10`) | `0.42 ah` (`0.20 + 0.22`) | **H1:** Named `WithdrawEnabled`, `Distinct10`, `hCoreTok`, `Nat` dest-credit \| **H2:** Core Op 9/25 `Contract` + `LedgerTrace` | **`0.33 ah`** (20m, `10:14→10:34Z`), `42fd8538`, `+489/-412` (**+77**) | H2 -> **`0.58 ah`** (35m, fresh turn P12) | Deferred to **P12** | Astra 1st-Pass PASS |
| **P12** (`#232` Core `Contract` + `InsExitStep` trace) | `0.42 ah` (`0.23 + 0.18`) | **H1:** `WithdrawBase`, `coreDebitContract`, `InsExitStep`/`InsExitTrace` \| **H2:** `#235` guard 5 short reads | **`0.75 ah`** (45m, `10:34→11:19Z`), `caf9b3f7`, `+2017/-75` (**+1942**) | H2 -> **`0.50 ah`** (queued behind `#239` P13) | Deferred to **P14** | Verified by Anatoly (`32/32 certified, PROOF-EXIT=0`) |
| **P13** (`#239` pin SDK `5430cfc` + `-1.8K` LOC slash) | `0.42 ah` (`0.23 + 0.18`) | **H1:** Pin `5430cfc`, replace CPI writeback via `CpiWriteback.of_forwarded_words2_spl` \| **H2:** `#235` 5 short-read guards | **`0.87 ah`** (52m, `11:19→12:11Z`), `9b615297`, `+514/-2391` (**-1877**, Verify **-1880**) | H2 -> **`0.58 ah`** (35m, fresh turn P14) | Deferred to **P14** | Closed `#239`; Verify LOC `50,497 → 48,617`; 12/12 ELFs byte-identical |
| **P14** (`#235` guard 5 short reads + `boring_99`) | `0.42 ah` (`0.23 + 0.18`) | **H1:** Guard Core Op 19, Vault Ops 3/4/9, Reward Op 2 + recertify 3 ELFs + `boring_99` \| **H2:** `Scalar` cleanup + `#231` CI | **`0.60 ah`** (36m, `12:11→12:47Z`), `38314b3f`, `+264/-18` (**+246**, Verify **+1**) | H2 -> **`0.42 ah`** (25m, fresh turn P15) | Deferred to **P15** | All 12 ELFs SIMD-0460-guarded; `100/100` 258-gate LiteSVM PASS |
| **P15** (`#232` `Query.Scalar` + `#231` CI + Astra trims) | `0.42 ah` (`0.20 + 0.22`) | **H1:** `InsuranceModule` `Query.Scalar` cleanup + `#231` `DispatchStatements` CI + 2 Astra trims \| **H2:** Vault Op 6 `Query.Update` | **`0.40 ah`** (24m, `12:49→13:13Z`), `74c779d2`, `+212/-509` (**-297**, Verify **-194**) | H2 -> **`0.42 ah`** (expanded to Ops 5/6 in P16) | Deferred to **P16** | Verify LOC `48,424` (`-2,073` below peak); `insurance_module.so` byte-identical |
| **P16** (`#232`/`#203`/`#230` Vault Ops 5/6 -> `Query.Update2`) | `0.42 ah` (`0.20 + 0.22`) | **H1:** Migrate Vault Ops 5 & 6 onto `Query.Update2` + `Bounded`/`Safe` + recertify ELF \| **H2:** Migrate Vault Ops 7 & 8 | **`0.45 ah`** (27m, `13:14→13:41Z`), H1 commit, `+565/-380` code+docs (**+185**, Verify **+44** → `48,468`) | H2 -> **`0.42 ah`** (25m, fresh turn P17) | Deferred to **P17** (H1 > 14m stop rule) | Recertified `percolator_vault.so` (`70,640 B`, all 4 stages PASS, `100/100` LiteSVM PASS); folded 2 `74c779d2` Astra trims (`InsuranceContract` dedup + `PROOFS.md` wording) |
