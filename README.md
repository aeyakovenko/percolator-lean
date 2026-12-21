# Percolator — Cross-margin perpetuals on Solana

**Research software. No independent production audit is claimed.** Provided under the
[Apache License 2.0](LICENSE), “AS IS”, without warranty.

[Architecture](ARCHITECTURE.md) · [Per-Program Audit Guides (`#247`)](#per-program-audit-surface-247-audit--128-dsl) ·
[Core Audit](Percolator/Core/AUDIT.md) · [Proof catalog](PROOFS.md) · [Invariants](INVARIANTS.md) ·
[Legacy Core audit guide](AUDIT_CORE.md) · [Build and test](#quickstart-build-test-and-verify)

`percolator-lean` is a margin and settlement engine written in Lean 4 and compiled to sBPF v3 with
[`lean-svm`](https://github.com/aeyakovenko/lean-svm). One portfolio supports eight positions sharing free cash.
Markets have separate price and funding rules, insurance, bankruptcy buffers, payout pots and rewards.
Companion programs provide quoting, pooled liquidity, oracles, incentives and voting.

## What is proved, in one page

The implementation is `13,114` lines of Lean. The proof stack is **`101` files and `42,762` lines** in
[`Percolator/Verify/`](Percolator/Verify/), down from `1,970` files and `417,123` lines (`9.8x` smaller). It
is organised so that a person can audit it top-down:

| Layer | Files | LOC | What it contains |
|---|---:|---:|---|
| **0. Compiled handler & kernel specs** | `32` | `17,319` | For all 21 Core handlers and most companion handlers: *a successful run passed these guards and made these writes* |
| **1. Certified ELF bridges** | `14` | `1,410` | For each of the 12 `--certify` ELF targets: what a certified artifact would imply. Conditional |
| **2. Core user promises** | `28` | `13,371` | A readable ledger model of Core with the user promises proved on it, compiled Core summaries, compiled backward safety (`#200`), two write-frame files (`#139`, `#178` / `#182`), forward existence of seven single Core transactions (Ops 7, 10, 13, 14, 16, 17, 19) and of the mode-1 reduce-only `Trade` (`#199`), the eight files that prove `WaveHandlers` for all 21 opcodes (`#200` G1) and the 21-opcode market-field frames (`#139`, `#178` / `#182`), and `MktInsStepLaw` / `MktBufStepLaw` across all 21 opcodes (`#206` row E / G5, `#220`) |
| **3. Companion & 6-program promises** | `25` | `10,461` | LP exit games, companion promise bundles, a six-program composition model, the compiled `#200` / `#176` / `#206` / `#220` Stage 1 files (backward safety, matcher footprints, the eight-program rely-guarantee assembly, the compiled 6-program `OpContractAuto` per-opcode refinement with zero `coreRebalance`, exit queues), and the `#201` serialized-transaction insurance file |

The remaining two files are the hygiene driver (`201` lines). The build-time audit in
[`TypedHygieneCheck`](Percolator/Verify/TypedHygieneCheck.lean) reported `10,444`
theorems (`9,912` under `Percolator.Verify.` and `532` under `Percolator.Core.Kernels.Specs.`) depending only
on `[propext, Classical.choice, Quot.sound]` (measured on this tree by `lake build --wfail Percolator
Percolator.Verify.TypedHygieneCheck`, 769/769 jobs). Start reading at
[`PromiseMasterIndex`](Percolator/Verify/PromiseMasterIndex.lean).

### Per-Program Audit Surface (`#247` `Audit/` & `#128` DSL)

In parallel with the `Percolator/Verify/` stack above, every production program (Core + all 7 companion groups)
now has a standalone `Audit/` surface with 1-to-1 paired concrete outer-existential (`∃`) `*NV` non-vacuity
witnesses, executable real-entrypoint `Abi/` `#guard` tests, and a human-readable `AUDIT.md` (strictly
`[propext, Classical.choice, Quot.sound]`; **zero `Percolator.Core` imports** in companion `Audit/` modules):

| Program / Group | Audit Guide | `Audit/` Surface | `#128` DSL Status | Highlights & Tracked Follow-Ups |
|---|---|---|---|---|
| **Core (`percolator.so`)** | [`Percolator/Core/AUDIT.md`](Percolator/Core/AUDIT.md) | [`Core/Audit/`](Percolator/Core/Audit/) (`1,637L`, `Audit/Impl = 0.51x`, `46/46` promises) | **21 / 21 live ops** (ALL Core ops: `0, 2, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 16, 17, 19, 21, 22, 23, 24, 25`) | All 21 live ops + C13/C14 ledgers in `AllPromises` + `#core_audit_check` (`Percolator/Core/Check.lean`); Op 12 freshness/healthy-reject/SPL flow follow-up tracked in `#259` |
| **PercolatorVault** | [`Percolator/Vault/AUDIT.md`](Percolator/Vault/AUDIT.md) | [`Vault/Audit/`](Percolator/Vault/Audit/) | Real `dispatch` + `Abi/` | Vault deposit/withdraw/exit promises & `#248` linked Core+SPL witnesses (`#253` ∀ delayed-exit settle follow-up) |
| **InsuranceModule** | [`Percolator/Insurance/AUDIT.md`](Percolator/Insurance/AUDIT.md) | [`Insurance/Audit/`](Percolator/Insurance/Audit/) | Ops 3, 4, 5 on `#128` DSL | Pool deposit/withdraw/delayed-exit/cancel/close promises + Core CPI checks |
| **RewardModule** | [`Percolator/Reward/AUDIT.md`](Percolator/Reward/AUDIT.md) | [`Reward/Audit/`](Percolator/Reward/Audit/) | Real `dispatch` + `Abi/` | All 5 ops (10 promises + 10 `*NV`, `#254` bidder exit follow-up) |
| **GovernanceModule** | [`Percolator/Governance/AUDIT.md`](Percolator/Governance/AUDIT.md) | [`Governance/Audit/`](Percolator/Governance/Audit/) (`Audit/Impl = 0.99x`) | Ops 5, 10 on `#128` DSL | Exact `↔` Finalize/Veto, `∀` forward `UnlockVoteCoins`, full-op 0–10 escrow exclusivity & Genesis solvency (`#255` closed) |
| **IncentivesModule** | [`Percolator/Incentives/AUDIT.md`](Percolator/Incentives/AUDIT.md) | [`Incentives/Audit/`](Percolator/Incentives/Audit/) (`515L < 932L`) | Real `dispatch` + `Abi/` | Ops 0–4 + `GlobalIssuanceCap` + funded Op 5 NV (`#260` PDA/identity binding follow-up) |
| **Oracles** (`OracleAdapter`, `EwmaOracle`) | [`Percolator/Oracles/AUDIT.md`](Percolator/Oracles/AUDIT.md) | [`Oracles/Audit/`](Percolator/Oracles/Audit/) (`926L / 1,465L = 0.63x`) | Real `dispatch` + `Abi/` | 12 universal promises + 12 `*NV` + 28 `#guard`s covering actual emitted `UpdateOracle` CPI payload, Hybrid AH, and EWMA live/AH/settle |
| **Matchers** (`Matcher`, `LimitMatcher`, `OracleAmmMatcher`) | [`Percolator/Matchers/AUDIT.md`](Percolator/Matchers/AUDIT.md) | [`Matchers/Audit/`](Percolator/Matchers/Audit/) (`685L / 2,576L = 0.27x`) | Real `dispatch` + `Abi/` | 14 universal promises + 14 `*NV` + 31 `#guard`s across all 3 matcher binaries |

**Read this before relying on any promise below.** The smaller stack is easier to audit, and it proves *less*
about compiled code than the stack it replaced:

- **User promises are proved on abstract models.** The Core model [`CoreWorld`](Percolator/Verify/PromiseCoreWorld.lean#L65) leaves out
  prices, funding and PnL formulas (every re-mark is an arbitrary value-conserving settlement) and keeps the
  pools as global numbers instead of per market. The link from compiled `Core.dispatch` to that model is a
  hypothesis that is not yet proved.
- **Compiled-code theorems are mostly backward.** They say what a *successful* transaction must have checked.
  Apart from helper kernels, CPI stages, one concrete fixture, three conditional dispatch proofs and thirteen narrowly scoped single transactions (Core
  `StartWindDown`, `ResolveMarket`, `CloseAccount`, `RefreshLeg`, `ClearDeadLeg`, `ClaimResolved`, a flat
  `WithdrawCollateral` and a mode-1 reduce-only `Trade`, Governance `UnlockVoteCoins`, and the request and cancel
  steps of the insurance, buffer and vault exit queues; see
  [Compiled `#200` / `#176` files](#compiled-200--176-files)), they do not say that a transaction succeeds.
- **Whole-trace invariants of the compiled Core rest on a per-handler interface, `WaveHandlers`, which is now proved**
  for all 21 opcodes ([`core_wave_handlers`](Percolator/Verify/PromiseCoreWaveHandlersLiq.lean#L1161)). They are backward
  statements about successful transactions and keep their per-step premises (transaction bounds, the CPI policy, the
  Token-2022 guard, the signer policy and the vault seed scope). `WaveHandlers` covers the SPL v1 Core trace invariants;
  the Token-2022 trace theorems rest on the separate, undischarged interface `Token2022HandlerPres` (G11).
- **The ELF bridges are conditional** on compiler artifacts that are not instantiated in Lean.

The exact list is in [Known proof gaps](#known-proof-gaps). Each promise below is tagged **Model**,
**Compiled**, **Conditional** or **Arithmetic** so the strength is visible at the point of use.

**Can I get my cash out?** *In the Core model:* at every state reachable from genesis, a registered user with positive
cash, no open positions, no locked margin and no delegated matcher has one signed withdrawal that pays their full cash,
with no oracle premise, so it exists during an outage. No history of actions the user did not sign can lower that cash.
*On compiled code:* a successful `WithdrawCollateral` was signed by the portfolio owner and passed the amount and margin
guards. A withdrawal from a **flat** portfolio on classic SPL Token is shown to succeed
([`op7_flat_withdraw_exists`](Percolator/Verify/PromiseCoreFlatWithdrawFwd.lean#L603)). **With an active leg, or on
Token-2022, success of a withdrawal on the compiled program is not proved in this stack.**

[Flat-cash exit (Model)](Percolator/Verify/PromiseCoreFlatExit.lean#L66) ·
[Other-user histories (Model)](Percolator/Verify/PromiseCoreCustodyNi.lean#L133) ·
[Withdrawal guards (Compiled)](Percolator/Verify/PromiseCoreFlatExit.lean#L145) ·
[Bridge to compiled traces (Conditional)](Percolator/Verify/PromiseCoreFlatExit.lean#L119)

## Shared assumptions and deployment checks

Four economic and availability assumptions are factored out of the user stories. Code cannot supply them:

- **Market risk & LVR.** Prices can move against you. Liquidity providers can lose money to better-informed
  traders even with correct prices. No theorem promises a profitable AMM or token value.
- **At least one honest keeper.** Someone must submit valid settlement and liquidation transactions in time and
  supply any capital and account resources a takeover needs. Permissionless access does not guarantee that
  anyone acts.
- **An honest, live oracle.** Price clamps constrain updates. They cannot ensure accurate prices or delivery.
- **A willing, live counterparty.** Closing or trading on a live market needs someone willing to take the other
  side. The LP exit games *assume* a reducing fill is available.

**Deployment verification and upgrade-authority freeze are a separate operational check.** Verify the deployed
bytes and program identities, then remove the loader upgrade authority for every relied-on program. An absent
Core admin opcode alone does not freeze a Solana deployment.
[The loader preservation theorem](Percolator/Verify/PromiseCoreMultiDex.lean#L231) is a model of the
loader's authority rule: it shows an already frozen ProgramData account stays frozen. It does not verify loader
code and does not perform deployment verification.

**Common proof conditions.** Accounts must be valid, signatures authentic, and addresses and PDA seeds covered
by the theorem's scope. The runtime and token program must obey their modeled ownership, signing and transfer
rules. Transactions must reach a block; code does not control ordering or inclusion.

[Account and signer model](Percolator/Verify/TypedChainComposition.lean#L249) ·
[Vault seed scope](Percolator/Verify/TypedChainComposition.lean#L553) ·
[Disjoint-account frame](Percolator/Verify/PromiseCoreMultiDex.lean#L87)

## Blast Radius: What Each Program Can (and Cannot) Break

These are **authority boundaries under the shared runtime assumptions**. A program cannot sign for another
program's PDA or rewrite another program's accounts merely because they are supplied to it. The proofs below
establish handler checks on the Lean programs. They are not a theorem that arbitrary replacement bytecode still
implements those checks. A Core failure can affect companion capital deposited in Core, and a pool failure can
affect all users of that pool.

For the three matchers, **bugs can only spend that AMM's own delegated LP funds**, through the Core interface. A
taker still authorizes its own trade and price limit. This is a custody boundary, not a promise that
counterparties never experience market losses.

The build script defines **13 ELF targets: Core, ten companions and two test fixtures**. No compiled `.so`
artifacts are checked into this repository. The inventory below was checked against
[the build script](scripts/build-and-test.sh) and the program sources. It is not a deployed-byte inspection.

### 1. Core — `percolator.so`

**Area of damage:** Core-owned DEX, market and portfolio state, and collateral in its token vault, including
companion deposits held inside Core.

**Worst case:** A Core bug could corrupt that accounting or lose those funds. Core does not thereby gain
control of independent programs' accounts, mints or pools.

**Proof boundary:** [Vault backing (Model)](Percolator/Verify/PromiseCoreConservation.lean#L128) ·
[Outflow restriction (Model)](Percolator/Verify/PromiseCoreConservation.lean#L142) ·
[Compiled-trace backing (Compiled, WaveHandlers proved)](Percolator/Verify/TypedChainComposition.lean#L609) ·
[Accounts outside a transaction's writable set](Percolator/Verify/PromiseCoreMultiDex.lean#L87) ·
[Vault token account has no delegate, under the global invariant](Percolator/Verify/PromiseCoreCompiledBridge.lean#L319).

### 2. Reference AMM — `matcher.so`

**Area of damage:** Its quote/configuration context and the LP portfolio that explicitly delegates to it. It
has no token custody.

**Worst case:** Bad quotes can lose that AMM's own delegated LP funds or prevent fills. They cannot grant it
another portfolio's withdrawal authority or bypass the taker's signed limit and Core's quote validation.

**Proof boundary (Compiled):** [Pinned authorities](Percolator/Verify/TypedMatcherSpecs.lean#L63) ·
[Delegation and taker authorization](Percolator/Verify/AbstractTradeAndLiqSpecs.lean#L842) ·
[CPI cannot write other accounts](Percolator/Verify/AbstractTradeAndLiqSpecs.lean#L487) ·
[Quantity and signed-price checks](Percolator/Verify/AbstractTradeAndLiqSpecs.lean#L29).

### 3. Oracle AMM — `oracle_amm_matcher.so`

**Area of damage:** Its AMM context, adaptive quote state and its own delegated LP/vault portfolio.

**Worst case:** A pricing bug can lose that AMM's delegated LP funds or stop its exits from finding fills. It
cannot withdraw unrelated traders' funds or spend another vault's capital. A risk estimate is not a guarantee
against LVR.

**Proof boundary (Compiled):** [Pinned portfolio](Percolator/Verify/TypedOracleAmmSpecs.lean#L174) ·
[Quote risk checks](Percolator/Verify/TypedOracleAmmSpecs.lean#L96) ·
[Only context writable during CPI](Percolator/Verify/AbstractTradeAndLiqSpecs.lean#L497) ·
[No quote without an accepted feed](Percolator/Verify/AbstractCompanionSuite.lean#L428).
The program has no configuration opcode. Init checks the parsed signing context, LP portfolio,
program account and instruction parameters. Its copies of the magic, LP key and program key refer
to intermediate states. The quote's return-header and fill conclusions
hold only under `SpanValid` on the context data, and its feed parse and the accepted-feed chain are stated on
existentially quantified states.

### 4. Personal order book — `limit_matcher.so`

**Area of damage:** Its order-book context and the owner's explicitly delegated LP portfolio.

**Worst case:** Buggy orders or triggers can lose that portfolio's delegated funds or fail to fill. Other
users' portfolios and token accounts remain outside its spending authority.

**Proof boundary (Compiled):**
[Owner-signed orders](Percolator/Verify/AbstractCompanionSuite.lean#L42) ·
[Trigger and price checks](Percolator/Verify/AbstractCompanionSuite.lean#L104) ·
[Delegated portfolio and caller check](Percolator/Verify/AbstractCompanionSuite.lean#L54).
For a successful slot fill, [`limitMatcher_oco_fill_decrement`](Percolator/Verify/PromiseRewardAndOracles.lean#L166)
proves the active same-market partner loses the quoted quantity, down to zero. A covering fill also
deactivates it and clears both links. The proof requires a valid book, distinct slots, a quote
before the orders and 24 bytes of stack room.

### 5. Oracle bridge — `oracle_adapter.so`

**Area of damage:** Its adapter state and the oracle updates it is authorized to submit for a bound Core
market. It holds no trader cash.

**Worst case:** Incorrect or missing prices can harm exposed positions or stall the market. On nonempty
markets, Core's price clamp bounds each accepted mark update. Empty markets can snap price, and repeated
bounded updates can still cause large cumulative trading losses.

**Proof boundary (Compiled):**
[Core authority and price clamp](Percolator/Verify/TypedOracleAdapterSpecs.lean#L28) ·
[Adapter pin](Percolator/Verify/TypedOracleAdapterSpecs.lean#L84) ·
[Frozen limits (Model)](Percolator/Verify/PromiseCoreConservation.lean#L208).
[`core_dispatch_funding_cap`](Percolator/Verify/PromiseCoreWaveHandlersSimple.lean#L1046)
bounds the funding magnitude encoded in a successful Core update using the previous market configuration.

### 6. EWMA/terminal oracle — `ewma_oracle.so`

**Area of damage:** Its smoothing/terminal-resolution state and updates to the Core market that chose it.

**Worst case:** A faulty feed path can misprice exposed positions or stop updates. Terminal mode can stop
future trading, and smoothing does not establish an honest price.

**Proof boundary (Compiled):** [Init checks (pre-state only)](Percolator/Verify/TypedEwmaAndOcoSpecs.lean#L274) ·
[Crank state step](Percolator/Verify/TypedEwmaAndOcoSpecs.lean#L297) ·
[One bounded step per crank](Percolator/Verify/TypedEwmaAndOcoSpecs.lean#L215).
The init statement lists checks on the pre-state and says nothing about the fields the final state holds. The
crank's terminal statement compares the final state byte and settled price with the CPI **output** state `sC`
(the state the oracle-update CPI returns), not with the pre-state, and only under the span premise
`d.toNat + 376 ≤ 2 ^ 64` on the config data pointer. Whole-lifecycle terminal monotonicity is not proved.

### 7. Trading vault — `percolator_vault.so`

**Area of damage:** Its own pool state, LP receipts, fee-token account and PDA-owned Core portfolio.

**Worst case:** A bug can lose or lock pooled capital across vaults governed by this program ID or misallocate
their shares. Its own Core deposits also depend on Core.

**Proof boundary:**
[Vault authority binding (Compiled)](Percolator/Verify/AbstractCompanionSuite.lean#L445) ·
[Deposit/withdraw checks (Compiled)](Percolator/Verify/AbstractCompanionSuite.lean#L710) ·
[Takeover authorization (Compiled)](Percolator/Verify/PromiseVaultLp.lean#L193) ·
[Share ledger (Model)](Percolator/Verify/PromiseVaultLp.lean#L84).
The compiled share ledger is not shown to refine the model ledger, and five queue and admin handlers have no
backward spec theorem; `CancelWithdrawVault` has an owner-signature theorem
([`pvCancel_requires_owner_signer`](Percolator/Verify/PromiseCompBackwardSafety.lean#L399)) ([`PROOFS.md` §4.5](PROOFS.md#45-companion-programs)).
The request (on a portfolio satisfying `PortfolioReady`) and the cancel are shown to succeed
([Exit queue (forward)](Percolator/Verify/PromiseVaultDelayedExitFwd.lean#L715)).
For `WithdrawVault` on `Query.CpiUpdate2`, [`withdrawVault_bounded`](Percolator/Verify/PromiseVaultPayFwd.lean#L97) / [`withdrawVault_safe`](Percolator/Verify/PromiseVaultPayFwd.lean#L103)
prove SIMD-0460 bounds for `withdrawQuery` fixed-account reads (dynamic trailing-market scans in `withdrawClock` are separately runtime-guarded),
[`withdrawVault_zero_checked`](Percolator/Verify/PromiseVaultPayFwd.lean#L7223) certifies partial zero-payout local refinement via `CpiUpdate2.verify_local` strictly from pre-state [`VaultClockReady`](Percolator/Verify/PromiseVaultPayFwd.lean#L1463),
and for positive-payout partial withdrawals [`withdrawVault_cpi_settled`](Percolator/Verify/PromiseVaultPayFwd.lean#L5839) / [`withdrawVault_cpi_checked`](Percolator/Verify/PromiseVaultPayFwd.lean#L5986) / [`delayed_settlement_of_ledger`](Percolator/Verify/PromiseVaultPayFwd.lean#L6238)
instantiate `CpiUpdate2.verify_cpi` directly from pre-state [`VaultCoreLedger`](Percolator/Verify/PromiseVaultPayFwd.lean#L1302) + [`VaultClockReady`](Percolator/Verify/PromiseVaultPayFwd.lean#L1463) (covering all-inactive via [`VaultClockReady.of_idle`](Percolator/Verify/PromiseVaultPayFwd.lean#L1511), active-flat `totalIm = 0` legs with pending `posPnl ≥ 0` via [`VaultClockReady.of_idle_flat`](Percolator/Verify/PromiseVaultPayFwd.lean#L1497), and open `1 ≤ m ≤ 8` portfolios via [`VaultClockReady.of_open`](Percolator/Verify/PromiseVaultPayFwd.lean#L1542) + [`MarketSpotReady`](Percolator/Verify/PromiseVaultPayFwd.lean#L1397) + [`pythScaleOk`](Percolator/Verify/PromiseVaultPayFwd.lean#L1369) covering general Pyth V2 `-18 ≤ expo ≤ 6` including live r16 `expo = -8` and both unpinned and feed-id-pinned `flags &&& 1 = 1` feeds, `#244`, `#246`; Chainlink/Switchboard feeds are excluded as live r16 markets are Pyth V2 only) + [`CollatFreshFor`](Percolator/Verify/PromiseVaultPayFwd.lean#L488)
(covering both idle `m = 0` via [`collatFresh_of_idle`](Percolator/Verify/PromiseVaultPayFwd.lean#L1158) and open `0 < m ≤ 8` portfolios via [`collatFresh_of_open`](Percolator/Verify/PromiseVaultPayFwd.lean#L1073) with concrete witness [`collatFresh_open_witness`](Percolator/Verify/PromiseVaultPayFwd.lean#L9789)),
proving all 7 exit effects (vault/receipt debits, Core DEX `totalCapital`/`vaultBalance` and `vaultPfl.capital` debits, DEX-vault SPL debit, owner-tied recipient classic SPL credit in `UInt64` and `Nat`, `LedgerFunds`, and third-party `Protects`) plus pinned-ELF transfer, concrete non-vacuity instantiations ([`withdrawVault_cpi_settled_open_witness`](Percolator/Verify/PromiseVaultPayFwd.lean#L9990) with pinned `expo = -8` Pyth V2 feed & non-zero vault pubkey, and [`withdrawVault_cpi_settled_flat_witness`](Percolator/Verify/PromiseVaultPayFwd.lean#L10244) with active-flat leg `posPnl > 0` at `totalIm = 0`), and end-to-end delayed settlement after a committed request and wait.
For full-burn exits (`burn = receipt.shares`, `#242`, `#246`), [`withdrawVault_full_zero_settled`](Percolator/Verify/PromiseVaultPayFwd.lean#L7482) / [`withdrawVault_full_zero_checked`](Percolator/Verify/PromiseVaultPayFwd.lean#L7593) (zero payout, also strictly from pre-state `VaultClockReady`) and [`withdrawVault_full_cpi_settled`](Percolator/Verify/PromiseVaultPayFwd.lean#L8590) / [`withdrawVault_full_cpi_checked`](Percolator/Verify/PromiseVaultPayFwd.lean#L8795) / [`delayed_full_settlement_of_ledger`](Percolator/Verify/PromiseVaultPayFwd.lean#L8835) (positive payout, classic SPL) prove receipt closure & reaping (`c'.accts receipt = none`) and exact full rent lamport refund to `owner` alongside all 7 exit effects (§7.5 of PROOFS.md).

### 8. Insurance and buffer pools — `insurance_module.so`

**Area of damage:** Its own pool/receipt state and the insurance or buffer balances for which each pool PDA is
the market's designated authority.

**Worst case:** A bug can lose or lock capital across pools governed by this program ID or misallocate their
shares. Fronting and bankruptcy can cause the specified pool losses without a module bug.

**Proof boundary:**
[Pool/market binding (Compiled)](Percolator/Verify/AbstractInsuranceSpecs.lean#L559) ·
[Exact payout (Compiled)](Percolator/Verify/AbstractInsuranceSpecs.lean#L1362) ·
[Compiled insurance share ledger (21/21 Core opcodes)](Percolator/Verify/PromiseCoreMktInsLaw.lean#L297) ·
[Compiled buffer share ledger (21/21 Core opcodes, non-bad-debt)](Percolator/Verify/PromiseCoreMktInsLaw.lean#L426) ·
[Core withdraw CPI marshalling (forward)](Percolator/Verify/TypedInsCpiForward.lean#L160) ·
[Request (forward)](Percolator/Verify/PromiseInsBufDelayedExitFwd.lean#L340) ·
[Cancel (forward)](Percolator/Verify/PromiseInsBufDelayedExitFwd.lean#L192).
For positive-payout delayed or instant withdrawals, [`withdraw_cpi_settled`](Percolator/Verify/PromiseInsBufWithdrawCpi.lean#L1483) and [`instant_withdraw_cpi_settled`](Percolator/Verify/PromiseInsBufWithdrawCpi.lean#L1679) discharge every Core/SPL callee check directly from pre-state [`CoreLedger`](Percolator/Verify/PromiseInsBufWithdrawFwd.lean#L88) accounts (no `CoreRely`) and settle share burns, market/DEX debits, vault/dest classic SPL updates, `LedgerFunds`, and third-party `Protects`.
[`delayed_settlement_of_ledger`](Percolator/Verify/PromiseInsBufWithdrawCpi.lean#L1909) derives the
cap and unlock check from the committed request after waiting without requiring `I + F < 2^64` (`#238`, [`nav_ok_overflow_saturates`](Percolator/Verify/InsuranceContract.lean#L195)), subject to the withdrawal checks in §7.5 of PROOFS.md, [`cancel_request_withdraw_close_trace`](Percolator/Verify/PromiseInsBufWithdrawCpi.lean#L2643) composes the full 4-op `cancel → request → tick → withdraw → close` lifecycle on [`InsExitTrace`](Percolator/Verify/PromiseInsBufWithdrawCpi.lean#L2072), and [`reaped_market_withdraw_close_trace`](Percolator/Verify/PromiseInsBufWithdrawCpi.lean#L2785) composes zero-payout share burn + receipt closure on reaped markets (`#234`) onto both `InsExitTrace` and `LedgerTrace`.

### 9. Fee auction — `reward_module.so`

**Area of damage:** Its own configuration, auction epochs, bid receipts, quote pot and target-token escrow,
plus the bound market's accrued rewards.

**Worst case:** A bug can lose or lock auction funds or mispay bidders. Choosing it as reward recipient does
not give it authority over collateral, insurance, buffers or unrelated markets' reward pots.

**Proof boundary (Compiled):**
[Bound reward authorities](Percolator/Verify/TypedRewardModuleSpecs.lean#L153) ·
[StartEpoch anti-spoof](Percolator/Verify/TypedRewardModuleSpecs.lean#L760) ·
[Mismatched-market StartEpoch drain (< and ≥ minBatchQuote)](Percolator/Verify/TypedRewardModuleSpecs.lean#L822) ·
[Bid/claim checks and pool arithmetic](Percolator/Verify/TypedRewardModuleSpecs.lean#L49) ·
[Mint extension policy](Percolator/Verify/TypedCompanionFixes.lean#L290).
For a positive payout [`paying_claim`](Percolator/Verify/PromiseRewardClaimFwd.lean#L441) proves dispatch and both balance changes under classic SPL and PDA checks. A committed claim history remains open.
A re-created market at a closed pubkey must name a fresh `RewardCfg` (an existing cfg treats it as non-live due to `marketId` mismatch, so any fees accrued to the old PDA on the re-created market cannot be claimed).

### 10. Emissions — `incentives_module.so`

**Area of damage:** Its own configuration, targets, epoch pools and checkpoints, and its PDA's authority to
mint the designated incentive token.

**Worst case:** A bug could misallocate incentives or damage its own issuance/state. It cannot spend Core
collateral, vault shares, insurance capital or voting escrow.

**Proof boundary (Compiled):**
[Token CPI restricted to capped minting](Percolator/Verify/AbstractIncentivesSpecs.lean#L789) ·
[Receipt authorization](Percolator/Verify/AbstractIncentivesSpecs.lean#L601) ·
[Timelocked governance application](Percolator/Verify/AbstractIncentivesSpecs.lean#L335) ·
[Global epoch cap (issuance model)](Percolator/Verify/AbstractIncentivesSpecs.lean#L1363).

### 11. Voting escrow — `governance_module.so`

**Area of damage:** Its own realm, proposals, vote records, escrow ledger and voting-token vault.

**Worst case:** A program bug can lose or lock its voting escrow or corrupt votes. A hostile majority can
redirect future incentives within the implemented schedule. Governance cannot withdraw Core collateral, vault
capital or insurance, and holds no incentive mint authority.

**Proof boundary (Compiled):**
[No mint/treasury authority; only token CPIs are the escrow transfers](Percolator/Verify/AbstractGovernanceSpecs.lean#L561)
· [Owner-signed unlock](Percolator/Verify/AbstractGovernanceSpecs.lean#L222) ·
[Open epochs protected](Percolator/Verify/AbstractIncentivesSpecs.lean#L458). `AllocVoteRecord` also invokes the
System program, a non-token CPI. Unlock liveness is proved on an escrow model (vote while open, then wait out the lock).
On compiled code one transaction has a forward theorem: an owner-signed `UnlockVoteCoins` of the full staked amount
succeeds once the lock slot is reached, from an assumed staked pre-state
([`gov_unlock_step`](Percolator/Verify/PromiseGovIncRewardFwd.lean#L231)).

### 12. Adversarial test fixture — `evil_matcher.so`

**Area of damage:** Its test quote context and any test LP portfolio deliberately delegated to it. **Do not
deploy it as a production matcher.**

**Proof boundary (Compiled):** [Magic/status/sequence checks](Percolator/Verify/AbstractTradeAndLiqSpecs.lean#L23) ·
[Quantity/price checks](Percolator/Verify/AbstractTradeAndLiqSpecs.lean#L29) ·
[CPI account frame](Percolator/Verify/AbstractTradeAndLiqSpecs.lean#L497). These are Core's defenses against
any matcher, not a correctness proof of the malicious fixture.

### 13. No-operation test fixture — `noop.so`

**Area of damage:** No intended custody or protocol state. Built from `Examples.Noop` in the pinned
dependency. It has no certified leaf and no theorem about its bytes in this repository.

## User promises

Each promise states its strength. **Model** promises are about the abstract models and do not yet transfer to
compiled code. **Compiled** promises say what a successful transaction must have checked.

### Trading and settlement

**1. Is the exchange backed?** *(Model; Compiled for whole traces.)* The vault covers user cash plus the
insurance, buffer, payout and fee pools at every reachable model state. Direct token transfers can create
surplus. Backing is an accounting guarantee, not a guarantee that every winner can be paid immediately.
[Conservation](Percolator/Verify/PromiseCoreConservation.lean#L128) ·
[Solvency](Percolator/Verify/PromiseCoreConservation.lean#L132) ·
[Compiled traces (WaveHandlers proved)](Percolator/Verify/TypedChainComposition.lean#L609)

**2. Who can trade or withdraw for me?** *(Compiled.)* A successful withdrawal carried the owner's signature. A
successful direct trade (opcode `11`) carried signatures from the accounts supplied in its two authority slots,
on two distinct portfolio keys; that summary does not establish that those signers equal the owners stored in
the portfolios. A matcher trade checked the taker's signature and the LP's delegation. A delegated matcher can fill its authorized portfolio without another LP signature.
[Withdrawal](Percolator/Verify/AbstractVaultSpecsCollateral.lean#L404) ·
[Direct trade](Percolator/Verify/AbstractTradeAndLiqSpecs.lean#L184) ·
[Matcher authorization](Percolator/Verify/AbstractTradeAndLiqSpecs.lean#L842) ·
[Account closure](Percolator/Verify/AbstractSimpleSpecs.lean#L671)

**3. Can the market maker change my terms?** *(Compiled, subject to transaction assumptions.)* Existing markets keep their fees, margin rates,
movement and funding limits and authority keys while the market remains live.
[`reaped_trace_safety`](Percolator/Verify/PromiseCoreCompiledBridge.lean#L108)
tracks the market ID and terms until the first retirement or deletion in the log. A reused address can have new terms.
The SDK deletes drained writable accounts at commit. The [funding assumptions](https://github.com/aeyakovenko/lean-svm/blob/8e28b4671153fa4c92146e0437f15823cca3f435/LeanSVM/Verify/ExitViewAuto.lean)
require nonzero starting lamports on existing writable accounts and a positive reserve on native SPL
token accounts. For ledger-wide non-native classic-SPL collateral mints (`NonNativeSplLedger`, `splIsNative = 0`; wSOL native-SPL mints
explicitly out of scope), [`NonNativeLedgerTrace.safety`](Percolator/Verify/LedgerTraceNonNative.lean#L498)
(from initial `LiveLedger`, `NonNativeSplLedger`, and `w.Inv`, witnessed on a positive-amount `externalSplTransfer` by
[`nonNativeLedgerTrace_splTransfer_concrete_witness`](Percolator/Verify/LedgerTraceSplTransferWitness.lean#L298)),
[`ledgerTrace_handler_extended`](Percolator/Verify/LedgerTraceOpAccounting.lean#L611) (zero post-commit owner or
native-accounting premise; op-specific eligibility including nonzero pre-state Op 23 `matcherCtx` and Token-2022
non-interference on a classic-SPL tracked DEX), and
[`coreGenesisTrace_safety`](Percolator/Verify/CoreGenesisLedgerTrace.lean#L372) discharge per-step
`NativeAccounting` and external SPL `TransferChecked` survival from the initial funded ledger `LedgerFunds c0` plus
the one-time Genesis `InitDex` certificate ([`CoreGenesisInit`](Percolator/Verify/CoreGenesisLedgerTrace.lean#L154):
non-native mint plus `noPreMktPfl`, `noFreshWrt`, and post-Genesis `adminNotCore`, with zero *per-step* ownership or
reserve premises across eligible Core ops, Op 23 matcher CPIs, unrestricted failing rollbacks, and interleaved
foreign programs). The proof derives DEX and vault survival. [`close_reaped`](Percolator/Verify/PromiseCoreCompiledBridge.lean#L92)
shows that successful Op 19 deletes the source and credits its full balance to the recipient.
[Frozen rules and authorities](Percolator/Verify/PromiseCoreConservation.lean#L208) ·
[Market creation checks (Compiled)](Percolator/Verify/AbstractSimpleSpecs.lean#L985)

**4. What price can I be charged?** *(Compiled.)* Checked matcher quotes carry the requested sequence, bounded
quantity and a price that respects a nonzero signed limit. A zero limit sets no matcher price limit. Exact
opening-spread, fee and margin-formula theorems are not in this stack.
[Quote header](Percolator/Verify/AbstractTradeAndLiqSpecs.lean#L23) ·
[Quote validation](Percolator/Verify/AbstractTradeAndLiqSpecs.lean#L29) ·
[Opening margin checks](Percolator/Verify/AbstractTradeAndLiqSpecs.lean#L152)

**5. How fast can prices change?** *(Compiled.)* Only the designated authority updates the mark, at a strictly
newer slot, by at most `mark · eff / 10000` on a nonempty market. Consecutive slots halve the limit above one
basis point. Price movement and funding share that budget. The absolute funding amount also obeys the
eight-hour cap prorated over at most ten windows. Empty markets may reset the price with zero funding.
[`core_dispatch_funding_cap`](Percolator/Verify/PromiseCoreWaveHandlersSimple.lean#L1046) ·
[Oracle authority and clamp](Percolator/Verify/TypedOracleAdapterSpecs.lean#L28) ·
[Conditional funding rounding bound (Arithmetic)](Percolator/Verify/AbstractCensorshipBounds.lean#L276)

**6. When can I be liquidated?** *(Compiled.)* A successful liquidation settled the one leg its own
`findLegLoop` selected for the market, at its own clock sample and with the bankruptcy flag `mode == 0` read
from its own instruction data, and then found an uncovered shortfall or equity below maintenance margin. If
settling exactly that leg with that flag leaves it healthy, liquidation fails. `liquidate_summary` reads the
chain `unpack → getClockSlot → findLegLoop → settleAndRefreshLeg → liqFreshState` and the liquidatable guard
directly off the successful run; given the portfolio frame and stack room, every active non-flat leg was
refreshed in the current slot. The loop context's trailing-account cursor and count are bound to the handler's
own block `liqTrail` on the instruction's account count and mode. Both theorems are read off ONE symbolic
execution, `handleLiquidate_spec`. **The fee cap, the fee transfer and the final state `post` are not in
`liquidate_summary` yet.** The fee cap (available cash plus that leg's locked margin) is stated only in the
handler spec, which pins neither `maxFee` nor the transfer states. There is no constructive liquidation theorem.
[Healthy-position immunity](Percolator/Verify/PromiseCoreLiqAndAdl.lean#L78) ·
[Guard on the selected leg](Percolator/Verify/PromiseCoreLiqAndAdl.lean#L53) ·
[Run chain, freshness and guard](Percolator/Verify/PromiseCoreCompiledBridge.lean#L272) ·
[Fee cap (handler spec only)](Percolator/Verify/AbstractTradeAndLiqSpecs.lean#L300)

**7. Can one market consume my other positions' margin?** *(Compiled kernel; Model.)* A loss consumes that
position's unpaid profit, shared cash and its own locked margin, in that order. Other markets' locked margin is
untouched. All shared cash can be lost. The five-move bound is arithmetic tied to the kernels, not a
whole-chain “honest keeper implies zero bad debt” theorem.
[Loss order](Percolator/Verify/PromiseCoreLiqAndAdl.lean#L130) ·
[Sibling isolation (Model)](Percolator/Verify/PromiseCoreCustodyNi.lean#L178) ·
[Five-move bound (Arithmetic)](Percolator/Verify/TypedAdlSafety.lean#L160)

**8. When do I receive trading profits?** *(Compiled kernel.)* The live payout kernel pays the amount it
processes or leaves it pending, and loser credits repay insurance advances before filling the payout pot. After
resolution, claims are paid pro rata with downward rounding. Whole-trace PnL solvency is not proved.
[Live payout](Percolator/Verify/AbstractKernelSpecs.lean#L389) ·
[Repayment order](Percolator/Verify/AbstractKernelSpecsCtx.lean#L318) ·
[Resolved claim](Percolator/Verify/AbstractTradeAndLiqSpecs.lean#L361) ·
[Claims fit the pool (Arithmetic)](Percolator/Verify/PromiseCoreOutageWindDown.lean#L209)

**9. Can my position be automatically reduced?** *(Arithmetic; Compiled kernel.)* The ADL scale only moves
down and never exceeds one. While it stays above the floor, a leg's raw basis is at most 1000 effective units.
A tiny reduced leg can keep one effective unit while its close cap is zero until wind-down or a size change.
[ADL bounds](Percolator/Verify/PromiseCoreLiqAndAdl.lean#L179) ·
[Dust-leg boundary](Percolator/Verify/PromiseCoreLiqAndAdl.lean#L205) ·
[Buffer charge](Percolator/Verify/PromiseCoreLiqAndAdl.lean#L144)

**10. What happens if the oracle stops?** *(Model.)* In the wind-down model, once the oracle is stale past the timeout
any third party can start wind-down, every unfinished state offers a third-party crank, and a trader ends resolved,
claimed and flat (`legs = 0`) within `legs + 2` cranks with at least the payout floor. Flatness is part of the model's
`Goal` and `Inv`, so a resolved state with open legs counts as neither. Only the owner can withdraw. *(Compiled.)* A
successful `StartWindDown` required an active market with a stale oracle and no signer. As single transactions,
`StartWindDown` on a stale active market and `ResolveMarket` on a drained wind-down market with `totalPosPnl ≠ 0` are
shown to succeed ([Start (forward)](Percolator/Verify/RefineWindDown.lean#L73) ·
[Resolve (forward)](Percolator/Verify/PromiseCoreWindDownFwd.lean#L271)). `ClearDeadLeg` on a side with zero open
interest and `ClaimResolved` with `posPnl < totalPosPnl` succeed as single transactions too
([`op13_clearDeadLeg_constructive`](Percolator/Verify/PromiseCoreCranksFwd.lean#L508) ·
[`op17_claimResolved_constructive`](Percolator/Verify/PromiseCoreCranksFwd.lean#L642)). **No constructive compiled
wind-down sequence is proved.** [Permissionless progress](Percolator/Verify/PromiseCoreOutageWindDown.lean#L159) ·
[Bounded exit game](Percolator/Verify/PromiseCoreOutageWindDown.lean#L173) ·
[Resolved with open legs is excluded](Percolator/Verify/PromiseCoreOutageWindDown.lean#L184) ·
[Compiled start guard](Percolator/Verify/PromiseCoreOutageWindDown.lean#L247) ·
[K = 4 censorship window (Arithmetic)](Percolator/Verify/PromiseCoreOutageWindDown.lean#L230)

**11. Can I withdraw my cash?** *(Model.)* See the flagship statement at the top. A portfolio with open
positions additionally needs fresh oracles on the markets of its open legs and enough margin after the debit.
[Flat exit](Percolator/Verify/PromiseCoreFlatExit.lean#L66) ·
[After other users act](Percolator/Verify/PromiseCoreFlatExit.lean#L73) ·
[Outage witness](Percolator/Verify/PromiseCoreFlatExit.lean#L90) ·
[Compiled withdrawal guards](Percolator/Verify/PromiseCoreCompiledBridge.lean#L251)

### Liquidity providers and rewards

**12. What happens to my insurance or buffer deposit?** *(Model; Compiled guards & 21/21 Core step laws.)* Per-share value `(I + F) / S`
never falls on live ledger traces (`core_dispatch_mktInsStepLaw` proves `MktInsStepLaw` across all 21 Core opcodes, and
`ins_lp_share_conservation_unconditional_core` removes the law hypothesis under per-step `w.Inv c` and pool-binding
premises). Likewise `core_dispatch_mktBufStepLaw` proves full `MktBufStepLaw` across all 21 Core opcodes and
`buf_lp_share_conservation_noBadDebt_core` conserves `B / S` across compiled buffer pool steps and non-bad-debt Core
traces (deriving `w.Inv` along multi-tx Core segments from entry `w.Inv c0`). Deposits are rejected on a non-active market or one fronted past its cap. A
delayed exit locks a cap at request time and never pays more. A resolve-sweep can write outstanding fronting
off, and exiting while advances are outstanding can forfeit your portion of them.
[Share conservation](Percolator/Verify/PromiseInsuranceLp.lean#L78) ·
[Compiled insurance share conservation (21/21 Core)](Percolator/Verify/PromiseCoreMktInsLaw.lean#L297) ·
[Compiled buffer share conservation (21/21 Core, non-bad-debt)](Percolator/Verify/PromiseCoreMktInsLaw.lean#L426) ·
[Deposit block (Compiled)](Percolator/Verify/PromiseInsuranceLp.lean#L132) ·
[Delayed cap (Compiled)](Percolator/Verify/PromiseInsuranceLp.lean#L179) ·
[Delayed exit game](Percolator/Verify/PromiseInsuranceLp.lean#L227)

**13. Can I share collateral across markets?** *(Compiled kernel; Model.)* Eight position slots share free
cash. A margin sync on one position writes only the portfolio header and that position's slot, and keeps the header
totals equal to the per-leg sums. Shared cash backs all positions.
[Sync write frame](Percolator/Verify/AbstractKernelSpecs.lean#L576) ·
[Margin sums](Percolator/Verify/AbstractKernelSpecs.lean#L613) ·
[Locked-margin isolation (Model)](Percolator/Verify/PromiseCoreCustodyNi.lean#L178)

**14. What happens to bankruptcy buffer capital?** *(Compiled kernel & 21/21 step law.)* Bad debt charges the smaller of the
shortfall and the market's buffer, only in bankruptcy mode; `core_dispatch_mktBufStepLaw` proves full `MktBufStepLaw` across all
21 Core opcodes and `buf_lp_share_conservation_noBadDebt_core` preserves `B / S` on non-bad-debt traces (deriving `w.Inv` from entry `w.Inv c0`). Pool shares do not prevent loss.
[Bad-debt charge](Percolator/Verify/AbstractKernelSpecs.lean#L417) ·
[Direct withdrawal checks](Percolator/Verify/AbstractVaultSpecsCollateral.lean#L223) ·
[Pooled withdrawal CPI](Percolator/Verify/AbstractInsuranceSpecs.lean#L1384)

**15. Can I collect auction proceeds?** *(Compiled; Arithmetic.)* A successful claim had a signer, a settled
epoch and a receipt matching that signer, configuration, epoch key and epoch ID. The parser and account
cursors bind those checks and the pinned quote vault to this instruction. The pool bound is
arithmetic over the payout formulas, not a statement about on-chain balances. For a positive payout [`paying_claim`](Percolator/Verify/PromiseRewardClaimFwd.lean#L441) proves the transfer and receipt closure under classic SPL and PDA checks. Ledger commit remains open.
[Bid and claim](Percolator/Verify/TypedRewardModuleSpecs.lean#L49)

**16. Can I deposit into and withdraw from a trading vault?** *(Model; Compiled gate.)* On the share ledger,
deposits, withdrawals, queue operations and fee sweeps never lower `NAV / S`. New automated risk enters at
most at a 10% margin cap, and from there a withdrawal of up to half of equity passes the 20% exit gate. A
zero-payout dust burn passes the gate provided equity does not overflow (`equityOf f s < 2 ^ 64`). The genesis
theorem is an immediate redemption bound at the first mint (redeeming at once pays at most the deposit); it is
not permanent accounting of who owns the dead shares. The takeover theorem shows the post-takeover state has
the 10% entry-cap / 20% exit-gate headroom; it does not execute a withdrawal transaction. Trading losses lower
NAV and are outside these statements. The headroom is aggregate and first-come.
[No dilution](Percolator/Verify/PromiseVaultLp.lean#L84) ·
[Genesis redemption bound](Percolator/Verify/PromiseVaultLp.lean#L99) ·
[Hysteresis headroom](Percolator/Verify/PromiseVaultLp.lean#L121) ·
[Dust burn](Percolator/Verify/PromiseVaultLp.lean#L141) ·
[Takeover headroom](Percolator/Verify/PromiseVaultLp.lean#L193) ·
[Entry cap](Percolator/Verify/TypedOracleAmmSpecs.lean#L84)

**17. Can a queued LP always leave?** *(Model, under two relies.)* The exit game has a progress rely and a
value rely. Under `ProgressEnv` (others leave this LP's receipt alone, never move the timer backwards, never
add open margin and never burn below this LP's shares) an LP starting from `.idle` (not yet requested) exits in
at most `delay + 3` attempts and is never paid above the request-time cap, **even when losses are realized or
fronting is drawn between attempts**. The `delay + 3` bound counts from `.idle`: a state that is already queued
with timer `wait` needs `wait + 1` attempts when `im = 0`, or `wait + 2` when `im > 0` (its `rank`). That statement claims no payout floor: a loss
can shrink the payout, down to zero. The floor (at least the starting pro-rata cash claim) needs `ValueEnv` (the structure `Env`), which adds no dilution: cash
per share never falls. Both games assume a reducing fill is available when the exit gate would reject, which
needs a counterparty.
[Bounded exit under losses](Percolator/Verify/PromiseLpExitGame.lean#L284) ·
[Vault instance under losses](Percolator/Verify/PromiseVaultLp.lean#L253) ·
[Value floor under no dilution](Percolator/Verify/PromiseLpExitGame.lean#L272) ·
[Vault instance with floor](Percolator/Verify/PromiseVaultLp.lean#L243) ·
[Progress rely](Percolator/Verify/PromiseLpExitGame.lean#L99) ·
[Value rely](Percolator/Verify/PromiseLpExitGame.lean#L105)

### Incentives and voting

**18. How many new tokens can be issued?** *(Compiled; issuance model.)* The compiled claim enforces the
per-pool cap and the only token CPI is the capped mint. Over registration and claim histories, total issuance
fits each epoch's budget and the schedule. This is not a universal Solana mint-supply trace theorem.
[Claim cap](Percolator/Verify/AbstractIncentivesSpecs.lean#L157) ·
[Combined issuance](Percolator/Verify/AbstractIncentivesSpecs.lean#L1363) ·
[Cumulative bound](Percolator/Verify/AbstractIncentivesSpecs.lean#L118) ·
[Bundle](Percolator/Verify/PromiseGovernanceAndIncentives.lean#L163)

**19. Can governance redirect future incentives?** *(Compiled.)* Governance can schedule future emission
parameters behind a timelock while preserving epochs still accepting receipts. A vetoed proposal never applies.
A one-epoch delay can leave little notice; it does not guarantee time to unwind.
[Timelock](Percolator/Verify/AbstractIncentivesSpecs.lean#L335) ·
[Open epochs](Percolator/Verify/AbstractIncentivesSpecs.lean#L458) ·
[Veto](Percolator/Verify/AbstractIncentivesSpecs.lean#L1072) ·
[Veto threshold](Percolator/Verify/AbstractGovernanceSpecs.lean#L140)

**20. What happens to my voting tokens?** *(Compiled; Model for liveness.)* A vote keeps recorded principal and
sets its lock to exactly `max(oldUnlock, votingEnd)` (extending up to `votingEnd` while preserving any existing
longer lock). Unlock needs your signature and an expired lock. On the escrow
model a vote is accepted only while `s.slot < votingEnd` (`Voted`), so right after voting the escrow is locked;
after an explicit wait `AdvanceSlot t u` that reaches the lock (`u.slot ≥ t.unlockSlot`) the owner has a
zero-fee exit of the full principal. On compiled code, an owner-signed `UnlockVoteCoins` succeeds once the lock
slot is reached and pays the full stake to the designated token account, from a staked pre-state that is a premise
([Compiled unlock](Percolator/Verify/PromiseGovIncRewardFwd.lean#L264)). Stake and vote are not
composed with it, and nothing proves that account is the owner's. There is no token-valuation guarantee.
[Voting](Percolator/Verify/AbstractGovernanceSpecs.lean#L181) ·
[Unlock checks](Percolator/Verify/AbstractGovernanceSpecs.lean#L222) ·
[Escrow exit game (Model)](Percolator/Verify/PromiseGovernanceAndIncentives.lean#L89) ·
[Bundle](Percolator/Verify/PromiseGovernanceAndIncentives.lean#L143)

### Six programs together

*(Model; Compiled `Percolator6World` per-opcode refinement via `OpContractAuto`, relative to `CoreRely` on the five CPI companions.)*
[`PromiseCrossProgram6`](Percolator/Verify/PromiseCrossProgram6.lean) composes six rely-guarantee modules over one ledger:
Core, PercolatorVault, InsuranceModule, RewardModule, GovernanceModule, and OracleAdapter with the matchers.
Any interleaving keeps bucket conservation, frozen rules, LP solvency, reward conservation, escrow reserves and
oracle bounds. Every model step changes state (`percolator6_no_identity_step`, with ZERO `coreRebalance`), and a
ten-step witness moves through all six.
[Global safety](Percolator/Verify/PromiseCrossProgram6.lean#L249) ·
[No identity steps](Percolator/Verify/PromiseCrossProgram6.lean#L282) ·
[Witness](Percolator/Verify/PromiseCrossProgram6.lean#L304) ·
[Conditional generic lifts](Percolator/Verify/PromiseCrossProgram6.lean#L266) ·
[`percolator6_compiled_trace_safe`](Percolator/Verify/Promise6ProgCompiledRefinement.lean#L500) ·
[`compiled_6prog_refinement_witness`](Percolator/Verify/Promise6ProgCompiledRefinement.lean#L625)

[`Promise6ProgCompiledRefinement`](Percolator/Verify/Promise6ProgCompiledRefinement.lean) instantiates
`LeanSVM.Verify.OpContractAuto` ([`coreOpContract`](Percolator/Verify/Promise6ProgCompiledRefinement.lean#L118), with
per-opcode [`CoreOpSpec`](Percolator/Verify/Promise6ProgCompiledRefinement.lean#L68)) from `core_wave_handlers`,
`core_dispatch_mktInsStepLaw` and `core_dispatch_mktBufStepLaw`, and discharges `percolator6_compiled_safety_star`
(`#220` Stage 1) across `CompiledPercolator6Step` and `MultiProgTxStep` traces via opcode-indexed `CoreOpStep`
([`core_committed_opStep`](Percolator/Verify/Promise6ProgCompiledRefinement.lean#L358),
[`core_compiled_refines_opStep`](Percolator/Verify/Promise6ProgCompiledRefinement.lean#L436), ZERO `coreRebalance`,
ZERO `lowerVNav`): unconditionally for Core (`core_compiled_refines_star`, `core_txTrace_refines_star`, with
`isTrackedDex`-guarded non-stuttering vault steps, 0 steps on simple ops, `SweepTrace` on Op 16, residual-only
`ClaimResolvedCoreStep` with `fromIns = 0` on Op 17, and `CoreOpTrace (opDexOk ix o)` on Ops 10/11/13/23 and `CoreOpTrace (liqDexOk ix)` on Op 12) and both
matchers (`noncore_compiled_refines_star`), and under per-step `CoreRely` on the five CPI-bearing companions (`#220`
Stage 2 remains open; `Percolator6ChainRel` pins the 6 Core DEX buckets + `slot` + `iReserved = 0` + `vNav = 0`,
carries non-Core fields from `GlobalSafe s₀`, and stutters non-Core steps; `OracleAdapter` / `EwmaOracle` remain
outside `Prog`).

### Compiled `#200` / `#176` files

Thirty-one `Promise*` files hold statements about compiled handlers that were added for `#200`, `#176`, `#139`,
`#178` / `#182`, `#199`, `#206`, and `#220` Stage 1. Each is partial.
[`PROOFS.md` §6.3](PROOFS.md#63-compiled-backward-safety-and-forward-cranks-two-files-200),
[§6.4](PROOFS.md#64-core-write-footprints-oracle-field-frame-and-buffer-provenance-two-files-plus-wavehandlers-139-178--182),
[§6.5](PROOFS.md#65-core-kernel-forward-layer-and-the-reduce-only-trade-two-files-199),
[§6.6](PROOFS.md#66-core-leg-cranks-and-the-flat-withdrawal-forward-two-files-200-g3),
[§6.7](PROOFS.md#67-wavehandlers-all-21-handler-obligations-eight-files-200-g1),
[§7.4](PROOFS.md#74-compiled-200--176-files-ten-files) and
[§7.5](PROOFS.md#75-delayed-exit-forward-files-three-files-200-g3) give the premises. One more file,
[`PromiseInsuranceTxSpecs`](Percolator/Verify/PromiseInsuranceTxSpecs.lean), was added for `#201`
([`PROOFS.md` §7.1](PROOFS.md#71-lp-exit-games-vault-and-insurance)).

- **`WaveHandlers`, `MktInsStepLaw`, and `MktBufStepLaw` for all 21 Core opcodes** *(Compiled, backward; `#200` G1, `#206` G5, `#220`)*. For
  every `TypedWorld`, a successful run of each of the 21 compiled Core handlers from a state satisfying the global
  invariant preserves that invariant and live market terms, moves the vault token
  balance by at least the ledger movement, and satisfies both `MktInsStepLaw` and `MktBufStepLaw` on every market (`InsRel`
  / `BufRel` on ops 0, 2, 4, 5, 10–14, 17, 19, 22, 23; `ResolveRel` / `BufRel` on op 16; `PostGen` on the seven vault
  ops). `Trade` in all five modes, `TradeWithMatcher` and `Liquidate` in both modes, with or without a fee, on SPL
  Token v1 and Token-2022, are included. With them the compiled-trace theorems,
  `ins_lp_share_conservation_unconditional_core`, and `buf_lp_share_conservation_noBadDebt_core` hold without an
  open `WaveHandlers`, `MktInsStepLaw`, or `MktBufStepLaw` hypothesis (`CompiledCoreBufStep` derives `w.Inv` along
  multi-tx Core segments from entry `w.Inv c0`, while `buf_lp_share_conservation_noBadDebt_core` keeps `noBadDebt`
  explicit). Neither is a liveness result or a refinement of
  `CoreWorld`, and each step still carries transaction bounds, `w.Inv c` (entry-only for Core buffer segments), the CPI policy, the Token-2022 guard, the
  signer policy and the vault seed scope (plus live-market / pinned-pool / no-signer premises on the insurance and
  buffer traces).
  [`core_wave_handlers`](Percolator/Verify/PromiseCoreWaveHandlersLiq.lean#L1161) ·
  [`trade_both`](Percolator/Verify/PromiseCoreWaveHandlersTradeCore.lean#L930) ·
  [`tradeWithMatcher_both`](Percolator/Verify/PromiseCoreWaveHandlersTradeMatcher.lean#L1285) ·
  [`liquidate_both`](Percolator/Verify/PromiseCoreWaveHandlersLiq.lean#L1114) ·
  [`core_compiled_trace_preserves_globalInv`](Percolator/Verify/PromiseCoreWaveHandlersLiq.lean#L1258) ·
  [`core_compiled_trace_no_unauthorized_outflow`](Percolator/Verify/PromiseCoreWaveHandlersLiq.lean#L1277) ·
  [`two_dex_solvency_compose`](Percolator/Verify/PromiseCoreMultiDex.lean#L169) ·
  [`core_dispatch_mktInsStepLaw`](Percolator/Verify/PromiseCoreMktInsLaw.lean#L218) ·
  [`ins_lp_share_conservation_unconditional_core`](Percolator/Verify/PromiseCoreMktInsLaw.lean#L292) ·
  [`core_dispatch_mktBufStepLaw`](Percolator/Verify/PromiseCoreMktInsLaw.lean#L221) ·
  [`buf_lp_share_conservation_noBadDebt_core`](Percolator/Verify/PromiseCoreMktInsLaw.lean#L421)
- **Compiled eight-program rely-guarantee traces** *(Compiled; Conditional on `CoreRely`; `#176`)*. Along any
  interleaving of real compiled transactions of Core, `LimitMatcher`, `OracleAmmMatcher`, `InsuranceModule`,
  `PercolatorVault`, `IncentivesModule`, `GovernanceModule` and `RewardModule`, Core's invariant holds at the end and
  every debit of the vault token account is a Core transaction. This is unconditional for Core and the two matchers.
  **For the five CPI-bearing companions each step assumes the rely `CoreRely`** (only lamport changes to Core-owned
  accounts, the vault token account's authorities and balance floor kept), which is not derived from their code. A
  transaction whose CPI runs `Core.dispatch` and changes Core data is outside these traces, so a paying `WithdrawVault`
  or insurance `Withdraw` is not covered. `OracleAdapter` and `EwmaOracle` are not included.
  [`compiled_6prog_trace_preserves_core_inv`](Percolator/Verify/Promise6ProgRg.lean#L262) ·
  [`compiled_6prog_trace_vault_custody`](Percolator/Verify/Promise6ProgRg.lean#L269) ·
  [`limitMatcher_external`](Percolator/Verify/Promise6ProgRg.lean#L117) ·
  [`oracleAmm_external`](Percolator/Verify/Promise6ProgRg.lean#L124) ·
  [`witness_trace`](Percolator/Verify/Promise6ProgRg.lean#L353)
- **Core backward safety** *(Compiled)*. A netted trade (opcode 11, mode 4) that opens a residual passes initial margin
  on both portfolios, under an assumed portfolio layout and stack room. A second liquidation on a leg carrying the
  summary `SettledHealthy` fails, where the summary is a hypothesis and is not derived from a first liquidation.
  `ClaimResolved` credits exactly the resolved payout, and at `post` the claimed leg has `posPnl = 0` and
  `resolvedPayout = 0` (`#202`: facts about `post` of this one run, no second claim run is modelled).
  [`handleTrade_bothIm`](Percolator/Verify/PromiseCoreBackwardSafety.lean#L143) ·
  [`handleLiquidate_partial_second_errors_of_post`](Percolator/Verify/PromiseCoreBackwardSafety.lean#L230) ·
  [`handleClaimResolved_exact_payout`](Percolator/Verify/PromiseCoreBackwardSafety.lean#L249)
- **Insurance specs on a serialized transaction (`#201`)** *(Compiled)*. On `serializeTxWithCpi`, the insurance and
  buffer pool `Deposit` and `Withdraw` specs take no `accCallerWritable` premise: the handler's own `isWritable mkt`
  check gives it (for `Withdraw`, whenever the payout is positive). Layouts and Core CPI contracts stay hypotheses, and
  the bare-`SvmState` specs keep the premise because of caller-slot aliasing.
  [`tx_insDeposit_refines_gen`](Percolator/Verify/PromiseInsuranceTxSpecs.lean#L112) ·
  [`tx_withdraw_mktCallerWritable`](Percolator/Verify/PromiseInsuranceTxSpecs.lean#L223) ·
  [`tx_withdraw_exact_payout`](Percolator/Verify/PromiseInsuranceTxSpecs.lean#L236)
- **Core forward cranks** *(Compiled, forward)*. `StartWindDown` on a stale active market, `ResolveMarket` on a drained
  wind-down market with `totalPosPnl ≠ 0`, and `CloseAccount` on a flat emptied portfolio succeed on compiled
  `Core.dispatch`, over any chain. So do `RefreshLeg` (one-byte instruction, settled leg), `ClearDeadLeg` (settled open
  leg whose side has zero open interest) and `ClaimResolved` (flat winner with `posPnl < totalPosPnl`), each with the
  committed records. The `totalPosPnl = 0` branch of `ResolveMarket`, the two-byte `RefreshLeg`, a `ClearDeadLeg` with
  open interest left, the last claim (`posPnl = totalPosPnl`) and the composed sequence are not proved.
  [`op14_startWindDown_constructive`](Percolator/Verify/RefineWindDown.lean#L83) ·
  [`op16_resolveMarket_constructive`](Percolator/Verify/PromiseCoreWindDownFwd.lean#L458) ·
  [`op19_closeAccount_constructive`](Percolator/Verify/PromiseCoreWindDownFwd.lean#L53) ·
  [`op10_refreshLeg_constructive`](Percolator/Verify/PromiseCoreCranksFwd.lean#L578) ·
  [`op13_clearDeadLeg_constructive`](Percolator/Verify/PromiseCoreCranksFwd.lean#L508) ·
  [`op17_claimResolved_constructive`](Percolator/Verify/PromiseCoreCranksFwd.lean#L642)
- **Core flat withdrawal** *(Compiled, forward; `#200` G3)*. `WithdrawCollateral` from a portfolio with no active leg,
  on classic SPL Token, succeeds on compiled `Core.dispatch` over any chain: `capital`, `totalCapital` and
  `vaultBalance` drop by the amount and the vault token account pays exactly that amount. A portfolio with an active leg
  and the Token-2022 arm are not proved, and nothing shows the destination token account belongs to the owner.
  [`op7_flat_withdraw_exists`](Percolator/Verify/PromiseCoreFlatWithdrawFwd.lean#L603) ·
  [`op7_flat_withdraw_witness`](Percolator/Verify/PromiseCoreFlatWithdrawFwd.lean#L668)
- **Core oracle-field frame and bad-debt buffer provenance** *(Compiled, 21 of 21 opcodes; `#139`, `#178` / `#182`)*.
  Derived directly from `WaveHandlers` (`core_handler_kept`), a successful `Core.dispatch` on a serialized transaction
  leaves every existing `Market` still a `Market` (`IsMktAcct`) — retirement is ruled out on all 20 opcodes other
  than `CloseAccount` (`ix[0] = 19`) — keeping `markPrice`, `lastOracleSlot`, `kLong` and `kShort` unchanged unless
  the opcode is `UpdateOracle` (`Liquidate` in both modes included), keeping `cumBadDebtPaid` unchanged unless it is
  `ClearDeadLeg` or a mode-0 `Liquidate` (`ix[1] ≠ 1`), and keeping `buffer` unchanged unless it is `ClearDeadLeg`,
  `ResolveMarket`, `ClaimResolved`, `DepositBuffer`, `WithdrawBuffer` or a mode-0 `Liquidate`. Mode-1 `Liquidate`
  takeover is covered in all three. Assumes the `HandlerPres` premises with `TxVaultScope` (`AgaveTxBounds`,
  `w.Inv c`, `CpiPolicyAgave`, `Token2022NoOwnerEscalation`, `ExtendedSignerOk`, `w.TxVaultScope`).
  [`core_handler_kept`](Percolator/Verify/PromiseCoreWaveHandlersLiq.lean#L1157) ·
  [`core_dispatch_oracle_field_frame_21`](Percolator/Verify/PromiseCoreWaveHandlersLiq.lean#L1223) ·
  [`core_dispatch_nonbankrupt_preserves_cumBadDebtPaid_21`](Percolator/Verify/PromiseCoreWaveHandlersLiq.lean#L1236) ·
  [`core_dispatch_nonbankrupt_preserves_buffer_21`](Percolator/Verify/PromiseCoreWaveHandlersLiq.lean#L1248)
- **Core reduce-only `Trade`** *(Compiled, forward; `#199`)*. A six-account mode-1 `Trade` that reduces both settled
  legs on unreduced sides, each partially or in full, succeeds on compiled `Core.dispatch` over any chain, at a price
  that may differ from the mark, and commits the market with `qty` less on each side. **Off the mark the spread payer
  must close its leg in full** (`PayerOk`): an off-mark reduce whose payer keeps an open leg is not proved. Nor are
  ADL-reduced sides, unsettled legs, opening trades, the other modes and `TradeWithMatcher`.
  [`core_dispatch_bilateral_reduce_close_exists`](Percolator/Verify/PromiseCoreTradeFwd.lean#L402) ·
  [`partial_witness`](Percolator/Verify/PromiseCoreTradeFwd.lean#L480)
- **Companion backward safety** *(Compiled)*. Insurance and buffer withdrawals enforce `minPayout`. A vault withdrawal
  pays the live pro-rata share of spot equity with zero delay. With delay it pays the smaller of that share
  and the prorated exit cap. The receipt values are read at the queue check. Both cases require entry stack room. Vault deposit, withdraw and cancel and
  LimitMatcher `CancelAll` need the owner's signature.
  [`handleWithdrawK_minPayout_enforced`](Percolator/Verify/PromiseCompBackwardSafety.lean#L28) ·
  [`handleWithdrawVault_payout_le_spot_equity`](Percolator/Verify/PromiseCompBackwardSafety.lean#L158) ·
  [`pvWithdraw_requires_owner_signer`](Percolator/Verify/PromiseCompBackwardSafety.lean#L358) ·
  [`limitMatcher_cancelAll_requires_owner_signer`](Percolator/Verify/PromiseCompBackwardSafety.lean#L420)
- **Governance forward exit** *(Compiled, forward)*.
  [`gov_unlock_step`](Percolator/Verify/PromiseGovIncRewardFwd.lean#L231) ·
  [`gov_staked_voter_exits_after_lock`](Percolator/Verify/PromiseGovIncRewardFwd.lean#L264).
- **Claims** *(Compiled, forward to dispatch)*. [`claim_epoch`](Percolator/Verify/PromiseIncentiveClaim.lean#L182) stages the exact mint amount. Under the classic SPL
  mint and runtime conditions, supply and destination balance increase by that amount relative to the staged state.
  [`paying_claim`](Percolator/Verify/PromiseRewardClaimFwd.lean#L441) proves a positive quote transfer, receipt closure, rent refund and final-claim rounding
  under the transfer and PDA checks. Both proofs stop before ledger commit.
- **Insurance and buffer exit queue** *(Compiled, forward; `#200` G3)*. For both pool kinds `RequestWithdraw` and
  `CancelWithdraw` succeed and commit, a cancel can be followed by a fresh request, and waiting out the delay opens
  the timer gate. For classic SPL, [`withdraw_cpi_settled`](Percolator/Verify/PromiseInsBufWithdrawCpi.lean#L1483) and [`delayed_settlement_of_ledger`](Percolator/Verify/PromiseInsBufWithdrawCpi.lean#L1909) discharge nested Core + SPL checks and writeback directly from pre-state [`CoreLedger`](Percolator/Verify/PromiseInsBufWithdrawFwd.lean#L88) accounts in [§6.9](PROOFS.md#69-linked-insurance-and-buffer-debits), [`cancel_request_withdraw_close_trace`](Percolator/Verify/PromiseInsBufWithdrawCpi.lean#L2643) composes `cancel → request → tick → withdraw → close` with zero `CoreRely`, and [`reaped_market_withdraw_close_trace`](Percolator/Verify/PromiseInsBufWithdrawCpi.lean#L2785) lifts zero-payout burn + `CloseReceipt` on reaped markets into `LedgerTrace`.
  [`ins_buf_request_withdraw_exists`](Percolator/Verify/PromiseInsBufDelayedExitFwd.lean#L342) ·
  [`ins_buf_cancel_exists`](Percolator/Verify/PromiseInsBufDelayedExitFwd.lean#L194) ·
  [`ins_buf_request_matures_after_delay`](Percolator/Verify/PromiseInsBufDelayedExitFwd.lean#L356) ·
  [`ins_buf_cancel_and_rerequest_exists`](Percolator/Verify/PromiseInsBufDelayedExitFwd.lean#L374)
- **Vault exit queue** *(Compiled, forward; `#200` G3)*. `RequestWithdrawVault` succeeds on a vault whose portfolio is
  open and satisfies [`PortfolioReady`](Percolator/Verify/PromiseVaultDelayedExitFwd.lean#L285).
  [`reqFresh_of_ready`](Percolator/Verify/PromiseVaultDelayedExitFwd.lean#L458) derives the scan from market data, margin
  bounds and the active legs' positive PnL. Request snapshots the exit cap. Cancel preserves readiness, so
  the owner can request again in the same slot. After a request, waiting out the delay opens the timer gate. For a positive quote,
  [`withdrawVault_cpi_settled`](Percolator/Verify/PromiseVaultPayFwd.lean#L5839) (with concrete non-vacuity witnesses [`withdrawVault_cpi_settled_open_witness`](Percolator/Verify/PromiseVaultPayFwd.lean#L9990) for pinned `expo = -8` Pyth V2 feeds & non-zero vault pubkey and [`withdrawVault_cpi_settled_flat_witness`](Percolator/Verify/PromiseVaultPayFwd.lean#L10244) for active-flat legs with `posPnl > 0` at `totalIm = 0`, `#244`, `#246`), [`withdrawVault_cpi_checked`](Percolator/Verify/PromiseVaultPayFwd.lean#L5986), and [`delayed_settlement_of_ledger`](Percolator/Verify/PromiseVaultPayFwd.lean#L6238) prove full 7-effect classic SPL partial settlement directly from pre-state [`VaultCoreLedger`](Percolator/Verify/PromiseVaultPayFwd.lean#L1302) + [`VaultClockReady`](Percolator/Verify/PromiseVaultPayFwd.lean#L1463) (idle via [`VaultClockReady.of_idle`](Percolator/Verify/PromiseVaultPayFwd.lean#L1511), active-flat `totalIm = 0` via [`VaultClockReady.of_idle_flat`](Percolator/Verify/PromiseVaultPayFwd.lean#L1497), and open `1 ≤ m ≤ 8` via [`VaultClockReady.of_open`](Percolator/Verify/PromiseVaultPayFwd.lean#L1542) + [`MarketSpotReady`](Percolator/Verify/PromiseVaultPayFwd.lean#L1397) + [`pythScaleOk`](Percolator/Verify/PromiseVaultPayFwd.lean#L1369)) + [`CollatFreshFor`](Percolator/Verify/PromiseVaultPayFwd.lean#L488) accounts (with zero `VaultClockWitness` or `CoreRely`), and for full-burn exits (`burn = receipt.shares`, `#242`, `#246`), [`withdrawVault_full_zero_settled`](Percolator/Verify/PromiseVaultPayFwd.lean#L7482) / [`withdrawVault_full_zero_checked`](Percolator/Verify/PromiseVaultPayFwd.lean#L7593) (zero payout, also strictly from pre-state `VaultClockReady`) and [`withdrawVault_full_cpi_settled`](Percolator/Verify/PromiseVaultPayFwd.lean#L8590) / [`withdrawVault_full_cpi_checked`](Percolator/Verify/PromiseVaultPayFwd.lean#L8795) / [`delayed_full_settlement_of_ledger`](Percolator/Verify/PromiseVaultPayFwd.lean#L8835) (positive payout) prove receipt closure & reaping (`c'.accts receipt = none`) and exact full rent lamport refund to `owner`. A partial zero quote skips the transfer
  ([`withdrawVault_zero_checked`](Percolator/Verify/PromiseVaultPayFwd.lean#L7223)). Ops 7 & 8 (`RequestVaultAmmExit`, `CancelVaultAmmExit`) run on `Query` with SIMD-0460 read bounds, exact dispatch/CPI handoff, and 5-account isolation + liquidity-shortfall / zero-pending-shares soundness ([`vault_request_amm_exit_dispatch`](Percolator/Verify/PromiseVaultDelayedExitFwd.lean#L1203) · [`vault_cancel_amm_exit_dispatch`](Percolator/Verify/PromiseVaultDelayedExitFwd.lean#L1229)). [`vault_request_withdraw_exists`](Percolator/Verify/PromiseVaultDelayedExitFwd.lean#L811) ·
  [`vault_request_matures_after_delay`](Percolator/Verify/PromiseVaultDelayedExitFwd.lean#L926) ·
  [`vault_cancel_withdraw_exists`](Percolator/Verify/PromiseVaultDelayedExitFwd.lean#L948) ·
  [`vault_cancel_and_rerequest_exists`](Percolator/Verify/PromiseVaultDelayedExitFwd.lean#L1005)
- **Forward certified-ELF headlines** *(Conditional)*. A handler success lifts to the checked ELF, given a
  `CheckedArtifact` and runtime obligations that nobody constructs (G6).
  [`routes_dispatch_ok`](Percolator/Verify/PromiseCertifiedForward.lean#L93) ·
  [`certified_handler_forward`](Percolator/Verify/PromiseCertifiedForward.lean#L114) ·
  [`certified_handler_forward_commit`](Percolator/Verify/PromiseCertifiedForward.lean#L141)
- **Certified Core traces** *(Conditional on G6, no `WaveHandlers` premise)*. Any halting run of the checked Core ELF
  commits the canonical Core transaction, and histories of such runs keep the global invariant and allow no unauthorized
  outflow with no `WaveHandlers` premise (`core_wave_handlers` supplies it). Still given the `CheckedArtifact` and
  per-transaction obligations (G6).
  [`certified_core_exec_commit`](Percolator/Verify/PromiseCertifiedForward.lean#L287) ·
  [`certified_core_trace_preserves_globalInv`](Percolator/Verify/PromiseCertifiedForward.lean#L342) ·
  [`certified_core_trace_no_unauthorized_outflow`](Percolator/Verify/PromiseCertifiedForward.lean#L350)
- **Token-2022 custody along traces** *(Conditional)*. Relative to the undischarged per-handler interface
  `Token2022HandlerPres` and the issuer model `IssuerRule`.
  [`token2022_trace_preserves_globalInv`](Percolator/Verify/PromiseToken2022Trace.lean#L294) ·
  [`token2022_trace_custody`](Percolator/Verify/PromiseToken2022Trace.lean#L314) ·
  [`collateral_mint_custody_safe`](Percolator/Verify/PromiseToken2022Trace.lean#L109) ·
  [`collateral_mint_kyc_rejects_permanentDelegate`](Percolator/Verify/PromiseToken2022Trace.lean#L126)
- **Linked CPI into Core** *(Compiled; `#176`)*. A successful linked CPI ran `Core.dispatch` and the handler the opcode
  names, with a frame outside writable infos. Given account geometry, distinct keys and the nested token
  policy, [`linked_core_cash`](Percolator/Verify/PromiseLinkedCoreCpi.lean#L291) proves the exact insurance or buffer
  change, unchanged fronted insurance and unchanged status in the proposed writeback.
  [`linked_core_cash_writeback`](Percolator/Verify/PromiseLinkedCoreCpi.lean#L448) proves the caller reads
  those values after the signed CPI for a writable Core-owned market. [`CashEffect.commit`](Percolator/Verify/PromiseLinkedCoreCpi.lean#L485)
  carries them to the committed account when the caller leaves that record alone before and after
  the call, preserves the owner and length, and leaves nonzero lamports.
  For insurance and buffer withdrawals on `Query.CpiUpdate2`, [`WithdrawBase`](Percolator/Verify/InsuranceContract.lean#L804), [`WithdrawEnabled`](Percolator/Verify/InsuranceContract.lean#L831), [`coreDebitContract`](Percolator/Verify/PromiseCoreDebitFwd.lean#L1015), [`linked_core_debit_realizes_contract`](Percolator/Verify/PromiseCoreDebitFwd.lean#L1263), [`Distinct10`](Percolator/Verify/PromiseInsBufWithdrawCpi.lean#L155), [`withdraw_cpi_validates`](Percolator/Verify/PromiseInsBufWithdrawCpi.lean#L1351), [`withdraw_cpi_settled`](Percolator/Verify/PromiseInsBufWithdrawCpi.lean#L1483), [`instant_withdraw_cpi_settled`](Percolator/Verify/PromiseInsBufWithdrawCpi.lean#L1679), [`delayed_settlement_of_ledger`](Percolator/Verify/PromiseInsBufWithdrawCpi.lean#L1909), [`withdraw_cpi_checked`](Percolator/Verify/PromiseInsBufWithdrawCpi.lean#L1726), [`withdraw_checked_settled`](Percolator/Verify/PromiseInsBufWithdrawCpi.lean#L1761), [`InsExitStep`](Percolator/Verify/PromiseInsBufWithdrawCpi.lean#L2010), [`InsExitStep.toLedgerTrace`](Percolator/Verify/PromiseInsBufWithdrawCpi.lean#L2303), [`cancel_request_withdraw_close_trace`](Percolator/Verify/PromiseInsBufWithdrawCpi.lean#L2643), and [`reaped_market_withdraw_close_trace`](Percolator/Verify/PromiseInsBufWithdrawCpi.lean#L2785) instantiate `CpiUpdate2.verify_cpi` directly from pre-state [`CoreLedger`](Percolator/Verify/PromiseInsBufWithdrawFwd.lean#L88) facts for both delayed and instant pools (using [`invoke`](Percolator/Verify/PromiseCoreDebitFwd.lean#L972) and [`debit_headers`](Percolator/Verify/PromiseLinkedCoreCpi.lean#L368), deriving `core ≠ splTokenProgId` from `Registered.token`), proving Core Op 9/Op 25 `Contract` realization, share burns, market/DEX debits, vault/dest classic SPL updates (in both `UInt64` and exact `Nat`), `LedgerFunds`, third-party `Protects`, unified zero/positive-payout `HandlerCertified` ELF transfer given a `CheckedArtifact` and `CheckedCursorRuntimeObligations`, and composed `cancel → request → tick → withdraw → close` and `withdraw(0) → close` traces. The withdrawal checks, including cooldown and a
  positive quote meeting the minimum, still apply. Token-2022 settlement remains open.
  [`linked_core_cpi_run`](Percolator/Verify/PromiseLinkedCoreCpi.lean#L76) ·
  [`linked_core_withdraw_allowed`](Percolator/Verify/PromiseLinkedCoreCpi.lean#L158) ·
  [`linked_core_cpi_frame`](Percolator/Verify/PromiseLinkedCoreCpi.lean#L197)
- **Matcher write footprints and the CPI write wall** *(Compiled; `#176`)*. A top-level `LimitMatcher` or
  `OracleAmmMatcher` transaction leaves every pre-existing account owned by another program unchanged. For an arbitrary
  CPI handler, every byte a successful CPI changes lies in the window of a callee-writable account info. The seven
  CPI-bearing companions (the five modules, `OracleAdapter` and `EwmaOracle`) have no footprint theorem: the wall is not
  lifted to their handlers. [`limitMatcher_dispatch_foot`](Percolator/Verify/PromiseCompanionFootprints.lean#L427) ·
  [`limitMatcher_exec_foreign_kept`](Percolator/Verify/PromiseCompanionFootprints.lean#L444) ·
  [`oracleAmm_dispatch_foot`](Percolator/Verify/PromiseCompanionFootprints.lean#L666) ·
  [`oracleAmm_exec_foreign_kept`](Percolator/Verify/PromiseCompanionFootprints.lean#L683) ·
  `LeanSVM.Verify.TxCpiWallAuto.cpi_wall` · `LeanSVM.Verify.TxCpiWallAuto.cpi_wall_direct`

## Token-2022 KYC stablecoin collateral

Core accepts the covered Token-2022 KYC stablecoin configuration (`DefaultAccountState::Frozen`,
`MetadataPointer`, `TokenMetadata`, and an optional issuer freeze authority under `allowFreeze = 1`),
and **unconditionally rejects `PermanentDelegate` (`ty = 12`)** alongside fee-on-transfer and other
accounting-breaking mint extensions under both `allowFreeze = 0` and `allowFreeze = 1`.
`TransferChecked` CPIs support both 165-byte base token accounts and real 170-byte `ImmutableOwner`
Token-2022 ATAs (preserving TLV bytes `165..size-1`). Token accounts carrying `CpiGuard` (`ty = 11`) or
`MemoTransfer` (`ty = 8`) are unsupported and revert safely.

**Issuer freeze powers remain real.** `allowFreeze = 1` opts into issuer-controlled freezing; nothing
here proves withdrawal liveness while frozen. The Token-2022 chain-trace theorem
[`token2022_trace_custody`](Percolator/Verify/PromiseToken2022Trace.lean#L314) remains conditional on the
undischarged per-handler interface `Token2022HandlerPres` (G11) and external `IssuerRule` model.

- [Accounting-breaking extensions rejected](Percolator/Verify/AbstractSimpleSpecs.lean#L3075),
  [`handleInitDex_rejects_permanentDelegate`](Percolator/Verify/AbstractSimpleSpecs.lean#L3100) (unconditional `PermanentDelegate` rejection),
  and [safe KYC configuration accepted](Percolator/Verify/AbstractSimpleSpecs.lean#L3120) (Compiled).
- [Transfer syscall guard](Percolator/Verify/TypedToken2022Guard.lean#L126) and
  [Vault initialization step](Percolator/Verify/TypedToken2022Guard.lean#L369).
- [Committed transfer](Percolator/Verify/AbstractToken2022VaultCpi.lean#L983),
  [PDA-signed committed transfer](Percolator/Verify/AbstractToken2022VaultCpi.lean#L997), and
  [`ata170_deposit_cpi_witness`](Percolator/Verify/PromiseToken2022Trace.lean#L434) /
  [`ata170_withdraw_cpi_witness`](Percolator/Verify/PromiseToken2022Trace.lean#L491) (170B `ImmutableOwner` ATA CPI witnesses)
  connect token effects and TLV preservation to account bytes.
- [One concrete InitDex fixture (Witness)](Percolator/Verify/TypedToken2022InitFixture.lean#L88).
- [boring_93_token2022_kyc_stable_collateral](svm-runner/src/boring_tests.rs#L20409) exercises the KYC
  configuration in LiteSVM; [the scenario](svm-runner/src/boring_tests.rs#L19373) includes rejection of
  transfer-fee collateral. A test is execution evidence, not a Lean theorem.

## Certification & TCB Boundary

Full detail: [`PROOFS.md` §5.1](PROOFS.md#51-certification--tcb-boundary).

`scripts/build-and-test.sh` compiles 13 ELFs with `--certify` (the 12 targets below plus `noop.so`). Layer 1
states in Lean what a certified artifact implies for each program. The terms come from the pinned compiler:

- `ProgramMachine` is the sBPF machine semantics an ELF runs on in the model.
- `StrictElfArtifact` is the older artifact record. It is indexed by a Lean environment and entrypoint and
  carries the proof that compiling that entrypoint produced the ELF. No current leaf takes one as a parameter;
  the name survives only in leaf docstrings.
- `CheckedArtifact sz hex` is its environment-independent replacement: a compile result whose validators all
  accepted, with ELF byte size `sz` and SHA-256 digest `hex`. It does not itself say which Lean program the
  ELF came from; that is the separate source-correspondence premise. The leaves already took `CheckedArtifact`
  before the proof-stack reduction (parent commit `3cd058ee`, from `#169`); the reduction did not introduce it.
- `FullCursorReplayCertificate` (cursor-scratch ABI, 11 targets) and `FullReplayCertificate` (direct ABI,
  `EvilMatcher`) are replayable certificates that yield a `CheckedArtifact`. They do not discharge the rest:
  every replay theorem still takes separate source, input and runtime obligations as hypotheses:
  `SourceCorrespondenceOn`, the per-input runtime preconditions `CursorRuntimeInput` and the per-input
  source-level obligations `CursorSourceObligations` (for the direct ABI: the input contract with rodata,
  CPI-privacy and lowering conditions).

**Proved:** given an artifact `art : CheckedArtifact expectedElfSize expectedSha256Hex` and per-input runtime
obligations, a successful Lean `dispatch` run is matched by a `ProgramMachine` run that never traps, halts
deterministically with return code `0`, and agrees with the Lean post-state on account memory and host
metadata; unknown opcodes are rejected; and the committed `Chain` state agrees
with the Lean transaction semantics.

**Not proved:** `art`, the runtime obligations, the replay certificates and their source, input and runtime
obligations are universally quantified. No concrete artifact or certificate for any Percolator program is built in Lean.
The only closed instances are toy programs
([`cursor_strict_discharge_nonvacuous`](Percolator/Verify/TypedCertifiedElfNonVacuity.lean#L198),
[`helperCall_serializeTxWithCpiSp_satisfiable`](Percolator/Verify/TypedCertifiedElfNonVacuity.lean#L128)). **All 12 bridges are
conditional.**

**The five companion leaves changed meaning.** `PercolatorVault`, `InsuranceModule`, `RewardModule`,
`GovernanceModule` and `IncentivesModule` used to lift byte-level forward-existence witnesses. They now lift
backward soundness specs `certified_<mod>_<op>_sound`: *if* the Lean handler succeeded, the artifact halts with
code `0` in an agreeing state and the lifted Layer 0 statement holds. They no longer show an operation can run.

**ELF agreement lifts the underlying spec; it does not strengthen it.** Each of these leaves is exactly as
strong as the Layer 0 statement it carries:

- `GovernanceModule` and `IncentivesModule`: the recorded accounting writes are stated on an intermediate state
  of the handler (after its prefix, before the token CPI), and only under stated layout conditions (span
  validity and disjointness, stack bounds).
- `InsuranceModule`: the payout facts require stack and layout premises and the Core withdraw CPI contract.
- `PercolatorVault`: the NAV checks are stated over witnesses that remain disconnected from the entry state.
- `RewardModule`: the bid and claim checks follow the parsed accounts. The payout bound is arithmetic.

| Target | ELF | Bytes | Leaf | Operation-level theorems (conditional on the artifact) |
|---|---|---:|---|---|
| `Core` | `percolator.so` | `128,640` | [`TypedCertifiedCore`](Percolator/Verify/TypedCertifiedCore.lean) | dispatch refinement, dead-opcode and empty-ix rejection, commit, and invariant preservation (`certified_core_chain_step_preserves_globalInv`, `certified_core_trace_*`) with no `WaveHandlers` premise (`core_wave_handlers` is supplied internally) |
| `PercolatorVault` | `percolator_vault.so` | `72,992` | [`TypedCertifiedPercolatorVault`](Percolator/Verify/TypedCertifiedPercolatorVault.lean) | `deposit_sound`, `withdraw_sound` |
| `InsuranceModule` | `insurance_module.so` | `28,672` | [`TypedCertifiedInsuranceModule`](Percolator/Verify/TypedCertifiedInsuranceModule.lean) | `withdraw_sound`, `requestWithdraw_sound` |
| `RewardModule` | `reward_module.so` | `38,720` | [`TypedCertifiedRewardModule`](Percolator/Verify/TypedCertifiedRewardModule.lean) | `init_sound`, `startEpoch_sound`, `submitBid_sound`, `claimQuote_sound` |
| `GovernanceModule` | `governance_module.so` | `26,704` | [`TypedCertifiedGovernanceModule`](Percolator/Verify/TypedCertifiedGovernanceModule.lean) | `lock_sound`, `unlock_sound`, `castVote_sound` |
| `IncentivesModule` | `incentives_module.so` | `38,680` | [`TypedCertifiedIncentivesModule`](Percolator/Verify/TypedCertifiedIncentivesModule.lean) | `claimEpoch_sound` |
| `OracleAdapter` | `oracle_adapter.so` | `25,072` | [`TypedCertifiedOracleAdapter`](Percolator/Verify/TypedCertifiedOracleAdapter.lean) | `init_sound`, `crank_sound` |
| `OracleAmmMatcher` | `oracle_amm_matcher.so` | `35,392` | [`TypedCertifiedOracleAmmMatcher`](Percolator/Verify/TypedCertifiedOracleAmmMatcher.lean) | `quote_sound` (the program has no config opcode, so there is no reconfiguration theorem) |
| `EwmaOracle` | `ewma_oracle.so` | `26,928` | [`TypedCertifiedEwmaOracle`](Percolator/Verify/TypedCertifiedEwmaOracle.lean) | `init_pins_authorities`, `crank_sound` |
| `Matcher` | `matcher.so` | `12,176` | [`TypedCertifiedMatcher`](Percolator/Verify/TypedCertifiedMatcher.lean) | `config_requires_authority`, `quote_bounds` |
| `LimitMatcher` | `limit_matcher.so` | `20,088` | [`TypedCertifiedLimitMatcher`](Percolator/Verify/TypedCertifiedLimitMatcher.lean) | `cancel_clears_slot` |
| `EvilMatcher` | `evil_matcher.so` (test fixture) | `1,776` | [`TypedCertifiedEvilMatcher`](Percolator/Verify/TypedCertifiedEvilMatcher.lean) | direct-ABI entry refinement, unknown `attackMode` rejection |

Sizes and digests are pinned in [`TypedCertifiedIndex`](Percolator/Verify/TypedCertifiedIndex.lean) and proved equal to the leaf constants
([`certifiedTarget_leaf_size_parity`](Percolator/Verify/TypedCertifiedIndex.lean#L148),
[`certifiedTarget_leaf_digest_parity`](Percolator/Verify/TypedCertifiedIndex.lean#L164)).

**Outside the model:** the Agave loader, interpreter and JIT; that deployed bytes are these ELFs; that upgrade
authorities are removed; the quote mint's freeze and Token-2022 policy.

## Known proof gaps

For insurance and buffer queues, [`insurance_request_refines`](Percolator/Verify/Promise6ProgCompiledRefinement.lean#L913)
and [`insurance_cancel_refines`](Percolator/Verify/Promise6ProgCompiledRefinement.lean#L945) track the committed shares across a selected
list of receipts. A request needs coverage from pool supply and leaves the cash reserve unchanged.

The vault queue has two compiled transitions, [`vault_request_refines`](Percolator/Verify/Promise6ProgCompiledRefinement.lean#L759)
and [`vault_cancel_refines`](Percolator/Verify/Promise6ProgCompiledRefinement.lean#L785).
They read the committed share counts. Requests require aggregate share coverage. Cancellation with no
pending shares leaves the queue unchanged. The paid exit through Core CPI remains open.

The gap identifiers match
[`PROOFS.md` §8](PROOFS.md#8-known-proof-gaps), which says where each one appears.

| Id | Gap |
|---|---|
| **G1** | **Discharged.** `core_wave_handlers` proves `WaveHandlers` for every `TypedWorld`: each of the 21 Core handlers preserves the SPL v1 global invariant on a successful run. The whole-trace SPL v1 safety theorems about compiled Core therefore have no open handler hypothesis. They keep their per-step premises and the `TypedWorld` assumptions (Token-2022 trace invariants use **G11**; `Token2022Trace.toAgave` needs neither). |
| **G2** | **`CoreWorld` `RefinesStep` is undischarged; 6-program `Percolator6World` per-opcode Core refinement is proved (`#220` Stage 1), while `CoreRely` on CPI companions stays open (`#220` Stage 2).** [`percolator6_compiled_trace_safe`](Percolator/Verify/Promise6ProgCompiledRefinement.lean#L500), [`percolator6_multiProg_refines_star`](Percolator/Verify/Promise6ProgCompiledRefinement.lean#L575) and [`percolator6_multiProg_preserves_inv`](Percolator/Verify/Promise6ProgCompiledRefinement.lean#L582) (`#176` / `#206` row A / `#220` Stage 1, via `OpContractAuto`) discharge 6-program refinement unconditionally for Core (all 21 opcodes via per-opcode `CoreOpSpec` and opcode-indexed `CoreOpStep`, with `s.vNav = 0`, zero `coreRebalance`, zero `lowerVNav`) and the two matchers, and under per-step `CoreRely` for the five CPI-bearing companions. Compiled `Core.dispatch` is still not shown to refine `CoreWorld` (`flat_exit_lifts_to_compiled`), so `CoreWorld` model promises still do not transfer, and `#220` Stage 2 (removing `CoreRely` from CPI companions / proving companion footprints) stays open. |
| **G3** | **No general forward-existence (liveness) theorems on compiled code** for withdrawal with an open leg, opening trades, liquidation, the wind-down sequence or paying LP exits. Thirteen narrowly scoped single transactions have one: Core `StartWindDown`, `ResolveMarket` with `totalPosPnl ≠ 0`, `CloseAccount`, `RefreshLeg` (one-byte form), `ClearDeadLeg` (zero open interest), `ClaimResolved` (`posPnl < totalPosPnl`), a flat classic-SPL `WithdrawCollateral` and the mode-1 reduce-only `Trade` (off the mark the payer closes in full), Governance `UnlockVoteCoins` from an assumed staked pre-state, InsuranceModule `RequestWithdraw` and `CancelWithdraw`, and PercolatorVault `RequestWithdrawVault` and `CancelWithdrawVault`. Four further proofs cover conditional handler execution. Insurance and buffer withdrawals prove a committed market debit and a matching classic SPL credit under the linked Core, account, PDA and token checks in §6.9 of PROOFS.md. A vault withdrawal credits a surviving classic SPL destination under the linked call, margin and account checks. `ClaimEpoch` and `ClaimQuote` require signed mint and transfer checks respectively. The claim proofs stop before ledger commit. The remaining local results include helper kernels, CPI stages, concrete fixtures. The legacy stack had many; most were removed with it. |
| **G4** | The compiled vault share ledger is not shown to refine the model ledger, the reducing fill in the LP exit game is assumed, and the payout floor additionally needs the no-dilution rely. |
| **G5** | **Discharged on compiled Core dispatches.** `core_dispatch_mktInsStepLaw` and `core_dispatch_mktBufStepLaw` prove `MktInsStepLaw` and full `MktBufStepLaw` for all 21 Core opcodes (`#206` / `#220`), and `ins_lp_share_conservation_unconditional_core` / `buf_lp_share_conservation_noBadDebt_core` prove insurance and non-bad-debt buffer LP share conservation with no law hypothesis; `CompiledCoreBufStep` derives `w.Inv` along Core segments from entry `w.Inv c0` (retaining per-step `w.Inv c` on `CompiledInsStep`), while `isLiveMktAcct`, `insuranceAuth = poolKey` / `bufferAuth = poolKey`, `poolKey ≠ 0`, `poolKey ∉ signers`, `HandlerPres` bounds, and `noBadDebt` (`cumBadDebtPaid` invariance for buffer) remain. |
| **G6** | No concrete `CheckedArtifact` or replay certificate for any of the 12 ELFs (`#169`). `certified_core_trace_*` lifts the `WaveHandlers`-free trace safety to the checked Core ELF under those assumed artifact and per-transaction obligations. |
| **G7** | Proved for successful slot fills with the stated geometry and active partner checks. |
| **G8** | Proved for the encoded funding amount on successful Core updates. |
| **G9** | Deployed-byte identity and upgrade-authority freeze are operational checks; the loader rule is a model. |
| **G10** | `CoreWorld` abstracts prices, funding and PnL to value-conserving settlements and models pools globally, so price-dependent and per-market-pool claims are not expressible in it. |
| **G11** | **`Token2022HandlerPres` is undischarged** (`#180`), so the Token-2022 trace theorems are conditional. |

Also unproved, as before: whole-trace PnL solvency, chain-wide no-saturation without raw-basis and keeper-rate
hypotheses, and general unwind progress without supplied liquidity.

The trusted components are the Lean kernel, the pinned runtime and compiler model, the account, signature and
PDA assumptions, the covered token semantics, and the adequacy of the abstract models. The hygiene audit's
vacuity check is a syntactic heuristic, not a semantic proof of non-vacuity.

## Quickstart: build, test and verify

Use the Lean toolchain in [lean-toolchain](lean-toolchain) and Rust/Cargo for [svm-runner](svm-runner). Lake
pins **`lean-svm` revision `8e28b4671153fa4c92146e0437f15823cca3f435`** in [lakefile.toml](lakefile.toml) and
[lake-manifest.json](lake-manifest.json). Run commands from the repository root.

```bash
# Build proofs and run the namespace hygiene audit.
lake build --wfail Percolator Percolator.Verify.TypedHygieneCheck

# Fresh kernel replay of Percolator.Core.Check via leanchecker (#130).
./scripts/check-kernel.sh

# Check module reachability, the certified index, and documentation anchors and pins.
python3 -B scripts/check_orphans.py
python3 -B scripts/check_certified_artifacts.py
python3 -B scripts/check_docs.py

# Build the pinned compiler, request certification for all 13 ELF targets,
# then run the LiteSVM suites and standalone Rust release tests.
./scripts/build-and-test.sh

# Run the standalone release tests again against the built ELF artifacts.
cargo test --manifest-path svm-runner/Cargo.toml --release

# Compare built ELFs against the pinned sizes and digests.
python3 -B scripts/check_certified_artifacts.py --check-build-dir build
```

The three Python checks read source text. They do not execute Lean builds, compiler certification or LiteSVM
tests. Build and certification failures must be resolved before claiming a fresh successful verification run.
See [ARCHITECTURE.md](ARCHITECTURE.md) for the wire layouts, instruction reference and further build details.
