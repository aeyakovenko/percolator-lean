# Companion oracles: audit guide (`OracleAdapter` and `EwmaOracle`)

Both programs read a price feed and hand a price to Core with a signed `UpdateOracle` call.

## The programs

- `OracleAdapter`: [`Oracle/Impl/Adapter.lean`](../Oracle/Impl/Adapter.lean) puts its three instructions together
  (Init, Crank, Record). [`Formats.lean`](../Oracle/Impl/Formats.lean) has the feed formats and the adapter account.
- `EwmaOracle`: [`EwmaOracle.lean`](../EwmaOracle.lean), with its handlers in
  [`EwmaDsl.lean`](../Oracle/Impl/EwmaDsl.lean) and [`EwmaInitDsl.lean`](../Oracle/Impl/EwmaInitDsl.lean).

## The pages to read

`OracleAdapter`, proofs in the files of the same name under `Proofs/`:

| Page | What it says |
|---|---|
| [`AdapterInit`](Audit/AdapterInit.lean) | Init: when it succeeds and what it writes |
| [`AdapterRead`](Audit/AdapterRead.lean) | A reading is what the pinned feed's bytes say, per format |
| [`AdapterRecord`](Audit/AdapterRecord.lean) | The rules of recording a publication |
| [`AdapterRecordProgram`](Audit/AdapterRecordProgram.lean) | What one successful record did to the chain |
| [`AdapterCrank`](Audit/AdapterCrank.lean) | Which price one crank hands to Core |
| [`AdapterCrankProgram`](Audit/AdapterCrankProgram.lean) | What one successful crank did to the chain |
| [`AdapterHistory`](Audit/AdapterHistory.lean) | What holds of an adapter over every history |

`EwmaOracle`: [`EwmaOracle`](Audit/EwmaOracle.lean), which gathers `EwmaInit`, `EwmaCrank`, `EwmaCrankProgram`,
`EwmaSettle` and `EwmaLatch`.

---

## Reading Lean as a Rust Engineer (2-Minute Primer)

You do **not** need to know Lean to audit what these oracle programs guarantee. Only the pages under `Audit/` and the two programs need human review:

| Lean syntax | Rust mental model |
|---|---|
| `Prop` / `def MyPromise : Prop := ...` | A formal specification / invariant claim (a type whose inhabitants are proofs). |
| `theorem my_proof : MyPromise := ...` | A compile-time guarantee checked by Lean's kernel that `MyPromise` holds for **all** inputs. |
| `∀ x, P x` | "For every possible input `x` (all `Chain`s, `Pubkey`s, `UInt64`s, accounts)..." — exhaustive over the full `2^64` state space. |
| `∃ x, P x` | "There exists a concrete input `x` such that `P x` holds." |
| `A → B` | "If precondition `A` holds, then postcondition `B` holds." |
| `dispatch input s = .ok () post` | `Result::Ok(post)` — the on-chain instruction succeeded and produced SVM state `post`. |
| `dispatch input s = .err e s` | `Result::Err(e)` — the instruction aborted with error code `e` and left state unchanged. |
| `ewmaOk` | The transaction succeeded under `EwmaOracle.dispatch` with `defaultCpiHandler`. |
| `ewmaDispatchWith cpiH` | Execution of `dispatch` with any external `cpiH : VerifyCpiHandler`. |
| `*NV` (Non-Vacuity Witness) | A **proved concrete integration test** (`∃ c ..., ...`) proving the universal promise's preconditions are satisfiable on a real transaction (prevents vacuous `False → anything` proofs). |
| Why you don't need to read `Proofs/` | Lean's small trusted kernel machine-checks every proof under strictly standard axioms `[propext, Classical.choice, Quot.sound]` (zero `sorry`, zero `admit`, zero `native_decide`, zero `bv_decide`, zero `maxHeartbeats`). |

---

## The promises of `Percolator.EwmaOracle` (unknown-op in `Audit/EwmaOracle.lean`; Init, crank and settle in their own audit files)

| # | Opcode | Promise (`Audit/EwmaOracle.lean`) | Witnesses (`*NV`) | Plain-English Guarantee (Verbatim Match to Lean) |
|---|---|---|---|---|
| 6 | Op 0 `Init` | `EwmaInit.InitPromises` (`Audit/EwmaInit.lean`) | — | An Init succeeds exactly when allowed, writes the whole record, and fixes settings that no later history changes (`EwmaLatch.SettingsFixed`). No instruction checks who owns a feed account. |
| — | Op 1 `Crank` | `CrankProgram`, `CrankPromises` (`Audit/EwmaCrankProgram.lean`, `Audit/EwmaCrank.lean`) | `EwmaCrank*NV` | What a successful crank read, decided and wrote; how far the price can move; a dead feed never repeats a price; only the config and the market are written |
| — | Op 2 `TriggerSettle` | `SettlePromises` (`Audit/EwmaSettle.lean`), `SettlePriceIsFinal` (`Audit/EwmaLatch.lean`) | `EwmaTriggerSettle*NV` | A settlement needs an active market past expiry, an owned fresh quote from after expiry and a bounded step; the settle price is final over every history |
| 12 | Op `≥ 3` & empty | `EwmaUnknownOpRejects` | `EwmaUnknownOpRejectsNV` | Universally over **any** `cpiH`: `ix.size = 0` or `3 ≤ byteArrayRead ix 0` always aborts pre-CPI (`t.cpiTrace = []`) with `ewmaOk = false` and unchanged accounts. |

---

## Certified binaries

[`TypedCertifiedOracleAdapter.lean`](../Verify/TypedCertifiedOracleAdapter.lean) and
[`TypedCertifiedEwmaOracle.lean`](../Verify/TypedCertifiedEwmaOracle.lean) pin:

- `build/oracle_adapter.so`: `70,888 B`, SHA-256 `716da58b28346b77e94e1e5387b6c67474f075d8e928485d675842843d694371`
- `build/ewma_oracle.so`: `72,872 B`, SHA-256 `94c30d5e037aeca324a65cc51cf5d1df2c2be4afc4a5c15a8beca3fe211e29ef`

Compare the on-chain program data with these hashes before relying on the proofs for a deployment.

---

## Named trust assumptions

1. **`AgaveTxBounds`**: bounds the account count, instruction length, account data sizes and memory layout of a
   transaction. It does not assume distinct accounts: the handlers check that.
2. **`ClockSysvar`**: the runtime gives the current slot and `unixTimestamp`.
3. **PDA derivation**: `sol_sha256` and the off-curve test match Solana's `create_program_address`.
4. **The callee of `UpdateOracle`**: the promises hold for any callee; what Core does with the call is Core's audit.
5. **Compiler and runtime**: code generation to sBPF, syscalls and consensus outside the `LeanSVM` model.

---

## External Risks (Outside On-Chain Program Logic)

1. **Pyth Network Publishers & Price Aggregation:** Both `OracleAdapter` and `EwmaOracle` trust the price, confidence interval, exponent, and `publishTime` attested by Pyth publishers for the pinned `feedId`. Malicious or compromised Pyth publishers within the quorum can move `feedP` inside the on-chain step/band clamps.
2. **Wormhole Guardians & Pyth Solana Receiver:** On-chain `PriceUpdateV2` accounts (`DISC_PYTH_V2`, `verLevel = 1` Full) are posted by the Pyth Solana Receiver after verifying Wormhole guardian signatures. Compromised Wormhole quorum keys or a bug in the external `feedOwner` Receiver program can forge arbitrary `PriceUpdateV2` accounts; pinning `feedOwner` and `feedId` restricts trust to the configured Receiver and feed ID but does not eliminate upstream attestation risk.
3. **Push-Oracle & Keeper Liveness / `postedSlot` Selection:** Cranks and terminal settlement are permissionless push operations driven by off-chain keepers. Keepers or block leaders can delay posting fresh Pyth V2 updates, selectively choose among valid quotes within `[curTs - maxFeedAge, curTs + 30]` and `postedSlot ≤ c.slot` (or within the `#50` post-expiry `publishTime` window `curTs - pubTime ≤ (c.slot - expirySlot) / 3` on `TriggerSettle`), or withhold cranks during volatile windows. On-chain step clamps (`maxMoveBps`), `afterHours` band caps (`ahBandBps`), hybrid `maxStaleness` carry horizons, and `[minSettlePrice, maxSettlePrice]` bounds mitigate — but do not eliminate — keeper timing advantage and censorship risk.
4. **Chainlink / Switchboard Feed Operators:** When `feedType`/`feedKind` is configured for `FEED_CHAINLINK` or `FEED_SWITCHBOARD` instead of `FEED_PYTH_V2`, liveness and data integrity depend on those external oracle networks and their Solana program owners (`feedOwner`).
