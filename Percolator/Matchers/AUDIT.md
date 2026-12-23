# Percolator Companion Matchers Formal Audit Guide

This audit guide documents the formally verified security promises for the Percolator companion matcher programs.
The PropAMM (`Percolator.PropAmm`, three declared handlers, §1) and the Limit order book (`Percolator.LimitBook`, six
declared handlers, §2) have their own sentences.

- **Audit Statements (read these):**
  - [`Percolator/Matchers/Audit/PropAmm.lean`](Audit/PropAmm.lean) — the PropAMM (§1)
  - [`Percolator/Matchers/Audit/LimitBook.lean`](Audit/LimitBook.lean) — the Limit order book (§2)
  - [`Percolator/Matchers/Audit/MatchersAll.lean`](Audit/MatchersAll.lean) — Combined master bundle (`MatchersAllPromises`)
- **Executable Real-Entrypoint ABI Suite (`#guard` tests):**
  - [`Percolator/Matchers/Abi/LimitMatcher.lean`](Abi/LimitMatcher.lean) (12 `#guard`s)
- **Kernel-Checked Proofs (machine-verified, no human read needed):**
  - [`Percolator/Matchers/Proofs/MatchersAll.lean`](Proofs/MatchersAll.lean) — Master closure theorem
    `matchers_all_complete : MatchersAllPromises`,
    namespace hygiene audit, and zero-Core-leak audit

---

## Percolator's request and the answer

The PropAMM and the Limit book: `QuoteGoodAnswer` of [`Audit/PropAmm.lean`](Audit/PropAmm.lean) and of
[`Audit/LimitBook.lean`](Audit/LimitBook.lean) says that every successful quote leaves a good answer to Percolator's
request (`MatcherRequest.GoodAnswer`).
**Open ([lean-svm#217](https://github.com/aeyakovenko/lean-svm/issues/217)):** that Core's call of the Limit book goes
through is shown by tests only. Tests are not a promise.

---

## Implementation Checklist

- [x] **Real compiled entry verified directly:** Zero shadow models: the theorems speak about
      `Percolator.PropAmm.entry` and `Percolator.LimitBook.entry`.
- [x] **Zero `Percolator.Core` transitive import leak:** Verified at compile time in
      `Proofs/MatchersAll.lean` (`0 Percolator.Core / PercolatorCore modules imported`) with
      `CERTIFIED_ARTIFACTS=OK (targets=12/12)` and zero ELF byte changes.
- [x] **Zero-slop & strict hygiene:** Zero `sorry`, `admit`, `native_decide`, `bv_decide`,
      `maxHeartbeats`, `maxRecDepth`, zero `;` / `<;>`, all lines <= 120 columns.

---

## Audited Promises

Master theorem:
- `Percolator.Matchers.Proofs.matchers_all_complete : Percolator.Matchers.Audit.MatchersAllPromises`

**Op 2 Caller-Auth Model (Permissionless vs Introspected):**
- `Quote` of the PropAMM is **permissionless** (0 signers required: anyone may invoke it directly
  or via Core Op 23 CPI to refresh the quote return buffer in `ctx`). Core Op 23 authenticates
  the CPI return via `reqSeq = preSeq + 1` and the pinned `lpPfl.matcherCtx`.
- `Quote` of the Limit book uses up resting orders, so it is **not** permissionless: it reads Solana's
  `Sysvar1nstructions` and requires that the running top-level instruction is Percolator's `TradeWithMatcher` on the
  book's `percolatorProg`, naming the book's DEX, the book and a portfolio of the book's owner that names it.

### 1. `Percolator.PropAmm` — PropAMM (`Audit/PropAmm.lean`)

`InitExactlyWhenAllowed` and `UpdateExactlyWhenAllowed` and `QuoteExactlyWhenAllowed` say when each call succeeds,
`InitEffect`, `UpdateEffect` and `QuoteEffect` what a success does, `QuoteGood` and `QuoteGoodAnswer` what every quote
is, `OnlyThreeCalls` that there is nothing else, `OwnerStays` that no history changes a context's owner or markets.

### 2. `Percolator.LimitBook` — Personal 8-Slot order book (`Audit/LimitBook.lean`)

The list of promises in plain English is the header of [`Audit/LimitBook.lean`](Audit/LimitBook.lean). The sentences:

| Sentence | What it says | Proof |
|---|---|---|
| `OnlySixCalls`, `AccountCounts` | Only opcodes 0 to 5, with exactly their accounts | `LimitSentences`, `LimitPromises` |
| `OnlyIf`, `Effects` | Success means allowed, and changes exactly the book as written | `LimitPromises` |
| `Works`, `QuoteWorks` | Every allowed call goes through (a quote: of a book the program made, rows with a band in range) | `LimitPromises`, `LimitHistory` |
| `SomeQuote` | A book made by `InitBook` and `PlaceOrder` quotes a size | `LimitExample` |
| `QuoteGoodAnswer` | The answer carries the request's number and, for every row, a price and a quantity Core accepts | `LimitSentences` |
| `LimitAndSize`, `NeverBeyondSize` | Never a worse price than the limit, never more than the order has, over all quotes | `LimitSentences`, `LimitOwner` |
| `NeverGrows`, `LinksAreMutual`, `OwnerStays` | Without the owner no order grows; links stay mutual; the book's keys never change | `LimitOwner`, `LimitLinks` |
| `MarketOrderPrice` | Orders without a limit trade within their slippage of the mark and the market's band | `LimitPromises` |

**Percolator takes every answer.** `accepted` in [`Proofs/PropAmmForCore.lean`](Proofs/PropAmmForCore.lean) and in
[`Proofs/LimitForCore.lean`](Proofs/LimitForCore.lean) puts the sentences about one quote together for a request of
Percolator. The quote succeeds, the answer is good, every price is inside the request's band (so a taker whose limit is
at or beyond the band's edge gets it) and only the matcher's own account changes. The premises are in the files; for
the order book they include that for each row there is a fitting order (`one_row` says what that means for one row).
A matcher never sees the taker's limit: with a tighter limit Percolator may refuse the answer.

Also: [`Proofs/LimitExternal.lean`](Proofs/LimitExternal.lean) (other programs' accounts are unchanged) and
[`Verify/TypedCertifiedLimitMatcher.lean`](../Verify/TypedCertifiedLimitMatcher.lean) (the compiled `.so`).
There is no pause: the owner stops an order by cancelling it.

---

## Axiom, Hygiene & Zero-Core-Leak Verification Summary

Reproduce locally (targeted incremental leaf build, zero root rebuild needed):
```bash
lake build --wfail \
  Percolator.Matchers.Audit.MatchersAll \
  Percolator.Matchers.Abi.LimitMatcher \
  Percolator.Matchers.Proofs.MatchersAll \
  Percolator.Matchers.Proofs.LimitExample
```

Verified outputs from `Percolator/Matchers/Proofs/MatchersAll.lean`:
- **`LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Matchers."`:**
  `[Hygiene & Axiom Audit PASSED]` with strictly `[propext, Classical.choice, Quot.sound]`.
- **Zero-Core-Leak Audit:**
  `[Zero-Core-Leak Audit PASSED] 0 Percolator.Core / PercolatorCore modules imported.`
- **Certified Artifacts:**
  `CERTIFIED_ARTIFACTS=OK (targets=10/10)` (both matcher `.so` binaries byte-identical).

---

## Trusted Base, Counterparty Trust & Remaining Boundaries

### Trusted Base & Counterparty Trust
1. **Lean 4 Kernel & Standard Axioms:** Strictly `[propext, Classical.choice, Quot.sound]` (zero `sorry`, `admit`, `native_decide`, `bv_decide`, or custom axioms).
2. **`LeanSVM` Execution Semantics & `AgaveTxBounds`:** Faithfulness of `LeanSVM`'s `SvmState`, `serializeTx`, `commitTx`, `calleeLinkedProgramCpiHandler`, and `AgaveTxBounds` to the Agave Solana runtime, plus Lean-to-sBPF lowering.
3. **Solana Sysvars (`Clock`, `Instructions`):** The runtime faithfully supplies `c.slot` and `c.unixTimestamp` via `Clock` (Limit book `CrankTrailing`) and genuine instruction introspection data under the `Instructions` sysvar key (Limit book `Quote`).
4. **Explicit Counterparty & Operator Trust Model:**
   - **EOA LP / Matcher Owner (PropAMM, Limit book):** The LP `owner` chooses spreads, `maxFillQty`, pause state, and resting orders. Takers do **not** trust the matcher owner for custody (matchers are zero-custody / zero-CPI) or for price safety beyond the taker's own limit, which `Percolator.Core` has to check: the request does not carry it. Conversely, an LP binding `lpPfl.matcherCtx` trusts the matcher program and its configured `owner` to quote quotes that the LP is willing to take.
   - **Permissionless Op 2 Front-Running / Griefing Surface:** Because the PropAMM's `Quote` is permissionless (0-signer), anyone can overwrite the 16 B return buffer in `ctx` outside a `TradeWithMatcher` CPI. This cannot steal funds or forge an Op 23 fill because `Percolator.Core` Op 23 invokes the matcher atomically via CPI inside the same transaction and requires `ret.seq == preSeq + 1`.

### Honest Remaining Boundaries
1. **The PropAMM trusts the request.** It quotes at the mark and band that Percolator wrote in it.
2. **Limit book: the request is trusted.** Expiry, trigger, TWAP interval and market-order price hold for the time,
   mark and band written in the request by Percolator's Core. That only Core can call inside `TradeWithMatcher` is
   read in Core's code, not proved.
3. **Cross-Program Economic Composition with `Percolator.Core`:** Each matcher is verified with zero `Percolator.Core` import.
4. **Compute Unit (CU) Budgeting:** `LeanSVM`'s verification semantics do not model sBPF instruction-level CU metering; runtime CU limits are covered by LiteSVM integration tests (`cargo test --release`).
