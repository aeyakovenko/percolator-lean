# Core's old protected promises: does a new sentence give them? BY READING ONLY (2026-12-23), not derived in Lean.
Read on main 85566425, core-landing 0aa54050, core-386-wmain b84f0158, wrip-cranks 4c9c196b, core-headline-next 3d2a941d.

## Decisions and results (2026-12-23, later than the rows below; these win)

- N1 (takeover signature): wrong as listed; the takeover draft has `TakerSigns`. Row stays open until the page is on
  core-landing; history sentence: w271.
- N2 / P5: fixed in B/trade_promises_wmain_v9.lean (approved; v8 is dead).
- N3: wrip adds "an unlisted or empty instruction is refused".
- N4 (bad-debt counter not stored): ACCEPTED by the user.
- Op 19 rent goes only to the owner: ACCEPTED by the user.
- P1: the old rule comes back (wrip). On wrip-table 8652b2c8 `handOn` equals the old sweep in every market with an
  insurance key or a reward recipient (proved: `sweep_same`). With neither key it differs; createMarket refuses those.
- P2, P3: w271 strengthens the history sentences. P4: the user's decision (whole portfolio only).
- w185 derived the two InitDex sentences of Audit/AdminAndOracle (B/w185-derive/Derive.lean).
- Derived so far (wip-wwords/): Ops 2, 7 flat, 10, 13, 16, 17, 19 portfolio, 22. wrip: 4, 5, 14. wmain branch: 6, 8, 9,
  21, 24, 25.

## Premises that the old sentences did not have

- Op 17 "the place holds no lock": not needed as a premise. It follows from `Sane` (`SumsExact`), proved in
  OldFromNewEnd `flat_unlocked`. The derivation now asks `Sane` instead. `Sane` over histories is `Headline.StaysSane`:
  written, not proved. Resolve has no `KeepsSane` sentence (ops 16, 17); neither have trade and takeover yet.
- Ops 10, 13 `Sane` and `VaultCovers`: `Headline.StaysSane` is meant to supply both, but its money clause is
  `Backed` of Audit/Money, which reads the OLD records (market 464 bytes, portfolio 976; new 424 and 904). On new records
  every account records 0, so the clause says nothing and gives no `VaultCovers`. It must say `VaultCovers`.
- Op 13 "no signers": Works for `sg = []` covers every call in which neither of the two accounts signs
  (`op13_anySigners`). A call where the market's or portfolio's own key signs is not covered. The program reads no signer
  flag, so `ClearPosition.ItWorks` can be stated for every `sg`.

## Trade rows against trade_promises_wmain_v9 (these win over the trade rows below; derived in OldFromNewTrade.lean)

- The four NOTHING rows about initial margin now follow (`opens_adds`, `handOff_adds`, `adds_needs_im`).
- Dead market by unpinned activeLegs/units: fixed by `NothingElseChanges`.
- Follow, derived: both sign; matcher choice; only valid quotes; only-reduce never turns around (exact when uncut,
  1 atom when cut); credit <= gain; no credit in a stopped market; close at the mark (`bilateral_close`).
- PARTLY, bilateral reduce: new premises `Sane`, `VaultCovers`, both up to date in every OTHER market. Off the mark only
  through `TradingWorks`: a payer needs young prices and full locks everywhere, old call took any price.
- PARTLY, smaller: "matcher program is executable" not said; credit counts a gain at an old price and can exceed the pool
  (lendable insurance); in a cut market a bystander can grow by 2 atoms.
- v9 still needs a real `AfterCall` (stand-in `True` here), so 18 `AnsweredTradesWork` says nothing yet.
- wpin derived old Ops 2 and 7 too (B/wpin-cert/Op2OldNow.lean, Op7OldNow.lean, from each page's `Promises`), and Op 7
  with open positions is covered (`unsigned`, `marks`, `books`).
- Outflow list: every non-paying row keeps the vault (OldFromNewOutflow.lean).

## Reduce row on v10 (core-386-wmain b32e610b; wins over the v9 lines above)
- At the mark: follows (`bilateral_close`), after both are up to date in every other market; plus `Sane`, `VaultCovers`.
- Closing at a price inside the band: adds nothing and needs no initial margin (`close_adds_nothing`,
  `close_needs_no_initial`); who pays still needs young prices and full maintenance locks.
- Outside the band the payer needs initial margins too (old call: any price up to `MAX_PRICE`; stricter than main).
  Row status: told to the user, no objection so far. The band stays (without it two own accounts can move money out and
  leave the loss to the buffer).
- Matcher executable: now said (`Offer.Allowed`), follows.

## Trade sentences now proved from `Done` (wins over "written" in the trade rows below)
`Done` = what an accepted Op 11 or 23 did (Proofs/TradeDone). That an accepted call gives `Done` is not proved yet, and
core-landing does not route Ops 11 and 23 yet. Proved on core-386-wmain (2d50bf90) and wwords-trade-11 (a258d839):

| Sentence | Theorem |
|---|---|
| 1 | `onlyWhatFits` |
| 2, 7 | `contracts_moved`, `position_after` |
| 3 | `exactCost` |
| 4 | `moreNeedsAll` (margin from the new records: defect 1 below is gone) |
| 5 | `settled_after` |
| 6 | `gains_both_or_none` |
| 8 | `premiumMoves` |
| 9 | `moneyIsThere`; over histories `booked` |
| 10 | `othersKeepTheirs` |
| 11 | `nothingElseChanges` (defect 2 below is gone: units and open counts are pinned) |
| Sane, lending | `keepsSane`, `limits_after` |

So: row `requireTradeIm_header...` and row `handleTrade_bothIm...` FOLLOW (4). Row `compiled_firewall_exhausts_equity_first`:
the trade part is stated and proved (9, 11). Row `adl_scale_monotone_and_bounded`: the bystander part is proved (10).
The insurance cap in a trade (solvency rows on `maxFrontBps`) is proved (11). The vault does not move in a trade
(`booked`). Still only written: 12-18 (who may ask, matcher, that trades work), which are about the call, not `Done`.

---- trade ----
# Old trade/liquidation/ADL promises vs the new sentences (by reading only, no build)

Old: W/main/Percolator/Verify (main 85566425). New: branches landing 0aa54050, wmain b84f0158, cranks 4c9c196b,
headline 3d2a941d; trade text = B/trade_promises_v8.lean; takeover text = scratch wdead/takeover_text.lean (exists
only in scratch). Audit/TradeAndLiq.lean, LiquidateDsl.lean and Vocabulary.lean on all four branches are identical to main
(old text), so they are not counted as new sentences.

Proved column: "proved" = a theorem of that name stands on the branch, no sorry by grep, NOT built here, and it speaks
of the operation's own entry or the small table, not of Core.dispatch. "written" = statement only.
Both the trade text and the takeover text are written only. The trade text still uses the stand-in
`PortfolioProgram.Program.entry` and the stub `AfterCall := True` (so sentence 18 is empty today).

Tags: NEW = not found accepted or open in protected-files.md section 0. S0 = already accepted or open there.
MECH = only a mechanism or memory fact of deleted code.
Later scratch trade texts (wdead/trade_promises_v9..v11 and trade_promises.lean) have older or different content; all
of those checked still use `sumOpenExpIm` (v10 168, v11 160, trade_promises.lean 160), so defect 1 is in them too.

## Defects in the new texts found on the way
1. **Trade sentence 4 `MoreNeedsAll` reads the wrong layout.** It uses `sumOpenExpIm` (Audit/Vocabulary.lean:153),
   which reads `legAt` = old `portfolioLayout` (header 144, leg 104) and old `Market.readBytes`. The new records are
   header 136, leg 96. The initial-margin inequality is therefore about unrelated bytes and can be 0 for a real
   portfolio. It should sum `Positions.im` over `positions d.after p` (as `Affords` does). Same term in `PromisesNV`
   (line 495). v7 has it too.
2. **Trade does not pin `activeLegs`, `rawBasisLong/Short`** (`NothingElseChanges` leaves them free; `OpenInterest`
   pins only oi; `Sane` gives only lower bounds). A program that closes the only two traders of a side and leaves
   activeLegs and rawBasis as they were satisfies the text; `Resolve.ResolveCall.Allowed` then needs both to be 0, so
   the market can never be resolved. The takeover text (sentence 9) leaves activeLegs free too.
## AbstractTradeAndLiqSpecs.lean

| Old theorem(s) | Promise | New sentence | Verdict | Lost or missing | Proved? |
|---|---|---|---|---|---|
| matcherHeader_valid, matcherLeg_valid, settleOffersLoopDsl_spec | A matcher quote is used only with right magic/status/number, price and size in bounds and within the taker's limit, checked before the trade | v8 `GoodAnswer`, 15 `OnlyGoodAnswers`, `Offer.Allowed` (limit not 0), 1, 2 | FOLLOWS | - | written |
| tradeWithMatcherEntry_auth_spec, dispatch_tradeWithMatcher_auth_spec | Op 23 success: taker signed and owns the taker portfolio, maker chose this context, matcher is executable, not Core, owns the context, 1..8 markets, CPI made | v8 13 `TakerSignedMakerChose`, 14 `AskedOnce` | PARTLY | NEW, small: "matcher program is executable" is in neither `Offer.Allowed` nor `AskedOnce` (a real runtime enforces it, which is outside the model and was not read here) | written |
| handleTrade_spec | Both owners signed, two different portfolios | v8 12 `BothSigned` (`Pair.Allowed`) | FOLLOWS | Stricter: one key can no longer own both sides (product change) | written |
| checkAllLegsFreshLoop_snapshot, freshLoop_frame | The freshness walk leaves every open leg refreshed this slot (and locked full, not bankrupt, when asked) | v8 4, 5; takeover 2, 3; `Positions.UpToDate`, `Priced` | FOLLOWS | MECH: the stamp is gone; "up to date with the market's values, young price where asked" replaces it | written |
| requirePortfolioIm_header | Strict IM check: totalIm <= capital + locked | takeover 10 `TakerCanCarryIt` | FOLLOWS | (withdraw's use of it is another file's sentence) | written |
| requireTradeIm_header, tradeCore_openImChecks, tradeCore_handOffImCheck | A trade that opens or takes over passes an IM check on each portfolio that gains a position | v8 4 `MoreNeedsAll` | NOTHING (as written) | NEW: defect 1, the IM inequality reads the old layout. What survives: maintenance locked, prices young | written |
| creditedLegPnl_le, fundedLegPnl_le, sumFundedPnlLoop_le | The credit given for a gain never exceeds the gain | v8 `share`, `credit`, 19 `CreditIsThere` | FOLLOWS | - | written |
| fundedLegPnl_le_pool | Credit never exceeds the market's paid-in pool: unfunded gains earn nothing | v8 `share`/`funds` | PARTLY | S0: `funds` = pool + insurance that may still be lent, so credit can exceed the pool | written |
| creditedLegPnl_stale | A wind-down, resolved or stale-price market credits nothing | v8 `share` (active only), `Priced`; takeover `gains` (active and young) | PARTLY | NEW (deliberate, stated in the v8 comment): a gain at an old price counts for opening; bites for closed (flat) positions, which `Priced` skips | written |
| handleLiquidate_spec | Liquidation: selected leg settled, guard passed, fee = min(max fee, free + leg lock), paid by token transfer from the vault to the liquidator | takeover 4, 7 `TheFee`; `PortfolioText` 7, 12 | PARTLY | NEW (deliberate product change): no token transfer; takeover fee goes to the taker's free money, capped by the taken share of the lock; mode 0 pays no fee. Guard: see PromiseCoreLiqAndAdl rows | takeover written; mode 0 proved |
| handleClaimResolved_spec | Claim: resolved market, flat leg, payout <= pool, capital + payout, gain zeroed | `Resolve.ClaimCall.OnlyIf`, `Effect`, `PaidOnce` | FOLLOWS | - | proved (all four branches, Proofs/Claim.lean) |
| handleRefreshLeg_spec | Refresh settles the selected leg at the current slot (or probes it bankrupt) | `PortfolioText` `UpToDateAfterwards`, 3, 8 | FOLLOWS | MECH: whole portfolio instead of one leg; the flag-2 probe is gone (`OnlyTheseCalls`) | proved |
| bankruptProbe_readback | The probe writes only the bankrupt mark and stamp | none | NOTHING | MECH: the probe no longer exists; nothing to promise | - |
| handleClearDeadLeg_spec | Clear runs only on active or winding-down markets, settles margins, frees the place | `ClearPosition.ClosesOnePosition`, `RefusedChangesNothing` | FOLLOWS | - | proved (Proofs/ClearPosition*) |

Helpers (23): ifRun, nextIndex, findMktInArrLoop_pure, findMktInTrailLoop_readback, verifyLegMktFresh_spec,
resolveLegMkt_keeps_state, satAdd64_le, tradeTrailingCursor, requirePortfolioIm_keeps,
sweepResolvedDust_preserves_pfl, realizeWinnerPnl_stack, conditionalRead, sumPortfolioMmLoop_pure, Pair.symm,
Pair.hdr, im_after_check, im_after_free, tradeImOk_of_agree, ImOk.trade, tradeIm_after_check,
tradeIm_after_tradeCheck, tradeIm_after_free, tradeStage_qty.

## PromiseCoreTradeFwd.lean

| Old theorem(s) | Promise | New sentence | Verdict | Lost or missing | Proved? |
|---|---|---|---|---|---|
| core_dispatch_bilateral_reduce_close_exists, tradeCore_close_fwd, handleTrade_wire | Two signers can always do a bilateral reduce (partial or full), at the mark or off it, six accounts; other positions do not matter at the mark; exact post-state | v8 16 `ReducingAtTheMarkWorks`, 17 `TradingWorks`, 1-3, 6, 7, 9, 11 | PARTLY | NEW: (a) 16 needs `Ready` (every OTHER position settled and locked) and all other markets passed; with a broke position elsewhere, liquidate first. (b) Off the mark only 17: a payer now needs young prices in all active markets and locks full, so an off-mark reduce at an old price is refused (`MoreNeedsAll`). (c) activeLegs and rawBasis not pinned (defect 2); locks are pinned by `Settled` (5) while free money is left. Also 17 asks sum < 2^64, <= 8 markets | written (calculation lemmas in Proofs/TradeReduces.lean) |

Helpers (6): allocAt, so64, so8, soSp, unpack_ok, redLeg_facts. Witnesses (2): wFit, partial_witness.

## PromiseCoreBackwardSafety.lean

| Old theorem(s) | Promise | New sentence | Verdict | Lost or missing | Proved? |
|---|---|---|---|---|---|
| handleTrade_bothIm, tradeNettedCore_flip_bothIm, nettedOpen_bothIm, nettedHandOff_im | Turning a position around: the opened rest needs IM on both; a hand-off needs IM on its receiver | v8 4 `MoreNeedsAll` (`adds`), 5 | NOTHING (as written) | NEW: defect 1. With `Positions.im` it would follow | written |
| handleLiquidate_partial_second_errors_of_post, settle_noop | A settled, covered remainder cannot be liquidated again | takeover 2, 4; `PortfolioText` 10, 12 | FOLLOWS | Mode 0 may now close other broke positions in the same portfolio, but keeps this one | takeover written; mode 0 proved |
| handleClaimResolved_exact_payout | Claim credits exactly posPnl*num/den and cannot be claimed twice | `ClaimCall.Effect`, `PaidOnce` | FOLLOWS | - | proved |

## PromiseCoreLiqAndAdl.lean

| Old theorem(s) | Promise | New sentence | Verdict | Lost or missing | Proved? |
|---|---|---|---|---|---|
| compiled_liquidate_passes_guard | Every liquidation had a shortfall, or an under-margin portfolio, or (mode 1) a leg below HALF its margin; all legs refreshed | takeover 2-4; `PortfolioText` 12 | PARTLY | S0 (open): the leg arm is three fifths instead of half. MECH: refreshed-this-slot becomes up to date | takeover written (CrossMargin lemmas proved); mode 0 proved |
| healthy_position_immune_to_liquidation | No shortfall, portfolio covers maintenance, leg not below half: refused | takeover 4 `WhoCanBeTaken` + 2; `PortfolioText` 11, 12 (headline 1a is narrower: no matcher, no waiting gain) | PARTLY | S0 (open): a covered portfolio's position with own money in [1/2, 3/5) of margin can now be taken. Mode 0 part follows | same |
| liquidation_waterfall_conserves_value | Model arithmetic: equity, insurance, buffer, haircut; nothing lost, haircut last | `PortfolioText` 8, 9, 12, 14; headline 4 | PARTLY | MECH: model only. The insurance tier does not absorb losses (old compiled note already said so); ADL haircut is replaced by buffer then wind-down | proved (MarketMoney) |
| compiled_firewall_exhausts_equity_first | Loss takes pnl, free money, lock first; bucket sum, vault, market pnl solvency kept | `PortfolioText` 8, 9, 12, 13 | FOLLOWS | Refresh/close: `MarketMoney` pins pool, lent and insurance. Trade: the same values follow from conservation (2, 3, 6, 9, 11), by my arithmetic, not stated | proved |
| compiled_buffer_absorbs_shortfall | Buffer pays min(shortfall, buffer), only for bankruptcy | `PortfolioText` 8 `MarketMoney`, 11 | FOLLOWS | - | proved |
| adl_scale_monotone_and_bounded | A cut only shrinks a bystander's size and required margin; at most 1000 units per contract | v8 10 `OthersKeepTheirs`; `Limits`/`ShareKept`; `PortfolioText` 14 | PARTLY | NEW (written in the texts): a bystander can GROW by up to 2 atoms through a trade, and margin on a cut side can rise (cushion) | written; `OthersInTheMarket` part proved |
| dust_leg_keeps_exposure_and_deletion_inflates | A dust leg is still one unit of exposure; dropping it inflates others, so not silently deleted while active | `ClearPosition` 1, 3 | NOTHING | NEW (deliberate reversal). Contracts round DOWN, a 0-contract position is deleted in an ACTIVE market with oi kept, so the others' units are worth a bit more | proved (ClearPosition) |
| reduce_only_never_increases_risk | Reducing never raises size or margin | v8 1, 2; `Positions.Settled` | PARTLY | MECH/rounding: exact in uncut markets; on a cut side size is +-1 atom and margin has the cushion | written |
| compiled_close_strictly_reduces_position | A close removes a positive raw amount within leg and side and does not lower others' scale | v8 2, 7, 10 | PARTLY | NEW: side's raw units not pinned (defect 2) | written |

Helpers (3): liqGuard_iff_not_healthy, marginReqN_mono, eff_le_raw. Witness (1): dust_leg_witness.

## TypedAdlSafety.lean

| Old theorem(s) | Promise | New sentence | Verdict | Lost or missing | Proved? |
|---|---|---|---|---|---|
| effQtyCeil_covers_true_notional, effQtyCeil_core_covers_true_notional | Margin size on a cut side is at least the true share (rounded up) | `marginNeeded`/`contractsUp` + `Settled` | FOLLOWS | - | proved for refresh; written for trade |
| gain_le_loss_le_gain_add_one, applySidePay_usd_roundtrip_bleed_bound | Winners' index step <= losers', differ by at most 1 | `Cranks.Price.Effect` (`up` floor, `down` ceil); cranks branch | FOLLOWS | - | proved (cranks, Proofs/Price.lean) |
| five_step_cumulative_move_bound | Five limited moves total at most k5 | `Headline.MarginCoversMoves`; `Price.Allowed` (funding within the step) | FOLLOWS | - | proved (headline, Proofs/Margin.lean) |
| reduced_adl_five_move_keeper_firewall_unconditional, _zero_hHead | On a CUT side too, the locked margin covers five updates' loss (and fee) | `Headline.MarginCoversMoves`, `CreateMarket.MarginCoversFiveMoves`, `marginNeeded` cushion | PARTLY | Known open (protected-files: cut side to be derived): 4d is per unit on uncut quantity; no sentence ties the rounded-up index step times raw units to the cut side's cushion, and nobody derived it (DeriveCensorship covers windows only). `CutTooFar` winds a market down (`OthersInTheMarket`, proved) but gives no margin bound | 4d proved (headline); CreateMarket written; cut side none |

Helpers (8): le_ceilDivN_mul, ceilDivN_le_of_le_mul, effQtyCeil_toNat, raw_le_thousand_oi_of_adl_min,
rawB_le_thousand_eff, winnerGainK_toNat, effQtyCeil_core_refines, winnerGainK_core_refines.

## Counts
91 public theorems = 48 promise theorems in 31 rows + 40 helpers + 3 witnesses.
FOLLOWS 15 rows (23 theorems), PARTLY 12 rows (16), NOTHING 4 rows (9).

---- solvency ----
# Old solvency / trace / frame promises against the new sentences

Read only, no build, no Lean derivation. So FOLLOWS means "by reading"; derive before deleting.
Old: W/main (PromiseCoreCompiledBridge, PromiseCoreMktInsLaw, PromiseCoreWaveHandlersLiq, PromiseCoreWaveHandlersTrade,
TypedChainComposition, TypedCertifiedCore). New: the checkout W/headline = core-headline-next 3d2a941d (final record layout: Sane, Limits, Money, per-op pages,
Headline; its Headline differs from origin/core-headline only in names), origin/core-headline 3f94b1f9 (Never, and the
theorems found there), and where named: origin/wrip-cranks 886677ee (Price), origin/core-op7 8c4f2464 (withdraw), origin/w185-initdex 286a8b47 (InitDex),
notes trade_promises_v8.lean. "proved" = a theorem of that name stands on the branch, and no `sorry` in Percolator/Core there; not built. Several
branch tips are "wip:" commits. Per-op sentences are proved
for the new operation alone; the link from Core.dispatch is part of the switch.
Tags: NEW = not found in protected-files.md / custody-exit-promises.md; KNOWN = already listed there.

State of the headline sentences: StaysSane, Never 1, 2b, 3, 4, and all of Headline 1a/2/4a/4b/4e: WRITTEN only.
RulesNeverChange, NumbersAreNew: proved IF `OpsStep` (no proof of OpsStep found). MarginCoversMoves: proved.

| # | Old theorem(s) | Plain line | New sentence(s) | Verdict | Lost or missing | New: proved? |
|---|---|---|---|---|---|---|
| 1 | typedChainTrace_preserves_globalInv, programAgaveTrace_..., core_compiled_trace_..., vault_owned_by_pda_no_delegate, compiled_trace_vault_no_delegate | In every history the vault is the DEX's own token account: mint, self-owned, no allowance, no close authority | Headline.StaysSane (VaultUsable) | FOLLOWS | Premise ExternalCannotSign (old TypedWorld assumed the same) | written; other-program half proved (VaultStays) |
| 2 | typedChainTrace_vault_never_insolvent (first two parts), inv_ledger, compiled_trace_abstract_solvency, absSolvent_of_inv, LedgerTrace.safety | What the DEX owes is in the vault | Headline.StaysSane (Backed) | FOLLOWS | The five DEX bucket totals are gone from the record; Backed sums markets and portfolios directly | written |
| 3 | core_compiled_trace_pfl_margin_exact, PflMmExact/PflMarginExact part of globalInv | Portfolio margin sums are exact; flat or empty places hold no margin | StaysSane -> Positions.Sane (SumsExact) | FOLLOWS | - | written; trade and takeover not proved to keep Sane |
| 4 | MktGlobalInv part of globalInv | Every market: ADL indices <= 1; pool and lent insurance never both nonzero; limit 0 means nothing lent; resolved ratio <= 100% | Positions.Limits (in Sane) | PARTLY, NEW | ADL bounds are moot (fields gone from the final record). Limits has none of realizedPool=0 or insFronted=0, maxFrontBps=0 -> insFronted=0, resolvedNum <= resolvedDen. A program that resolves with num > den, or lends with limit 0, keeps Sane and Backed. (Resolve.Effect and ClaimCall.KeepsCovered cover the ratio per call) | written |
| 5 | AuthFrozen (DEX part) in every trace theorem | A DEX's mint and vault never change | Never.ADexStays | FOLLOWS | one step; history by induction | written |
| 6 | AuthFrozen (market part), reaped_trace_safety | A live market's id, rules and four keys never change until it is closed | Never.RulesNeverChange, Never.NumbersAreNew | PARTLY, NEW | RulesNeverChange assumes marketId is equal. A step that changes the marketId of a LIVE market without positions (it may hold insurance and buffer money) together with its keys and fees satisfies both and Sane (NumbersAreNew speaks only of a market that was not there). Nor does either say that a market stays a market until closed (retired marker: replaced by new numbers, by design) | proved if OpsStep |
| 7 | typedChainTrace_no_unauthorized_outflow, core_compiled_..._outflow, genesis_initDex item 5 | The vault falls only in operations 7,9,12,21,25 | Never.VaultFallsOnlyForSigners; per-op OnlyChanges | PARTLY, NEW (small) | Never 1 bounds the fall by what a signer's records give up, in any operation: an owner-signed trade or refresh that sends its fee out as tokens passes it and breaks the old sentence. The per-op OnlyChanges lists exclude the vault (takeover has none). Gain: names the signer and the bound | written |
| 8 | typedChainTrace_bounty_not_claimable, ledger_telescopes, "surplus" part of vault_never_insolvent | Over a history tokens that no record claims never leave the vault nor become claims: paid out <= paid in | Backed + VaultFallsOnlyForSigners; per op MoneyBooked | PARTLY, NEW | No history sentence says tokens minus recorded money never shrinks. A call may write donated surplus into somebody's record and keep Backed. Per-op TheMoneyIsThere/MoneyIsThere forbid it, but there is no takeover text | written; per-op proved for pay in/out, pots, reward, resolve, claim, refresh, close |
| 9 | DEX account survives: w.Inv c' in reaped_trace_safety, LedgerTrace.safety | The DEX account is never deleted | StaysSane (premise IsDex), ADexStays | PARTLY, NEW | Sane demands lamports for markets and portfolios, not for the DEX. A program that drains the DEX account's lamports lets Solana remove it at transaction end; every headline sentence is then vacuous and the vault is stranded. (Per-op OnlyChanges/OnlyDataChanges forbid it where written) | written |
| 10 | core_handler_kept/core_wave_handlers/nonVault_handlerBoth, core_dispatch_market_fields_kept, HandlerPost/StepFacts | All 21 operations keep the invariant and field frames | rows 1-9, 16-19 | (rows 1-9) | grouped, no own count | - |
| 11 | core_dispatch_oracle_field_frame_21 | Only an oracle update changes a market's price, oracle slot and K indices | Price.Effect; each other op's full-record Effect | PARTLY, NEW | No history sentence; RulesNeverChange lists these fields as free counters. A trade-like or takeover call that moves markPrice breaks no headline/Never sentence; takeover has no text, trade's is only in notes | Price proved (wrip-cranks) |
| 12 | core_dispatch_nonbankrupt_preserves_cumBadDebtPaid_21, cumBadDebtPaid clauses of MktBufStepLaw | The bad-debt counter rises only by a real buffer charge (exactly by the drop) | none: the counter is not in the final Market record | NOTHING, NEW (field removed; confirm it is meant) | No on-chain record of bad debt paid. What the drop was charged for is bounded by 4a and, per call, by MarketMoney | - |
| 13 | core_dispatch_nonbankrupt_preserves_buffer_21, buffer clauses of MktBufStepLaw, core_dispatch_buf_drop_only_authed_or_badDebt | Without the buffer key and without bad debt the buffer never falls, resolving included | Headline.BufferPaysOnlyPriceRisk; Resolve/Claim Effect (handOn); PotPayout | PARTLY, NEW | 4a skips every call whose market ends RESOLVED (old: keyed buffer kept through the sweep) and needs distinct accounts. At headline level a resolve that moves a keyed buffer into pool/insurance is invisible (same recorded sum). handOn keeps a keyed buffer, per call only | 4a written; Resolve/Claim proved |
| 14 | core_(op_/dispatch_)mktInsStepLaw: insurance part | Without the insurance key: I+F never falls before resolving, I falls only by lending within maxFrontBps, resolving keeps I | Headline.InsuranceFallsOnlyByItsKey | PARTLY (keyless KNOWN, cap NEW) | Keyless markets left out (old covered them). The cap F <= (I+F)*maxFrontBps is gone: a program that lends 100% passes 4e (cap only in per-op refresh MarketMoney via CanPay and in trade notes) | written |
| 15 | mktInsStepLaw/BufStepLaw status clauses, BufStatusMono | A resolved market stays resolved; a buffer charge only moves ACTIVE to WINDDOWN | per-op Effects (WindDown, Resolve, ...) | PARTLY, NEW | No history sentence; status is a free counter in RulesNeverChange. A call that reopens a resolved market satisfies Never. Takeover has no text | per op where proved |
| 16 | resolved => insFronted = 0 (both laws) | Resolving writes off what was lent | Positions.Limits | FOLLOWS | - | written |
| 17 | signed-withdraw clauses of both laws | A keyed withdrawal only lowers its own pot | Pots / PotPayout.OnlyThisPotPays | FOLLOWS | - | proved |
| 18 | ins_lp_share_conservation_unconditional_core, CompiledInsStep(.combined) | Insurance LP share value never falls over any mix of pool and Core steps | none | NOTHING, KNOWN (w272) | whole promise | - |
| 19 | buf_lp_share_conservation_noBadDebt_core, core_buf_trace_preserves, CompiledCoreBufStep | Buffer LP share value never falls without bad debt | none | NOTHING, KNOWN (w272) | whole promise, incl. "buffer never drops over a Core history without bad debt" | - |
| 20 | typedChainTrace_late_depositor_ins_floor, late_floor_arith (both conditional) | A late insurance depositor does not dilute holders; redeemable floor | none | NOTHING, KNOWN (with LP value) | floor and cap bounds | - |
| 21 | typedChainTrace_noSatLoss_discharge, kSeq_drift, keeper_rate_noSatLoss (conditional) | With an honest keeper no leg loss ever saturates | Price.Allowed (K fits); Portfolio resultOf | PARTLY, NEW (minor) | New design cuts results that do not fit ("What is above is dropped"); no sentence says bounded moves never reach the cut | resultOf is text |
| 22 | dispatch_eq_route, dispatch_invalid_opcodes_err, entrypoint_invalid_..., dispatch/entrypoint_empty_ix_err | Unknown or missing opcode is refused | none | NOTHING, NEW | An unknown opcode that succeeds and does harmless writes breaks no new sentence | - |
| 23 | close_reaped | Only the signing authority closes; account deleted, all lamports to the recipient | OwnerOps ClosePfl/CloseMkt OnlyIf+Effect | FOLLOWS | Market close needs no signer now (old accepted any signer) | proved |
| 24 | initDex_summary, initDex_establishes_globalInv, genesis_initDex_trace_globalInv, genesis witness | A new DEX is sane, empty, its vault locked and empty | InitDex Works, ExactlyThisDex, ExactlyAnEmptyVault, StartsBacked, Example | FOLLOWS | Admin signer replaced by dex-account + payer (design). wSOL refused (accepted) | proved (w185-initdex) |
| 25 | initDex_rejects_token2022_accounting_extensions, collateral_mint_freeze_guard | Dangerous Token-2022 mints refused; freeze authority only by opt-in | InitDex.Money, NobodyCanFreeze in Works | FOLLOWS | Token-2022 refused altogether (accepted) | proved (w185-initdex) |
| 26 | updateOracle_summary | Only the oracle key, active market, newer slot, clamped price | Price Works (iff Allowed), Effect | FOLLOWS | - | proved (wrip-cranks) |
| 27 | trade_summary | Both owners sign; two different portfolios | trade BothSigned / Pair.Allowed | FOLLOWS | stronger (signers are the owners) | WRITTEN, notes only, not in any branch |
| 28 | depositCollateral_summary | Payer signed, amount > 0, portfolio of this DEX | PayIn.OnlyIf | FOLLOWS | - | proved |
| 29 | withdrawCollateral_summary | Owner signs; amount <= free money; initial margin still covered | WithdrawCollateral OnlyIf, YourFreeMoneyPays | FOLLOWS | - | proved (core-op7) |
| 30 | liquidate_summary | Success only after settling at this slot, all legs fresh, and only if liquidatable (short, under maintenance, or mode 1 near bankrupt) | mode 0: Portfolio 12; mode 1: Headline.NobodyTakesWhatIsCovered (1a) | PARTLY, NEW | No takeover OnlyIf text in any branch or notes. 1a says nothing for portfolios with a matcher, or with a gain waiting; 1b (three fifths) is only docstring prose, no def; freshness of prices/legs is not stated. A takeover on stale prices passes | 1a written |
| 31 | liq_mode1_auth_spec | A takeover needs the signature of the owner of the portfolio that receives the position | none | NOTHING, NEW | Never 3 keeps only the portfolio HEADER (positions are separate); Untouched is silent when the call names any market of mine; 1a only keeps existing positions of a covered portfolio. A takeover that also names one of my other markets and adds a NEW position to my portfolio without my signature passes | - |
| 32 | refreshLeg_auth_spec, claimResolved_dex_auth_spec, clearDeadLeg_auth_spec | Those calls act only on real dex/market/portfolio in the right status | Portfolio refresh OnlyIf, ClaimCall.OnlyIf, ClearPosition | FOLLOWS | read at Allowed level only for claim; refresh/clear not compared field by field | claim proved; others have proofs on core-headline |
| 33 | claimResolved_both, sweep_keeps, dust sweep specs | After the last claim the rest goes to insurance (with key) else rewards; keyed buffer stays | Resolve.handOn in Resolve/Claim Effect | FOLLOWS | per call only (see 13) | proved |
| 34 | certified_core_chain_step_preserves_globalInv, ..._full_cursor_replay_chain_step | The invariant survives the real certified ELF's run | none (headline speaks of Core.dispatch) | NOTHING (leaf stays as name, KNOWN) | ELF-level statement must be restated on the new sentences | - |
| 35 | certified_core_refines_dispatch_ok/_err, chain_txn_commit | The binary does what Core.dispatch does, errors included | none | NOTHING (KNOWN, leaf) | not a Core Audit sentence; must stay in the leaf | - |
| 36 | certified_core_unknown_opcode_rejects, empty_ix_rejects | The binary refuses unknown and empty instructions | none | NOTHING, NEW | see 22 | - |

Not promises (internal steps, no own row): absRel_total_unique, absRel_refines_image, compiled_trace_lifts_inv, coreTrace_of_*,
WaveHandlers/TypedWorld plumbing, routeOK, typed_of_exec, CustodyFrame/ext_backtrack, concrete world/witnesses
(new non-vacuity: InitDex.Example, onlyItSigns_holds), default_cpi_no_token2022_owner_escalation (model lemma), PflExact /
LegMove / DM / Keep lemmas, liq_entry/liq_body/liq_takeover and other body lemmas, law_of_*/bufLaw_*, Token2022 invariant
aliases (accepted end), entry_ok_iff, commit_step_facts.

## Older Audit pages (not counted as new sentences)
Core/Audit/{Ledger, LiquidateDsl, TradeAndLiq, BufferAndIns, WindDown, AdminAndOracle}.lean are on the branches too, and
their theorems stand for the old handlers. Today they also state several facts above (Ledger: mktLedgerInv = MktGlobalInv
word for word, the DEX account exists, outflow opcodes; LiquidateDsl: taker owner signs, healthy or stale is refused;
TradeAndLiq: both stored owners sign). legacy-inventory.md marks all six "goes" at the switch. So they do not replace the
files here: rows 4, 7, 9, 30, 31 are losses unless something is written for after the switch.

Takeover: Impl/Takeover.lean and Proofs/Takeover*.lean are the calculation on plain memory; no handler and no Audit page.

Not checked: that each per-op file's OnlyChanges/Effect really is total for all 21 opcodes; proofs were not built.

---- simple ----
# Old promises against new sentences: AbstractSimpleSpecs, and the Core theorem of AbstractCompanionSuite

Read only. Nothing built, nothing derived in Lean. "Proved" means: a theorem of that name with no `sorry` was seen
by grep in the branch's proofs. No build was run.

Branches read: core-headline 3f94b1f9; wrip-cranks (origin 4c9c196b); core-op2 (e90facbc); w185-initdex (286a8b47);
core-386-wmain; core-op7 (823fa72b). Note: the checkout W/headline is 3d2a941d = core-headline-next, not
core-headline; its Headline.lean differs by names only in the lines looked at.
Rule used: FOLLOWS only if every old conjunct has a new conjunct with no extra premise.

## Counts
13 rows: 6 FOLLOWS, 5 PARTLY, 2 NOTHING.

## Table

| # | Old theorem(s) | What it promises | New sentence(s), file, branch | Verdict | Lost or missing / differences | Proved? (entry, layout) |
|---|---|---|---|---|---|---|
| S1 | startWindDown_checked, startWindDown_effect, handleStartWindDown_spec | Only a stale ACTIVE market; only status becomes WINDDOWN; nothing else changes | Cranks.WindDown.Works, Effect (Audit/Cranks.lean, core-headline, wrip-cranks) | FOLLOWS | New is iff, needs exactly 1 account and 1 data byte | windDown_works, windDown_effect (Proofs/Cranks). Own entry windDownEntry, not dispatch. Rec.Market |
| S2 | initPortfolio_record, initPortfolio_effect, handleInitPortfolio_spec | Owner signed; unused account becomes an empty portfolio of this dex and owner, all 8 places empty; nothing else changes | Cranks.NewPfl.Works, Effect (same file) | FOLLOWS | New layout (904 bytes, not 976); every field and place is listed | init_works, init_effect. Entry initEntry, not dispatch. Rec.Portfolio |
| S3 | setPortfolioMatcher_effect, handleSetPortfolioMatcher_spec | Only the signing owner; only matcherCtx changes; places unchanged | OwnerOps.Matcher.OnlyIf, Effect (Audit/OwnerOps.lean, core-headline) | FOLLOWS | ABI change: the 2-account form that cleared the matcher is refused; pass the System program instead. Record fields cover every byte | matcher_onlyIf/works/effect. Entry dispatch. Rec.Portfolio |
| S4 | resolveMarket_effect, handleResolveMarket_spec | WINDDOWN market with no positions becomes RESOLVED at ratio min(pool,pnl)/pnl; exact distribution of leftovers when no gain is left; five dex sums conserved | Resolve.ResolveCall.OnlyIf, Effect, Covers, TheMoneyIsThere (Audit/Resolve.lean, core-headline) | PARTLY | Distribution differs (table below): with insurance key AND reward recipient AND no buffer key, the orphan buffer now goes to the INSURER, old: to the REWARD RECIPIENT. With neither insurance key nor recipient, insurance and pool move to rewardAccrued, which nobody can claim (Op 2 forbids such markets). The dex account is no longer passed | resolve_onlyIf/works/effect/covers/money (Proofs/Resolve). Entry resolveEntry, not dispatch. Rec.Market |
| S5 | updateOracle_backward, oracle_writes, oracle_effect, handleUpdateOracle_spec | Only the signing price key, ACTIVE, one per slot, 0 < price <= MAX, move and funding within budget; only 5 price fields written | Cranks.Price.Works, Effect (Audit/Cranks.lean) | FOLLOWS | New is stricter (side=0 and funding=0 if empty or no funding; exact data size). Funding cap is the same formula | price_works, price_effect (Proofs/Price.lean, wrip-cranks ONLY; core-headline has no Price proof). Entry priceEntry. Rec.Market |
| S6 | closeAccount_effect, handleCloseAccount_spec | Signer; account differs from destination; portfolio of the signer, or RESOLVED market; account gone, all its SOL to destination | OwnerOps.ClosePfl.OnlyIf, Effect; CloseMkt for markets (Audit/OwnerOps.lean, core-headline) | FOLLOWS | ABI change: Op 19 now closes only empty portfolios, rent only to the owner; markets close by Op 26 (no signer, any destination, empty only). Old code already let any signer close a resolved market | portfolio_onlyIf/works/effect. Entry dispatch. Rec.Portfolio |
| S7 | initDex_effect, handleInitDex_spec, initDex_genesis_effect | Admin signed; missing vault rent (>= 2,039,280) paid by admin; exact new dex; vault is a new empty token account without delegate or close authority; five sums = vault balance; only dex and vault change | InitDex.Works, ExactlyThisDex, ExactlyAnEmptyVault, NothingElseChanges, StartsBacked (Audit/InitDex.lean, w185-initdex) | PARTLY | (a) Signer and token conditions are only in Works, under `d.OnChain` (usual rent, pid != SPL Token, payer and vault not programs, vault did not sign), although onlyIfAllowed proves them without. (b) The money clause (old Conserved, unconditional) is StartsBacked, under the premise "no market or portfolio names this dex", which no sentence discharges over history. (c) Rent is the chain's minimum, not the literal 2,039,280. (d) Dex must now sign. Vault owner, delegate, close authority, zero balance: follow from CreatedToken (exact bytes) | Written with proofs, NOT buildable as committed: uses CreatedToken (lean-svm 42d14b9), absent at its pin 160f15a. Theorems onlyIfAllowed, ifAllowed, promises; no sorry. Own entry. 80-byte Dex of Percolator.Records |
| S8 | createMarket_effect, handleCreateMarket_spec | Unused market account; genuine dex; counter +1 without wrap; new market ACTIVE, ADL one, K zero; conservation kept; only dex and market change | CreateMarket.Works, ExactlyAsAsked, NothingElseChanges, TheMoneyIsThere (Audit/CreateMarket.lean on core-op2, NOT the backup copy: 209 bytes, `IsRecord .. 0`) | PARTLY | Only the money clause: old `Conserved after <-> Conserved before` has a written counterpart only (TheMoneyIsThere, KeepsSane have no proof). The dex words themselves are covered by NothingElseChanges. All other conjuncts follow | works, exactlyAsAsked, noPriceYet, nothingElseChanges, numbersNeverRepeat. Entry createEntry, not dispatch. NewMarket struct, not Rec.Market |
| S9 | handleInitDex_rejects_accounting_extensions, handleInitDex_rejects_permanentDelegate | A Token-2022 mint with a dangerous extension is never accepted | InitDex.Money in Works (w185-initdex): only 82-byte classic SPL mints | PARTLY | Stronger in scope (all Token-2022 refused), but only under `d.OnChain`; the old had no such premise. A second sentence "a successful call has Money" without premise would close it (proof exists) | as S7 |
| S10 | handleInitDex_accepts_kyc_extension | A Token-2022 mint with DefaultAccountState, MetadataPointer or TokenMetadata IS accepted and yields a dex | none; InitDex.Money refuses it | NOTHING | Ended by the user's decision (INVARIANTS row 25); wrapped SOL refusal also accepted | - |
| C1 | core_outflow_ops_exhaustive, part 1 (model traces) | In any history the vault balance falls only in Op 7, 9, 12, 21, 25 | Never.VaultFallsOnlyForSigners + Headline.StaysSane (Backed) (core-headline) | PARTLY | No opcode list. Under premise OnlyItSigns. Never alone is not enough: its bound also counts a signer's recorded trade loss, so Backed is needed too. (Old Audit/Ledger.lean states the list {7,9,12,21,25} on legacy code; it is not a new sentence) | NOT proved: Proofs/Never has only onlyItSigns_holds; Proofs/Headline has no StaysSane. History.lean proves other sentences under the hypothesis OpsStep |
| C2 | core_outflow_ops_exhaustive, part 2a (signers) | Ops 7, 9, 21, 25: signer is owner / insurance key / reward recipient / buffer key; vault is the dex's; 0 < amount <= available (0 = all for 21); the vault signs that transfer | Withdraw.OnlyIf, NothingElseChanges (WithdrawCollateral.lean, core-op7); PotPayout.OnlyIf, NothingElseChanges; ClaimReward the same (core-386-wmain, core-headline) | FOLLOWS | Stricter (classic SPL only, key != 0, amount <= capital). Speaks of the stand-alone entries; the link from dispatch is C3 | promises (Proofs/PotPayout, ClaimReward, WithdrawExample). Own entries. New Rec layout. OldFromNew.lean covers Audit sentences of 9, 21, 25, not this theorem and not Op 7 |
| C3 | core_outflow_ops_exhaustive, part 2b (dispatch) | A successful Core.dispatch is exactly one of the listed live ops, by its first data byte, running that handler (so retired and unknown opcodes do nothing) | none found in Core/Audit of core-headline or wrip-cranks | NOTHING | Nothing says an unassigned or retired opcode fails, or that dispatch runs the handler the sentences speak of. Only a proof-side hypothesis (OpsStep, OpStep in History.lean) | - |

## S4: leftovers when no gain is left (old resolveDustSweepPure, new handOn)
P pool, N insurance, F buffer. I insurance key, R reward recipient, B buffer key.

| I | R | B | old | new | same? |
|---|---|---|---|---|---|
| y | y | y | P to insurance; F stays | same | yes |
| y | y | n | P to insurance; F to REWARDS | P and F to INSURANCE | NO |
| y | n | y | P to insurance | same | yes |
| y | n | n | P, F to insurance | same | yes |
| n | y | y | P, N to rewards; F stays | same | yes |
| n | y | n | P, N, F to rewards | same | yes |
| n | n | y | P to insurance (N stays) | P, N to rewards | NO (nobody can take it either way) |
| n | n | n | P to insurance; F stays buffer | P, N, F to rewards | NO (nobody can take it either way) |

## Class line: memory-level conjuncts (not counted against any row)
`MemStackOr`, `StructMemWrites`, `AccMemUnchanged`, `*_bounded`, `*_safe`, the word equations of
`updateOracle_backward`: replaced by OnlyChanges / OnlyDataChanges on committed accounts, or are safety lemmas the
new proofs have for their own handlers. The acceptance in protected-files.md ("real transactions, not any memory
state") names the leaves, not these two files.

## Side notes
- S6: CreateMarket has a `rentTo` field, but OwnerOps.CloseMkt (core-headline) lets any destination take the rent.
  Not an old loss; the two new texts do not fit together.
- Core ops are proved for stand-alone entries in several rows; dispatch must be switched and linked.

## Theorem count
AbstractSimpleSpecs: 45 public = 24 in rows S1-S10 + 4 fixtures + 17 helpers.
- fixtures (non-vacuity, end with row 25 or with the mint guard): test92KycMint_layout, test92PermDelMint_rejected,
  test92KycMint_accepted, test92_initializeAccount3_syscall_exists
- helpers: clock, via, accountEq, acctFit, slotDirty, fieldWithin, dataKeyDisj, wSpan_inSpan, resolveMarket_bounded,
  clock_foot, wspan_field, updateOracle_safe, updateOracle_bounded, byteArrayReadU64_and_ff, CloseCommit.dest,
  closeTail, closeAccount_bounded_aux

AbstractCompanionSuite: 23 public = core_outflow_ops_exhaustive (C1-C3) + 22 limit / oracle / vault and their helpers
(out of scope).

---- cranks ----
# Old crank, wind-down and flat-withdraw promises against the new texts (by reading, no build)

Old files (W/main at 85566425, `Percolator/Verify`): PromiseCoreCranksFwd, PromiseCoreWindDownFwd, RefineWindDown,
PromiseCoreFlatWithdrawFwd. They are identical on origin/wrip-cranks.

New texts read: core-headline-next 3d2a941d (= W/headline; Resolve, ClearPosition, Portfolio), origin/wrip-cranks 886677ee
(Cranks, ClearPosition with `clearEntry`; W/cranks checkout 4c9c196b is older), origin/core-headline 3f94b1f9 and
core-landing-wrip 691e643e (OwnerOps), origin/core-op7 8c4f2464 (WithdrawCollateral; its last change there is only a line break).
Refs moved during the reading; the audit texts and Dispatch were diffed between the old and new tips.
`Core/Audit/WindDown.lean` and `Audit/Withdraw.lean` also exist on main: legacy texts, not counted as new.

## Caveats that apply to every row

1. **Not through the program yet.** New sentences speak of one handler entry (`claimEntry`, ...). On every branch read, the
   `Core.dispatch` arms for ops 7, 10, 13, 14, 16, 17 still call the OLD handlers. Op 19 is the exception: core-headline
   dispatches it to the new handler. Checked at 886677ee, 8c4f2464, 3f94b1f9, 3d2a941d, 0aa54050. The old theorems speak of `Core.dispatch`.
2. **Runtime acceptance is not restated.** Old conclusions include `ExitStep` / `P.Step` (the runtime accepts the result,
   under any `AgavePolicy`). The new vocabulary (`ok`, `after`, `OnlyChanges`, `OnlyDataChanges`) has no such clause.
3. **Call shapes changed** (ABI, class "a"): exact data length, exact account count, `[17, place]`, no dex account for
   ops 13/16/17. Not counted as a loss below.
4. **Old-from-new derivation in Lean: none found** for any theorem of these four files. `wrip-texts/Cranks.lean` holds only
   text (no theorem); `OldFromNew.lean` covers the six payments only; `wfull-derive`, `wreward-derive` cover other files.
5. "Proved" = a theorem of the sentence's name stands in that branch's proof folder and the proof files concerned have no
   `sorry`/`native_decide`/`axiom` (grep over all of `Core/Proofs` and `Core/Audit` at 3d2a941d, 886677ee, 8c4f2464,
   3f94b1f9). Not built by me.

Extra premises are sorted: (b) implied by the old premises (fine); (c) global invariant (`Sane`, `VaultCovers`, ...) not
derivable from the old local premises, so it rests on `Headline.StaysSane` over histories (written; I found no proof of
that name); (d) a new fact about the state (real loss).

## Table

| Old theorem(s) | Plain line | New sentence(s), file, branch | Verdict | What is lost or missing | Proved / derived |
|---|---|---|---|---|---|
| `op10_refreshLeg_constructive` (CranksFwd) | Anybody refreshes a settled leg of an active or wind-down market with only dex, that market, portfolio | `PortfolioText.OneOfThemWorks`, `UpToDateAfterwards`, `LocksAreSeparate`, `PositionsStay`, `MarketMoney`, `HeaderStays`; `Audit/Portfolio.lean` (headline-next, landing, op7, wrip-cranks) | **PARTLY** | (d) refused if ANY other position of the portfolio is broke (`BrokeIsRefused`): one leg can no longer be refreshed alone. (d) all markets of all positions must be passed, writable, ascending. (c) `Sane`, `VaultCovers`, `tokens < most`, market numbers not 0, dex holds SOL. The `lastRefreshSlot` stamp is gone (no such field). Exact `syncHdr`/`syncLeg` values are replaced by `Settled` and lock rules; equality of the two not checkable by reading | `oneOfThemWorks`, `upToDateAfterwards`, `locksAreSeparate`, `positionsStay`, `marketMoney`, `headerStays`, `brokeIsRefused` all proved (handler in its own small table); not derived |
| `op13_clearDeadLeg_constructive` (CranksFwd) | Anybody clears a settled open leg whose side has no open interest | `ClearPosition.ItWorks`, `ClosesOnePosition` (`MyMoneyIsFree`, `OthersKeepTheirs`); `Audit/ClearPosition.lean` (wrip-cranks `clearEntry`; older `handle` on headline-next) | **PARTLY** | (c) `ItWorks` needs `Sane` and `VaultCovers`; old needed only local `SyncFits`, `raw`, `activeLegs >= 1`. The effect sentences are stated only for sane states (`Clear.sane`). `ItWorks` is stated for signers `[]` only (old: any signer list). Condition `contracts = 0` covers `oiOf = 0` (and more); `posPnl = 0` no longer needed. (`contracts` returns `rawBasis` if a side has no units, so `oiOf = 0` gives `contracts = 0` only with units > 0: given by the old `0 < rawBasis <= rawOf`, and by `Sane`) | `itWorks`, `closesOnePosition` proved; not derived |
| `op17_claimResolved_constructive` (CranksFwd) | Anybody pays a flat winner of a resolved market its share | `Resolve.ClaimCall.Works`, `Effect`, `TheMoneyIsThere`; `Audit/Resolve.lean` (headline-next, landing, op7, wrip-cranks) | **PARTLY** | (c) `Allowed` needs `leg.lockedMm = 0`; old had no such premise. It follows from `Sane` (`SumsExact`: a flat or free place holds no lock) but not from the old premises; a flat winner with a lock in a non-sane state is refused. DEX residual premise and DEX totals dropped (replaced by `MoneyBooked`). Payout, pool, pending gains, capital, freed place: all kept. The old `claimDex` words (`totalResidual`, `totalCapital`) do not follow: those totals are no longer written | `claim_works`, `claim_effect`, `claim_money` proved; not derived |
| `op19_closeAccount_constructive` (WindDownFwd) | Owner closes an empty portfolio and sends the rent to a chosen account | `OwnerOps.ClosePfl.Works`, `Effect`, `TheMoneyIsThere`; `Audit/OwnerOps.lean` (core-headline, core-landing-wrip ONLY) | **PARTLY** | The separate recipient `dest` is gone: rent goes to the owner, who must now be writable. Also: OwnerOps uses the old layout (`PflOff.size`) and is absent from core-landing, headline-next, wrip-cranks and wmain, so it has to be carried to the new records layout | `portfolio_works`, `_effect`, `_money` proved on those two branches; not derived |
| `op16_resolveMarket_constructive` (WindDownFwd) | Anybody resolves a drained wind-down market | `Resolve.ResolveCall.Works`, `Effect`; `Audit/Resolve.lean` (same branches as claim) | FOLLOWS | Nothing. Stronger: no dex account or link, also covers `totalPosPnl = 0` | `resolve_works`, `resolve_effect` proved; not derived |
| `op14_startWindDown_constructive` (RefineWindDown) | Anybody starts the wind-down of a stale active market; only the status changes | `Cranks.WindDown.Works`, `Effect`; `Audit/Cranks.lean` (wrip-cranks, core-headline; not on landing or wmain) | FOLLOWS | Shape only: exactly `[14]` and exactly one account (old allowed trailing data) | `windDown_works`, `_effect` proved; not derived |
| `windDown_refines`, `windDown_refines_slots` (RefineWindDown) | The exact outcome of any Op 14 transaction on the chain, success or refusal | same `WindDown.Works` (iff) + `Effect` + refused changes nothing | FOLLOWS | Shape only: extra accounts, duplicate keys or longer data were allowed, are now refused | as above; not derived |
| `windDown_verified`, `windDown_verified_slots` (RefineWindDown) | Same, at machine level: dirty bytes and written words, log buffer included | same | **PARTLY** (low stakes: no account state) | No new sentence says what is logged (old postcondition fixes `t.logs`; the new handler has an `event` that no sentence mentions). Memory footprint is replaced by `OnlyDataChanges`/`OnlyChanges` | as above; not derived |
| `op7_flat_withdraw_exists`, `withdraw_runs` (FlatWithdrawFwd) | Owner with no position takes out any amount of free money up to the initial margin | `Withdraw.Works` (not only `WorksWithoutPositions`), `YourFreeMoneyPays`, `TokensArrive`, `NothingElseChanges`, `TheMoneyIsThere`; `Audit/WithdrawCollateral.lean` (core-op7, core-op2) | FOLLOWS | For the owner nothing. The old conclusions about the dex totals `totalCapital`, `vaultBalance` do not follow: they are no longer written, `TheMoneyIsThere` replaces them (by design). `WorksWithoutPositions` alone would NOT do (needs `totalIm = 0`; old allows `totalIm <= what stays`); plain `Works` does: with 8 free places `Settled`, `Priced`, `Passes` are empty. `FundedTransfer` follows from classic SPL + nonzero lamports | `works`, `tokensArrive`, `promises` proved on core-op7; not derived |

## Not in the table

- Pure helper theorems: 16. CranksFwd: `wire`, `Post.ofCtx`, `Post.release`, `Post.exit`, `cap0_fwd`, `adl0_fwd`,
  `closeLong`, `closeShort`, `lockRebal_zero`. WindDownFwd: `fieldIn`. RefineWindDown: `dispatch_route_slots`,
  `dispatch_route`. FlatWithdrawFwd: `ledger`, `freshLoop_idle`, `fwd_freshLoop`, `cpi_at`.
- Non-vacuity witnesses: 13. CranksFwd: `wLive_wire`, `wDone_wire`, `wLive_fit`, `refresh_witness`, `clear_witness`,
  `claim_witness`. WindDownFwd: `startWindDown_witness`, `witPfl_flat`, `closeAccount_witness`, `witMkt_drained`,
  `resolveMarket_witness`. FlatWithdrawFwd: `wReady`, `op7_flat_withdraw_witness`.
