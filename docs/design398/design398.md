# #398: A+, a short trader's gains are paid in part (design only)

**A+.** "When your money does not cover your losses and locks, a gain that its market cannot pay in full is paid in part, as far as you lack and the market can (pool, then insurance within its limit), older markets first. Anybody may trigger it by refreshing you. WARNING: others in that market, and its insurers, can get less. A claim in a second portfolio is not reached."

**What it achieves.** Keepers cut risk before anybody is broke. Margin 100, lock 40, 80 unpaid in a market N that cannot pay all: takeable today (below three fifths), lock full and safe with A+. In the issue's case M's buffer pays nothing instead of 70. When N can pay all, nothing changes.

**But a keeper can already do it (Headline 4g).** Once every portfolio is up to date, no active market owes a gain. So refresh or close N's losers, then Tom: paid in full, nobody harmed. At one price nothing else keeps an active N short (a closing that its buffer cannot cover winds N down). A+ adds something only here:

| What blocks the keeper | For how long |
|---|---|
| Losers, then Tom, must all land between two price updates, or Tom's new gain is not covered | while the price keeps moving his way; more losers, longer |
| A loser is broke in N and N's price is old | until the next price; winding N down stops gains until resolve |
| A loser is broke in another market with an old price | one call: anybody winds that market down, for good |
| N's buffer runs empty | N winds down; A+ would not pay either |

Lendable insurance covers part of the first row. A loser broke elsewhere is closed (N's buffer pays); an old price alone never blocks a refresh.

**What it takes.** No new operation or field. It is more than one rule in the refresh: the amount depends on the whole portfolio, the walk needs one more word (lean-svm), and takeover's "up to date" test changes. Trade stays as it is. **A** (only when closing, up to what is missing) helps nobody early, and a position it saves has an empty lock: no fee, so nobody takes it over.

**Price** (N has 100, owes Tom 100 and Carol 1,000; Tom misses 70, margin 25)

| Form | Tom gets now | Carol, if N resolves |
|---|---:|---:|
| Today | 0 | 90.9 |
| A | 70 | 29.1 |
| A+ | 95 | 4.9 (margin 30: 0) |
| Equal share, rest of claim stays | 9.1, again 7.6, up to 70: rejected | |
| Equal share, claim used up | 9.1 | 90.9 |

**Dangers**
- **Short on purpose:** with two portfolios on opposite sides of a market of their own, any winner in N can turn the claim into cash ahead of the others. One call is bounded by the margin, repeated calls only by the claim and N's money.
- **Insurance** is lent while N cannot pay all (never today), up to the market's limit; the trick above reaches that limit. Losers repay it before winners get anything.
- **A second refresh** draws nothing: the lock is full, or the claim or N is empty.
- **Two short traders:** the first refreshed gets it.

**Risk taken off in pieces**

| Step (who) | Pieces today? | Stops a piece | A+ or a small change | Worse for |
|---|---|---|---|---|
| Losers book (anybody) | per portfolio | one broke position refuses all | A+: fewer are broke | nobody |
| Gain paid (anybody) | no | market must cover all | A+, for the short | others in N |
| Lock filled (anybody) | from free money | gain unpaid | A+ | others in N |
| Takeover (needs margin) | yes | smallest piece; gains hold it off to three fifths; empty lock, no fee; not once broke | none proposed | nobody else |
| Closing (anybody) | no: all broke, each whole | one old price blocks until wind-down | close what can be closed (not designed) | buffer, other side |
| Clear dead (anybody) | yes | must be settled | none needed | nobody |
| Add capital (with tokens) | yes | nothing | none needed | nobody |
| Wind-down, resolve, claim (anybody) | yes, each | resolve waits for all positions | none needed | that market's traders |

**Why not the moved claim (B):** it needs new portfolio fields and pays M only if and when N pays, so it cuts no risk early. A second portfolio avoids it, as it avoids A and A+.

**Promises.** Portfolio 3, 4, 5, 8-16, `UpToDate`, takeover, Headline point 1 and the warnings, Exit's payout bound; new proofs for 4b, 4g, `EveryGainBecomesCash`. **Cost:** a guess of 100 Core lines, no layout change, many proofs; no basis for a duration; CU not measured. **Lean:** `design398.lean` compiles; takeover's page must ask `NothingToDraw`.

**My view:** do not build A+. A keeper gets the same result harmlessly except in the cases above, and its price falls on winners who did nothing, and can be forced. The safe form (equal share, used up, only at closing) recovers 9 of 70.

**Yours to decide**
1. May other winners and insurers of N get less so a short trader is filled, even one short on purpose?
2. If yes: insurance too, or the pool only?
3. If no: cash the claim at the share and use it up, or leave things as they are?
4. Should closing also take the share of a resolved market (I say yes)?
