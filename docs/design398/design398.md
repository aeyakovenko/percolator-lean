# #398: pay what the market's pool holds beyond what it owes others (design only)

## Recommendation: S, with the partial payment from the pool only

> A gain is paid in full if its market can pay everything it owes, as today. Otherwise you are paid what the pool holds beyond what the market owes everybody else, and the rest stays booked for you.
> WARNING: if the market then fails to collect, who was refreshed first and is owed much keeps more than others.

It cuts risk in pieces where today nothing moves, needs no new field, no walk word, and leaves trades as they are. Its harm needs a market that fails: with all losers booked or closed, an active market owes nothing it cannot pay (Headline 4g), so otherwise S only changes who is paid sooner.

**Moving price** (10 updates, Tom gains 100 at each from 10 losers, 3 refreshed per update; no insurance): during them today pays Tom **0**, S **880** of 1,000 (today pays once the price rests and all losers are booked). If the market may lend at least the lag (120), today already pays all.

**The issue's case** (others are owed 1,000): S pays 0, as today. S does **not** close #398.

**A second refresh pays 0** (checked over small numbers), so `UpToDate` and 4g keep their meaning.

## Who is worse off

The shortfall (booked claims less pool) does not change by a payment: each booked winner can be paid their gain less the shortfall.

| Pool 160, Carol and Tom booked 100 each, losers pay no more | Carol | Tom |
|---|---:|---:|
| Today | 80 | 80 |
| S, both refreshed, either order | 80 | 80 |
| S, only Tom refreshed | 71.4 | 88.6 |
| **Pool 961, Tom 1,000, Carol 1** | | |
| Today | 0.96 | 960 |
| S, Tom refreshed | 0.02 | 960.98 |

- Among booked winners, all the others together lose less than the shortfall. But a winner smaller than the shortfall can lose almost all of their claim.
- Repeating gains nothing; splitting over two portfolios hurts the splitter. No trick is needed: timing is enough.
- **Winners not booked yet are not seen.** S can hand the first one the whole pool, also when the gain is larger than the pool. Today's "first refreshed, first paid" does that only when the gain fits in the pool.

**Insurance.** Pool only for the part: insurance is lent exactly as today, and 4b stands. Lending for the part too is one expression shorter and pays more, but lends while the market is short, and losers repay that before any winner is paid.

## What changes
- **Refresh and closing:** Portfolio 5; "paid" under 3, 4, 8, 11, 15; `UpToDate` (one more condition: nothing to pay).
- **Takeover:** `noPayableGain` uses the new amount. **Trade:** unchanged, `BothGainsOrNone` stands (it pays both or neither; a refresh before it pays a part). Sharing the new rule with it would let two own accounts net their shortfalls, so do not.
- **Headline:** point 1 ("or NOTHING") and the 4 warning. 4b, 4g, `EveryGainBecomesCash`: same text, proofs redone.
- **Core lines:** under 20 (a second payment function for the refresh, the takeover check). No layout change. CU: a subtraction or two per position, not measured. No basis for a duration.

## Not taken
- **A+** (pay as far as the trader is short): anybody can make themselves short to draw N; needs a walk word. **A** (only when closing): no early help. **Moved claim:** new fields, pays only when N pays. None of them, nor S, reaches a claim kept in a second portfolio. Drafts: `design398.lean`, `design398-moved-claim.*`.
- **Risk in pieces:** losers book per portfolio; takeover and clearing already work in pieces; closing takes all broke positions at once; a gain is all or nothing today, which S changes.

Lean for S: `surplus.lean` (compiles, with these numbers).

## Yours to decide
1. S, or leave as is?
2. With S: may a large early winner take from a small or not yet booked one when the market fails?
3. With S: partial payment from the pool only (proposed), or insurance too?
