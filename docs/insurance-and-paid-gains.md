# How much insurance makes gains pay at once

From a MODEL, not a promise. A market pays a gain only if it can pay all gains it owes, from its pool plus what its
insurance may lend. Assumed: price moves of about 1% between two refreshes of a portfolio, 200 traders, 3 markets,
money at 1.05 times the initial margin, no fees or funding. Lowest to highest of ten random seeds. "Order" is who the
keeper refreshes first. "Counts" is the share of a trader's worth that counts for opening; counting every gain at once
would give 1.

| lendable insurance / open interest | paid at once, random | counts, random | paid, winners first | counts, winners first |
|---|---|---|---|---|
| 0%    | 0.48-0.62 | 0.97-0.99 | 0.24-0.42 | 0.88-0.94 |
| 0.15% | 0.82-0.88 | 0.99-1.00 | 0.49-0.58 | 0.95-0.97 |
| 0.3%  | 0.90-0.95 | 1.00      | 0.62-0.69 | 0.97-0.98 |
| 0.5%  | 0.94-0.99 | 1.00      | 0.74-0.79 | 0.98-0.99 |
| 1%    | 0.99-1.00 | 1.00      | 0.90-0.93 | 0.99      |
| 1.5%  | 1.00      | 1.00      | 0.97-0.98 | 1.00      |
| 3%    | 1.00      | 1.00      | 1.00      | 1.00      |

Lendable insurance is about `insurance * maxFrontBps / 10000` while nothing is lent. Gains are paid at once in any
order if it is at least the open interest times the price move since the losers were last refreshed.
