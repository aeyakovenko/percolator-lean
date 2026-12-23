# Compute units of the Core

For the documentation at the switch; run `compute_units` in `core_units_tests.rs` again on the certified Core first.
Measured on 2026-12-23. New Core: the trial Core of 2026-12-23 with rows 11, 15 and 23
(takeover-program 123b6651, wwalk's Op 23, wsteps' Op 11), without a certificate. Old Core: main at 252c3b49, smallest
and largest value in all its runner tests with a classic SPL token.
"Largest" is the largest that a test has seen, not a proved limit. A transaction may use 1,400,000.

| Op | What it does | New, smallest | New, largest | Old, smallest | Old, largest |
|---:|---|---:|---:|---:|---:|
| 0 | new DEX (1) | 7,354 | 10,354 | 5,327 | 5,329 |
| 2 | new market | 761 | 761 | 732 | 939 |
| 4 | price | 583 | 798 | 467 | 1,029 |
| 5 | new portfolio | 1,184 | 1,184 | 1,097 | 1,097 |
| 6 | pay in | 1,925 | 1,925 | 1,800 | 1,800 |
| 7 | withdraw | 2,324 | 6,206 | 2,251 | 4,173 |
| 8 | pay into the insurance | 1,929 | 1,929 | 1,810 | 1,810 |
| 9 | take from the insurance | 2,044 | 2,044 | 1,911 | 1,911 |
| 10 | settle: new the whole portfolio, old one position | 861 | 15,306 | 778 | 1,813 |
| 11 | trade | 5,675 | 24,765 | 2,779 | 13,750 |
| 12 | close what is broke: new all positions, old one | 2,774 | 16,835 | 2,640 | 3,319 |
| 13 | clear a position after the end | 747 | 747 | 1,343 | 2,581 |
| 14 | start the end of a market | 398 | 398 | 321 | 321 |
| 15 | takeover: old Op 12, one market (3) | 6,871 | 25,316 | 5,934 | 6,806 |
| 16 | resolve a market | 537 | 540 | 455 | 477 |
| 17 | claim after the end | 808 | 808 | 657 | 816 |
| 19 | close a portfolio | 479 | 479 | 260 | 286 |
| 21 | take the fees | 2,057 | 2,057 | 1,921 | 1,921 |
| 22 | name a matcher | 479 | 479 | 188 | 220 |
| 23 | trade with a matcher (2) | 8,976 | 47,578 | 4,939 | 35,297 |
| 24 | pay into the buffer | 1,943 | 1,943 | 1,823 | 1,823 |
| 25 | take from the buffer | 2,058 | 2,058 | 1,924 | 1,924 |
| 26 | close a market | 469 | 469 | | |

(1) The new Core looks for the address of the vault itself, and each try costs 1,500. So this is luck and has no fixed
limit. The old Core was given the number of the try.

(2) With the PropAmm of branch propamm (e12a5bd9), not certified. The largest: eight markets in one
call, every position turns around. Fifteen markets, one of them traded: 27,776 CU and 1,232 bytes. That is the limit of
a transaction, with a fee payer other than the taker; a taker who pays the fee saves 96 bytes.

(3) Op 15 of wrepro's tree on 2026-12-23, not certified. The largest: fifteen markets.

One transaction with eight positions per portfolio, everything settled in it:

| | New | Old |
|---|---:|---:|
| settle one portfolio | 15,306 | 10,539 |
| settle and withdraw | 21,520 | 17,981 |
| settle both and trade, the same eight markets | 47,231 | 32,140 |
| trade with fifteen markets, both settled in the transaction before | 24,722 (1,230 bytes) | not tested |
| settle both and take over, the same eight markets | 45,940 (722 bytes) | not tested |
| settle both and take over, fifteen markets | 53,969 (1,009 bytes) | not tested |
| close one broke position | 15,024 | 14,246 |
| close all eight | 16,810 | one position per call |

A transaction has at most 1,232 bytes. With fifteen markets the two refreshes do not fit beside the trade, unless the
transaction names its accounts through a lookup table.

The stories of the two Cores are not the same, so differences of a few hundred mean nothing.
