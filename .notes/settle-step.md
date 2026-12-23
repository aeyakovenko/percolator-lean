# Notes of this branch. Remove this file in the landing commit.

## Places where program code uses the five totals of the DEX (line numbers at 9c6c8f7a)

All of them go in ONE commit, together with refresh, mode 0 and trade. The check: `Balanced` for each opcode, and no hit
for `git grep -E "Dex(Off)?\.(get_|set_|add_|sub_)?total(Capital|Insurance|Residual|Rewards|Buffer)"`.

- `Percolator/Core/Impl/AdminOpsDsl.lean` lines 159, 165: Op 17 ClaimResolved
- `Percolator/Core/Impl/Cash.lean` lines 111, 116, 119, 124, 127, 132: Ops 6, 8, 24 deposits
- `Percolator/Core/Impl/LiquidateDsl.lean` lines 205: Op 12 Liquidate (fee)
- `Percolator/Core/Impl/SimpleOpsDsl.lean` lines 113, 114, 149, 150: Op 16 ResolveMarket
- `Percolator/Core/Impl/VaultPayoutsDsl.lean` lines 87, 90, 93, 96, 99, 102: Ops 9, 25, 21 pot payouts
- `Percolator/Core/Impl/Withdraw.lean` lines 110, 145, 156: Op 7 Withdraw
- `Percolator/Core/Kernels.lean` lines 105, 108, 111, 114, 121, 123, 130, 132, 135, 137, 727, 788, 793, 804, 807, 811, 835, 837, 875, 950, 1026, 1029, 1031: sweep of dust, settling, buffer, trade fee
- `Percolator/Layout.lean` lines 124, 125, 126, 127, 128, 242, 243, 244, 245, 246, 346, 347, 348, 403, 404: the fields themselves, offsets, layout checks

New handlers on this branch (`Impl/PortfolioCall.lean`) do not use them.

## Fields of a position that the new refresh no longer writes

The old trade, liquidation and refresh still read them, so the new refresh cannot replace the old one alone.

- `Percolator/Core/Impl/TradeDsl.lean` lines 125
- `Percolator/Core/Kernels.lean` lines 278, 283, 370, 373, 477, 527, 644, 757, 758, 760

## ClearDeadLeg (`Impl/ClearPositionDsl.lean`)

It does not touch the totals, but it needs the new refresh and mode 0: it refuses a position that is not settled, so a
broke position in a market that winds down must be closed by mode 0. Today's mode 0 may not do that. Land them together.

## Who still owes `Sane` (`Audit/Positions.lean`)

Every sentence assumes `Sane` before the call, so every instruction must keep it. Proved so far: 13 ClearDeadLeg only.
The reasons below come from reading the code. None of them is proved. Parts: S sums of a market, P portfolios
(totals, free places zero, real markets, no empty position), L limits of a market.

| Op | What it changes | Why `Sane` should stay, or what is missing |
|---|---|---|
| 0 InitDex | nothing in S, P, L | the new account was no market and no portfolio |
| 2 CreateMarket | a new market | its key is in no position (P: positions name real markets); L is checked, but `minMm <= MAX_MKT_NOTIONAL` is still MISSING (wpin) |
| 4 UpdateOracle | price, indices | L: checks the new price (`0 < p <= MAX_PRICE`) and value; the premium average only decays towards `PREM_ZERO`. The oracle programs do not own the market, and their only call is this instruction (`OracleAdapter.lean`, `EwmaDsl.lean`), wrepro's crank included. No instruction named `UpdateMark` found: if one is planned in Core, it needs its own row |
| 5 InitPortfolio | a new portfolio | writes zeros over the whole account |
| 6, 7 deposit, withdraw | free money | not in S, P, L |
| 8, 9, 21, 24, 25 pots | insurance, buffer, fees | not in S, P, L |
| 10 refresh, 12 mode 0 | S, P, L | new handler; a flat position without a gain must become zeros |
| 11, 23 trades | S, P, L | new handler; also what the matcher call leaves |
| 12 mode 1 | S, P, L | new handler |
| 14 StartWindDown | status | S, P stay; L asks less |
| 16 ResolveMarket | status, pots | needs both sides and the count of open positions at 0, so by S only flat positions are left |
| 17 ClaimResolved | gain owed, one position | the paid position becomes zeros (`freeLegIfEmpty`); wpin's port must keep that |
| 19 CloseAccount | a market or portfolio ends | market: count of positions and gains owed are 0, so by S no position names it |
| 22 SetPortfolioMatcher | the matcher's key | not in S, P, L |

`Limits` (part L) now also has: `0 < price <= MAX_PRICE`, `maxMoveBps <= 1500`, `minMm <= MAX_MKT_NOTIONAL`, premium
average within 10^6 of `PREM_ZERO`. The trades must keep the last one too: sentence 13b says the average stays between
its old value and the fill's own premium, and that is at most 1500 * 100 from `PREM_ZERO`.
