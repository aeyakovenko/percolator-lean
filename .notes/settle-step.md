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
