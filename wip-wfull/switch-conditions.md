# Conditions for the switch to the new Core (kept by wfull)

The switch lands only when all of these hold. All open on 2026-12-23.

1. **Old promises:** every row of `custody-exit-promises.md` and `protected-files.md` is on main and derived, or its loss is accepted by the user.
2. **No read of old Core records:** every row of `core-reads-outside-core.md` (w185) is done, and `Percolator/Layout.lean` no longer declares `MktOff`, `DexOff`, `PflOff`, `LegOff`, `Market`, `Dex`, `PortfolioHeader`, `Leg`. A program that reads old offsets builds and certifies and is wrong; without the names it does not compile. Core's own new pages have two checks from wrip (`scripts/check_new_core_imports.py`, `check_new_core_words.py`, branch wrip-table); both must report 0.
3. **Offsets written as plain numbers:** neither the compiler nor that list finds them. Each owner checks their own programs, the runner tests and the scripts, and says so here.
4. **Tests:** those of `wfull-sim/tests-at-the-switch.md` are in, the callers of Op 2 use wpin's `new_market.rs` (last section there, branch wpin-never e4acdc0d; about 173 places, not converted yet), and the runner and cargo tests are green with all programs against the new Core.
5. **`Incentives/Proofs/CoreRely.lean` and `Verify/HandlerExternal`** go only when Core's history sentences of core-headline are on main (wwords).
6. **Full build green** on the commit of the switch, with all programs certified.
