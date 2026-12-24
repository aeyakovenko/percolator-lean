import Lean.Elab.Command
/-! The old exit game (row 16, `Verify/PromiseCoreOutageWindDown`, a model of one trader) and the new sentences.
The new ones are about the program: `Audit/Exit.lean` (`NobodyStuck`, `OwnExit`, `KeepsTheirMoney`, and `...Ever`).
- `outage_winddown_permissionless_progress`: `Exit.NobodyStuck`, `OwnExit` (the calls exist, nobody signs); that only the
  owner takes money out: `Never.VaultFallsOnlyForSigners`. weaker: a holder's other active markets must have a young
  price, or be wound down first.
- `winddown_bounded_exit_game`: `Exit.NobodyStuck` (count), `KeepsTheirMoney` (floor), `OwnExit`. weaker: all of them
  at most `2 + 3 * holders` calls, not `legs + 2` (my own position: at most 3); one sequence from any state, not a game
  against turns in between; no fee bound; the gain only if no gain is cut.
- `resolved_with_open_legs_excluded`: `Resolve.ResolveCall.OnlyIf` (no open interest, no units) with `Positions.Sane`.
- `exit_value_cases`: `Exit.KeepsTheirMoney`. weaker: the loss is that of every market of the holder.
- `resolve_freezes_ratio`: `Resolve.ResolveCall.Effect`.
- `pro_rata_claims_fit_pool`: `Resolve.PoolCoversEveryPay` with `ResolveCall.Covers`, `ClaimCall.KeepsCovered`.
- `payout_matches_compiled_claim`: `Resolve.ClaimCall.Effect` (`ClaimCall.pay`).
- `compiled_startWindDown_needs_stale_oracle`: `Cranks.WindDown.Works` (it holds only if the price is old).
- `compiled_withdraw_needs_owner_signature`: `Audit/WithdrawCollateral`, `OnlyIf`.
- open: `censorship_window_health_preservation` (about the step limit of the price; not an exit sentence).
- open: `exit_game_witness` (no example of the new sentences yet).
- helper: `crank_exists`, `crank_facts`, `env_facts`, `next_enabled`, `next_not_withdraw`, `game_turn`, `contract`,
  `value` (the model's game, used only by the above). -/
