import Percolator.Core.Audit.TradeOp23
import Percolator.Core.Audit.Portfolio
import Percolator.Core.Audit.ClearPosition

/-!
Not part of the tree (`lake env lean wip-wwords/AbstractOldFromNew.lean`). Old statements of
`Percolator/Verify/AbstractTradeAndLiqSpecs.lean` on main, derived from today's page sentences (hypotheses). The old
ones were about compiled handlers that are gone.

* `dispatch_tradeWithMatcher_auth_spec`: `matcher_auth` (and `t.Accounts`, from `OnlyIf`, for the accounts). Weaker:
  that the matcher account is executable is not said (the runtime requires it of any call), and not that at least one
  market is traded.
* `handleLiquidate_spec`: replaced by the takeover and close operations. `wip-wrip/derive/OldLiq.lean` derives
  `healthyRefused`, `fullLockStays` and `feeCapped` (a takeover's fee, paid by the loser to the taker). The old fee from
  the vault for closing a broke position is gone: the user decided that on 2026-12-23 (header of `OldLiq.lean`).
* `handleRefreshLeg_spec`: replaced by decision, `refresh`: the call takes the whole portfolio and leaves all of it up
  to date and books only what the prices did (and the losses that could not be paid). The bankruptcy probe (flag 2) is
  gone: a refresh is the single byte 10, and a broke position refuses it (`BrokeIsRefused`).
* `handleClearDeadLeg_spec`: `clear`.
* `tradeTrailingCursor`, `im_after_check`, `im_after_free`, `ImOk.trade`: frame: not promises. They speak of cursor
  addresses and of memory states between two steps of the old code, nothing that a caller can see.
-/
set_option autoImplicit false

namespace AbstractOldFromNew
open LeanSVM LeanSVM.Verify Percolator Percolator.Core Percolator.Core.Audit Percolator.Core.Audit.Positions

section Matcher
open Percolator.Core.Audit.TradeText Percolator.Core.Audit.TradeOp23

theorem matcher_auth (onlyIf : OnlyIf) (once : AskedOnce) (t : Call) (h : t.Happened) :
    t.Accounts ∧ t.takerOwner.signed ∧ t.taker.before.owner = t.takerOwner.key ∧ PortfolioOf t.c t.pid t.dex.key t.taker.key ∧
    PortfolioOf t.c t.pid t.dex.key t.maker.key ∧ t.taker.key ≠ t.maker.key ∧
    t.maker.before.matcherCtx = t.ctx.key ∧ t.maker.before.matcherCtx ≠ Pubkey.zero ∧
    t.ctx.old.owner = t.matcher.key ∧ t.matcher.key ≠ t.pid ∧ t.orders.length ≤ 8 ∧
    CalledOnce t.c t.calls t.matcher.key t.ctx.key t.maker.key t.instructions.key t.orders := by
  obtain ⟨⟨two, -, -, -, -, -, -, -, taker, maker, signs, owns, -, chose, some, own, -, -, other, -⟩, eight, -⟩ :=
    onlyIf t h
  exact ⟨(onlyIf t h).1, signs, owns, taker, maker, two, chose, chose ▸ some, own, other, eight, once t h⟩

end Matcher

section Refresh
open Percolator.Core.Audit.PortfolioText

theorem refresh (only : OnlyTheseCalls) (all : UpToDateAfterwards) (stay : PositionsStay)
    (books : BooksOnlyTheResults) (r : Call IxOp.refreshLeg) (h : r.Happened) :
    r.ix = ⟨#[IxOp.refreshLeg]⟩ ∧ UpToDate r.after r.portfolio.key ∧
    (∀ l ∈ r.mine, ¬ r.Broke l → ¬ r.Done l → ∃ l' ∈ r.mine', l'.marketId = l.marketId) ∧
    (let worth (p : Rec.Portfolio) (ls : List Rec.Leg) : Int :=
       p.capital.toNat + p.totalLockedMm.toNat + Call.sum (·.posPnl.toNat) ls
     worth r.h' r.mine' = worth r.h r.mine + (r.mine.map r.result).sum + Call.sum r.missing r.mine) := by
  refine ⟨(only r h.1).1 rfl, all r (.inl rfl) h, fun l mem fine open_ => ?_, books r (.inl rfl) h⟩
  obtain ⟨l', mem', same⟩ := ((stay r (.inl rfl) h).1 l mem fine).2 open_
  exact ⟨l', mem', by rw [same]⟩

end Refresh

section Clear
open Percolator.Core.Audit.ClearPosition

theorem clear (does : ClosesOnePosition) (r : Call) (h : r.Happened) :
    ∃ l, (r.m.status = STATUS_WINDDOWN ∨ r.m.status = STATUS_ACTIVE) ∧ l ∈ positions r.c r.pfl.key ∧
      l.market = r.mkt.key ∧ r.h'.capital.toNat = r.h.capital.toNat + l.lockedMm.toNat ∧
      (¬ 0 < l.posPnl → ∀ x ∈ positions r.after r.pfl.key, x.marketId ≠ l.marketId) := by
  obtain ⟨⟨l, ⟨-, -, mem, market, -, -, status⟩, ⟨money, -, places⟩, -⟩, -⟩ := does r h
  refine ⟨l, status.imp_right (·.1), mem, market, money, fun none x inside => ?_⟩
  rcases (places x).1 inside with ⟨-, other⟩ | ⟨-, gain⟩
  · exact other
  · exact absurd gain none

end Clear
end AbstractOldFromNew
