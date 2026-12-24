import Percolator.Core.Audit.Takeover
import Percolator.Core.Audit.Portfolio

/-!
The old promises about Op 12 liquidation (`Audit/LiquidateDsl`, `PromiseCoreLiqAndAdl`), restated over the two new
calls and proved from the new promises alone. Old mode 1 (a takeover by a liquidator) is Op 15; old mode 0 (bankrupt)
is Op 12 closing broke positions.

Weaker than before:
- WAITS FOR THE USER: closing a broke position pays nobody (old: a fee from the vault to the liquidator).
- accepted by the user: a position below 3/5 of its margin can be taken although the whole portfolio covers all
  margins; unpaid gains hold off a takeover only down to that floor; the healthy side of a hedge can be taken (a WARNING
  on the page).
- no loss (lead; mentioned to the user): a broke position in a market that winds down is closed, at the last price, which
  stays for good.
- no loss (lead): Op 12 settles the whole portfolio, as the refresh that anybody may call at any time. Side, units,
  market and worth stay (`otherStays`, `worthKept`).
Accepted before: takeover instead of partial liquidation at the liquidator's choice; taken = min(requested, needed);
the margin of a cut side can rise by the rounding; a position under one contract can be cleared.
-/
set_option autoImplicit false

namespace OldLiq
open LeanSVM LeanSVM.Verify Percolator Percolator.Core Percolator.Core.Audit Percolator.Core.Audit.Positions

section Takeover
open Percolator.Core.Audit.TakeoverText

structure Promises : Prop where
  onlyIf : OnlyIf
  takes : TakesWhatIsNeeded
  moves : OnlyThisPositionMoves
  stays : MarketStays
  carry : TakerCanCarryIt
  only : OnlyTheseAccounts

variable (P : Promises) (r : Call) (h : r.Happened)
include P h

/-- Old: a second portfolio, writable, of the same dex, whose owner signed. -/
theorem takerConsents : r.taker.key ≠ r.loser.key ∧ r.taker.writable ∧ r.owner.key ∈ r.sg ∧
    PortfolioOf r.c r.pid r.dex.key r.taker.key ∧ (portfolioAt r.c r.taker.key).owner = r.owner.key := by
  obtain ⟨⟨-, -, two, -, w, -, -, -, taker, -⟩, -, -, signed, owner, -⟩ := P.onlyIf r h
  exact ⟨Ne.symm two, w, signed, taker, owner⟩

/-- Old: rejected if the market is not active or its price is stale. -/
theorem onlyActiveAndYoung : r.hit.m.status = STATUS_ACTIVE ∧ Young r.c r.hit.m := by
  obtain ⟨-, -, -, -, -, -, -, active, young, -⟩ := P.onlyIf r h
  exact ⟨active, young⟩

/-- Old: a healthy portfolio is not liquidated. What is left of it: all margins covered by money and young gains, and
    this position at least three fifths covered by its own money. -/
theorem healthyRefused (whole : (portfolioAt r.c r.loser.key).totalMm.toNat ≤
      TakeoverText.cash (portfolioAt r.c r.loser.key) + r.hit.gains r.loser.key)
    (own : r.hit.x.cachedMm.toNat * 3 / 5 ≤
      (portfolioAt r.c r.loser.key).capital.toNat + r.hit.x.lockedMm.toNat + r.hit.x.posPnl.toNat) : False := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, taken, -⟩ := P.onlyIf r h
  obtain ⟨-, -, low⟩ := taken
  have : r.loser.before = portfolioAt r.c r.loser.key := rfl
  rw [this] at low
  omega

/-- Old: a full lock of this position is never taken. -/
theorem fullLockStays : r.hit.x.lockedMm < r.hit.x.cachedMm := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, taken, -⟩ := P.onlyIf r h
  exact taken.2.1

/-- Old: the target exists, some contracts and at most all go; no other market of either trader changes. -/
theorem onlyTheTarget : r.hit.qty ≤ r.hit.held ∧ 0 < r.hit.held ∧ r.hit.y'.side = r.hit.x.side ∧
    ∀ p ∈ [r.loser.key, r.taker.key], ∀ l, l.market ≠ r.hit.market →
      (l ∈ positions r.c p ↔ l ∈ positions r.after p) := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, held, -⟩ := P.onlyIf r h
  obtain ⟨side, -, -, -, -, -, rest⟩ := P.moves r h
  exact ⟨(P.takes r h).1, held, side, rest.1⟩

/-- Old: open contracts, prices, rules and money of the market are unchanged. Raw units may only fall. -/
theorem marketKept : r.hit.m'.oiLong = r.hit.m.oiLong ∧ r.hit.m'.oiShort = r.hit.m.oiShort ∧
    r.hit.m'.status = r.hit.m.status ∧ r.hit.m'.insurance = r.hit.m.insurance ∧ r.hit.m'.buffer = r.hit.m.buffer ∧
    r.hit.m'.rawBasisLong ≤ r.hit.m.rawBasisLong ∧ r.hit.m'.rawBasisShort ≤ r.hit.m.rawBasisShort := by
  obtain ⟨same, long, short, -⟩ := P.stays r h
  refine ⟨?_, ?_, ?_, ?_, ?_, long, short⟩ <;> rw [same]

/-- Old: the taker ends with its initial margin covered. Now unpaid gains count, as for any opening. -/
theorem takerCovered : TradeText.initialMargins r.after r.taker.key ≤
    TakeoverText.cash r.taker.after + TradeText.credit r.after r.taker.key :=
  (P.carry r h).2

/-- Old: only the accounts of the call change, and the money of the dex stays covered by its vault. -/
theorem moneyAndFrame : r.OnlyChanges [r.hit.market, r.loser.key, r.taker.key] ∧
    ∀ dex vault, vault ∉ [r.hit.market, r.loser.key, r.taker.key] →
      MoneyBooked r.pid dex vault [r.hit.market, r.loser.key, r.taker.key] r.c r.after := by
  obtain ⟨only, -, -, -, -, -, -, money⟩ := P.only r h
  exact ⟨only, money⟩

end Takeover

section Closing
open Percolator.Core.Audit.PortfolioText Percolator.Core.Audit.PortfolioText.Call

structure Closing : Prop where
  market : MarketMoney
  money : MoneyIsThere
  only : OnlyTheseAccounts
  closes : ClosesExactlyTheBroke
  healthy : HealthyKeepsItsLock
  others : OthersInTheMarket
  young : ClosedAtAYoungPrice
  stay : PositionsStay
  books : BooksOnlyTheResults

variable (P : Closing) {op : UInt8} (r : Call op) (close : r.isClose) (h : r.Happened)
include P close h

/-- Old guard: rejected unless something cannot be paid; then exactly that goes and no free money is left. -/
theorem onlyBankrupt : (∃ l ∈ r.mine, r.Broke l) ∧ r.h'.capital.toNat = 0 ∧
    ∀ l ∈ r.mine, r.Broke l → (∀ l' ∈ r.mine', l'.marketId ≠ l.marketId) ∧ r.gain l = 0 ∧ r.left l = 0 :=
  P.closes r close h

/-- Old waterfall: the trader's own money first, then the buffer, then the rest is lacking; insurance is only lent for
    gains and comes back. -/
theorem waterfall (l : Rec.Leg) (mem : l ∈ r.mine) :
    let m := r.m l; let m' := marketAt r.after l.market
    m'.buffer.toNat + min (r.missing l) m.buffer.toNat = m.buffer.toNat ∧
    ∃ lent givenBack, m'.insurance.toNat + lent = m.insurance.toNat + givenBack ∧
      m'.insFronted.toNat + givenBack = m.insFronted.toNat + lent := by
  obtain ⟨-, insurance, fronted, buffer, -⟩ := P.market r (.inr close) h l mem
  exact ⟨buffer, _, _, insurance, fronted⟩

/-- Old: the market is active or winding down, its rules stay, only the closed side loses raw units. -/
theorem sideCut (l : Rec.Leg) (mem : l ∈ r.mine) (broke : r.Broke l) :
    let m := r.m l; let m' := marketAt r.after l.market
    OnlyMoneyAndSides m m' ∧ (m'.status = m.status ∨ m'.status = STATUS_WINDDOWN) :=
  have o := P.others r close h l mem broke
  ⟨o.1, o.2.2.1⟩

/-- Old: a fresh price in an active market. Now also: any price, if the market winds down. -/
theorem priceAge (l : Rec.Leg) (mem : l ∈ r.mine) (broke : r.Broke l) :
    (r.m l).status = STATUS_WINDDOWN ∨ ((r.m l).status = STATUS_ACTIVE ∧ Young r.c (r.m l)) :=
  P.young r close h l mem broke

/-- Old `#366`: the other positions keep their locks, up to their own losses and what their margins need. -/
theorem otherLocks (l : Rec.Leg) (mem : l ∈ r.mine) (fine : ¬ r.Broke l) (open_ : ¬ r.Done l) :
    ∃ l' ∈ r.mine', l'.marketId = l.marketId ∧ l'.lockedMm.toNat = min (l.lockedMm.toNat - r.loss l) (mm l (r.m l)) :=
  P.healthy r close h l mem fine open_

/-- Old: no tokens move, nothing else changes, the dex stays covered by its vault. -/
theorem closingMoney : r.OnlyChanges (r.portfolio.key :: r.markets.map (·.key)) ∧
    ∀ dex vault, vault ∉ r.portfolio.key :: r.markets.map (·.key) →
      MoneyBooked r.pid dex vault (r.portfolio.key :: r.markets.map (·.key)) r.c r.after :=
  ⟨(P.only r (.inr close) h.1).1, P.money r (.inr close) h⟩

/-- Old: the other positions are untouched. Now: they keep market, side and units; only money, margins and the
    settled index move, and in their markets only money. -/
theorem otherStays (l : Rec.Leg) (mem : l ∈ r.mine) (fine : ¬ r.Broke l) :
    OnlyMoneyMoved (r.m l) (marketAt r.after l.market) ∧
    (¬ r.Done l → ∃ l' ∈ r.mine', l' = { l with entryK := l'.entryK, posPnl := l'.posPnl, lockedMm := l'.lockedMm,
                                                cachedMm := l'.cachedMm, cachedIm := l'.cachedIm }) :=
  (P.stay r (.inr close) h).1 l mem fine

/-- And my money changes only by what the prices did already and by the losses that could not be paid. -/
theorem worthKept :
    let worth (p : Rec.Portfolio) (ls : List Rec.Leg) : Int :=
      p.capital.toNat + p.totalLockedMm.toNat + Call.sum (·.posPnl.toNat) ls
    worth r.h' r.mine' = worth r.h r.mine + (r.mine.map r.result).sum + Call.sum r.missing r.mine :=
  P.books r (.inr close) h

end Closing
end OldLiq
