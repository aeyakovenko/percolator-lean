import Percolator.Core.Audit.Takeover
import Percolator.Core.Audit.Portfolio
import Percolator.Core.Audit.Never

/-!
The old promises about Op 12 liquidation (`Audit/LiquidateDsl`, `PromiseCoreLiqAndAdl`), restated over the two new
calls and proved from the new promises alone. Old mode 1 (a takeover by a liquidator) is Op 15; old mode 0 (bankrupt)
is Op 12 closing broke positions.

Old theorem: what derives it here.
- `LiquidateDsl.LiquidateMode0BankruptcySafety`: `onlyBankrupt`, `waterfall`, `insuranceStays`, `sideCut`, `priceAge`,
  `closingMoney`
- `LiquidateDsl.LiquidateMode1TakeoverAndPartial`: `takerConsents`, `onlyTheTarget`, `unitsMoved`, `feeCapped`,
  `marketKept`, `takerCovered`, `moneyAndFrame`
- `LiquidateDsl.LiquidateKeepsOtherLegs`: `otherStays`, `otherLocks`, `worthKept`
- `LiquidateDsl.LiquidateRejectsInvalid`: `onlyActiveAndYoung`, `takerConsents`
- `LiquidateDsl.LiquidateRejectsHealthyOrStale`: `healthyRefused`, `fullLockStays`, `onlyActiveAndYoung`
- `compiled_liquidate_passes_guard`, `healthy_position_immune_to_liquidation`: `healthyRefused`, `onlyBankrupt`
- `liquidation_waterfall_conserves_value`: `waterfall`, `insuranceStays`. Weaker: insurance bears no loss for good;
  it is lent and comes back (a model of the old order of losses).
- `liq_mode1_auth_spec`: `takerConsents`
- `core_dispatch_oracle_field_frame_21`: `pricesStay`
- `core_dispatch_nonbankrupt_preserves_cumBadDebtPaid_21`: the field is gone; nothing counts lost money
- `core_handler_kept`: `OldHistory.staysInOrder`
- `core_compiled_trace_no_unauthorized_outflow`: `OldHistory.outflowOnlySigned`
- helper: the other theorems of `PromiseCoreWaveHandlersLiq` and `liquidateMode1TakeoverAndPartial_proved`

Weaker than before:
- decided by the user 2026-12-23: closing a broke position pays nobody (old: a fee from the vault to the liquidator).
- accepted by the user: a position below 3/5 of its margin can be taken although the whole portfolio covers all
  margins; unpaid gains hold off a takeover only down to that floor; the healthy side of a hedge can be taken (a WARNING
  on the page).
- no loss (lead; mentioned to the user): a broke position in a market that winds down is closed, at the last price,
  which stays for good.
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
  fee : TheFee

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
  obtain ⟨side, -, -, -, -, -, rest, -⟩ := P.moves r h
  exact ⟨(P.takes r h).1, held, side, rest⟩

/-- Old: open contracts, prices, rules and money of the market are unchanged. Raw units may only fall. -/
theorem marketKept : let h := r.hit
    h.m' = { h.m with rawBasisLong := h.m'.rawBasisLong, rawBasisShort := h.m'.rawBasisShort
                      activeLegs := h.m'.activeLegs } ∧
    h.m'.rawBasisLong ≤ h.m.rawBasisLong ∧ h.m'.rawBasisShort ≤ h.m.rawBasisShort :=
  have o := P.stays r h
  ⟨o.1, o.2.1, o.2.2.1⟩

/-- Old: exactly the contracts of the call leave the loser and arrive at the taker. Now up to one contract of rounding
    on a side that was cut, and the taker never gets more units than the loser loses. -/
theorem unitsMoved : (r.hit.held ≤ contracts r.hit.x' r.hit.m' + r.hit.qty + 1 ∧
      contracts r.hit.x' r.hit.m' + r.hit.qty ≤ r.hit.held + 1) ∧
    contracts r.hit.y' r.hit.m' ≤ contracts r.hit.y r.hit.m + r.hit.qty + 1 ∧
    contracts r.hit.y r.hit.m + r.hit.qty ≤ contracts r.hit.y' r.hit.m' + 1 ∧
    r.hit.y'.rawBasis.toNat ≤ r.hit.y.rawBasis.toNat + r.hit.gone := by
  have t := P.takes r h
  have m := P.moves r h
  exact ⟨⟨t.2.1, t.2.2.1⟩, m.2.2.1, m.2.2.2.1, m.2.1⟩

/-- Old: the fee is capped. It is paid by the loser to the taker, at most the market's share of the value taken and at
    most the part of the lock that goes with the units taken. -/
theorem feeCapped : ∃ fee, fee ≤ r.hit.qty * r.hit.m.markPrice.toNat / 10 ^ 6 * r.hit.m.liqFeeBps.toNat / 10 ^ 4 ∧
    fee ≤ r.hit.x.lockedMm.toNat * r.hit.gone / r.hit.x.rawBasis.toNat ∧
    TakeoverText.cash r.loser.after + fee = TakeoverText.cash r.loser.before ∧
    TakeoverText.cash r.taker.after = TakeoverText.cash r.taker.before + fee :=
  ⟨_, Nat.min_le_left _ _, Nat.min_le_right _ _, (P.fee r h).1, (P.fee r h).2⟩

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

/-- Old: insurance does not fall in a bankruptcy. -/
theorem insuranceStays (l : Rec.Leg) (mem : l ∈ r.mine) (broke : r.Broke l) :
    (r.m l).insurance.toNat ≤ (marketAt r.after l.market).insurance.toNat := by
  have nothing : r.paid l = 0 := by
    have zero := ((P.closes r close h).2.2 l mem broke).2.1
    unfold Call.paid
    simp only [zero]
    split <;> rfl
  obtain ⟨-, insurance, -⟩ := P.market r (.inr close) h l mem
  rw [nothing, Nat.zero_sub, Nat.add_zero] at insurance
  omega

/-- Old: the market is active or winding down, its rules stay, only the closed side loses raw units. -/
theorem sideCut (l : Rec.Leg) (mem : l ∈ r.mine) (broke : r.Broke l) :
    let m := r.m l; let m' := marketAt r.after l.market
    OnlyMoneyAndSides m m' ∧ (m'.status = m.status ∨ m'.status = STATUS_WINDDOWN) ∧
    m'.rawBasisLong.toNat = m.rawBasisLong.toNat - (if l.side = SIDE_LONG then l.rawBasis.toNat else 0) ∧
    m'.rawBasisShort.toNat = m.rawBasisShort.toNat - (if l.side = SIDE_LONG then 0 else l.rawBasis.toNat) := by
  have o := P.others r close h l mem broke
  exact ⟨o.1, o.2.2.1, o.2.2.2.2.1, o.2.2.2.2.2.1⟩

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

/-- Old: only the oracle moves a price, its slot and the side indices. -/
theorem pricesStay (P : Never.PricesMoveOnlyInAPriceUpdate) {dep : Deployment} {dex k : Pubkey} {c c' : Chain}
    {metas sg data calls} (next : Never.Next dep dex c (.ours metas sg data calls) c')
    (before : MarketOf c dep.progId dex k) (after : MarketOf c' dep.progId dex k)
    (other : byteArrayRead data 0 ≠ IxOp.updateOracle) :
    let m := Never.marketNow c k; let m' := Never.marketNow c' k
    m'.markPrice = m.markPrice ∧ m'.lastOracleSlot = m.lastOracleSlot ∧ m'.kLong = m.kLong ∧ m'.kShort = m.kShort := by
  rcases P dep dex k c c' _ next before after with same | ⟨_, _, _, _, is, op, -⟩
  · exact same
  · cases is
    exact absurd op other

end OldLiq
