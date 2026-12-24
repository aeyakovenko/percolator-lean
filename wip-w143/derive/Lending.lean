import LeanSVM.Verify.PromiseHandler
import Percolator.Core.Audit.PayIn
import Percolator.Core.Audit.Portfolio

/-! # Points 3 and 6 from the pages of Ops 10, 12 (mode 0) and 24: lending keeps the sum, and what a paying buffer does

The trade's page says the first one itself (`TradeText.NothingElseChanges`), the takeover's `MarketStays` too. -/
set_option autoImplicit false

namespace OldFromNewLending
open LeanSVM LeanSVM.Verify Percolator Percolator.Core Percolator.Core.Audit Percolator.Core.Audit.Positions
open Percolator.Core.Audit.PortfolioText

variable {op : UInt8} (r : Call op)

/-- 3. Lying and lent insurance together stay equal, also when the market lends or gets its loan back. -/
theorem lending_keeps_the_sum (money : MarketMoney) (which : r.isRefresh ∨ r.isClose) (ok : r.Happened)
    (l : Rec.Leg) (mem : l ∈ r.mine) :
    (marketAt r.after l.market).insurance.toNat + (marketAt r.after l.market).insFronted.toNat =
      (r.m l).insurance.toNat + (r.m l).insFronted.toNat := by
  obtain ⟨-, lies, lent, -, -⟩ := money r which ok l mem
  omega

/-- 6. The status of a market of the call stays, or becomes "winding down"; the latter only by closing a broke one. -/
theorem status_only_to_winding_down (stay : PositionsStay) (others : OthersInTheMarket)
    (which : r.isRefresh ∨ r.isClose) (ok : r.Happened) (refused : BrokeIsRefused) (l : Rec.Leg) (mem : l ∈ r.mine) :
    (marketAt r.after l.market).status = (r.m l).status ∨
      (r.isClose ∧ r.Broke l ∧ (marketAt r.after l.market).status = STATUS_WINDDOWN) := by
  by_cases broke : r.Broke l
  · rcases which with refresh | close
    · exact absurd broke (refused r refresh ok l mem)
    · obtain ⟨-, -, status, -⟩ := others r close ok l mem broke
      exact status.imp_right fun s => ⟨close, broke, s⟩
  · have same := ((stay r which ok).1 l mem broke).1
    unfold OnlyMoneyMoved at same
    exact .inl (by rw [same])

/-- 6. A deposit into a buffer lends nothing and changes no status: only the buffer grows. -/
theorem buffer_deposit (gets : PayIn.GoalGetsIt) (d : PayIn.Call .buffer) (ok : d.ok) :
    let m := Rec.Market.readBytes d.goal.old.data
    let m' := Rec.Market.readBytes d.goal.new.data
    m'.insurance = m.insurance ∧ m'.insFronted = m.insFronted ∧ m'.status = m.status ∧
      m'.buffer = m.buffer + d.amount := by
  have got := (gets _ d ok).1
  simp only [PayIn.Goal.Got] at got
  simp only [got, and_self]

#print axioms lending_keeps_the_sum
#print axioms status_only_to_winding_down
#print axioms buffer_deposit
end OldFromNewLending
