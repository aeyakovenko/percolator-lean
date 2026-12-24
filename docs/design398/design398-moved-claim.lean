import Percolator.Core.Audit.Headline
import Percolator.Core.Audit.Resolve

/-! DRAFT for percolator-lean#398. Text of a promise only: no program, no proofs.

`note c p k`: what portfolio `p` still owes market `k` out of its unpaid gains. `held c p k`: what a claim on a
resolved market has collected for `k` and not yet handed over. Neither field exists. Both would be on the place that
the closing empties. A note ends, and what is held goes back to the trader, once `k` is resolved. -/
namespace Percolator.Core.Audit.ClaimsPay
open LeanSVM LeanSVM.Verify Percolator Percolator.Core Percolator.Core.Audit.Positions
open Percolator.Core.Audit.PortfolioText
open Percolator.Core.Audit.PortfolioText.Call (sum)

/-! ## The arithmetic, on plain numbers -/

/-- `want`, as far as `have_` reaches after older markets. -/
def share (want have_ older : Nat) : Nat := min want (have_ - older)

/-- The market with the loss. `funds` is pool, insurance and rewards together. `got` is what it receives from notes. -/
def marketOk (active : Bool) (buffer buffer' funds funds' paid loss missing fromBuffer got : Nat) : Bool :=
  buffer' + fromBuffer == buffer + (if active then got else 0) &&
  funds' + paid == funds + (loss - missing + fromBuffer) + (if active then 0 else got)
def sizeOk (total total' unpaid claim : Nat) : Bool := total' + unpaid == total + claim
def worthOk (worth worth' result : Int) (missing dues : Nat) : Bool := worth' + dues == worth + result + missing
/-- Notes are never more than unpaid gains. -/
def coveredOk (notes unpaid : Nat) : Bool := notes ≤ unpaid
def claimOk (pay notes notes' held held' capital capital' : Nat) : Bool :=
  let got := min notes pay
  notes' + got == notes && held' == held + got && capital' + got == capital + pay

/-! ### The issue: Tom has 70 in cash and an unpaid 100 in N. M's loss is 140, its buffer 1000. -/

-- the closing: 70 is missing, the buffer pays it as today, the note is 70; Tom is worth their claim of 100
#guard share 70 100 0 = 70
#guard marketOk true 1000 930 0 140 0 140 70 70 0
#guard sizeOk 100 100 100 100
#guard worthOk 170 100 (-140) 70 0
-- N pays 100: M's buffer gets 70 back, Tom has 30
#guard share 70 100 0 = 70
#guard marketOk true 930 1000 140 140 0 0 0 0 70
#guard worthOk 100 30 0 0 70
#guard coveredOk 0 0
-- N resolves at 40 percent: all 40 is held for M
#guard claimOk 40 70 30 0 40 0 0
-- two broke markets, 70 and 50, one claim of 100: the older gets 70, the newer 30
#guard share 70 100 0 = 70 ∧ share 50 100 70 = 30
-- a later loss in N leaves a claim of 1: the note is 1
#guard share 70 1 0 = 1

/-! ### Broken programs, each refused -/
#guard !sizeOk 100 30 100 100                      -- burns the claim in N
#guard !marketOk true 1000 1000 0 140 0 140 70 70 0  -- takes the claim and lets the buffer advance nothing
#guard !marketOk true 930 930 140 210 0 0 0 0 70     -- gives the money to the pool or insurance of an active market
#guard !worthOk 100 0 0 0 70                       -- takes more from Tom than the dues
#guard !coveredOk 70 0                             -- a trade pays Tom 100 and leaves the note
#guard !claimOk 40 70 30 0 0 0 0                   -- a claim from a resolved N burns M's share
/-! ### Broken, and NOT refused -/
#guard coveredOk 0 0                               -- a trade pays Tom 100 and erases the note

/-! ## The sentences -/

variable (note held : Chain → Pubkey → Pubkey → Nat)
variable {op : UInt8} (r : Call op)

def resolved (l : Rec.Leg) : Bool := (r.m l).status = STATUS_RESOLVED
def noted (l : Rec.Leg) : Nat := if resolved r l then 0 else note r.c r.portfolio.key l.market
def claim (l : Rec.Leg) : Nat := r.gain l - r.paid l
def claims : Nat := sum (claim r) r.mine
def taken (l : Rec.Leg) : Nat :=
  share (r.missing l) (claims r - sum (noted note r) r.mine) (sum r.missing (r.older l))
/-- Gains paid now that are left after the losses of now. Older free money is never used. -/
def payable : Nat := min (sum r.paid r.mine) r.spare
def dues (l : Rec.Leg) : Nat := share (noted note r l) (payable r) (sum (noted note r) (r.older l))
def wanted (l : Rec.Leg) : Nat := noted note r l - dues note r l + taken note r l

/-- **1.** The closing takes what is missing from the claims, and a note is never more than the claims that are left. -/
def NoteFollows : Prop := ∀ {op : UInt8} (r : Call op), r.isRefresh ∨ r.isClose → r.Happened → ∀ l ∈ r.mine,
  note r.after r.portfolio.key l.market =
    share (wanted note r l) (claims r) (sum (wanted note r) (r.older l))

/-- **2.** The market with the loss: its buffer advances what it advances today, and gets the dues back. -/
def MarketGetsIt : Prop := ∀ {op : UInt8} (r : Call op), r.isRefresh ∨ r.isClose → r.Happened → ∀ l ∈ r.mine,
  resolved r l = false →
  held r.after r.portfolio.key l.market = 0 ∧
  let m := r.m l; let m' := marketAt r.after l.market
  marketOk (m.status = STATUS_ACTIVE) m.buffer.toNat m'.buffer.toNat
    (m.realizedPool.toNat + m.insurance.toNat + m.rewardAccrued.toNat)
    (m'.realizedPool.toNat + m'.insurance.toNat + m'.rewardAccrued.toNat)
    (r.paid l) (r.loss l) (r.missing l) (min (r.missing l) m.buffer.toNat)
    (dues note r l + held r.c r.portfolio.key l.market)

/-- **3.** Every market owes what it owed, less what it paid. -/
def ClaimKeepsItsSize : Prop := ∀ {op : UInt8} (r : Call op), r.isRefresh ∨ r.isClose → r.Happened → ∀ l ∈ r.mine,
  sizeOk (r.m l).totalPosPnl.toNat (marketAt r.after l.market).totalPosPnl.toNat l.posPnl.toNat (claim r l)

/-- **4.** My money follows today's rule, less the dues. -/
def OnlyClaimsPay : Prop := ∀ {op : UInt8} (r : Call op), r.isRefresh ∨ r.isClose → r.Happened →
  let worth (h : Rec.Portfolio) (ls : List Rec.Leg) : Int :=
    h.capital.toNat + h.totalLockedMm.toNat + sum (·.posPnl.toNat) ls
  worth r.h' r.mine' + sum (dues note r) r.mine = worth r.h r.mine + (r.mine.map r.result).sum + sum r.missing r.mine

/-- **5.** Every call keeps the notes within the unpaid gains. -/
def NotesStayCovered : Prop := ∀ (dep : Deployment) (dex p : Pubkey) (c c' : Chain) metas sg,
  Percolator.Core.Audit.Headline.Call dep dex c metas sg c' → PortfolioOf c dep.progId dex p →
  let ok (c : Chain) : Bool := coveredOk ((positions c p).map fun l => note c p l.market).sum
    ((positions c p).map (·.posPnl.toNat)).sum
  ok c → ok c'

/-- **6.** A claim on a resolved market serves the notes first, and holds the money for them. -/
def ClaimServesNotes : Prop := ∀ d : Percolator.Core.Audit.Resolve.ClaimCall, d.ok →
  let total (f : Chain → Pubkey → Pubkey → Nat) (c : Chain) : Nat :=
    ((positions c d.pfl.key).map fun l => f c d.pfl.key l.market).sum
  claimOk d.pay (total note d.c) (total note d.after) (total held d.c) (total held d.after)
    d.pfl.before.capital.toNat d.pfl.after.capital.toNat

end Percolator.Core.Audit.ClaimsPay
