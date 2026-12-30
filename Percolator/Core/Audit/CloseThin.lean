import Percolator.Core.Audit.Portfolio

/-! # Close a thin position (Op 27): nobody stays open for free

Anybody may call it for anybody; nobody signs. It settles a whole portfolio like the refresh, with the same accounts
(`[27]`), and closes every position whose lock is thin. A lock is **thin** if nothing is in it, or less than both the
fee of taking the whole position over and one price step of it.

It works only if, after settling, no money is free and nothing is broke: all free money went into losses. Otherwise
refresh first, or use Op 12.

Paying in a little does not keep a thin position: a refresh moves the money into its lock, and the refresh and this
call go in one transaction. Only paying in enough to make the lock not thin does.

**It takes nothing that `Headline` 1a or 1b protects.** After settling, each lock is at most its margin, and money is
free only if every lock is full. Here none is free, so my paid money is the sum of the locks.
- 1a: if that covers all my maintenance margins, every lock is at its margin, and none is thin (a thin lock is at most
  a fifth of its margin, `Proofs/ThinLock.lean`).
- 1b: a call may take my position if the position's own money is below three fifths of its margin. With nothing free,
  its own money is its lock. A gain that another market has not paid does not count below that line, as at a takeover.

A position is closed only if it has no unpaid gain, its market is active with a young price, and the market would not
end with it. What is left of the lock goes to the market's buffer. The other side keeps its units and gives up as many
contracts, as at a bankruptcy. Every other position stays, as after a refresh.

WARNING: this can close a position that its owner could still have saved by paying in before the call. A takeover can
already do that, and takes the same lock. -/
set_option autoImplicit false

namespace Percolator.Core.Audit.CloseThinText
open LeanSVM LeanSVM.Verify Percolator Percolator.Core Percolator.Core.Impl Percolator.Core.Audit.Positions
open Percolator.Core.Audit.PortfolioText

def isCloseThin {op : UInt8} (_ : Call op) : Prop := op = IxOp.closeThin

/-- No money is free after settling, and every loss that the locks did not cover is paid. -/
def NothingFree {op : UInt8} (r : Call op) : Prop := r.free = Call.sum r.debt r.mine

/-- The smaller of the takeover fee and one price step, of the value of the position. -/
def least (l : Rec.Leg) (m : Rec.Market) : Nat :=
  contractsUp l m * m.markPrice.toNat / POS_SCALE.toNat * min m.liqFeeBps.toNat m.maxMoveBps.toNat / BPS_DEN.toNat

/-- A position that has a thin lock and no unpaid gain, in an active market with a young price. -/
def Thin {op : UInt8} (r : Call op) (l : Rec.Leg) : Prop :=
  l.side ≠ SIDE_FLAT ∧ r.gain l = r.paid l ∧ (r.kept l = 0 ∨ r.kept l < least l (r.m l)) ∧
  (r.m l).status = STATUS_ACTIVE ∧ Young r.c (r.m l)

/-- The market stays active when the position goes: the buffer is not empty afterwards, and no side is cut too far. -/
def MarketStays {op : UInt8} (r : Call op) (l : Rec.Leg) : Prop :=
  let m := r.m l; let long := l.side = SIDE_LONG
  let own := if long then m.rawBasisLong.toNat else m.rawBasisShort.toNat
  let other := if long then m.rawBasisShort.toNat else m.rawBasisLong.toNat
  let had := if long then m.oiLong.toNat else m.oiShort.toNat
  m.buffer.toNat + r.kept l ≠ 0 ∧
  (had ≠ 0 → ¬ CutTooFar (had - contracts l m) (own - l.rawBasis.toNat) other)

def Closes {op : UInt8} (r : Call op) (l : Rec.Leg) : Prop := Thin r l ∧ MarketStays r l

/-- 1. The call succeeds only with nothing free afterwards. It does not matter whether something is thin: then it only
    refreshes. That every such call succeeds is to be stated with the refresh's conditions. -/
def OnlyWithNothingFree : Prop := ∀ {op : UInt8} (r : Call op), isCloseThin r → r.Happened → NothingFree r

/-- 2. It closes exactly the thin positions whose market stays. -/
def ClosesExactlyTheThin : Prop := ∀ {op : UInt8} (r : Call op), isCloseThin r → r.Happened → ∀ l ∈ r.mine,
  ¬ r.Done l → (Closes r l ↔ ∀ l' ∈ r.mine', l'.marketId ≠ l.marketId)

/-- 3. What is left of the lock goes to the buffer. -/
def LockGoesToTheBuffer : Prop := ∀ {op : UInt8} (r : Call op), isCloseThin r → r.Happened → ∀ l ∈ r.mine,
  Closes r l → (marketAt r.after l.market).buffer.toNat = (r.m l).buffer.toNat + r.kept l ∧
    (marketAt r.after l.market).status = STATUS_ACTIVE

/-- 4. The portfolio is marked as bankrupt exactly if something was closed. -/
def Marks : Prop := ∀ {op : UInt8} (r : Call op), isCloseThin r → r.Happened →
  OnlySums r.h { r.h' with bankrupt := r.h.bankrupt } ∧ r.h'.capital.toNat = 0 ∧
  ((∃ l ∈ r.mine, Closes r l) → r.h'.bankrupt = 1) ∧ ((∀ l ∈ r.mine, ¬ Closes r l) → r.h'.bankrupt = r.h.bankrupt)

end Percolator.Core.Audit.CloseThinText

/-! # Close an emptied portfolio (Op 28)

A portfolio that a bankruptcy marked (Op 12, Op 27) and that holds nothing may be closed by anybody, who keeps its
rent. Money that the owner pays in or takes out clears the mark, so nobody can close the empty portfolio of a trader
who has just paid in or just taken out. Accounts: portfolio, whoever gets the rent. Data: `[28]`. -/
namespace Percolator.Core.Audit.CloseEmptiedText
open LeanSVM LeanSVM.Verify Percolator Percolator.Core Percolator.Core.Impl Percolator.Core.Impl.ClosePortfolio

svm_call Call accounts CloseEmptied entry Core.program opcode IxOp.closeEmptied records pfl : Rec.Portfolio

def Call.Allowed (d : Call) : Prop :=
  let p := d.pfl.before
  d.metas.length = 2 ∧ d.Distinct ∧ d.ix.size = 1 ∧ d.pfl.writable ∧ d.taker.writable ∧
  PortfolioAt d.pfl.old d.pid ∧ p.bankrupt = 1 ∧
  p.capital = 0 ∧ p.totalLockedMm = 0 ∧ p.totalMm = 0 ∧ p.totalIm = 0 ∧
  (∀ j < MAX_LEGS.toNat, (positionIn d.pfl.old.data j).active = 0) ∧
  Fits (d.taker.old.lamports.toNat + d.pfl.old.lamports.toNat)
def OnlyIf : Prop := ∀ d : Call, d.ok → d.Allowed
def Works : Prop := ∀ d : Call, d.Allowed → d.ok
def Effect : Prop := ∀ d : Call, d.ok →
  d.pfl.Closed ∧ d.taker.new.lamports.toNat = d.taker.old.lamports.toNat + d.pfl.old.lamports.toNat ∧
  d.taker.new = { d.taker.old with lamports := d.taker.new.lamports } ∧ d.OnlyChanges [d.pfl.key, d.taker.key]

end Percolator.Core.Audit.CloseEmptiedText
