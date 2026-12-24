import Percolator.Core.Audit.Portfolio
import Percolator.Core.Audit.Headline

/-! DRAFT for percolator-lean#398. Text of a promise only: no program, no proofs.
**A+**: a gain that its market cannot pay in full is paid in part, as far as this portfolio is short.
(`A` is the same, only in the closing call, and only up to what is missing: the lacks are left out.) -/
namespace Percolator.Core.Audit.ShortIsFilled
open LeanSVM LeanSVM.Verify Percolator Percolator.Core Percolator.Core.Audit.Positions
open Percolator.Core.Audit.PortfolioText
open Percolator.Core.Audit.PortfolioText.Call (sum)

/-! ## The arithmetic, on plain numbers -/

/-- `want`, as far as `need` reaches after older markets. -/
def upTo (want need older : Nat) : Nat := min want (need - older)

/-- A market that owes: what its winners can get (`pool`, lendable insurance left out here) and what it owes. -/
structure N where
  (pool owed : Nat)
/-- What a claim gets when the market resolves. -/
def atResolve (n : N) (claim : Nat) : Nat := min claim (claim * n.pool / n.owed)
/-- One call. A1: all the market has. A2: the equal share, the rest of the claim stays. A3: the equal share, and the
    claim is used up at that rate. Returns the market, the claim and the money paid. -/
def a1 (n : N) (claim need : Nat) : N × Nat × Nat :=
  let p := min need (min claim n.pool)
  (⟨n.pool - p, n.owed - p⟩, claim - p, p)
def a2 (n : N) (claim need : Nat) : N × Nat × Nat :=
  let p := min need (claim * n.pool / n.owed)
  (⟨n.pool - p, n.owed - p⟩, claim - p, p)
def a3 (n : N) (claim need : Nat) : N × Nat × Nat :=
  let p := min need (claim * n.pool / n.owed)
  let cut := if n.pool = 0 then 0 else (p * n.owed + n.pool - 1) / n.pool
  (⟨n.pool - p, n.owed - cut⟩, claim - cut, p)

/-- `k` calls of a form: what is left and what was paid in all. -/
def again (f : N → Nat → Nat → N × Nat × Nat) : Nat → N → Nat → Nat → N × Nat × Nat
  | 0, n, claim, _ => (n, claim, 0)
  | k + 1, n, claim, need =>
    let (n, claim, p) := f n claim need
    let (n, claim, q) := again f k n claim (need - p)
    (n, claim, p + q)

/-! ### The issue: N has 100 and owes Tom 100 and another account 1,000. Tom is short by 70. In cents. -/
def issue : N := ⟨10000, 110000⟩
#guard (a1 issue 10000 7000).2.2 = 7000
#guard (a2 issue 10000 7000).2.2 = 909
-- A2 again draws again: one refresh is not enough, and by repeating it reaches A1
#guard (a2 (a2 issue 10000 7000).1 (a2 issue 10000 7000).2.1 6091).2.2 = 757
#guard (again a2 200 issue 10000 7000).2.2 > 6900
-- A3 draws once
#guard (again a3 200 issue 10000 7000).2.2 = (a3 issue 10000 7000).2.2
#guard (a3 issue 10000 7000).2 = (1, 909)

/-! ### Who bears it: let the other 1,000 be Carol's. Her share when N resolves and no loser has paid. -/
#guard atResolve issue 100000 = 9090                              -- today
#guard atResolve (a1 issue 10000 7000).1 100000 = 2912             -- A1
#guard atResolve (a2 issue 10000 7000).1 100000 = 8333             -- A2, one call
#guard atResolve (a3 issue 10000 7000).1 100000 = 9090             -- A3: not less than today

/-! ### Saving from a takeover. `Takeover.allowed` on one position: margin 100, lock 40, no free money. -/
def takeable (lock mm free gains : Nat) : Bool := lock < mm && (free + lock + gains < mm || free + lock < mm * 3 / 5)
#guard takeable 40 100 0 80                -- today, with 80 unpaid in N: below three fifths
#guard !takeable (40 + (a1 ⟨100, 1100⟩ 80 60).2.2) 100 0 20   -- A+: the lock is filled
#guard takeable 40 100 0 50 && takeable 90 100 0 0             -- money and gains below the margin: not saved

/-! ### Short on purpose: each loss opens the gap again, so calls add up to the claim, not to the margin. -/
#guard (a1 (a1 ⟨100, 200⟩ 100 40).1 (a1 ⟨100, 200⟩ 100 40).2.1 40).2.2 +
  (a1 ⟨100, 200⟩ 100 40).2.2 = 80

/-! ## A whole A+ refresh, one position in M, a claim on N, with insurance. In cents. -/

structure Bank where
  (pool insurance lent bps owed : Nat)
def Bank.funds (n : Bank) : Nat := n.pool + min n.insurance ((n.insurance + n.lent) * n.bps / 10000 - n.lent)

structure After where
  (bank : Bank) (claim free lock missing drawn : Nat)

def refresh (free lock loss mm claim : Nat) (n : Bank) : After :=
  let paid := if n.owed ≤ n.funds then claim else 0
  let debt := loss - lock
  let kept := lock - loss
  let lack := mm - min kept mm
  let need := debt + lack - (free + paid)
  let part := min need (min (claim - paid) (n.funds - paid))
  let all := paid + part
  let fromPool := min all n.pool
  let lend := all - fromPool
  let money := free + all
  let more := min lack (money - debt)
  { bank := ⟨n.pool - fromPool, n.insurance - lend, n.lent + lend, n.bps, n.owed - all⟩
    claim := claim - all, free := money - debt - more, lock := min kept mm + more
    missing := debt - money, drawn := part }

-- the issue: lock 50, free 20, loss 140, margin 25; N has 100 and owes 1,100. A+ draws 95, not 70
def first : After := refresh 2000 5000 14000 2500 10000 ⟨10000, 0, 0, 0, 110000⟩
#guard first.drawn = 9500 && first.missing = 0 && first.lock = 2500 && first.bank.pool = 500
#guard first.bank.pool * 100000 / first.bank.owed = 497          -- Carol at resolve: 4.9
#guard (refresh first.free first.lock 0 2500 first.claim first.bank).drawn = 0
-- with a margin of 30 or more the whole claim goes
#guard (refresh 2000 5000 14000 3000 10000 ⟨10000, 0, 0, 0, 110000⟩).bank.pool = 0
-- insurance: N has 40 in the pool, 200 insurance, limit 50%: 55 is lent, inside the limit of 100
def lending : After := refresh 2000 5000 14000 2500 10000 ⟨4000, 20000, 0, 5000, 110000⟩
#guard lending.drawn = 9500 && lending.bank.lent = 5500 && lending.bank.lent ≤ (20000 * 5000 / 10000)
#guard (refresh lending.free lending.lock 0 2500 lending.claim lending.bank).drawn = 0

/-! ## A+ as sentences about refresh and closing -/

variable {op : UInt8} (r : Call op)

/-- What all debts and all locks need beyond the free money. -/
def need : Nat := sum r.debt r.mine + sum r.lacks r.mine - r.free
/-- What this market could pay of the gain that it does not pay in full. -/
def able (l : Rec.Leg) : Nat :=
  if (r.m l).status = STATUS_ACTIVE then min (r.gain l - r.paid l) (funds (r.m l)) else 0
/-- **The part**, older markets first. -/
def part (l : Rec.Leg) : Nat := upTo (able r l) (need r) (sum (able r) (r.older l))
def freeWith : Nat := r.free + sum (part r) r.mine
def missingAfter (l : Rec.Leg) : Nat := r.debt l - (freeWith r - sum r.debt (r.older l))
def spareAfter : Nat := freeWith r - sum r.debt r.mine

/-- **5, new.** A gain is paid in full, or as far as I am short and its market can. -/
def GainsPaidAsFarAsShort : Prop := ∀ {op : UInt8} (r : Call op), r.isRefresh ∨ r.isClose → r.Happened →
  ∀ l' ∈ r.mine', ∃ l ∈ r.mine, l.marketId = l'.marketId ∧ l'.posPnl.toNat = r.gain l - r.paid l - part r l

/-- **8, new.** The pool pays first, insurance only for what the pool lacks. -/
def MarketMoney : Prop := ∀ {op : UInt8} (r : Call op), r.isRefresh ∨ r.isClose → r.Happened → ∀ l ∈ r.mine,
  let m := r.m l; let m' := marketAt r.after l.market; let fromBuffer := min (missingAfter r l) m.buffer.toNat
  let paidIn := r.loss l - missingAfter r l + fromBuffer
  let paid := r.paid l + part r l
  let givenBack := min paidIn m.insFronted.toNat
  let pool := m.realizedPool.toNat + (paidIn - givenBack)
  m'.realizedPool.toNat = pool - paid ∧
  m'.insurance.toNat + (paid - pool) = m.insurance.toNat + givenBack ∧
  m'.insFronted.toNat + givenBack = m.insFronted.toNat + (paid - pool) ∧
  m'.buffer.toNat + fromBuffer = m.buffer.toNat ∧
  m'.totalPosPnl.toNat + l.posPnl.toNat = m.totalPosPnl.toNat + (r.gain l - paid)

/-- **4, new.** The parts fill locks like free money. -/
def Locks : Prop := ∀ {op : UInt8} (r : Call op), r.isRefresh ∨ r.isClose → r.Happened →
  (∀ l' ∈ r.mine', ∃ l ∈ r.mine, l.marketId = l'.marketId ∧
    l'.lockedMm.toNat = r.kept l + min (r.lacks l) (spareAfter r - sum r.lacks (r.older l))) ∧
  r.h'.capital.toNat = spareAfter r - sum r.lacks r.mine

/-- **10 and 11, new.** Broke means: not paid even with the parts. -/
def BrokeAfterParts : Prop := ∀ {op : UInt8} (r : Call op), r.Happened →
  (r.isRefresh → ∀ l ∈ r.mine, missingAfter r l = 0) ∧
  (r.isClose → ∀ l ∈ r.mine, 0 < missingAfter r l → ∀ l' ∈ r.mine', l'.marketId ≠ l.marketId)

/-- **What "up to date" must now say** (trade and takeover ask it): a lock is short only if I have no free money and
    no market can pay any part of an unpaid gain of mine. -/
def NothingToDraw (c : Chain) (p : Pubkey) : Prop :=
  (∀ l ∈ positions c p, l.lockedMm = l.cachedMm) ∨
  ((portfolioAt c p).capital = 0 ∧ ∀ l ∈ positions c p,
    let m := marketAt c l.market
    l.posPnl = 0 ∨ m.status ≠ STATUS_ACTIVE ∨ funds m = 0)

end Percolator.Core.Audit.ShortIsFilled
