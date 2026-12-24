import Percolator.Core.Audit.Portfolio

/-! DRAFT for percolator-lean#398, variant S. Text of a promise only: no program, no proofs. -/
namespace Percolator.Core.Audit.Surplus
open LeanSVM LeanSVM.Verify Percolator Percolator.Core Percolator.Core.Audit.Positions
open Percolator.Core.Audit.PortfolioText

/-- What is paid of a booked gain: all of it if the market can pay all it owes (today's rule, insurance lent as
    today), otherwise what the POOL holds beyond everything that is owed to the others. -/
def paid (gain owed pool funds : Nat) : Nat := if owed ≤ funds then gain else gain - (owed - pool)
/-- The other form, where the partial payment may also lend insurance. -/
def paidLending (gain owed funds : Nat) : Nat := gain - (owed - funds)

/-! ## The issue: the others are owed 1,000, N has 100 -/
#guard paid 100 1100 100 100 = 0

/-! ## A second refresh pays nothing, and neither form moves the shortfall -/
#guard paid 100 100 60 60 = 60 && paid 40 40 0 0 = 0
#guard paid 100 200 160 160 = 60 && paid 40 140 100 100 = 0
def noSecond : Bool := (List.range 40).all fun gain => (List.range 40).all fun others => (List.range 40).all fun pool =>
  (List.range 10).all fun lend =>
    let owed := gain + others
    let p := paid gain owed pool (pool + lend)
    p == 0 || paid (gain - p) (owed - p) (pool - p) (pool + lend - p) == 0
#guard noSecond

/-! ## Carol and Tom: booked 100 each, the pool has 160, the losers pay nothing more. In cents. -/
def share (claim owed pool : Nat) : Nat := claim * pool / owed
#guard share 10000 20000 16000 = 8000                                          -- today, each
#guard paid 10000 20000 16000 16000 = 6000                                     -- Tom first
#guard paid 10000 14000 10000 10000 = 6000                                     -- then Carol gets the same
#guard 6000 + share 4000 8000 4000 = 8000                                      -- both refreshed: as today
#guard share 10000 14000 10000 = 7142 && 6000 + share 4000 14000 10000 = 8857  -- Carol never refreshed
-- a winner smaller than the shortfall: Tom is owed 1,000, Carol 1, the pool has 961
#guard share 100 100100 96100 = 96                                             -- Carol today
#guard paid 100000 100100 96100 96100 = 96000 && paid 100 4100 100 100 = 0 && share 100 4100 100 = 2
-- splitting a claim over two portfolios only hurts: each part leaves the whole shortfall behind
#guard paid 5000 20000 16000 16000 + paid 5000 19000 15000 15000 = 2000
-- a winner who is not booked yet is not seen: pool 60, Tom takes all of it (today: nothing)
#guard paid 10000 10000 6000 6000 = 6000

/-! ## The price moves for 10 updates. Tom gains 100 at each, 10 from each of 10 losers; 3 losers are refreshed per
update, in turn, then Tom. No insurance. -/
structure Story where
  (unbooked : List Nat) (pool unpaid got worstLag : Nat)
def step (partly : Bool) (s : Story) (t : Nat) : Story :=
  let due := s.unbooked.map (· + 10)
  let turn := [3 * t % 10, (3 * t + 1) % 10, (3 * t + 2) % 10]
  let paidIn := (turn.map fun i => due.getD i 0).sum
  let left := due.zipIdx.map fun (d, i) => if turn.contains i then 0 else d
  let unpaid := s.unpaid + 100
  let pool := s.pool + paidIn
  let p := if unpaid ≤ pool then unpaid else if partly then paid unpaid unpaid pool pool else 0
  { unbooked := left, pool := pool - p, unpaid := unpaid - p, got := s.got + p,
    worstLag := max s.worstLag (unpaid - pool) }
def story (partly : Bool) : Story :=
  (List.range 10).foldl (step partly) ⟨List.replicate 10 0, 0, 0, 0, 0⟩
#guard (story false).got = 0
#guard (story true).got = 880
-- today pays all the same if the market may lend at least the lag
#guard (story false).worstLag = 120 && (story true).worstLag = 120

/-! ## The sentences, on the words of the refresh page -/
variable {op : UInt8} (r : Call op)
/-- Replaces `Call.paid`. -/
def paidS (l : Rec.Leg) : Nat :=
  let m := r.m l
  if m.status = STATUS_ACTIVE then
    paid (r.gain l) (m.totalPosPnl.toNat - l.posPnl.toNat + r.gain l) m.realizedPool.toNat (funds m)
  else 0
/-- **5, new.** -/
def GainsPaidAsFarAsThePoolReaches : Prop := ∀ {op : UInt8} (r : Call op), r.isRefresh ∨ r.isClose → r.Happened →
  ∀ l' ∈ r.mine', ∃ l ∈ r.mine, l.marketId = l'.marketId ∧ l'.posPnl.toNat = r.gain l - paidS r l
/-- **In `UpToDate`**, for `l.posPnl = 0 ∨ ¬ CanPay m`: a refresh would pay nothing of this gain. -/
def NothingToPay (m : Rec.Market) (l : Rec.Leg) : Prop :=
  l.posPnl = 0 ∨ m.status ≠ STATUS_ACTIVE ∨ (¬ CanPay m ∧ m.realizedPool.toNat + l.posPnl.toNat ≤ m.totalPosPnl.toNat)

end Percolator.Core.Audit.Surplus
