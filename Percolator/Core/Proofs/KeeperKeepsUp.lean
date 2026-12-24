import Percolator.Core.Audit.Never
import Percolator.Core.Proofs.LentSteps

/-! # What a late keeper can cost the buffer (percolator-lean#444)

The two sentences are those of the issue, unchanged.

**Goal 1** is put together below from four lemmas.

**Goal 2** is not proved, and its history part is NOT split yet. Below are only the facts about one position and one
price update that a proof needs. The idea: with `d = maxMoveBps` and `r` free updates left, a position of value `v` is
safe while `lock * 10000 ^ r ≥ v * ((10000 + d) ^ r - 10000 ^ r)`. Every price path keeps this, and a lock that is cut to
the new margin still has it. After the free updates, each update takes at most one full step from every unit.
What is missing: the step over all rows of the table (`Headline.BufferPaysOnlyPriceRisk`, `LockStaysWithUnits` and
`PricesMoveOnlyInAPriceUpdate` speak about one call, but none says how the total shortfall of a market changes). -/
set_option autoImplicit false

namespace Percolator.Core.Proofs.KeeperKeepsUp
open LeanSVM LeanSVM.Verify Percolator Percolator.Core
open Percolator.Core.Audit Percolator.Core.Audit.Positions Percolator.Core.Audit.Headline

open Classical in
/-- The unpaid gains of `p` that hold off a takeover: in active markets with a young price. -/
noncomputable def gains (c : Chain) (p : Pubkey) : Nat := ((positions c p).map fun l =>
  if (marketAt c l.market).status = STATUS_ACTIVE ∧ Young c (marketAt c l.market) then l.posPnl.toNat else 0).sum

/-- Nobody could take over the position `l` of `p`: its lock is full, or all money and gains cover all margins and what
only this position can use covers three fifths of its margin. -/
def Safe (c : Chain) (p : Pubkey) (l : Rec.Leg) : Prop := let m := marketAt c l.market
  mm l m ≤ l.lockedMm.toNat ∨ (marginNow c p ≤ money c p + gains c p ∧
    mm l m * 3 ≤ ((portfolioAt c p).capital.toNat + l.lockedMm.toNat + l.posPnl.toNat) * 5)

/-- **The keeper was here**: EVERY portfolio is refreshed, the losers' too, and nothing is left to take over in an
active market. -/
def Kept (c : Chain) (pid dex : Pubkey) : Prop := ∀ p, PortfolioOf c pid dex p → UpToDate c p ∧
  ∀ l ∈ sided c p, (marketAt c l.market).status = STATUS_ACTIVE → Safe c p l

/-- No active market owes a gain. -/
def GainsPaid (c : Chain) (pid dex : Pubkey) : Prop := ∀ p, PortfolioOf c pid dex p →
  ∀ l ∈ positions c p, (marketAt c l.market).status = STATUS_ACTIVE → l.posPnl = 0

/-- The buffer's key signs nothing in this history. -/
def KeySignsNothing (key : Pubkey) (es : List TxEntry) : Prop :=
  ∀ metas sg data calls, .ours metas sg data calls ∈ es → key ∉ sg

/-- What the larger side of the market is worth at the mark. -/
def sideValue (m : Rec.Market) : Nat :=
  max m.rawBasisLong.toNat m.rawBasisShort.toNat * m.markPrice.toNat / POS_SCALE.toNat + 1

/-- One step; whenever the market `k` gets a price, its larger side is worth at most `value`. -/
def StepWithin (dep : Deployment) (k : Pubkey) (value : Nat) (a : Chain) (e : TxEntry) (b : Chain) : Prop :=
  EntryStep dep a e b ∧ (UpdatesPrice k e → sideValue (marketAt a k) ≤ value)

/-- A full margin pays for `n` updates, each of them a full move and each on top of the one before. -/
def MarginPays (m : Rec.Market) (n : Nat) : Prop :=
  (10000 + m.maxMoveBps.toNat) ^ n * 10000 ≤ (10000 + m.mmBps.toNat) * 10000 ^ n

/-- **1. After a visit of the keeper no active market owes a gain.** So every lock is full then. -/
def AVisitPaysEveryGain : Prop := ∀ (dep : Deployment) (dex : Pubkey) (c : Chain),
  Reached Percolator.Core.program dep c → DexOf c dep.progId dex →
  (∀ k, MarketOf c dep.progId dex k → ReachedWithLossesInFull dep dex k c) →
  Kept c dep.progId dex → GainsPaid c dep.progId dex

/-- **2. What a late keeper can cost the buffer.** After a visit, the first `free` price updates of a market cost its
buffer nothing, if a margin pays for that many. Every later one, until the keeper is back, costs it at most
`maxMoveBps` of the value of the larger side. A market takes at most one update in a slot, so this is also the most
that a slot can cost. All this whatever anybody else does, and however the other markets move.
Rounding can add eight of the smallest units for each instruction. No side of the market was cut before the visit. -/
def LatenessBoundsTheLoss : Prop :=
  ∀ (dep : Deployment) (dex k : Pubkey) (c c' : Chain) (es : List TxEntry) (free value : Nat),
  Reached Percolator.Core.program dep c → DexOf c dep.progId dex → MarketOf c dep.progId dex k →
  Kept c dep.progId dex → GainsPaid c dep.progId dex →
  let m := marketAt c k
  m.oiLong = m.rawBasisLong → m.oiShort = m.rawBasisShort → MarginPays m free →
  HistoryPath (StepWithin dep k value) c es c' → KeySignsNothing m.bufferAuth es →
  MarketOf c' dep.progId dex k → (marketAt c' k).marketId = m.marketId → (marketAt c' k).status ≠ STATUS_RESOLVED →
  let late := (es.filter (UpdatesPrice k)).length - free
  m.buffer.toNat ≤ (marketAt c' k).buffer.toNat + late * (value * m.maxMoveBps.toNat / 10000 + 1) + 8 * es.length

/-- With 2.5% margin and moves of at most 0.05%, 49 updates are free, and not 50. -/
example (m : Rec.Market) (h : m.mmBps = 250) (h' : m.maxMoveBps = 5) : MarginPays m 49 ∧ ¬ MarginPays m 50 := by
  unfold MarginPays; rw [h, h']; decide

/-! ## Goal 1 -/

/-- On a way where every loss fits, the market's money covers what is owed and not yet booked. -/
theorem owes_history (dep : Deployment) (dex k : Pubkey) (c : Chain)
    (way : ReachedWithLossesInFull dep dex k c) : Proofs.Lent.Owes c dep.progId dex k :=
  (Proofs.Lent.owes_reached Proofs.Lent.lentOpSteps way).2

/-- A settled portfolio has nothing left to book in any market. -/
theorem nothing_due (c : Chain) (p k : Pubkey) (settled : Settled c p) : Proofs.Lent.due c p k = 0 := by
  sorry

/-- When nothing is left to book, the pool alone holds every gain that is owed. -/
theorem owed_in_pool (c : Chain) (pid dex k : Pubkey) (bal : Proofs.Lent.Balanced c pid dex k)
    (none : ∀ p, PortfolioOf c pid dex p → Proofs.Lent.due c p k = 0) :
    (marketAt c k).totalPosPnl.toNat ≤ (marketAt c k).realizedPool.toNat := by
  sorry

/-- An up to date portfolio has no unpaid gain in an active market whose pool holds all that it owes. -/
theorem gain_is_paid (c : Chain) (p : Pubkey) (l : Rec.Leg) (fresh : UpToDate c p) (mine : l ∈ positions c p)
    (active : (marketAt c l.market).status = STATUS_ACTIVE)
    (held : (marketAt c l.market).totalPosPnl.toNat ≤ (marketAt c l.market).realizedPool.toNat) : l.posPnl = 0 := by
  sorry

theorem aVisitPaysEveryGain : AVisitPaysEveryGain := by
  intro dep dex c reached _ ways kept p isP l mine active
  have sane := (Proofs.Never.reached_sane Proofs.Never.opsStep reached).2 dex
  have market : MarketOf c dep.progId dex l.market := ((sane.2.1 p isP).2.2.2 l mine).1
  have bal := owes_history dep dex l.market c (ways _ market) market active
  have held := owed_in_pool c dep.progId dex l.market bal
    (fun q isQ => nothing_due c q l.market (kept q isQ).1.1)
  exact gain_is_paid c p l (kept p isP).1 mine active held

/-! ## Goal 2: facts for one position and one update -/

/-- At the visit every lock in an active market is full. -/
theorem lock_full_at_visit (c : Chain) (pid dex p : Pubkey) (sane : Sane c pid dex) (isP : PortfolioOf c pid dex p)
    (kept : Kept c pid dex) (paid : GainsPaid c pid dex) (l : Rec.Leg) (mine : l ∈ sided c p)
    (active : (marketAt c l.market).status = STATUS_ACTIVE) : mm l (marketAt c l.market) ≤ l.lockedMm.toNat := by
  sorry

/-- One price update, from `p` to `p'`: a lock that pays for `r + 1` updates, less the loss, pays for `r` updates. -/
theorem room_after_update (d r lock loss p p' : Nat) (up : p' * 10000 ≤ p * (10000 + d))
    (lost : loss * 10000 ≤ p * d)
    (room : p * ((10000 + d) ^ (r + 1) - 10000 ^ (r + 1)) ≤ lock * 10000 ^ (r + 1)) :
    p' * ((10000 + d) ^ r - 10000 ^ r) ≤ (lock - loss) * 10000 ^ r := by
  sorry

/-- A full margin at any price pays for any number of updates up to `free`. -/
theorem room_of_full_margin (d margin free r lock p : Nat) (pays : (10000 + d) ^ free * 10000 ≤
      (10000 + margin) * 10000 ^ free) (within : r ≤ free) (full : p * margin ≤ lock * 10000) :
    p * ((10000 + d) ^ r - 10000 ^ r) ≤ lock * 10000 ^ r := by
  sorry

/-- A paying side's index falls by at most the full step per unit, whether the side is cut or not. -/
theorem index_falls_at_most_step (raw oi k rem step : Int) (some : 0 < raw) (cut : oi ≤ raw) (left : 0 ≤ rem)
    (size : 0 ≤ step) : k - step ≤ (raw * k + rem - oi * step) / raw := by
  sorry

/-- What one late update takes from a whole side is within the allowance of the sentence. -/
theorem late_allowance (raw price budget d value : Nat) (side : raw * price / 1000000 + 1 ≤ value)
    (move : budget * 10000 ≤ price * d) : raw * budget ≤ (value * d / 10000 + 1) * 1000000 := by
  sorry

theorem latenessBoundsTheLoss : LatenessBoundsTheLoss := by
  sorry

end Percolator.Core.Proofs.KeeperKeepsUp
