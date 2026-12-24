import Percolator.Core.Audit.Never
import Percolator.Core.Proofs.BufferRows
import Percolator.Core.Proofs.LentSteps
import Percolator.Core.Proofs.RowTables

/-! # Each price update costs a market's buffer at most one step (percolator-lean#444, goal 2)

One measure carries it: what the positions of the market owe beyond their own unpaid gain and locked money (`short`).
A price update raises it by at most one step of the larger side. Every other call leaves each portfolio's part or makes
it smaller, and the buffer pays only out of it. So measure plus what the buffer has paid stays below the allowance. -/
set_option autoImplicit false

namespace Percolator.Core.Proofs.LateKeeper
open LeanSVM LeanSVM.Verify Percolator Percolator.Core
open Percolator.Core.Audit Percolator.Core.Audit.Positions Percolator.Core.Audit.Headline
open Percolator.Core.Proofs.Lent (held open_)
open Percolator.Core.Proofs.Never (path_append)

/-- The buffer's key signs nothing in this history. -/
def KeySignsNothing (key : Pubkey) (es : List TxEntry) : Prop :=
  ∀ metas sg data calls, .ours metas sg data calls ∈ es → key ∉ sg

/-- What the larger side of the market is worth at the mark. -/
def sideValue (m : Rec.Market) : Nat :=
  max m.rawBasisLong.toNat m.rawBasisShort.toNat * m.markPrice.toNat / POS_SCALE.toNat + 1

/-- One step; whenever the market `k` gets a price, its larger side is worth at most `value`. -/
def StepWithin (dep : Deployment) (k : Pubkey) (value : Nat) (a : Chain) (e : TxEntry) (b : Chain) : Prop :=
  EntryStep dep a e b ∧ (UpdatesPrice k e → sideValue (marketAt a k) ≤ value)

/-- The most that one price update takes from a side that is worth `value`. -/
def oneStep (value : Nat) (m : Rec.Market) : Nat := value * m.maxMoveBps.toNat / 10000 + 1

/-- **Each price update costs the buffer at most one step.** Start where no position of the market owes more than its
unpaid gain and locked money. Then, whatever anybody does or leaves undone. -/
def OneStepPerUpdate : Prop :=
  ∀ (dep : Deployment) (dex k : Pubkey) (c c' : Chain) (es : List TxEntry) (value : Nat),
  Reached Percolator.Core.program dep c → MarketOf c dep.progId dex k →
  (∀ p, PortfolioOf c dep.progId dex p → shortIn c k p = 0) →
  let m := marketAt c k
  HistoryPath (StepWithin dep k value) c es c' → KeySignsNothing m.bufferAuth es →
  MarketOf c' dep.progId dex k → (marketAt c' k).marketId = m.marketId → (marketAt c' k).status ≠ STATUS_RESOLVED →
  m.buffer.toNat ≤ (marketAt c' k).buffer.toNat + (es.filter (UpdatesPrice k)).length * oneStep value m + es.length

/-! ## The measure -/

/-- Amounts are counted in `scale` parts of the smallest unit, so that nothing is rounded. -/
def scale : Int := (POS_SCALE.toNat * K_SCALE.toNat : Nat)

/-- What one position owes beyond its own unpaid gain and locked money, scaled. As in `resultOf`, a loss counts up to
what one booking takes. -/
def owes (m : Rec.Market) (l : Rec.Leg) : Int :=
  max 0 (min (-(open_ m l)) ((Positions.most : Int) * scale) - (l.posPnl.toNat + l.lockedMm.toNat : Nat) * scale)

def short (c : Chain) (k p : Pubkey) : Int := ((held c p k).map (owes (marketAt c k))).sum

/-- **The invariant**: what all portfolios of the DEX are short, and what the buffer has paid since it held `start`,
is at most `allowed`. -/
def Within (c : Chain) (pid dex k : Pubkey) (start allowed : Nat) : Prop :=
  ∀ ps : List Pubkey, ps.Nodup → (∀ p ∈ ps, PortfolioOf c pid dex p) →
    (ps.map (short c k)).sum + ((start : Int) - (marketAt c k).buffer.toNat) * scale ≤ (allowed : Int) * scale

/-- One step of the program in which the market `k` stays the same market and is not resolved. -/
structure Step (dep : Deployment) (dex k : Pubkey) (a : Chain) (e : TxEntry) (b : Chain) : Prop where
  reached : Reached Percolator.Core.program dep a
  step : EntryStep dep a e b
  before : MarketOf a dep.progId dex k
  after : MarketOf b dep.progId dex k
  same : (marketAt b k).marketId = (marketAt a k).marketId
  open_yet : (marketAt b k).status ≠ STATUS_RESOLVED

/-! ## Lemmas -/

/-- A market that is there before and after a history was there all the way, and its status only moved forward. -/
theorem still_there (dep : Deployment) (dex k : Pubkey) (c a c' : Chain) (es fs : List TxEntry)
    (reached : Reached Percolator.Core.program dep c) (one : HistoryPath (EntryStep dep) c es a)
    (two : HistoryPath (EntryStep dep) a fs c') (at_ : MarketOf c dep.progId dex k)
    (end_ : MarketOf c' dep.progId dex k) (same : (marketAt c' k).marketId = (marketAt c k).marketId)
    (open_yet : (marketAt c' k).status ≠ STATUS_RESOLVED) :
    MarketOf a dep.progId dex k ∧ (marketAt a k).marketId = (marketAt c k).marketId ∧
    (marketAt a k).status ≠ STATUS_RESOLVED ∧ (marketAt a k).maxMoveBps = (marketAt c k).maxMoveBps ∧
    (marketAt a k).bufferAuth = (marketAt c k).bufferAuth := by
  sorry

/-- A step that is not a price update leaves the indices of an active market, and a winding one keeps them too. -/
theorem index_stays (dep : Deployment) (dex k : Pubkey) (a b : Chain) (e : TxEntry) (s : Step dep dex k a e b)
    (quiet : ¬ UpdatesPrice k e) (side : UInt8) : index (marketAt b k) side = index (marketAt a k) side := by
  sorry

/-- A price update changes no portfolio and not the buffer. -/
theorem price_leaves (dep : Deployment) (dex k : Pubkey) (a b : Chain) (e : TxEntry) (s : Step dep dex k a e b)
    (price : UpdatesPrice k e) (p : Pubkey) (there : PortfolioOf b dep.progId dex p) :
    PortfolioOf a dep.progId dex p ∧ held b p k = held a p k ∧
    (marketAt b k).buffer = (marketAt a k).buffer := by
  sorry

/-- In one price update a unit of either side loses at most the full step, cut side or not. A side that nobody holds
is left out: its price may jump. -/
theorem price_index (dep : Deployment) (dex k : Pubkey) (a b : Chain) (e : TxEntry) (s : Step dep dex k a e b)
    (price : UpdatesPrice k e) (side : UInt8) (units : Nat)
    (some : units ≤ (if side = SIDE_LONG then (marketAt a k).rawBasisLong else (marketAt a k).rawBasisShort).toNat) :
    (units : Int) * ((index (marketAt a k) side).toNat - (index (marketAt b k) side).toNat) ≤
      units * ((marketAt a k).markPrice.toNat * (marketAt a k).maxMoveBps.toNat / 10000 * K_SCALE.toNat : Nat) := by
  sorry

/-- When each unit of a side loses at most `fall` of the index, all portfolios together lose at most `fall` for every
unit that the market counts, on the one side that falls. -/
theorem sides_sum (dep : Deployment) (dex k : Pubkey) (a : Chain) (reached : Reached Percolator.Core.program dep a)
    (market : MarketOf a dep.progId dex k) (ps : List Pubkey) (once : ps.Nodup)
    (all : ∀ p ∈ ps, PortfolioOf a dep.progId dex p) (now : Rec.Market) (fall : Nat)
    (lost : ∀ side units, units ≤ (if side = SIDE_LONG then (marketAt a k).rawBasisLong
        else (marketAt a k).rawBasisShort).toNat →
      (units : Int) * ((index (marketAt a k) side).toNat - (index now side).toNat) ≤ units * (fall : Int))
    (one_side : (index (marketAt a k) SIDE_LONG).toNat ≤ (index now SIDE_LONG).toNat ∨
      (index (marketAt a k) SIDE_SHORT).toNat ≤ (index now SIDE_SHORT).toNat) :
    (ps.map fun p => ((held a p k).map (owes now)).sum).sum ≤ (ps.map (short a k)).sum +
      (max (marketAt a k).rawBasisLong.toNat (marketAt a k).rawBasisShort.toNat : Nat) * (fall : Int) := by
  sorry

/-- A price moves the two sides against each other. -/
theorem one_side_falls (dep : Deployment) (dex k : Pubkey) (a b : Chain) (e : TxEntry) (s : Step dep dex k a e b)
    (price : UpdatesPrice k e) :
    (index (marketAt a k) SIDE_LONG).toNat ≤ (index (marketAt b k) SIDE_LONG).toNat ∨
    (index (marketAt a k) SIDE_SHORT).toNat ≤ (index (marketAt b k) SIDE_SHORT).toNat := by
  sorry

/-- The full step of a whole side is within the allowance for one update. -/
theorem step_fits (raw price move value : Nat) (side : raw * price / 1000000 + 1 ≤ value) :
    raw * (price * move / 10000 * 10000) ≤ (value * move / 10000 + 1) * 10000000000 := by
  sorry

/-- Refresh and closing: the portfolio of the call is settled afterwards, and every other one is as before. -/
theorem settles_by_portfolio (dep : Deployment) (dex k : Pubkey) (a b : Chain) (metas : List TxAccMeta)
    (sg : List Pubkey) (data : ByteArray) (calls : List CpiCall)
    (s : Step dep dex k a (.ours metas sg data calls) b)
    (op : byteArrayRead data 0 = IxOp.refreshLeg ∨ byteArrayRead data 0 = IxOp.liquidate)
    (p : Pubkey) (there : PortfolioOf b dep.progId dex p) :
    PortfolioOf a dep.progId dex p ∧ ∀ l ∈ held b p k, l ∈ held a p k ∨ l.entryK = index (marketAt b k) l.side := by
  sorry

/-- The three trades and the takeover: a position that changed is settled. -/
theorem settles_by_trade (dep : Deployment) (dex k : Pubkey) (a b : Chain) (metas : List TxAccMeta)
    (sg : List Pubkey) (data : ByteArray) (calls : List CpiCall)
    (s : Step dep dex k a (.ours metas sg data calls) b)
    (op : byteArrayRead data 0 ∈ [IxOp.trade, IxOp.tradeWithMatcher, IxOp.takeover])
    (p : Pubkey) (there : PortfolioOf b dep.progId dex p) :
    PortfolioOf a dep.progId dex p ∧ ∀ l ∈ held b p k, l ∈ held a p k ∨ l.entryK = index (marketAt b k) l.side := by
  sorry

/-- All other rows: no position appears or changes. New portfolios are empty. -/
theorem settles_by_rest (dep : Deployment) (dex k : Pubkey) (a b : Chain) (metas : List TxAccMeta)
    (sg : List Pubkey) (data : ByteArray) (calls : List CpiCall)
    (s : Step dep dex k a (.ours metas sg data calls) b)
    (op : byteArrayRead data 0 ∉ [IxOp.refreshLeg, IxOp.liquidate, IxOp.trade,
      IxOp.tradeWithMatcher, IxOp.takeover, IxOp.updateOracle])
    (p : Pubkey) (there : PortfolioOf b dep.progId dex p) :
    held b p k = [] ∨ PortfolioOf a dep.progId dex p ∧ ∀ l ∈ held b p k, l ∈ held a p k := by
  sorry

/-- A step that is no instruction of the program changes no position and no buffer. -/
theorem settles_by_others (dep : Deployment) (dex k : Pubkey) (a b : Chain) (other : Pubkey)
    (s : Step dep dex k a (.other other) b) (p : Pubkey) (there : PortfolioOf b dep.progId dex p) :
    PortfolioOf a dep.progId dex p ∧ held b p k = held a p k ∧ (marketAt b k).buffer = (marketAt a k).buffer := by
  sorry

/-- The buffer falls only when a position is closed, unless its key signs. -/
theorem buffer_stands (dep : Deployment) (dex k : Pubkey) (a b : Chain) (metas : List TxAccMeta)
    (sg : List Pubkey) (data : ByteArray) (calls : List CpiCall)
    (s : Step dep dex k a (.ours metas sg data calls) b) (key : (marketAt a k).bufferAuth ∉ sg)
    (op : byteArrayRead data 0 ≠ IxOp.liquidate) : (marketAt a k).buffer ≤ (marketAt b k).buffer := by
  sorry

/-- A closing takes from the buffer no more than one portfolio owes beyond its own money, rounded up, and afterwards
that portfolio owes nothing. -/
theorem closing_pays (dep : Deployment) (dex k : Pubkey) (a b : Chain) (metas : List TxAccMeta)
    (sg : List Pubkey) (data : ByteArray) (calls : List CpiCall)
    (s : Step dep dex k a (.ours metas sg data calls) b) (key : (marketAt a k).bufferAuth ∉ sg)
    (op : byteArrayRead data 0 = IxOp.liquidate) : (marketAt a k).buffer ≤ (marketAt b k).buffer ∨
    ∃ p, PortfolioOf a dep.progId dex p ∧ PortfolioOf b dep.progId dex p ∧ short b k p = 0 ∧
      (((marketAt a k).buffer.toNat : Int) - (marketAt b k).buffer.toNat) * scale ≤ short a k p + scale := by
  sorry

/-- Time passes, or empty accounts are removed: the invariant stays. -/
theorem within_quiet (dep : Deployment) (dex k : Pubkey) (a b : Chain) (start allowed : Nat)
    (reached : Reached Percolator.Core.program dep a) (market : MarketOf a dep.progId dex k)
    (still : b = reapZeroLamportAccounts a ∨ (a.slot.toNat ≤ b.slot.toNat ∧ b.accts = a.accts))
    (now : MarketOf b dep.progId dex k) (within : Within a dep.progId dex k start allowed) :
    Within b dep.progId dex k start allowed := by
  sorry

/-- A position that is settled owes nothing. -/
theorem settled_owes_nothing (m : Rec.Market) (l : Rec.Leg) (settled : l.entryK = index m l.side) : owes m l = 0 := by
  sorry

/-- At the start: nothing beyond own money, rounded up to whole units, is nothing at all. -/
theorem short_at_start (dep : Deployment) (dex k p : Pubkey) (c : Chain)
    (reached : Reached Percolator.Core.program dep c) (there : PortfolioOf c dep.progId dex p)
    (none : shortIn c k p = 0) : short c k p = 0 := by
  sorry

/-! ## The sentence -/

/-- A call that is no price update keeps the invariant, with one unit more for its rounding. -/
theorem within_call (dep : Deployment) (dex k : Pubkey) (a b : Chain) (metas : List TxAccMeta)
    (sg : List Pubkey) (data : ByteArray) (calls : List CpiCall) (start allowed : Nat)
    (s : Step dep dex k a (.ours metas sg data calls) b) (key : (marketAt a k).bufferAuth ∉ sg)
    (quiet : ¬ UpdatesPrice k (.ours metas sg data calls)) (within : Within a dep.progId dex k start allowed) :
    Within b dep.progId dex k start (allowed + 1) := by
  sorry

/-- A step that is no instruction of the program keeps the invariant. -/
theorem within_other (dep : Deployment) (dex k : Pubkey) (a b : Chain) (other : Pubkey) (start allowed : Nat)
    (s : Step dep dex k a (.other other) b) (within : Within a dep.progId dex k start allowed) :
    Within b dep.progId dex k start (allowed + 1) := by
  sorry

/-- A price update adds at most one step. -/
theorem within_price (dep : Deployment) (dex k : Pubkey) (a b : Chain) (e : TxEntry) (start allowed value : Nat)
    (s : Step dep dex k a e b) (price : UpdatesPrice k e) (worth : sideValue (marketAt a k) ≤ value)
    (within : Within a dep.progId dex k start allowed) :
    Within b dep.progId dex k start (allowed + oneStep value (marketAt a k)) := by
  sorry

theorem oneStepPerUpdate : OneStepPerUpdate := by
  intro dep dex k c c' es value reached market none m path keys end_ sameId open_
  have plain : ∀ {a b fs}, HistoryPath (StepWithin dep k value) a fs b → HistoryPath (EntryStep dep) a fs b := by
    intro a b fs h
    induction h with
    | nil => exact .nil _
    | entry step _ ih => exact .entry step.1 ih
    | reap _ ih => exact .reap ih
    | time slot accts _ ih => exact .time slot accts ih
  suffices run : ∀ a fs b, HistoryPath (StepWithin dep k value) a fs b → b = c' →
      ∀ gone, HistoryPath (EntryStep dep) c gone a → (∀ e ∈ fs, e ∈ es) → ∀ allowed,
      Within a dep.progId dex k m.buffer.toNat allowed →
      Within b dep.progId dex k m.buffer.toNat
        (allowed + (fs.filter (UpdatesPrice k)).length * oneStep value m + fs.length) by
    have start : Within c dep.progId dex k m.buffer.toNat 0 := by
      intro ps once all
      have zero : (ps.map (short c k)).sum = 0 :=
        Proofs.Lent.sum_zero _ _ fun p here => short_at_start dep dex k p c reached (all p here) (none p (all p here))
      rw [zero]
      change 0 + ((m.buffer.toNat : Int) - m.buffer.toNat) * scale ≤ (0 : Int) * scale
      rw [Int.sub_self]
      simp
    have last := run c es c' path rfl [] (.nil _) (fun _ h => h) 0 start [] List.nodup_nil (by simp)
    simp only [List.map_nil, List.sum_nil, Int.zero_add, Nat.zero_add] at last
    have pos : (0 : Int) < scale := by decide
    have := Int.le_of_mul_le_mul_right last pos
    omega
  intro a fs b path
  induction path with
  | nil => intro _ _ _ _ allowed within; simpa using within
  | @entry a mid b e fs one rest ih =>
    intro isEnd gone before inside allowed within
    have reachedA : Reached Percolator.Core.program dep a := by
      obtain ⟨entry, ne, c₀, history, fresh, old⟩ := reached
      exact ⟨entry, ne, c₀, _, fresh, path_append old before⟩
    have thereA := still_there dep dex k c a c' gone _ reached before (plain (isEnd ▸ HistoryPath.entry one rest))
      market end_ sameId open_
    have after : HistoryPath (EntryStep dep) c (gone ++ [e]) mid := path_append before (.entry one.1 (.nil _))
    have thereB := still_there dep dex k c mid c' _ _ reached after (plain (isEnd ▸ rest)) market end_ sameId open_
    have s : Step dep dex k a e mid := ⟨reachedA, one.1, thereA.1, thereB.1, thereB.2.1.trans thereA.2.1.symm,
      thereB.2.2.1⟩
    have size : oneStep value (marketAt a k) = oneStep value m := by
      unfold oneStep
      rw [thereA.2.2.2.1]
    have next : Within mid dep.progId dex k m.buffer.toNat
        (allowed + (if UpdatesPrice k e then oneStep value m else 0) + 1) := by
      by_cases price : UpdatesPrice k e
      · rw [if_pos price]
        have := within_price dep dex k a mid e _ allowed value s price (one.2 price) within
        rw [size] at this
        intro ps once all
        exact Int.le_trans (this ps once all) (Int.mul_le_mul_of_nonneg_right (by omega) (by decide))
      · rw [if_neg price, Nat.add_zero]
        cases e with
        | ours metas sg data calls =>
          have key : (marketAt a k).bufferAuth ∉ sg := by
            rw [thereA.2.2.2.2]
            exact keys metas sg data calls (inside _ List.mem_cons_self)
          exact within_call dep dex k a mid metas sg data calls _ _ s key price within
        | other other => exact within_other dep dex k a mid other _ _ s within
    have done := ih isEnd _ after (fun x h => inside x (List.mem_cons_of_mem _ h)) _ next
    intro ps once all
    refine Int.le_trans (done ps once all) (Int.mul_le_mul_of_nonneg_right (Int.ofNat_le.mpr ?_) (by decide))
    rw [List.filter_cons]
    split <;> simp [Nat.add_mul] <;> omega
  | @reap a b fs rest ih =>
    intro isEnd gone before inside allowed within
    have reachedA : Reached Percolator.Core.program dep a := by
      obtain ⟨entry, ne, c₀, history, fresh, old⟩ := reached
      exact ⟨entry, ne, c₀, _, fresh, path_append old before⟩
    have after : HistoryPath (EntryStep dep) c gone (reapZeroLamportAccounts a) := by
      simpa using path_append before (.reap (.nil _))
    have thereA := still_there dep dex k c a c' gone _ reached before (plain (isEnd ▸ HistoryPath.reap rest))
      market end_ sameId open_
    have thereB := still_there dep dex k c _ c' gone _ reached after (plain (isEnd ▸ rest)) market end_ sameId open_
    exact ih isEnd gone after inside allowed
      (within_quiet dep dex k a _ _ _ reachedA thereA.1 (.inl rfl) thereB.1 within)
  | @time a mid b fs slot accts rest ih =>
    intro isEnd gone before inside allowed within
    have reachedA : Reached Percolator.Core.program dep a := by
      obtain ⟨entry, ne, c₀, history, fresh, old⟩ := reached
      exact ⟨entry, ne, c₀, _, fresh, path_append old before⟩
    have after : HistoryPath (EntryStep dep) c gone mid := by
      simpa using path_append before (.time slot accts (.nil _))
    have thereA := still_there dep dex k c a c' gone _ reached before (plain (isEnd ▸ HistoryPath.time slot accts rest))
      market end_ sameId open_
    have thereB := still_there dep dex k c mid c' gone _ reached after (plain (isEnd ▸ rest)) market end_ sameId open_
    exact ih isEnd gone after inside allowed
      (within_quiet dep dex k a _ _ _ reachedA thereA.1 (.inr ⟨slot, accts⟩) thereB.1 within)

end Percolator.Core.Proofs.LateKeeper
