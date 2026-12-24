import Percolator.Core.Audit.Portfolio
import Percolator.Core.Audit.Resolve
import Percolator.Core.Audit.Takeover
import Percolator.Core.Audit.TradeOp11

/-! The three old promises of `PromiseCoreBackwardSafety`, restated over the new calls, from the new pages alone.

1. Who opens, or takes a position over from the other, has the initial margin afterwards (`handleTrade_bothIm`).
2. A trader whose remaining position is covered is not taken over again
   (`handleLiquidate_partial_second_errors_of_post`).
3. A claim pays exactly the gain at the fixed ratio, once (`handleClaimResolved_exact_payout`).

Every sentence that is used is a hypothesis.

Old theorems of PromiseCoreBackwardSafety. A name without a file is in this one, `X.y` is in `X.lean`.
- handleTrade_bothIm: opened_both, handed_over
- handleLiquidate_partial_second_errors_of_post: not_twice, settled_refused
- handleClaimResolved_exact_payout: claim_exact, claim_once
- nettedOpen_bothIm: helper: used only by tradeNettedCore_flip_bothIm
- nettedHandOff_im: helper: used only by tradeNettedCore_flip_bothIm
- tradeNettedCore_flip_bothIm: opened_both, handed_over
- settle_noop: helper: used only by handleLiquidate_partial_second_errors_of_post
-/
set_option autoImplicit false

namespace OldFromNewBackward
open LeanSVM LeanSVM.Verify Percolator Percolator.Core Percolator.Core.Audit Percolator.Core.Audit.Positions

/-! ### 1. Turning a position around -/
section Flip
open Percolator.Core.Audit.TradeText

def HasInitialMargin (d : Deal) (p : Pubkey) : Prop :=
  (initialMargins d.after p : Int) ≤ cash d.after p + credit d.after p

/-- `BothIm`: what is left of the quantity after closing and handing over is opened, and both have the margin. -/
theorem opened_both (needs : ∀ t : TradeOp11.Call, t.Happened → MoreNeedsAll t.deal) (t : TradeOp11.Call)
    (h : t.Happened) (f : Fill) (mem : f ∈ t.fills) (opens : 0 < f.bothOpen t.c) :
    HasInitialMargin t.deal t.buyer.key ∧ HasInitialMargin t.deal t.seller.key := by
  have adds (p : Pubkey) : 0 < f.adds t.c p := by
    unfold Fill.adds
    omega
  exact ⟨(needs t h _ (by simp [TradeOp11.Call.deal])).2 ⟨f, mem, .inl (adds _)⟩,
    (needs t h _ (by simp [TradeOp11.Call.deal])).2 ⟨f, mem, .inl (adds _)⟩⟩

/-- `HandOffIm`: whoever takes contracts over from the other has the margin. That is the buyer if the seller still has a
long position after both closed, otherwise the seller. -/
theorem handed_over (needs : ∀ t : TradeOp11.Call, t.Happened → MoreNeedsAll t.deal) (t : TradeOp11.Call)
    (h : t.Happened) (two : t.buyer.key ≠ t.seller.key) (f : Fill) (mem : f ∈ t.fills)
    (over : 0 < f.handedOver t.c) :
    HasInitialMargin t.deal (if f.bothClose t.c < (position t.c f.seller f.market).toNat then t.buyer.key
      else t.seller.key) := by
  have who : f.buyer = t.buyer.key := by
    obtain ⟨_, -, rfl⟩ := List.mem_map.mp mem
    rfl
  split
  · rename_i long
    refine (needs t h _ (by simp [TradeOp11.Call.deal])).2 ⟨f, mem, .inl ?_⟩
    change 0 < f.adds t.c t.buyer.key
    unfold Fill.adds
    rw [ite_eq_left (by simp [who, long])]
    omega
  · rename_i short
    refine (needs t h _ (by simp [TradeOp11.Call.deal])).2 ⟨f, mem, .inl ?_⟩
    change 0 < f.adds t.c t.seller.key
    unfold Fill.adds
    rw [ite_eq_left (by simp [who, short, Ne.symm two])]
    omega

/-- `trade_summary` (`PromiseCoreCompiledBridge`), and more: the two who signed are the recorded owners. -/
theorem both_signed (onlyIf : TradeOp11.OnlyIf) (t : TradeOp11.Call) (h : t.Happened) :
    t.buyerOwner.signed ∧ t.sellerOwner.signed ∧ t.buyer.key ≠ t.seller.key ∧
    t.buyer.before.owner = t.buyerOwner.key ∧ t.seller.before.owner = t.sellerOwner.key := by
  obtain ⟨⟨two, -, -, -, -, -, -, -, -, -, bs, bo, ss, so, -⟩, -⟩ := onlyIf t h
  exact ⟨bs, ss, two, bo, so⟩

end Flip

/-! ### 2. A covered trader is not taken over again -/
section Again
open Percolator.Core.Audit.TakeoverText

theorem position_mem {c : Chain} {p k : Pubkey} (some : (positionAt c p k).side ≠ SIDE_FLAT) :
    positionAt c p k ∈ positions c p ∧ (positionAt c p k).market = k := by
  unfold positionAt at some ⊢
  cases e : TradeText.legsIn c p k with
  | nil =>
    rw [e] at some
    exact absurd rfl some
  | cons l rest =>
    have mem : l ∈ TradeText.legsIn c p k := e ▸ List.mem_cons_self
    exact ⟨(List.mem_filter.mp mem).1, of_decide_eq_true (List.mem_filter.mp mem).2⟩

/-- The old `SettledHealthy` for the one who would be taken over, position by position. In the old sentence one position
had to be covered by free money and its own lock at the margin of now, and the others by their own locks. -/
def Covered (c : Chain) (p : Pubkey) : Prop := ∀ l ∈ positions c p, l.side ≠ SIDE_FLAT →
  mm l (marketAt c l.market) ≤ (portfolioAt c p).capital.toNat + l.lockedMm.toNat ∨ l.cachedMm ≤ l.lockedMm

/-- In a portfolio that is up to date and covered like that, every lock is full. -/
theorem full_lock {c : Chain} {p : Pubkey} (now : UpToDate c p) (covered : Covered c p) (l : Rec.Leg)
    (mem : l ∈ positions c p) (some : l.side ≠ SIDE_FLAT) : l.cachedMm ≤ l.lockedMm := by
  rcases covered l mem some with enough | full
  · rcases now.2.2 with none | all
    · rw [← (now.1 l mem some).2.1, none, UInt64.toNat_zero, Nat.zero_add] at enough
      exact UInt64.le_iff_toNat_le.mpr enough
    · rw [all l mem]
      exact UInt64.le_refl _
  · exact full

/-- Old: the second attempt fails. No new premise. -/
theorem covered_not_taken (onlyIf : OnlyIf) (r : Call) (sane : Sane r.c r.pid r.dex.key)
    (covered : Covered r.c r.loser.key) : ¬ r.ok := by
  intro ok
  obtain ⟨-, -, -, -, -, now, -, -, -, -, can, -⟩ := onlyIf r ⟨ok, sane⟩
  obtain ⟨some, short, -⟩ := can
  exact absurd short (UInt64.not_lt.mpr (full_lock now covered _ (position_mem some).1 some))

/-- And without any premise about the state: when a taker took everything that was needed, the same position cannot be
taken over again right afterwards, by anybody. -/
theorem not_twice (onlyIf : OnlyIf) (helps : EveryPieceHelps) (r s : Call) (first : r.Happened)
    (sane : Sane s.c s.pid s.dex.key) (next : s.c = r.after) (loser : s.loser.key = r.loser.key)
    (market : s.hit.market = r.hit.market) (all : r.hit.needed ≤ r.hit.asks.toNat) : ¬ s.ok := by
  intro ok
  obtain ⟨-, -, -, -, -, -, -, -, -, -, can, -⟩ := onlyIf s ⟨ok, sane⟩
  obtain ⟨some, short, -⟩ := can
  have same : s.hit.x = r.hit.x' := by
    change positionAt s.c s.loser.key s.hit.market = positionAt r.after r.loser.key r.hit.market
    rw [next, loser, market]
  rw [same] at some short
  rcases helps r first with gone | ⟨-, full⟩
  · exact some gone
  · rw [full all] at short
    exact absurd short (UInt64.lt_irrefl _)

end Again

section Close
open Percolator.Core.Audit.PortfolioText Percolator.Core.Audit.PortfolioText.Call

/-- Old mode 0 (Op 12 now). A settled position cannot be broke. -/
theorem settled_not_broke {op : UInt8} (r : Call op) (l : Rec.Leg)
    (settled : l.side ≠ SIDE_FLAT → l.entryK = index (r.m l) l.side) : ¬ r.Broke l := by
  have zero : r.result l = 0 := by
    unfold Call.result resultOf
    split
    · rfl
    · rename_i open_
      rw [settled open_]
      have top : (0 : Int) ≤ (most - max (r.m l).totalPosPnl.toNat l.posPnl.toNat : Nat) := Int.natCast_nonneg _
      have low : (0 : Int) ≤ (most : Int) := Int.natCast_nonneg _
      simp only [Int.sub_self, Int.mul_zero, Int.zero_ediv]
      omega
  have loss : r.loss l = 0 := by
    unfold Call.loss
    rw [zero]
    omega
  unfold Call.Broke Call.missing Call.debt
  rw [loss]
  omega

/-- So such a position stays, whatever else the call closes. -/
theorem settled_stays (stay : PositionsStay) (r : Call IxOp.liquidate) (h : r.Happened) (l : Rec.Leg)
    (mem : l ∈ r.mine) (open_ : l.side ≠ SIDE_FLAT) (settled : l.entryK = index (r.m l) l.side) :
    ∃ l' ∈ r.mine', l'.market = l.market ∧ l'.side = l.side ∧ l'.rawBasis = l.rawBasis := by
  obtain ⟨l', mem', same⟩ := ((stay r (.inr rfl) h).1 l mem (settled_not_broke r l fun _ => settled)).2
    fun done => open_ done.1
  exact ⟨l', mem', by rw [same], by rw [same], by rw [same]⟩

/-- And the call is refused if every position is settled. -/
theorem settled_refused (closes : ClosesExactlyTheBroke) (r : Call IxOp.liquidate) (sane : Sane r.c r.pid r.dex.key)
    (settled : Settled r.c r.portfolio.key) : ¬ r.ok := by
  intro ok
  obtain ⟨⟨l, mem, broke⟩, -⟩ := closes r rfl ⟨ok, sane⟩
  exact settled_not_broke r l (fun open_ => (settled l mem open_).1) broke

end Close

/-! ### 3. A claim pays exactly, once -/
section Claim
open Percolator.Core.Audit.Resolve

/-- The old `resolvedPayout`. -/
def resolvedPayout (m : Rec.Market) (l : Rec.Leg) : Nat :=
  l.posPnl.toNat * m.resolvedNum.toNat / m.resolvedDen.toNat

/-- Old: every successful claim is on a resolved market, pays exactly this, and leaves no gain there. -/
theorem claim_exact (onlyIf : ClaimCall.OnlyIf) (effect : ClaimCall.Effect) (d : ClaimCall) (ok : d.ok) :
    d.mkt.before.status = STATUS_RESOLVED ∧ d.index < 8 ∧ d.leg.market = d.mkt.key ∧
    d.pfl.after.capital.toNat = d.pfl.before.capital.toNat + resolvedPayout d.mkt.before d.leg ∧
    (positionIn d.pfl.new.data d.index).posPnl = 0 ∧
    resolvedPayout d.mkt.after (positionIn d.pfl.new.data d.index) = 0 := by
  obtain ⟨-, -, -, -, -, -, -, -, status, place, -, market, -, -, -, -, -, fits, -⟩ := onlyIf d ok
  obtain ⟨after, -, gone, -⟩ := effect d ok
  have pay : d.pay = resolvedPayout d.mkt.before d.leg := by
    unfold ClaimCall.pay resolvedPayout
    split
    · rename_i none
      rw [none]
      exact (Nat.div_zero _).symm
    · rfl
  refine ⟨status, place, market, ?_, by rw [gone]; rfl, ?_⟩
  · rw [after, ← pay]
    have small : d.pfl.before.capital.toNat + d.pay < 2 ^ 64 := fits
    simp only [UInt64.toNat_add, UInt64.toNat_ofNat']
    omega
  · rw [gone]
    unfold resolvedPayout
    change 0 * _ / _ = 0
    rw [Nat.zero_mul, Nat.zero_div]

/-- Old: no double claim. -/
theorem claim_once (once : ClaimCall.PaidOnce) (d e : ClaimCall) (ok : d.ok) (next : e.c = d.after)
    (same : e.pfl.key = d.pfl.key) (place : e.index = d.index) : ¬ e.ok := once d e ok next same place

end Claim
end OldFromNewBackward

#print axioms OldFromNewBackward.both_signed
#print axioms OldFromNewBackward.opened_both
#print axioms OldFromNewBackward.handed_over
#print axioms OldFromNewBackward.covered_not_taken
#print axioms OldFromNewBackward.not_twice
#print axioms OldFromNewBackward.settled_stays
#print axioms OldFromNewBackward.settled_refused
#print axioms OldFromNewBackward.claim_exact
#print axioms OldFromNewBackward.claim_once
