import LeanSVM.Verify.PromiseHandler
import Percolator.Core.Audit.Cranks
import Percolator.Core.Audit.PayIn
import Percolator.Core.Audit.PotPayout
import Percolator.Core.Audit.ClaimReward
import Percolator.Core.Audit.Portfolio
import Percolator.Core.Audit.ClearPosition
import Percolator.Core.Audit.Takeover
import Percolator.Core.Audit.TradeOp11
import Percolator.Core.Audit.TradeOp23
import Percolator.Core.Audit.Resolve
import Percolator.Core.Audit.OwnerOps

/-!
- core_op_mktInsStepLaw, core_dispatch_mktInsStepLaw: w143: Histories.insurance_law, Histories.resolved_stays;
  insurance_by_row (nothing weaker is left; replaces the line that asks for an insurance key)

The three points of the old insurance law (`MktInsStepLaw`) that w143's `Histories.insurance_law` does not say, from
the pages alone: what each row of the table does to the insurance of the market of the call, **whoever signs**.

1. Only Op 9 lowers lying and lent insurance of a market that is not resolving, by exactly what it pays out.
2. A call that lends keeps lying plus lent exactly (Ops 10, 11, 12, 23; Op 15 moves no money).
3. A market without an insurance key: after the last claim its insurance is in the rewards, to the last unit.

A market that a row does not list among the accounts it changes is untouched (the frames in w143's `Outflow.lean`).
Op 2 makes a new market. Ops 0, 5, 7, 19 and 22 list only records that are no market, token accounts and wallets.
-/
set_option autoImplicit false

namespace OldFromNewInsurance
open LeanSVM LeanSVM.Verify Percolator Percolator.Core Percolator.Core.Audit Percolator.Core.Audit.Positions

/-- Lying insurance does not fall and nothing more is lent. -/
def Stays (m m' : Rec.Market) : Prop := m.insurance.toNat ≤ m'.insurance.toNat ∧ m'.insFronted = m.insFronted

theorem stays_of_eq {m m' : Rec.Market} (lies : m'.insurance = m.insurance) (lent : m'.insFronted = m.insFronted) :
    Stays m m' := ⟨Nat.le_of_eq (congrArg UInt64.toNat lies.symm), lent⟩

/-- Lying plus lent stays. -/
def SameSum (m m' : Rec.Market) : Prop :=
  m'.insurance.toNat + m'.insFronted.toNat = m.insurance.toNat + m.insFronted.toNat

/-- What resolving and the claims do with the insurance of `m` (`m` is the market before it is handed on). -/
def AtTheEnd (settledNow : Prop) (m m' : Rec.Market) : Prop :=
  (m.insuranceAuth ≠ Pubkey.zero → m.insurance.toNat ≤ m'.insurance.toNat) ∧
  (¬ settledNow → m'.insurance = m.insurance) ∧
  (settledNow → m.insuranceAuth = Pubkey.zero → m'.insurance = 0 ∧
    m'.rewardAccrued.toNat = m.rewardAccrued.toNat + m.realizedPool.toNat + (Resolve.looseBuffer m).toNat +
      m.insurance.toNat)

theorem atTheEnd {m : Rec.Market} (room : m.totalPosPnl = 0 → Resolve.Room m) :
    AtTheEnd (m.totalPosPnl = 0) m (Resolve.settled m) := by
  unfold AtTheEnd Resolve.settled
  by_cases last : m.totalPosPnl = 0
  case neg =>
    rw [ite_eq_right last]
    exact ⟨fun _ => Nat.le_refl _, fun _ => rfl, fun h => absurd h last⟩
  rw [ite_eq_left last]
  have room := room last
  unfold Resolve.Room at room
  unfold Resolve.handOn
  by_cases key : m.insuranceAuth ≠ Pubkey.zero
  · rw [ite_eq_left key] at room ⊢
    refine ⟨fun _ => ?_, fun h => absurd last h, fun _ none => absurd none key⟩
    have fits := room.1
    unfold Resolve.Fits at fits
    show m.insurance.toNat ≤ (m.insurance + (m.realizedPool + Resolve.looseToInsurance m)).toNat
    rw [UInt64.toNat_add, UInt64.toNat_add,
      Nat.mod_eq_of_lt (a := m.realizedPool.toNat + (Resolve.looseToInsurance m).toNat) (by omega),
      Nat.mod_eq_of_lt (by omega)]
    omega
  · rw [ite_eq_right key] at room ⊢
    refine ⟨fun h => absurd h key, fun h => absurd last h, fun _ _ => ⟨rfl, ?_⟩⟩
    unfold Resolve.Fits at room
    show (m.rewardAccrued + (m.realizedPool + Resolve.looseBuffer m + m.insurance)).toNat = _
    rw [UInt64.toNat_add, UInt64.toNat_add, UInt64.toNat_add,
      Nat.mod_eq_of_lt (a := m.realizedPool.toNat + (Resolve.looseBuffer m).toNat) (by omega),
      Nat.mod_eq_of_lt (a := m.realizedPool.toNat + (Resolve.looseBuffer m).toNat + m.insurance.toNat) (by omega),
      Nat.mod_eq_of_lt (by omega)]
    omega

/-- **What every row does to the insurance.** No premise speaks of who signs. -/
theorem insurance_by_row
    (price : Cranks.Price.Effect) (windDown : Cranks.WindDown.Effect)
    (payIf : PayIn.OnlyIf) (payGets : PayIn.GoalGetsIt)
    (potIf : PotPayout.OnlyIf) (potPays : PotPayout.OnlyThisPotPays) (potElse : PotPayout.NothingElseChanges)
    (reward : ClaimReward.OnlyTheRewardPays) (market : PortfolioText.MarketMoney)
    (clear : ClearPosition.ClosesOnePosition) (take : TakeoverText.MarketStays)
    (op11 : TradeOp11.WhatItDoes) (op23 : TradeOp23.WhatItDoes)
    (resolveIf : Resolve.ResolveCall.OnlyIf) (resolve : Resolve.ResolveCall.Effect)
    (claimIf : Resolve.ClaimCall.OnlyIf) (claim : Resolve.ClaimCall.Effect) (closeIf : OwnerOps.CloseMkt.OnlyIf) :
    -- Op 4, Op 14
    (∀ d : Cranks.Price, d.ok → Stays d.mkt.before d.mkt.after) ∧
    (∀ d : Cranks.WindDown, d.ok → Stays d.mkt.before d.mkt.after) ∧
    -- Ops 8 and 24 (Op 6 pays into a portfolio)
    (∀ d : PayIn.Call .insurance, d.ok →
      Stays (Rec.Market.readBytes d.goal.old.data) (Rec.Market.readBytes d.goal.new.data)) ∧
    (∀ d : PayIn.Call .buffer, d.ok →
      Stays (Rec.Market.readBytes d.goal.old.data) (Rec.Market.readBytes d.goal.new.data)) ∧
    -- Op 9: the only one that takes, by exactly what it pays, and only with the key
    (∀ d : PotPayout.Call .insurance, d.ok →
      d.mkt.before.insuranceAuth = d.auth.key ∧ d.auth.signed ∧ d.amount ≤ d.mkt.before.insurance ∧
      d.mkt.after.insurance = d.mkt.before.insurance - d.amount ∧ d.mkt.after.insFronted = d.mkt.before.insFronted ∧
      Payment.PaysOut d.calls d.vault.key d.mint.key d.dest.key d.amount d.dex.before.decimals) ∧
    -- Op 25, Op 21
    (∀ d : PotPayout.Call .buffer, d.ok → Stays d.mkt.before d.mkt.after) ∧
    (∀ d : ClaimReward.Call, d.ok → Stays d.mkt.before d.mkt.after) ∧
    -- Ops 10 and 12: lending keeps the sum
    (∀ (op : UInt8) (r : PortfolioText.Call op), r.isRefresh ∨ r.isClose → r.Happened → ∀ l ∈ r.mine,
      SameSum (r.m l) (marketAt r.after l.market)) ∧
    -- Op 13, Op 15
    (∀ r : ClearPosition.Call, r.Happened → Stays r.m r.m') ∧
    (∀ r : TakeoverText.Call, r.Happened → Stays r.hit.m r.hit.m') ∧
    -- Ops 11 and 23: lending keeps the sum
    (∀ t : TradeOp11.Call, t.Happened → ∀ f ∈ t.deal.fills, SameSum (f.m t.deal.before) (f.m t.deal.after)) ∧
    (∀ t : TradeOp23.Call, t.Happened → ∀ f ∈ t.deal.fills, SameSum (f.m t.deal.before) (f.m t.deal.after)) ∧
    -- Ops 16 and 17: what is lent is written off or stays; the lying insurance
    (∀ d : Resolve.ResolveCall, d.ok → d.mkt.after.insFronted = 0 ∧
      AtTheEnd (d.resolved.totalPosPnl = 0) d.resolved d.mkt.after) ∧
    (∀ d : Resolve.ClaimCall, d.ok → AtTheEnd (d.paid.totalPosPnl = 0) d.paid d.mkt.after) ∧
    -- Op 26: nothing lies there
    (∀ d : OwnerOps.CloseMkt, d.ok → d.mkt.before.insurance = 0) := by
  refine ⟨fun d ok => ?_, fun d ok => ?_, fun d ok => ?_, fun d ok => ?_, fun d ok => ?_, fun d ok => ?_,
    fun d ok => ?_, fun op r which h l mem => ?_, fun r h => ?_, fun r h => ?_, fun t h f mem => ?_,
    fun t h f mem => ?_, fun d ok => ?_, fun d ok => ?_, fun d ok => ?_⟩
  · rw [(price d ok).1]; exact stays_of_eq rfl rfl
  · rw [(windDown d ok).1]; exact stays_of_eq rfl rfl
  · have got := (payGets _ d ok).1
    simp only [PayIn.Goal.Got] at got
    obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, fits⟩ := payIf.1 _ d ok
    simp only [PayIn.Goal.holds] at fits
    rw [got]
    refine ⟨?_, rfl⟩
    show _ ≤ ((Rec.Market.readBytes d.goal.old.data).insurance + d.amount).toNat
    rw [UInt64.toNat_add, Nat.mod_eq_of_lt fits]
    exact Nat.le_add_right _ _
  · have got := (payGets _ d ok).1
    simp only [PayIn.Goal.Got] at got
    rw [got]; exact stays_of_eq rfl rfl
  · obtain ⟨-, -, -, -, -, -, -, -, -, key, signed, -, -, -, -, -, -, -, le⟩ := potIf.1 _ d ok
    have after := (potPays _ d ok).1
    refine ⟨key, signed, le, ?_, ?_, (potElse _ d ok).2⟩
    · rw [after]; rfl
    · rw [after]; rfl
  · rw [(potPays _ d ok).1]; exact stays_of_eq rfl rfl
  · rw [(reward d ok).1]; exact stays_of_eq rfl rfl
  · obtain ⟨-, lies, lent, -, -⟩ := market r which h l mem
    unfold SameSum
    omega
  · obtain ⟨⟨l, -, -, others⟩, -⟩ := clear r h
    rw [others.1]; exact stays_of_eq rfl rfl
  · rw [(take r h).1]; exact stays_of_eq rfl rfl
  · have frame : TradeText.NothingElseChanges t.deal [] := (op11 t h).1.2.2.2.2.2.2.2.2.2.2.2.1
    obtain ⟨-, -, -, -, sum, -⟩ := frame.2.2.2 f mem
    exact sum
  · have frame : TradeText.NothingElseChanges t.deal [t.ctx.key] := (op23 t h).1.2.2.2.2.2.2.2.2.2.2.2.1
    obtain ⟨-, -, -, -, sum, -⟩ := frame.2.2.2 f mem
    exact sum
  · obtain ⟨-, -, -, -, -, -, -, -, -, -, room⟩ := resolveIf d ok
    have after := (resolve d ok).1
    refine ⟨?_, ?_⟩
    · rw [after]
      unfold Resolve.settled
      split
      · unfold Resolve.handOn
        split <;> rfl
      · rfl
    · rw [after]; exact atTheEnd room
  · have allowed := claimIf d ok
    have room : d.paid.totalPosPnl = 0 → Resolve.Room d.paid := by
      obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, room⟩ := allowed
      exact room
    rw [(claim d ok).2.1]; exact atTheEnd room
  · obtain ⟨-, -, -, -, -, -, -, -, -, -, -, insurance, -⟩ := closeIf d ok
    exact insurance

end OldFromNewInsurance

#print axioms OldFromNewInsurance.insurance_by_row
