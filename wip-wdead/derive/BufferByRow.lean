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
The old law of a market's buffer (`MktBufStepLaw` in `PromiseCoreMktInsLaw`), from the pages alone: what each row of the
table does to the buffer of the market of the call, **whoever signs**. The same for the insurance is wmain's
`OldFromNewInsurance.insurance_by_row`.

- core_op_mktStepLaws, core_dispatch_mktStepLaws, market_post: buffer_by_row for the buffer; wmain:
  OldFromNewInsurance.insurance_by_row for the insurance; w143: Histories.insurance_law, Histories.resolved_stays
- bufLaw_kept: buffer_by_row (`Same`)
- bufLaw_deposit: buffer_by_row (Op 24)
- bufLaw_withdraw: buffer_by_row (Op 25)

The old law also said that the market's counter of bad debt paid rises by exactly what the buffer pays for losses. The
counter is gone, by the user's decision. What the buffer pays is said by itself: exactly what the broke positions of the
call could not pay, or all of it (Op 12).

The status in Ops 10 and 12 (it stays, or closing a broke position starts the winding down) is in w143's `Lending.lean`.
A market that a row does not list among the accounts it changes is untouched (the frames in w143's `Outflow.lean`).
Op 2 makes a new market. Ops 0, 5, 6, 7, 19 and 22 list only records that are no market, token accounts and wallets.
-/
set_option autoImplicit false

namespace OldFromNewBuffer
open LeanSVM LeanSVM.Verify Percolator Percolator.Core Percolator.Core.Audit Percolator.Core.Audit.Positions

/-- Status, buffer and its key stay. -/
def Same (m m' : Rec.Market) : Prop :=
  m'.status = m.status ∧ m'.buffer = m.buffer ∧ m'.bufferAuth = m.bufferAuth

/-- What resolving and the claims do with the buffer of `m` (`m` is the market before it is handed on): it stays, except
that a buffer without a key leaves whole when no gain is owed any more. It goes to the insurance if the market has no
reward recipient but an insurance key, and to the rewards otherwise. -/
def AtTheEnd (m m' : Rec.Market) : Prop :=
  m'.status = STATUS_RESOLVED ∧ (m.bufferAuth ≠ Pubkey.zero ∨ m.totalPosPnl ≠ 0 → m'.buffer = m.buffer) ∧
  (m.bufferAuth = Pubkey.zero → m.totalPosPnl = 0 → m'.buffer = 0 ∧
    m'.insurance.toNat + m'.rewardAccrued.toNat + m'.realizedPool.toNat =
      m.insurance.toNat + m.rewardAccrued.toNat + m.realizedPool.toNat + m.buffer.toNat ∧
    (m.insuranceAuth ≠ Pubkey.zero → m.rewardRecipient = Pubkey.zero → m'.rewardAccrued = m.rewardAccrued) ∧
    (m.insuranceAuth ≠ Pubkey.zero → m.rewardRecipient ≠ Pubkey.zero →
      m'.rewardAccrued.toNat = m.rewardAccrued.toNat + m.buffer.toNat))

theorem atTheEnd {m : Rec.Market} (resolved : m.status = STATUS_RESOLVED)
    (room : m.totalPosPnl = 0 → Resolve.Room m) : AtTheEnd m (Resolve.settled m) := by
  unfold AtTheEnd Resolve.settled
  by_cases last : m.totalPosPnl = 0
  case neg =>
    rw [ite_eq_right last]
    exact ⟨resolved, fun _ => rfl, fun _ h => absurd h last⟩
  rw [ite_eq_left last]
  have room := room last
  unfold Resolve.Room Resolve.Fits Resolve.looseToInsurance Resolve.looseBuffer at room
  unfold Resolve.handOn Resolve.looseToInsurance Resolve.looseBuffer
  by_cases key : m.insuranceAuth ≠ Pubkey.zero <;> by_cases buf : m.bufferAuth = Pubkey.zero <;>
    by_cases rew : m.rewardRecipient = Pubkey.zero <;>
    simp [key, buf, rew, last, resolved, UInt64.toNat_add] at room ⊢ <;> omega

/-- **What every row does to the buffer.** No premise speaks of who signs. -/
theorem buffer_by_row
    (price : Cranks.Price.Effect) (windIf : Cranks.WindDown.Works) (windDown : Cranks.WindDown.Effect)
    (payIf : PayIn.OnlyIf) (payGets : PayIn.GoalGetsIt)
    (potIf : PotPayout.OnlyIf) (potPays : PotPayout.OnlyThisPotPays) (potElse : PotPayout.NothingElseChanges)
    (reward : ClaimReward.OnlyTheRewardPays) (market : PortfolioText.MarketMoney)
    (clear : ClearPosition.ClosesOnePosition) (take : TakeoverText.MarketStays)
    (op11 : TradeOp11.WhatItDoes) (op23 : TradeOp23.WhatItDoes)
    (resolveIf : Resolve.ResolveCall.OnlyIf) (resolve : Resolve.ResolveCall.Effect)
    (claimIf : Resolve.ClaimCall.OnlyIf) (claim : Resolve.ClaimCall.Effect) (closeIf : OwnerOps.CloseMkt.OnlyIf) :
    -- Op 4
    (∀ d : Cranks.Price, d.ok → Same d.mkt.before d.mkt.after) ∧
    -- Op 14: only the status, from active to winding down
    (∀ d : Cranks.WindDown, d.ok → d.mkt.before.status = STATUS_ACTIVE ∧
      d.mkt.after = { d.mkt.before with status := STATUS_WINDDOWN }) ∧
    -- Op 8, Op 24
    (∀ d : PayIn.Call .insurance, d.ok →
      Same (Rec.Market.readBytes d.goal.old.data) (Rec.Market.readBytes d.goal.new.data)) ∧
    (∀ d : PayIn.Call .buffer, d.ok → let m := Rec.Market.readBytes d.goal.old.data
      Rec.Market.readBytes d.goal.new.data = { m with buffer := m.buffer + d.amount } ∧
      (m.buffer + d.amount).toNat = m.buffer.toNat + d.amount.toNat) ∧
    -- Op 9
    (∀ d : PotPayout.Call .insurance, d.ok → Same d.mkt.before d.mkt.after) ∧
    -- Op 25: only with the key, and by exactly what it pays
    (∀ d : PotPayout.Call .buffer, d.ok →
      d.mkt.before.bufferAuth = d.auth.key ∧ d.auth.signed ∧ d.amount ≤ d.mkt.before.buffer ∧
      d.mkt.after = { d.mkt.before with buffer := d.mkt.before.buffer - d.amount } ∧
      Payment.PaysOut d.calls d.vault.key d.mint.key d.dest.key d.amount d.dex.before.decimals) ∧
    -- Op 21
    (∀ d : ClaimReward.Call, d.ok → Same d.mkt.before d.mkt.after) ∧
    -- Ops 10 and 12: exactly what the position could not pay, or all. Lying and lent insurance keep their sum
    (∀ (op : UInt8) (r : PortfolioText.Call op), r.isRefresh ∨ r.isClose → r.Happened → ∀ l ∈ r.mine,
      let m := r.m l; let m' := marketAt r.after l.market
      m'.buffer.toNat + min (r.missing l) m.buffer.toNat = m.buffer.toNat ∧
      m'.insurance.toNat + m'.insFronted.toNat = m.insurance.toNat + m.insFronted.toNat) ∧
    -- Op 13, Op 15, Ops 11 and 23
    (∀ r : ClearPosition.Call, r.Happened → Same r.m r.m') ∧
    (∀ r : TakeoverText.Call, r.Happened → Same r.hit.m r.hit.m') ∧
    (∀ t : TradeOp11.Call, t.Happened → ∀ f ∈ t.deal.fills, Same (f.m t.deal.before) (f.m t.deal.after)) ∧
    (∀ t : TradeOp23.Call, t.Happened → ∀ f ∈ t.deal.fills, Same (f.m t.deal.before) (f.m t.deal.after)) ∧
    -- Ops 16 and 17
    (∀ d : Resolve.ResolveCall, d.ok → d.mkt.before.status = STATUS_WINDDOWN ∧ AtTheEnd d.resolved d.mkt.after) ∧
    (∀ d : Resolve.ClaimCall, d.ok → d.mkt.before.status = STATUS_RESOLVED ∧ AtTheEnd d.paid d.mkt.after) ∧
    -- Op 26: nothing lies there
    (∀ d : OwnerOps.CloseMkt, d.ok → d.mkt.before.buffer = 0) := by
  refine ⟨fun d ok => ?_, fun d ok => ?_, fun d ok => ?_, fun d ok => ?_, fun d ok => ?_, fun d ok => ?_,
    fun d ok => ?_, fun op r which h l mem => ?_, fun r h => ?_, fun r h => ?_, fun t h f mem => ?_,
    fun t h f mem => ?_, fun d ok => ?_, fun d ok => ?_, fun d ok => ?_⟩
  · rw [(price d ok).1]; exact ⟨rfl, rfl, rfl⟩
  · refine ⟨?_, (windDown d ok).1⟩
    have allowed := (windIf d).mp ok
    unfold Cranks.WindDown.Allowed at allowed
    simp_all
  · have got := (payGets _ d ok).1
    simp only [PayIn.Goal.Got] at got
    rw [got]; exact ⟨rfl, rfl, rfl⟩
  · have got := (payGets _ d ok).1
    simp only [PayIn.Goal.Got] at got
    obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, fits⟩ := payIf.1 _ d ok
    simp only [PayIn.Goal.holds] at fits
    exact ⟨got, by rw [UInt64.toNat_add, Nat.mod_eq_of_lt fits]⟩
  · rw [(potPays _ d ok).1]; exact ⟨rfl, rfl, rfl⟩
  · obtain ⟨-, -, -, -, -, -, -, -, -, key, signed, -, -, -, -, -, -, -, le⟩ := potIf.1 _ d ok
    exact ⟨key, signed, le, (potPays _ d ok).1, (potElse _ d ok).2⟩
  · rw [(reward d ok).1]; exact ⟨rfl, rfl, rfl⟩
  · obtain ⟨-, lies, lent, paid, -⟩ := market r which h l mem
    exact ⟨paid, by omega⟩
  · obtain ⟨⟨l, -, -, others⟩, -⟩ := clear r h
    rw [others.1]; exact ⟨rfl, rfl, rfl⟩
  · rw [(take r h).1]; exact ⟨rfl, rfl, rfl⟩
  · have frame : TradeText.NothingElseChanges t.deal [] := (op11 t h).1.2.2.2.2.2.2.2.2.2.2.2.1
    obtain ⟨-, -, -, only, -⟩ := frame.2.2.2 f mem
    rw [only]; exact ⟨rfl, rfl, rfl⟩
  · have frame : TradeText.NothingElseChanges t.deal [t.ctx.key] := (op23 t h).1.2.2.2.2.2.2.2.2.2.2.2.1
    obtain ⟨-, -, -, only, -⟩ := frame.2.2.2 f mem
    rw [only]; exact ⟨rfl, rfl, rfl⟩
  · obtain ⟨-, -, -, -, winding, -, -, -, -, -, room⟩ := resolveIf d ok
    exact ⟨winding, (resolve d ok).1 ▸ atTheEnd rfl room⟩
  · obtain ⟨-, -, -, -, -, -, -, -, resolved, -, -, -, -, -, -, -, -, -, room⟩ := claimIf d ok
    exact ⟨resolved, (claim d ok).2.1 ▸ atTheEnd resolved room⟩
  · obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, buffer, -⟩ := closeIf d ok
    exact buffer

end OldFromNewBuffer

#print axioms OldFromNewBuffer.buffer_by_row
