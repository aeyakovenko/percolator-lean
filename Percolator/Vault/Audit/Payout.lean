import Percolator.Vault.Impl.VaultPayout

/-!
# Percolator.Vault.Audit.Payout

What the arithmetic of a withdrawal (Op 3) promises, for any numbers. There is no queue order: whether a withdrawal is
paid depends only on the receipt, the vault and the portfolio's numbers. These are about numbers alone; who may
withdraw and where the money goes is said with the handler.
-/
namespace Percolator.Vault.Audit.Payout

open LeanSVM LeanSVM.Verify LeanSVM.Verify.Query
open Percolator Percolator.PercolatorVault Percolator.PercolatorVault.Payout

/-- One withdrawal that the arithmetic accepts. -/
structure Accepted where
  (s : Stored) (now : UInt64) (p : Paid)
  ok : (pay s now).eval = .ok p

/-- What the shares are worth together: free cash and locked margin. -/
def value (s : Stored) : Nat := s.free.toNat + s.locked.toNat

/-- The queued shares the burn uses up. -/
def taken (s : Stored) : Nat := min s.burn.toNat s.pending.toNat

/-- What a withdrawal pays: the shares' part of the value, and on a delayed vault no more than their part of the
    request's cap, both rounded down. -/
def payout (s : Stored) : Nat :=
  let part := s.burn.toNat * value s / s.total.toNat
  if s.delay = 0 then part else min part (s.burn.toNat * s.cap.toNat / s.pending.toNat)

/-- The part of the request's cap that the queued shares of the burn use up. -/
def capUsed (s : Stored) : Nat := if s.pending = 0 then 0 else taken s * s.cap.toNat / s.pending.toNat

/-- 1. Only shares the receipt holds, never the dead shares, only after the lockup, not in the slot of the last deposit
    while there are positions, and on a delayed vault only queued shares that are due. -/
def OnlyWhatIsDue : Prop := ∀ a : Accepted,
  0 < a.s.burn ∧ a.s.burn ≤ a.s.shares ∧ DEAD_PV_SHARES.toNat ≤ a.s.total.toNat - a.s.burn.toNat ∧
  a.s.deposited.toNat + a.s.lockup.toNat ≤ a.now.toNat ∧ (a.s.positions = true → a.s.deposited < a.now) ∧
  (a.s.delay ≠ 0 → a.s.burn ≤ a.s.pending ∧ a.s.unlock ≤ a.now)

/-- 2. What is paid is exactly `payout`, not less and not more. -/
def PaysExactly : Prop := ∀ a : Accepted, a.p.payout.toNat = payout a.s

/-- 2b. So the vault's value per share never falls by a withdrawal. -/
def StayersKeep : Prop := ∀ a : Accepted,
  value a.s * a.p.total.toNat ≤ (value a.s - a.p.payout.toNat) * a.s.total.toNat

/-- 3. Never more than the free cash, and if something is paid, the margin in use stays at most a fifth of what
    remains. A burn that pays nothing is not held back by the margin, so a worthless receipt can be closed. -/
def Affordable : Prop := ∀ a : Accepted,
  a.p.payout ≤ a.s.free ∧ (a.p.payout ≠ 0 → a.s.margin.toNat * 5 ≤ value a.s - a.p.payout.toNat)

/-- 4. Never less than the owner named. Nothing is paid for shares only when they are the receipt's last, so that it can
    be closed. -/
def AtLeastWhatYouNamed : Prop := ∀ a : Accepted,
  a.s.least ≤ a.p.payout ∧ (a.s.burn ≠ a.s.shares → 0 < a.p.payout)

/-- 5. The books: the burnt shares leave the receipt and the vault, the queued ones among them leave both queues, and
    the request's cap loses exactly their part of it. -/
def Books : Prop := ∀ a : Accepted,
  a.p.shares.toNat = a.s.shares.toNat - a.s.burn.toNat ∧ a.p.total.toNat = a.s.total.toNat - a.s.burn.toNat ∧
  a.p.pending.toNat = a.s.pending.toNat - taken a.s ∧ a.p.queued.toNat = a.s.queued.toNat - taken a.s ∧
  taken a.s ≤ a.s.queued.toNat ∧ a.p.cap.toNat = a.s.cap.toNat - capUsed a.s

/-- 5b. A queued withdrawal is refused for lack of money (rules 3 above) only when the vault is short, in the words
    of `Pause`: paying all who wait would take more than the free cash, or leave the margin over a fifth. This says
    nothing of shares that were not asked for, on a vault without a delay. -/
def QueuedRefusedOnlyWhenShort : Prop := ∀ s : Stored,
  s.burn ≤ s.pending → s.pending ≤ s.queued →
  (s.free.toNat < payout s ∨ (payout s ≠ 0 ∧ value s - payout s < s.margin.toNat * 5)) →
  let waiting := s.queued.toNat * value s / s.total.toNat
  s.free.toNat < waiting ∨ (value s - waiting) / 5 < s.margin.toNat

/-- 6. A withdrawal never turns queued shares into earning ones: shares minus queued shares does not grow. -/
def EarningNeverGrows : Prop := ∀ a : Accepted,
  a.p.shares.toNat - a.p.pending.toNat ≤ a.s.shares.toNat - a.s.pending.toNat

/-- 7. A withdrawal that keeps all these rules is accepted. The last two say that the books are sound enough: the
    vault's queue has the shares this burn takes out of it, and the value fits. A vault that has lost value since the
    request is no exception. -/
def Works : Prop := ∀ (s : Stored) (now : UInt64),
  0 < s.burn → s.burn ≤ s.shares → s.shares ≤ s.total → DEAD_PV_SHARES.toNat ≤ s.total.toNat - s.burn.toNat →
  s.deposited.toNat + s.lockup.toNat ≤ now.toNat → (s.positions = true → s.deposited < now) →
  (s.delay ≠ 0 → s.burn ≤ s.pending ∧ s.unlock ≤ now) →
  taken s ≤ s.queued.toNat → value s < 2 ^ 64 →
  payout s ≤ s.free.toNat → (payout s ≠ 0 → s.margin.toNat * 5 ≤ value s - payout s) → s.least.toNat ≤ payout s →
  (0 < s.least ∨ s.burn = s.shares) → ∃ p, (pay s now).eval = .ok p

end Percolator.Vault.Audit.Payout
