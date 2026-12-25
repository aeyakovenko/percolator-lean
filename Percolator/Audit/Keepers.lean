import Percolator.Core.Audit.Cranks
import Percolator.Core.Audit.ClearPosition
import Percolator.Core.Audit.Portfolio
import Percolator.Core.Audit.Resolve
import Percolator.Core.Audit.OwnerOps
import Percolator.Core.Audit.PayIn
import Percolator.Core.Audit.Takeover
import Percolator.Reward.Audit.StartEpoch
import Percolator.Reward.Audit.SettleEpoch
import Percolator.Insurance.Audit.InsuranceInitPool
import Percolator.Oracles.Audit.AdapterRecord
import Percolator.Oracles.Audit.AdapterCrank
import Percolator.Oracles.Audit.EwmaCrank

/-!
# What a keeper can and cannot decide

A keeper is anybody who sends a call that nobody losing by it has to sign. Core: refresh (10), close a broke (12) or
dead (13) position, wind a market down (14), resolve it (16), pay a resolved gain (17), close it (26), take over (15,
only the taker signs). Also: record and crank a price, start and settle a reward epoch, decide and close a proposal,
apply or veto an incentive proposal, open its pool, move a trailing watermark, ask a PropAMM for a quote, pay into any
account, open an insurance pool.

**Who is paid, how much and to which account is read from the accounts, not chosen by the keeper,** except:

**A. When.** Whoever lands first fixes the moment, also between two of your own transactions.
* A broke position: closed (12) at a dip, it is gone; uncalled, it may recover. A refresh at a dip takes the loss from
  money and lock then. A stranger's payment to you, or refreshing your winning market's losers, can end a takeover.
* A stale price: a wind-down and a late price are both open. The first counts; a wind-down stays.
* Everything else: how often a price is cranked, which publications are recorded, the coin supply when votes are
  counted, what has accrued when an epoch starts, which price a trailing order has seen.

**B. Order, when there is not enough.** A market that cannot pay every gain pays in the order of refreshes. If everybody
is paid in the end, the order did not matter (`PaidMeansSameResult`). A refresh can be refused in one order and succeed
in the other (a hedge). Of passed incentive proposals that need the same room, the first applied gets it (#453).

**C. Pay to the keeper,** only: the fee of a takeover (the taker picks whom, which position and how much, so also which
side of a hedge), and the rent of a failed or veto proposal, to whoever closes it.

**D. Rounding.** A refresh rounds against the holder by less than 0.000001 for each position, at most about 0.2 USDC a
day. This can exceed a small position's funding: for 0.1 coin, 0.01 USDC in 8 hours; refreshed after a price in every
slot, the payer pays 0.072 and the receiver gets 0. The keeper earns none of it; it stays in the market (#452).
-/
set_option autoImplicit false
namespace Percolator.Audit.Keepers
open LeanSVM LeanSVM.Verify Percolator Percolator.Core.Audit Percolator.Core.Audit.Positions
/-- What these calls ask is asked of the accounts; no condition names the caller (a takeover names the taker). -/
def NobodyIsNamed : Prop :=
  PortfolioText.OnlyTheStateDecides ∧ ClearPosition.OnlyIf ∧ ClearPosition.ItWorks ∧ Cranks.WindDown.Works ∧
  Resolve.ResolveCall.Works ∧ Resolve.ClaimCall.Works ∧ OwnerOps.CloseMkt.Works ∧ TakeoverText.Works ∧ PayIn.Works ∧
  Reward.Audit.SettleEpoch.Works ∧ Reward.Audit.StartEpoch.Works ∧ Oracles.Audit.AdapterRecord.WhoCan ∧
  Oracles.Audit.AdapterCrank.WhoCan ∧ Oracles.Audit.EwmaCrank.WhoCan ∧
  Insurance.Audit.InitPoolCall.OnlyAndAlwaysIfAllowed
/-- Each of these calls changes only the accounts that it is about. -/
def OnlyTheirAccounts : Prop :=
  PortfolioText.OnlyTheseAccounts ∧ ClearPosition.ClosesOnePosition ∧ Cranks.WindDown.Effect ∧
  Resolve.ResolveCall.Effect ∧ Resolve.ClaimCall.Effect ∧ OwnerOps.CloseMkt.Effect ∧ TakeoverText.OnlyTheseAccounts ∧
  Reward.Audit.SettleEpoch.NothingElseChanges ∧ Reward.Audit.StartEpoch.NothingElseChanges ∧
  Oracles.Audit.AdapterRecord.NothingElse ∧ Oracles.Audit.AdapterCrank.NothingElse ∧
  Oracles.Audit.EwmaCrank.NothingElse ∧ PayIn.GoalGetsIt ∧ Insurance.Audit.InitPoolCall.PayerPaysTheRent
/-- Refreshes of one dex in a row, from `c` to `c'`, of the portfolios `ps`. A refused one changes nothing. -/
inductive Refreshes (pid dex : Pubkey) : Chain → List Pubkey → Chain → Prop where
  | none (c) : Refreshes pid dex c [] c
  | next (r : PortfolioText.Call IxOp.refreshLeg) {ps c'} : r.Happened → r.pid = pid → r.dex.key = dex →
      Refreshes pid dex r.after ps c' → Refreshes pid dex r.c (r.portfolio.key :: ps) c'
/-- No gain is left unpaid in a market that pays gains. -/
def Paid (c : Chain) (p : Pubkey) : Prop :=
  ∀ l ∈ positions c p, (marketAt c l.market).status = STATUS_ACTIVE → l.posPnl = 0
/-- **NEW.** From the same chain, two runs of refreshes of the same portfolios, any order and number. If at the end of
both none of these has an unpaid gain, all accounts are the same. -/
def PaidMeansSameResult : Prop := ∀ pid dex c c₁ c₂ ps qs,
  Refreshes pid dex c ps c₁ → Refreshes pid dex c qs c₂ → (∀ p, p ∈ ps ↔ p ∈ qs) →
  (∀ p ∈ ps, Paid c₁ p ∧ Paid c₂ p) → PortfolioText.SameAccounts c₁ c₂
/-- **NEW.** After a price, another one for the market in the same slot is refused. -/
def OnePriceInASlot : Prop := ∀ d e : Cranks.Price, Positions.Limits d.mkt.before → d.ok →
  e.mkt.before = d.mkt.after → Positions.Limits e.mkt.before → e.c.slot = d.c.slot → ¬ e.ok

def Promises : Prop := NobodyIsNamed ∧ OnlyTheirAccounts ∧ PortfolioText.UpToDateAfterwards ∧
  PortfolioText.UpToDateMeansNothingToDo ∧ PaidMeansSameResult ∧ OnePriceInASlot
end Percolator.Audit.Keepers
