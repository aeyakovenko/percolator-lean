import Percolator.Core.Audit.Positions
import Percolator.Core.Audit.Trade
import Percolator.Core.Audit.TradeOp11
import Percolator.Core.Audit.WithdrawCollateral

/-!
Two old kernel claims from `Verify/AbstractKernelSpecsCtx.lean`, from today's page sentences alone.

`postAdlRawAddU64_err_wipedOut`: nothing is opened on a side that has units and no contract left
(`wiped_side_opens_nothing`; `OnlyWhatFits` is part of every trade page's sentences).
`postAdlRawAddU64_err_overfull`: a side with more contracts than units is refused. No market within `Limits`, so none
in a sane DEX, is in that state (`no_side_is_overfull`).

`creditMarketFromLoser_spec` (what a loser pays repays lent insurance first): after a trade, insurance and lent
insurance together are what they were, and the market's pool holds money only if nothing is lent (`lent_before_pool`).

The freshness clause of `handleWithdrawCollateral_complete`: `withdraw_needs_settled_positions`.
-/
set_option autoImplicit false

namespace Percolator.Core.OldKernelClaims
open LeanSVM LeanSVM.Verify Percolator Percolator.Core Percolator.Core.Audit Percolator.Core.Audit.Positions

theorem wiped_side_opens_nothing (d : TradeText.Deal) (fits : TradeText.OnlyWhatFits d) (f : TradeText.Fill) (mem : f ∈ d.fills)
    (opens : 0 < f.bothOpen d.before) :
    ((f.m d.before).oiLong = 0 → (f.m d.before).rawBasisLong = 0) ∧
    ((f.m d.before).oiShort = 0 → (f.m d.before).rawBasisShort = 0) := by
  obtain ⟨-, -, -, -, -, -, -, wiped, -⟩ := (fits f mem).1
  exact wiped opens

theorem no_side_is_overfull {c : Chain} {pid dex k : Pubkey} (sane : Sane c pid dex) (market : MarketOf c pid dex k) :
    (marketAt c k).oiLong ≤ (marketAt c k).rawBasisLong ∧ (marketAt c k).oiShort ≤ (marketAt c k).rawBasisShort := by
  have limits := sane.2.2.1 k market
  unfold Limits at limits
  obtain ⟨-, -, -, l, s, -⟩ := limits
  exact ⟨l, s⟩

theorem lent_before_pool (d : TradeText.Deal) (written : List Pubkey) (rest : TradeText.NothingElseChanges d written)
    (f : TradeText.Fill) (mem : f ∈ d.fills) (market : MarketOf d.after d.pid d.dex f.market) :
    (f.m d.after).insurance.toNat + (f.m d.after).insFronted.toNat =
      (f.m d.before).insurance.toNat + (f.m d.before).insFronted.toNat ∧
    ((f.m d.after).realizedPool = 0 ∨ (f.m d.after).insFronted = 0) := by
  obtain ⟨-, sane, -, fills⟩ := rest
  have limits : Limits (f.m d.after) := sane.2.2.1 f.market market
  have pool : (f.m d.after).realizedPool = 0 ∨ (f.m d.after).insFronted = 0 := by
    unfold Limits Lending at limits
    grind
  exact ⟨(fills f mem).2.2.2.2.1, pool⟩

theorem withdraw_needs_settled_positions (only : Withdraw.OnlyIf) (d : Withdraw.Call)
    (ok : d.ok) : Settled d.c d.pfl.key ∧ Priced d.c d.pfl.key ∧ ∀ l ∈ d.positions, l.cachedMm ≤ l.lockedMm := by
  obtain ⟨-, -, settled, priced, all⟩ := only.1 d ok
  exact ⟨settled, priced, fun l mem => (all l mem).2.1⟩

end Percolator.Core.OldKernelClaims
