import Percolator.Core.Audit.ClearPosition
import Percolator.Core.Audit.Portfolio
import Percolator.Core.Audit.Trade
import Percolator.Core.Proofs.TradeWorks

/-!
# Old promises about the parts of a trade and of a refresh

From `PromiseCoreKernelFwd`, `AbstractKernelSpecs` and `AbstractKernelSpecsCtx` at e2d03e89aff4 (percolator-lean#420).
These were about functions of the old program. The sentences here are about whole calls, or about `move`, which
moves contracts in every trade and takeover.

- `bilateralReduceCore_full_close_fwd`: `full_close`, for each side by itself: who closes all that they hold always can,
  also in a cut market, and keeps no unit.
- `bilateralReduceCore_full_close_sweeps_zero_cap`, `witness_236_adl_full_close`: WEAKER. Who closes only a part on a
  cut side can keep units that are worth no contract. The old trade removed them in the same call. Now they stay
  (`remainder_stays`, with the old numbers) until somebody calls `ClearPosition`, which anybody can right after the
  trade (`remainder_clears`). Until then the position keeps its place and needs at least the market's smallest margin.
- `creditMarketFromLoser_spec`: `loser_pays_in`.
- `postAdlRawAddU64_err_wipedOut`: `none_opens`. `postAdlRawAddU64_err_overfull`: `Sane` excludes the state.
-/
set_option autoImplicit false

namespace OldKernel
open LeanSVM LeanSVM.Verify LeanSVM.Verify.Query LeanSVM.Verify.DslArith Percolator Percolator.Core
open Percolator.Core.Audit Percolator.Core.Audit.Positions Percolator.Core.Audit.TradeText
open Percolator.Core.Impl.TradeSides Percolator.Core.Impl.Settle

/-- Closing all `held` contracts works on every side, cut or not, and takes every unit. -/
theorem full_close {s : Side} {had held : UInt64} (cut : s.contracts.toNat ≤ s.units.toNat) (raw : s.units ≤ MAX_RAW)
    (part : had.toNat ≤ s.units.toNat)
    (holds : held.toNat = Proofs.TradeSides.worth s.units.toNat s.contracts.toNat had.toNat) :
    ∃ s', (move s had held held 0).eval = .ok (s', had, 0) := by
  obtain ⟨s', taken, h⟩ := Proofs.TradeWorks.move_works cut raw part holds (UInt64.le_refl held)
  have all := h
  simp only [move, Scalar.eval_ok_bind, Scalar.eval_ok_require, Scalar.eval_ok_pure, Scalar.eval_ite, decide_true,
    ite_true] at all
  obtain ⟨_, _, _, same, _, _, _, _, _, _, out⟩ := all
  cases same
  cases out
  exact ⟨_, h⟩

/-- The old numbers: 4 contracts and 6 units on the short side. Who has 3 units (2 contracts) closes 1. The old trade
left 3 contracts and 3 units, and nothing of the position. Now 1 unit of 4 stays, which is worth no contract. -/
theorem remainder_stays :
    (move ⟨0, 4, 6⟩ 3 2 1 0).eval = .ok (⟨0, 3, 4⟩, 2, 0) ∧ Proofs.TradeSides.worth 4 3 (3 - 2) = 0 :=
  ⟨rfl, by decide⟩

/-- After a trade anybody can clear what a trader keeps, if it is worth no contract. `d` is a successful Op 11 or 23. -/
theorem remainder_clears (works : ClearPosition.ItWorks) {d : Deal} {written : List Pubkey} (all : Sentences d written)
    {p : Pubkey} (one : p ∈ [d.a, d.b]) {l : Rec.Leg} (mine : l ∈ positions d.after p) (open_ : l.side ≠ SIDE_FLAT)
    (active : (marketAt d.after l.market).status = STATUS_ACTIVE)
    (nothing : contracts l (marketAt d.after l.market) = 0)
    (r : ClearPosition.Call) (chain : r.c = d.after) (program : r.pid = d.pid) (market : r.mkt.key = l.market)
    (portfolio : r.pfl.key = p) (two : r.metas.length = 2) (w0 : r.mkt.writable) (w1 : r.pfl.writable)
    (data : r.ix.size = 1) (vault : Pubkey) (covers : VaultCovers d.after d.pid d.dex vault) : r.ok := by
  obtain ⟨-, -, -, -, hidden, -, -, -, -, -, -, rest, stays, -⟩ := all
  have real : PortfolioOf d.after d.pid d.dex p := stays.1 p one
  have sane := rest.2.1
  have dex : r.dex = d.dex := by
    change (portfolioAt r.c r.pfl.key).dex = d.dex
    rw [chain, portfolio]
    exact real.2.2.2
  have settled := ((hidden p one).2.1 l mine open_).1
  have here : MarketOf d.after d.pid d.dex l.market := ((sane.2.1 p real).2.2.2 l mine).1
  have m : r.m = marketAt d.after l.market := by
    change marketAt r.c r.mkt.key = _
    rw [chain, market]
  refine works r l vault two w0 w1 ?_ ?_ ?_ ⟨data, ?_, ?_, market.symm, open_, ?_, .inr ⟨?_, ?_⟩⟩
  · rwa [chain, program, dex]
  · rwa [chain, program, dex]
  · rwa [chain, program, dex, portfolio]
  · rwa [chain, program, dex, market]
  · rwa [chain, portfolio]
  · rwa [m]
  · rwa [m]
  · rwa [m]

/-- What a loser pays gives back lent insurance first, and the rest goes to the pool. `r` is a refresh. -/
theorem loser_pays_in (money : PortfolioText.MarketMoney) (refused : PortfolioText.BrokeIsRefused) {op : UInt8}
    (r : PortfolioText.Call op) (which : r.isRefresh) (happened : r.Happened) (l : Rec.Leg) (mine : l ∈ r.mine)
    (noGain : r.paid l = 0) :
    let m := r.m l
    let m' := marketAt r.after l.market
    let back := min (r.loss l) m.insFronted.toNat
    m'.insFronted.toNat + back = m.insFronted.toNat ∧ m'.insurance.toNat = m.insurance.toNat + back ∧
    m'.realizedPool.toNat = m.realizedPool.toNat + (r.loss l - back) := by
  have full : r.missing l = 0 := Nat.eq_zero_of_not_pos (refused r which happened l mine)
  obtain ⟨pool, insurance, lent, -⟩ := money r (.inl which) happened l mine
  simp only [noGain, full, Nat.sub_zero, Nat.zero_min, Nat.add_zero, Nat.zero_sub] at pool insurance lent
  exact ⟨lent, insurance, pool⟩

/-- No trade opens anything while a side has units and no contract. -/
theorem none_opens {d : Deal} {written : List Pubkey} (all : Sentences d written) {f : Fill} (mem : f ∈ d.fills)
    (dead : ((f.m d.before).oiLong = 0 ∧ (f.m d.before).rawBasisLong ≠ 0) ∨
      ((f.m d.before).oiShort = 0 ∧ (f.m d.before).rawBasisShort ≠ 0)) : f.bothOpen d.before = 0 := by
  obtain ⟨-, -, -, -, -, -, -, alive, -⟩ := (all.1 f mem).1
  refine Nat.eq_zero_of_not_pos fun opens => ?_
  rcases dead with ⟨none, some⟩ | ⟨none, some⟩
  · exact some ((alive opens).1 none)
  · exact some ((alive opens).2 none)

end OldKernel
