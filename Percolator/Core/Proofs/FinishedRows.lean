import Percolator.Core.Proofs.FinishedStep
import Percolator.Core.Proofs.Claim
import Percolator.Core.Proofs.ClearPositionFacts
import Percolator.Core.Proofs.CloseEmptied
import Percolator.Core.Proofs.CreateMarket
import Percolator.Core.Proofs.Cranks
import Percolator.Core.Proofs.InitDex
import Percolator.Core.Proofs.OwnerSane
import Percolator.Core.Proofs.PayIn
import Percolator.Core.Proofs.PortfolioSane
import Percolator.Core.Proofs.PotPayout
import Percolator.Core.Proofs.Price
import Percolator.Core.Proofs.Resolve
import Percolator.Core.Proofs.WithdrawRan

/-!
# A finished market stays finished, operation by operation (never page, 2f)

Each theorem is about the handler's own attempt and the chain right after the instruction. The trades and the takeover
are in `FinishedStep`.
-/
set_option autoImplicit false

namespace Percolator.Core.Proofs.Finished

open LeanSVM LeanSVM.Verify Percolator Percolator.Core
open Percolator.Core.Audit Percolator.Core.Audit.Positions Percolator.Core.Audit.Never

/-- A token account is no market. -/
private theorem token {c c' : Chain} {pid k : Pubkey} (is165 : (c.acctOrEmpty k).data.size = 165) :
    Quiet c c' pid k := .fresh fun _ is =>
  absurd (is165.symm.trans is.2.1) (by decide)

private theorem not_market {n : Nat} (size : n = 165 ∨ n = Rec.Dex.size.toNat ∨ n = Rec.Portfolio.accountSize.toNat ∨
    n = 0) : n ≠ Rec.Market.size.toNat := by
  rcases size with rfl | rfl | rfl | rfl <;> decide

theorem initDex (d : Audit.InitDex.Call) (ok : d.ok) : ∀ k, Quiet d.c d.after d.pid k := fun k => by
  rcases Proofs.InitDex.untouched d ok k with same | ⟨-, now⟩
  · exact .same (congrArg (·.data) same)
  · exact .gone now.not_record.1

open Percolator.Core.Audit.CreateMarket in
theorem createMarket (d : Audit.CreateMarket.Call) (ok : d.ok) : ∀ k, Quiet d.c d.after d.pid k := by
  have allowed := (Proofs.CreateMarket.works d).mp ok
  obtain ⟨-, -, -, -, -, -, isDex, -, unused, -⟩ := allowed
  obtain ⟨only, -, dexData, -⟩ := Proofs.CreateMarket.nothingElseChanges d ok
  refine of_keys [d.dex.key, d.market.key] (fun k out => d.after_of_onlyChanges ok only out) fun k m => ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false] at m
  rcases m with rfl | rfl
  · have size : (d.after.acctOrEmpty d.dex.key).data.size = Rec.Dex.size.toNat := dexData.2.2.trans isDex.2.2.1
    exact .gone (not_market (.inr (.inl size)))
  · refine .fresh fun x is => ?_
    have zero : (0 : UInt32) = Rec.Market.marker := unused.2.2.2.symm.trans is.2.2.1
    exact absurd zero (by decide)

open Percolator.Core.Audit.Cranks in
theorem price (d : Price) (ok : d.ok) : ∀ k, Quiet d.c d.after d.pid k := by
  have active := (price_checks d ok).2.2.2.2.2.2.1
  obtain ⟨_, -, -, -, -, only⟩ := price_written d ok
  refine of_keys [d.mkt.key] (fun k out => d.after_of_onlyChanges ok only out) fun k m => ?_
  obtain rfl := List.mem_singleton.mp m
  refine .open_ fun resolved => ?_
  exact absurd (active.symm.trans resolved) (by decide)

open Percolator.Core.Audit.Cranks in
theorem newPfl (d : NewPfl) (ok : d.ok) : ∀ k, Quiet d.c d.after d.pid k := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, unused⟩ := (init_works d).mp ok
  obtain ⟨-, -, -, -, only⟩ := init_effect d ok
  refine of_keys [d.pfl.key] (fun k out => d.after_of_onlyChanges ok only out) fun k m => ?_
  obtain rfl := List.mem_singleton.mp m
  refine .fresh fun x is => ?_
  have zero : (0 : UInt32) = Rec.Market.marker := unused.symm.trans is.2.2.1
  exact absurd zero (by decide)

theorem deposit {kind : Audit.PayIn.Goal} (d : Audit.PayIn.Call kind) (ok : d.ok) :
    ∀ k, Quiet d.c d.after d.pid k := by
  obtain ⟨-, -, -, -, -, -, -, takes, -⟩ := Audit.PayIn.onlyIf.1 kind d ok
  obtain ⟨got, -, after, -⟩ := Audit.PayIn.goalGetsIt kind d ok
  obtain ⟨only, -⟩ := Audit.PayIn.nothingElseChanges kind d ok
  have moves := Audit.PayIn.tokensArrive kind d ok
  refine of_keys [d.goal.key, d.source.key, d.vault.key] (fun k out => d.after_of_onlyChanges ok only out)
    fun k m => ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false] at m
  rcases m with rfl | rfl | rfl
  · cases kind with
    | portfolio => exact .gone (not_market (.inr (.inr (.inl after.1.2.2.1))))
    | crossMarginBuffer =>
      have gained : Rec.Market.readBytes d.goal.new.data =
          Audit.PayIn.intoBuffer (rolled (Rec.Market.readBytes d.goal.old.data) (hourOf d.c)) d.amount := got
      obtain ⟨_, _, _, _, only_⟩ :=
        Audit.PayIn.into_only (Rec.Market.readBytes d.goal.old.data) (hourOf d.c) d.amount
      have same : marketAt d.after d.goal.key = _ := gained.trans only_
      exact .kept (by rw [same]; rfl) (by rw [same]; rfl)
    | bankruptcyBuffer =>
      have gained : marketAt d.after d.goal.key = { marketAt d.c d.goal.key with
          bankruptcyBuffer := (marketAt d.c d.goal.key).bankruptcyBuffer + d.amount } := got
      exact .kept (by rw [gained]) (by rw [gained])
  · exact token moves.source.2.1
  · exact token moves.destination.2.1

open Percolator.Core.Audit.Withdraw in
theorem withdraw (d : Audit.Withdraw.Call) (ok : d.ok) : ∀ k, Quiet d.c d.after d.pid k := by
  have p := Proofs.Withdraw.did ok
  have old := p.isPortfolio
  have new := p.pflAfter ok
  refine of_keys [d.pfl.key, d.dest.key, d.vault.key] (fun k out => d.after_of_onlyChanges ok p.only out)
    fun k m => ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false] at m
  rcases m with rfl | rfl | rfl
  · have size : d.pfl.new.data.size = Rec.Portfolio.accountSize.toNat := by
      rw [new]
      exact (Words.put_size _ _).trans old.2.2.1
    exact .gone (not_market (.inr (.inr (.inl size))))
  · exact token p.paid.destination.2.1
  · exact token p.paid.source.2.1

open Percolator.Core.Audit.PotPayout in
theorem potPayout {pot : Pot} (d : Audit.PotPayout.Call pot) (ok : d.ok) : ∀ k, Quiet d.c d.after d.pid k := by
  have allowed : d.Allowed := Audit.PotPayout.onlyIf.1 pot d ok
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, some, held, -⟩ := allowed
  obtain ⟨now, -, -⟩ := Audit.PotPayout.onlyThisPotPays pot d ok
  obtain ⟨only, -⟩ := Audit.PotPayout.nothingElseChanges pot d ok
  have moves := Audit.PotPayout.tokensArrive pot d ok
  refine of_keys [d.mkt.key, d.dest.key, d.vault.key] (fun k out => d.after_of_onlyChanges ok only out)
    fun k m => ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false] at m
  rcases m with rfl | rfl | rfl
  · have moved : marketAt d.after d.mkt.key = pot.take d.market d.amount := now
    cases pot
    case reward =>
      intro dex _ done x _
      have none_ : d.mkt.before.rewardAccrued = 0 := done.2.2
      change d.amount ≤ d.mkt.before.rewardAccrued at held
      rw [none_] at held
      exact absurd (Nat.lt_of_lt_of_le (UInt64.lt_iff_toNat_lt.mp some) (UInt64.le_iff_toNat_le.mp held))
        (Nat.lt_irrefl 0)
    case crossMarginBuffer =>
      have keeps : (rolled d.mkt.before (hourOf d.c)).totalPosPnl = d.mkt.before.totalPosPnl ∧
          (rolled d.mkt.before (hourOf d.c)).rewardAccrued = d.mkt.before.rewardAccrued := by
        unfold rolled
        split
        · exact ⟨rfl, rfl⟩
        split <;> exact ⟨rfl, rfl⟩
      exact .kept (by rw [moved]; exact keeps.1) (by rw [moved]; exact keeps.2)
    case bankruptcyBuffer => exact .kept (by rw [moved]; rfl) (by rw [moved]; rfl)
  · exact token moves.destination.2.1
  · exact token moves.source.2.1

/-- The refresh and Op 12 list only markets where the portfolio has a position. -/
theorem portfolio {op : UInt8} (r : PortfolioText.Call op) (which : r.isRefresh ∨ r.isClose) (ok : r.ok)
    (sane : ∀ dex, Sane r.c r.pid dex) : ∀ k, Quiet r.c r.after r.pid k := by
  have happ : r.Happened := ⟨ok, sane _⟩
  obtain ⟨only, -, -⟩ := Proofs.PortfolioRan.onlyTheseAccounts r which ok
  have whole := Proofs.PortfolioRan.wholePortfolio r which happ
  have isP := whole.2.1
  refine of_keys (r.portfolio.key :: r.markets.map (·.key)) (fun k out => r.after_of_onlyChanges ok only out)
    fun k m => ?_
  rcases List.mem_cons.mp m with first | listed
  · have after := (Proofs.PortfolioSane.portfolio_iff which happ r.portfolio.key).mpr isP
    rw [first]
    exact .gone (not_market (.inr (.inr (.inl after.2.1))))
  obtain ⟨l, inside, rfl⟩ := List.mem_map.mp (whole.2.2.1.mem_iff.mp listed)
  intro dex is done
  exact absurd rfl (unheld sane done isP inside)

/-- Clearing needs a market that is active or winds down. -/
theorem clear (d : Audit.ClearPosition.Call) (ok : d.ok) (sane : ∀ dex, Sane d.c d.pid dex) :
    ∀ k, Quiet d.c d.after d.pid k := by
  have status := (Proofs.ClearPosition.onlyIf.1 d ok).2.2.2.2.2
  have isPfl := Proofs.ClearPosition.is_portfolio d ok
  obtain ⟨-, -, portfolio, -, -, rest, -⟩ := Proofs.ClearPosition.closesOnePosition d ⟨ok, sane _⟩
  refine of_keys [d.mkt.key, d.pfl.key] (fun k out => d.after_of_onlyChanges ok rest out) fun k m => ?_
  rcases List.mem_cons.mp m with first | m
  · rw [first]
    refine .open_ fun resolved => ?_
    have now : d.m.status = STATUS_RESOLVED := resolved
    rcases status with h | h
    all_goals exact absurd (h.symm.trans now) (by decide)
  · rw [List.mem_singleton.mp m]
    exact .gone (not_market (.inr (.inr (.inl portfolio.2.1))))

open Percolator.Core.Audit.Cranks in
theorem windDown (d : WindDown) (ok : d.ok) : ∀ k, Quiet d.c d.after d.pid k := by
  have active := ((windDown_works d).mp ok).2.2.2.2.1
  obtain ⟨-, -, -, only⟩ := windDown_effect d ok
  refine of_keys [d.mkt.key] (fun k out => d.after_of_onlyChanges ok only out) fun k m => ?_
  obtain rfl := List.mem_singleton.mp m
  refine .open_ fun resolved => ?_
  exact absurd (active.symm.trans resolved) (by decide)

open Percolator.Core.Audit.Resolve in
theorem resolve (d : ResolveCall) (ok : d.ok) : ∀ k, Quiet d.c d.after d.pid k := by
  obtain ⟨-, -, -, -, winding, -⟩ := resolve_onlyIf d ok
  obtain ⟨-, -, -, only⟩ := resolve_effect d ok
  refine of_keys [d.mkt.key] (fun k out => d.after_of_onlyChanges ok only out) fun k m => ?_
  obtain rfl := List.mem_singleton.mp m
  refine .open_ fun resolved => ?_
  exact absurd (winding.symm.trans resolved) (by decide)

open Percolator.Core.Audit.Resolve in
/-- A claim needs a position, and a finished market has none. -/
theorem claim (d : Audit.Resolve.ClaimCall) (ok : d.ok) (sane : ∀ dex, Sane d.c d.pid dex) :
    ∀ k, Quiet d.c d.after d.pid k := by
  have allowed : d.Allowed := claim_onlyIf d ok
  obtain ⟨-, -, -, -, -, -, atPfl, -, -, index, active, market, -⟩ := allowed
  obtain ⟨-, -, -, -, -, -, -, pflRec, only⟩ := claim_effect d ok
  have isPfl : PortfolioOf d.c d.pid d.pfl.before.dex d.pfl.key := ⟨atPfl.2.1, atPfl.2.2.1, atPfl.2.2.2, rfl⟩
  have inside : d.leg ∈ positions d.c d.pfl.key :=
    List.mem_filter.mpr ⟨List.mem_map.mpr ⟨d.index, List.mem_range.mpr index, rfl⟩, by simpa using active⟩
  refine of_keys [d.mkt.key, d.pfl.key] (fun k out => d.after_of_onlyChanges ok only out) fun k m => ?_
  rcases List.mem_cons.mp m with first | m
  · rw [first]
    intro dex is done
    exact absurd market (unheld sane done isPfl inside)
  · rw [List.mem_singleton.mp m]
    exact .gone (not_market (.inr (.inr (.inl pflRec.2.2.1))))

open Percolator.Core.Audit.OwnerOps in
theorem matcher (d : Matcher) (ok : d.ok) : ∀ k, Quiet d.c d.after d.pid k := by
  obtain ⟨-, -, -, is, only⟩ := matcher_effect d ok
  refine of_keys [d.pfl.key] (fun k out => d.after_of_onlyChanges ok only out) fun k m => ?_
  obtain rfl := List.mem_singleton.mp m
  exact .gone (not_market (.inr (.inr (.inl is.2.2.1))))

open Percolator.Core.Audit.OwnerOps in
theorem closePortfolio (d : ClosePfl) (ok : d.ok) : ∀ k, Quiet d.c d.after d.pid k := by
  obtain ⟨closed, paid, -, only⟩ := portfolio_closed d ok
  refine of_keys [d.pfl.key, d.owner.key] (fun k out => d.after_of_onlyChanges ok only out) fun k m => ?_
  rcases List.mem_cons.mp m with first | m
  · rw [first]
    have size := (gone d ok _ closed.2.1 closed.2.2).1
    exact .gone (not_market (.inr (.inr (.inr size))))
  · rw [List.mem_singleton.mp m]
    exact .same (congrArg (·.data) paid)

open Percolator.Core.Audit Percolator.Core.Audit.OwnerOps in
theorem closeEmptied (d : CloseEmptiedText.Call) (ok : d.ok) : ∀ k, Quiet d.c d.after d.pid k := by
  obtain ⟨shut, paid, -, only⟩ := CloseEmptiedText.closed d ok
  refine of_keys [d.pfl.key, d.taker.key] (fun k out => d.after_of_onlyChanges ok only out) fun k m => ?_
  rcases List.mem_cons.mp m with first | m
  · rw [first]
    have size := (gone d ok _ shut.2.1 shut.2.2).1
    exact .gone (not_market (.inr (.inr (.inr size))))
  · rw [List.mem_singleton.mp m]
    exact .same (congrArg (·.data) paid)

/-- Closing a market leaves no account there, and only gives its SOL away. About the chain after the transaction: the
empty account is gone by then. -/
theorem closeMarket (d : Audit.OwnerOps.CloseMkt) (ok : d.ok) (sane : ∀ dex, Sane d.c d.pid dex) :
    ∀ k, Quiet d.c d.committed d.pid k := fun k => by
  obtain ⟨-, -, -, -, -, at_, -⟩ := Audit.OwnerOps.market_onlyIf d ok
  obtain ⟨closed, moved, total, only⟩ := Audit.OwnerOps.market_closed d ok
  by_cases mine : k = d.mkt.key
  · have size : (d.committed.acctOrEmpty d.mkt.key).data.size = 0 := closed.2.1
    rw [mine]
    exact .gone (not_market (.inr (.inr (.inr size))))
  by_cases dest : k = d.dest.key
  · have is : MarketOf d.c d.pid d.mkt.before.dex d.mkt.key := ⟨at_.2.1, at_.2.2.1, at_.2.2.2, rfl⟩
    have lives : (d.c.acctOrEmpty d.mkt.key).lamports ≠ 0 := (sane _).2.2.2 _ (.inr (.inl is))
    have left : (d.after.acctOrEmpty d.dest.key).lamports ≠ 0 := fun none_ => by
      have sum : (d.after.acctOrEmpty d.dest.key).lamports.toNat =
          (d.c.acctOrEmpty d.dest.key).lamports.toNat + (d.c.acctOrEmpty d.mkt.key).lamports.toNat := total
      rw [none_] at sum
      refine lives (UInt64.toNat_inj.mp ?_)
      change _ = 0
      change 0 = _ at sum
      omega
    have eq : d.after.acctOrEmpty k = d.committed.acctOrEmpty k := dest ▸ d.after_survivor ok left
    have same : d.after.acctOrEmpty k =
        { d.c.acctOrEmpty k with lamports := (d.after.acctOrEmpty k).lamports } := dest ▸ moved
    refine .same ?_
    rw [← eq, same]
  · exact .same (congrArg (·.data) (only k (by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]
      exact ⟨mine, dest⟩)))

end Percolator.Core.Proofs.Finished
