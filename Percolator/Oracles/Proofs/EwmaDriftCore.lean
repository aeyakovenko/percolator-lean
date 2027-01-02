import Percolator.Core.Proofs.FundingUnderTheCap
import Percolator.Core.Proofs.PaysStep
import Percolator.Core.Proofs.RowTables
import Percolator.Oracles.Proofs.EwmaDriftSteps

/-!
# Percolator.Oracles.Proofs.EwmaDriftCore

One call of Core in the drift: either it is a price update, and the market's last price is of this slot, or the price
stays and so does the sum since then, as it stands now.
-/
set_option autoImplicit false

namespace Percolator.Oracles.Proofs.EwmaDriftCore
open LeanSVM LeanSVM.Verify LeanSVM.Verify.HandlerContract Percolator Percolator.Core Percolator.Core.Audit
open Percolator.Core.Audit.Never Percolator.Core.Audit.Funding Percolator.Core.Audit.Cranks
open Percolator.Core.Proofs.Never Percolator.Core.Proofs.Lend Percolator.Oracles.Proofs.EwmaDriftSteps

/-- A price update writes the slot, and only into a market whose last price is older. -/
theorem price_dated (d : Price) (ok : d.ok) : d.mkt.after.lastOracleSlot = d.c.slot ∧
    d.mkt.before.lastOracleSlot < d.c.slot := by
  obtain ⟨w, moved, after, -⟩ := Core.Audit.Cranks.price_written d ok
  refine ⟨?_, ?_⟩
  · rw [after]
    rfl
  · unfold Impl.NewPrice.move at moved
    obtain ⟨_, later, -⟩ := Query.Scalar.eval_ok_bind.mp moved
    exact of_decide_eq_true (Query.Scalar.eval_ok_require.mp later)

/-- The premium's words and the sum are as before, or a trade wrote them in this slot. -/
private theorem stamped_kept {a b : Rec.Market} {slot : UInt64} (cfg : b.fundingCfg = a.fundingCfg)
    (move : b.maxMoveBps = a.maxMoveBps) (last : b.lastOracleSlot = a.lastOracleSlot)
    (is : Stamped a b slot.toNat) (held : Held a) : stoodAt b slot.toNat = stoodAt a slot.toNat := by
  rcases is with ⟨ewma, since, due, sum⟩ | ⟨since, -, sum⟩
  · unfold stoodAt
    rw [Proofs.FundingOwedAt.same ewma since due last cfg move]
    unfold stood owed
    rw [sum, due]
  · have sum := sum.resolve_left fun none => held.elim (fun h => h none.1) (fun h => h none.2)
    unfold stoodAt at sum ⊢
    rw [Proofs.FundingOwedAt.stamped since, sum]
    omega

/-- **One call of Core** on a market that was there before it and is there after. -/
theorem coreKept (dep : Deployment) (dex k : Pubkey) : CoreKept dep dex k := by
  intro a b metas sg data calls reached one is now _
  have rules : OnlyMarketCounters (marketAt a k) (marketAt b k) := by
    have each := Core.Proofs.MarketEach.marketOpSteps
    have last := marketsLast_entry each reached (reached_statuses each reached) one
    rcases last.stays _ _ is with ⟨-, rules, -⟩ | ⟨-, gone⟩
    · exact rules
    · have size := now.2.1
      rw [gone] at size
      exact absurd size (by decide)
  have numbered := Proofs.Never.reached_numbered opsStep reached
  have sane := (Proofs.Never.reached_sane opsStep reached).2
  by_cases priced : byteArrayRead data 0 = IxOp.updateOracle
  · have entry : dep.entrypoint = Percolator.Core.program := reached.1
    have saneAfter := (opsStep dep a b metas sg data calls reached numbered sane one).2 dex
    have all := Percolator.Core.Proofs.Pays.of_call Percolator.Core.itself
      (Q := fun x => x = b → Kept (marketAt a k) (marketAt x k) a.slot)
      entry priced one (fun d ok pid start _ _ done => by
        have eq : d.after.acctOrEmpty k = d.committed.acctOrEmpty k := by
          refine d.after_acct ok (.inl ?_)
          rw [done]
          exact saneAfter.2.2.2 k (.inr (.inl now))
        have view : marketAt d.committed k = marketAt d.after k := by
          unfold marketAt
          rw [eq]
        rw [view]
        obtain ⟨st, post, mem, _, _, _, _, _, _, _, _, _, _, ran, _, _⟩ := d.ran_routed Core.Audit.Cranks.routes_price ok
        have count := (CheckedDispatch.exactly_ok d.fits mem ran).1
        let call : Price := { d with enough := Nat.le_of_eq count.symm }
        have worked : call.ok := ok
        obtain ⟨_, -, -, -, -, only⟩ := Core.Audit.Cranks.price_written call worked
        by_cases here : k = call.mkt.key
        · have old : marketAt a k = call.mkt.before := by
            change _ = marketAt d.c call.mkt.key
            rw [start, here]
          have new : marketAt d.after k = call.mkt.after := by
            change _ = marketAt d.after call.mkt.key
            rw [here]
          have slots : call.c.slot = a.slot := congrArg Chain.slot start
          obtain ⟨at_, older⟩ := price_dated call worked
          rw [old, new, ← slots]
          exact .inl ⟨at_, older⟩
        · have same : d.after.acctOrEmpty k = d.c.acctOrEmpty k :=
            call.after_of_onlyChanges worked only fun m => here (List.mem_singleton.mp m)
          have view : marketAt d.after k = marketAt a k := by
            unfold marketAt
            rw [same, start]
          rw [view]
          exact .inr ⟨rfl, rfl, fun _ => rfl⟩) rfl
    exact all
  · have live := (numbered.markets dex k is).1
    have within : Within a b k :=
      (Percolator.Core.Proofs.Lend.step ⟨reached, live.1, one⟩ is now).resolve_right fun ⟨_, _, _, _, _, _, call, signed⟩ => by
        cases call
        exact priced signed.1
    obtain ⟨⟨mark, last, -, -⟩, premium⟩ := within.2.1 now.2.1
    have cfg : (marketAt b k).fundingCfg = (marketAt a k).fundingCfg ∧
        (marketAt b k).maxMoveBps = (marketAt a k).maxMoveBps := by
      have rules := rules
      unfold OnlyMarketCounters at rules
      rw [rules]
      exact ⟨rfl, rfl⟩
    exact .inr ⟨mark, last, fun held => stamped_kept cfg.1 cfg.2 last premium held⟩

end Percolator.Oracles.Proofs.EwmaDriftCore
