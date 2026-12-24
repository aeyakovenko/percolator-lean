import Percolator.Core.Audit.Headline
import Percolator.Core.Audit.Takeover
import Percolator.Core.Proofs.Booked
import LeanSVM.Verify.Hygiene

/-! `OnlyTheseAccounts` (12) of the Takeover page, with its old text, from the sentences that stay there and
`Headline.KeepsSane`. The lemmas of `Booked` speak of any records. -/
set_option autoImplicit false

namespace Percolator.Core.Derive.OldTakeoverMoney
open LeanSVM LeanSVM.Verify Percolator Percolator.Core Percolator.Core.Audit Percolator.Core.Audit.Positions
open Percolator.Core.Audit.TakeoverText Percolator.Core.Proofs.Booked

def OldOnlyTheseAccounts : Prop := ∀ r : Call, r.Happened →
  r.OnlyChanges [r.hit.market, r.loser.key, r.taker.key] ∧
  (∀ m ∈ r.markets, m.OnlyDataChanges) ∧ r.loser.OnlyDataChanges ∧ r.taker.OnlyDataChanges ∧
  OnlySums r.loser.before r.loser.after ∧ OnlySums r.taker.before r.taker.after ∧ Sane r.after r.pid r.dex.key ∧
  ∀ dex vault, vault ∉ [r.hit.market, r.loser.key, r.taker.key] →
    MoneyBooked r.pid dex vault [r.hit.market, r.loser.key, r.taker.key] r.c r.after

theorem onlyTheseAccounts (onlyIf : OnlyIf) (theFee : TheFee) (stays : MarketStays) (these : OnlyTheseAccounts)
    (keeps : Headline.KeepsSane) : OldOnlyTheseAccounts := by
  intro r h
  obtain ⟨only, markets, l, t, sl, st, isM', isL', isT'⟩ := these r h
  refine ⟨only, markets, l, t, sl, st, keeps _ { r with enough := Nat.zero_le _ } _ h.1
    (fun same => absurd same (by decide)) h.2, fun dex vault apart => ?_⟩
  have same (k : Pubkey) (no : k ∉ [r.hit.market, r.loser.key, r.taker.key]) := r.after_of_onlyChanges h.1 only no
  obtain ⟨⟨-, -, -, -, -, -, -, isL, isT, all, -⟩, -, one, -⟩ := onlyIf r h
  have isM : MarketOf r.c r.pid r.dex.key r.hit.market := by
    obtain ⟨x, is⟩ := List.length_eq_one_iff.mp one
    have m : x ∈ r.asked := by rw [is]; exact List.mem_singleton.mpr rfl
    have here : r.hit.market = x.1 := by
      change (r.asked.map (·.1)).headD Pubkey.zero = _
      rw [is]
      rfl
    obtain ⟨⟨a, i⟩, at_, rfl⟩ := List.mem_map.mp (List.mem_filter.mp m).1
    rw [here]
    exact all _ (List.mem_map_of_mem (List.fst_mem_of_mem_zipIdx at_))
  refine ⟨?_, fun k no => owedBy_same (same k no)⟩
  have still : tokens r.after vault = tokens r.c vault := by
    unfold tokens
    rw [same vault apart]
  rw [still]
  refine congrArg (· + _) ?_
  obtain ⟨paid, got⟩ := theFee r h
  have market := (stays r h).1
  change marketAt r.after r.hit.market = _ at market
  simp only [owedByAll, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  rw [owedBy_market isM, owedBy_market isM', owedBy_portfolio isL, owedBy_portfolio isL', owedBy_portfolio isT,
    owedBy_portfolio isT', market]
  unfold cash at paid got
  by_cases e : r.dex.key = dex
  · simp only [ite_eq_left e]
    change r.hit.m.realizedPool.toNat + r.hit.m.insurance.toNat + r.hit.m.rewardAccrued.toNat + r.hit.m.buffer.toNat +
        (r.loser.after.capital.toNat + r.loser.after.totalLockedMm.toNat +
          (r.taker.after.capital.toNat + r.taker.after.totalLockedMm.toNat + 0)) =
      r.hit.m.realizedPool.toNat + r.hit.m.insurance.toNat + r.hit.m.rewardAccrued.toNat + r.hit.m.buffer.toNat +
        (r.loser.before.capital.toNat + r.loser.before.totalLockedMm.toNat +
          (r.taker.before.capital.toNat + r.taker.before.totalLockedMm.toNat + 0))
    omega
  · simp only [ite_eq_right e]

end Percolator.Core.Derive.OldTakeoverMoney

#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Core.Derive.OldTakeoverMoney."
