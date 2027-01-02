import Percolator.Core.Proofs.CreateMarketSane
import Percolator.Core.Proofs.History
import Percolator.Core.Proofs.WithdrawSane

/-! # Op 2: a new market gets a new number, and every DEX and every other market stays -/
set_option autoImplicit false

namespace Percolator.Core.Proofs.CreateMarket
open LeanSVM LeanSVM.Verify
open Percolator Percolator.Core Percolator.Core.Audit Percolator.Core.Audit.Never
open Percolator.Core.Audit.CreateMarket Percolator.Core.Impl.CreateMarket Percolator.Core.Proofs.Never

/-- The call closes no account. -/
theorem committed_is (d : Call) (ok : d.ok) (k : Pubkey) :
    d.committed.acctOrEmpty k = d.after.acctOrEmpty k := by
  have only := (effect d ok).1
  by_cases listed : k ∈ [d.dex.key, d.market.key]
  · have funded : (d.after.acctOrEmpty k).lamports ≠ 0 := by
      obtain ⟨-, -, dexIs, marketIs, -⟩ := effect d ok
      simp only [List.mem_cons, List.not_mem_nil, or_false] at listed
      rcases listed with rfl | rfl
      · change d.dex.new.lamports ≠ 0
        rw [dexIs.2.1]
        exact dexIs.1
      · change d.market.new.lamports ≠ 0
        rw [marketIs.2.1]
        exact marketIs.1
    exact (d.after_survivor ok funded).symm
  · rw [d.after_of_onlyChanges ok only listed, only k listed]

theorem createMarket_step (d : Call) (ok : d.ok) : Step d.pid d.c d.committed := by
  obtain ⟨-, -, -, -, -, -, isDex, -, isNew, -, room, -⟩ := (works d).mp ok
  obtain ⟨-, -, dexIs, -, dexData, -⟩ := effect d ok
  have was : LiveDex d.c d.pid d.dex.key := ⟨isDex.2, isDex.1⟩
  have counted : dexAt d.committed d.dex.key =
      { d.dex.before with nextMarketId := d.dex.before.nextMarketId + 1 } := by
    unfold dexAt
    rw [committed_is d ok]
    exact dex_is d ok
  have up : (d.dex.before.nextMarketId + 1).toNat = d.dex.before.nextMarketId.toNat + 1 := by
    rw [UInt64.toNat_add]
    exact Nat.mod_eq_of_lt room
  have rest : ∀ k, k ≠ d.dex.key → k ≠ d.market.key → d.committed.acctOrEmpty k = d.c.acctOrEmpty k :=
    fun k a b => (committed_is d ok k).trans (other d ok a b)
  constructor
  · intro x live
    by_cases dex : x = d.dex.key
    · subst dex
      refine ⟨⟨⟨?_, ?_, ?_⟩, ?_⟩, ?_⟩
      · rw [committed_is d ok]
        change d.dex.new.owner = d.pid
        rw [dexIs.2.1]
        exact isDex.2.1
      · rw [committed_is d ok]
        exact dexIs.2.2.trans isDex.2.2.1
      · rw [committed_is d ok]
        change byteArrayReadU32 d.dex.new.data 0 = _
        rw [dexData, ← Words.put_eq]
        refine (Words.u32_other (fun w hw => ?_) _).trans isDex.2.2.2
        rcases List.mem_singleton.mp hw with rfl
        exact .inl (show 0 + 4 ≤ (72 : UInt64).toNat by decide)
      · rw [committed_is d ok]
        change d.dex.new.lamports ≠ 0
        rw [dexIs.2.1]
        exact dexIs.1
      · rw [counted]
        refine UInt64.le_iff_toNat_le.mpr ?_
        change d.dex.before.nextMarketId.toNat ≤ (d.dex.before.nextMarketId + 1).toNat
        omega
    · have market : x ≠ d.market.key := fun e => by
        have size := live.1.2.1
        rw [e] at size
        exact absurd (isNew.2.2.1.symm.trans size) (by decide)
      unfold LiveDex DexOf dexAt at *
      rw [rest x dex market]
      exact ⟨live, UInt64.le_refl _⟩
  · intro x k is
    obtain ⟨-, -, -, -, dexSize⟩ := accounts d ok x
    by_cases market : k = d.market.key
    · subst market
      have record : marketAt d.committed d.market.key = marketOf (seen d) d.c.slot := by
        unfold marketAt
        rw [committed_is d ok]
        exact market_is d ok
      have mine : d.dex.key = x := by
        have named := is.2.2.2
        rw [record] at named
        exact named
      subst mine
      refine .inr ⟨was, ?_, ?_, ?_⟩
      · change _ ≤ (marketAt d.committed d.market.key).marketId
        rw [record]
        exact UInt64.le_refl _
      · change (marketAt d.committed d.market.key).marketId < _
        rw [record, counted]
        refine UInt64.lt_iff_toNat_lt.mpr ?_
        change d.dex.before.nextMarketId.toNat < (d.dex.before.nextMarketId + 1).toNat
        omega
      · have now : d.committed.slot = d.c.slot := by
          unfold LeanSVM.Verify.Attempt.committed
          obtain ⟨post, run, accepted⟩ := ok
          rw [d.result_of_run run accepted]
          rfl
        rw [record, now]
        rfl
    · have dex : k ≠ d.dex.key := fun e => by
        have size := is.2.1
        rw [e, committed_is d ok] at size
        exact absurd (dexSize.symm.trans size) (by decide)
      unfold MarketOf marketAt at *
      rw [rest k dex market] at is ⊢
      exact .inl ⟨is, counters_refl _⟩
  · intro x k is
    obtain ⟨-, -, none_, -, dexSize⟩ := accounts d ok x
    have dex : k ≠ d.dex.key := fun e => by
      have size := is.2.1
      rw [e, committed_is d ok] at size
      exact absurd (dexSize.symm.trans size) (by decide)
    have market : k ≠ d.market.key := fun e => by
      subst e
      unfold PortfolioOf portfolioAt at is none_
      rw [committed_is d ok] at is
      exact none_ is
    unfold PortfolioOf portfolioAt at *
    rw [rest k dex market] at is
    exact .inl is
  · intro x is
    refine .inl ?_
    by_cases dex : x = d.dex.key
    · exact dex ▸ was.1
    obtain ⟨-, -, -, -, dexSize⟩ := accounts d ok x
    have market : x ≠ d.market.key := fun e => by
      obtain ⟨-, -, -, marketOnly, -⟩ := effect d ok
      have long : (d.committed.acctOrEmpty d.market.key).data.size = Rec.Market.size.toNat := by
        rw [committed_is d ok]
        change d.market.new.data.size = _
        rw [(effect d ok).2.2.2.2.2, DslLifecycle.applyWordsBytes_size]
        exact ((works d).mp ok).2.2.2.2.2.2.2.2.1.2.2.1
      exact absurd (long.symm.trans (e ▸ is.2.1)) (by decide)
    unfold DexOf at *
    rw [rest x dex market] at is
    exact is
  · intro x live
    by_cases dex : x = d.dex.key
    · subst dex
      have before : dexAt d.c d.dex.key = d.dex.before := rfl
      rw [counted, before]
    have market : x ≠ d.market.key := fun e => by
      have size := live.1.2.1
      rw [e] at size
      exact absurd (isNew.2.2.1.symm.trans size) (by decide)
    unfold dexAt
    rw [rest x dex market]

theorem saneOpStep_createMarket : SaneOpStep IxOp.createMarket :=
  saneOpStep_of_handler Percolator.Core.itself fun _ run ran _ _ _ sane =>
    let d : Call := { run with enough := Nat.le_of_eq (exactlyFour run ran).symm }
    ⟨createMarket_step d ran, fun dex =>
      Withdraw.sane_records (later := Percolator.DexSol.after_committed d ran) (keepsSane d ran dex (sane dex)) fun k
          _ => committed_is d ran k⟩

end Percolator.Core.Proofs.CreateMarket
