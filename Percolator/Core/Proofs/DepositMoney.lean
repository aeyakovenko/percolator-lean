import Percolator.Core.Proofs.Deposit
import Percolator.Core.Proofs.Money

/-!
# Deposits keep the money complete: sentence 8 of `Audit/Deposit.lean`
-/
namespace Percolator.Core.Proofs.Deposit
open LeanSVM LeanSVM.Verify Percolator Percolator.Core Percolator.Core.Audit Percolator.Core.Audit.Deposit CashFrame

theorem theMoneyIsThere : TheMoneyIsThere := by
  intro d h f live
  obtain ⟨-, -, -, -, -, isTok, moved⟩ := tokensArrive d h
  obtain ⟨arrive, -⟩ := moved f
  obtain ⟨other, -, kept⟩ := nothingElseChanges d h
  obtain ⟨own, vlt, src, -⟩ := kept f
  obtain ⟨⟨dexIs, goalIs⟩, goalNew⟩ := goalGetsIt d h
  have goalNew := goalNew f
  have allowed := (onlyWithPermission d h).2
  have dexNew := (theDexCounts d h f).2.2
  have sized {k : Pubkey} {n : Nat} (hn : n ≠ Market.size.toNat ∧ n ≠ PflOff.size.toNat) (c : Chain)
      (z : (c.acctOrEmpty k).data.size = n) (dx : Pubkey) : recorded c d.pid dx k = 0 :=
    Money.recorded_size (z ▸ hn.1) (z ▸ hn.2)
  have same (k : Pubkey) (hk : k ∉ [d.goal.key, d.dex.key, d.from_.key, d.vault.key]) :
      d.after.accts k = d.c.accts k := (other k hk).elim id fun gone => gone.2.2.trans (by
    cases e : d.c.accts k with
    | none => rfl
    | some a => exact absurd (lookup_eq e ▸ gone.2.1) (live k gone.1 a e))
  have sameAcct (k : Pubkey) (hk : k ∉ [d.goal.key, d.dex.key, d.from_.key, d.vault.key]) :
      d.after.acctOrEmpty k = d.c.acctOrEmpty k := by
    unfold Chain.acctOrEmpty
    rw [same k hk]
  have others (dx k : Pubkey) (hk : k ≠ d.goal.key) : recorded d.after d.pid dx k =
      recorded d.c d.pid dx k := by
    have dexSize := (own d.dex.key (by simp)).2.2.trans dexIs.2.1
    have srcSize := src.2.1.trans (isTok d.from_.key (by simp)).2.1
    have vltSize := vlt.2.1.trans (isTok d.vault.key (by simp)).2.1
    by_cases h0 : k = d.dex.key
    · subst h0
      rw [sized (by decide) _ dexSize, sized (by decide) _ dexIs.2.1]
    by_cases h3 : k = d.from_.key
    · subst h3
      rw [sized (by decide) _ srcSize, sized (by decide) _ (isTok d.from_.key (by simp)).2.1]
    by_cases h5 : k = d.vault.key
    · subst h5
      rw [sized (by decide) _ vltSize, sized (by decide) _ (isTok d.vault.key (by simp)).2.1]
    exact Money.recorded_same (sameAcct k (by simp [hk, h0, h3, h5]))
  have grows (dx : Pubkey) : recorded d.after d.pid dx d.goal.key =
      recorded d.c d.pid dx d.goal.key + if d.dex.key = dx then d.amount.toNat else 0 := by
    have new := own d.goal.key (by simp)
    revert goalIs goalNew
    cases d.kind with
    | portfolio =>
      intro g n
      have g' : IsPortfolio d.after d.pid d.dex.key d.goal.key := ⟨new.1, new.2.2.trans g.2.1,
        (congrArg PortfolioHeader.magic n.2.1).trans g.2.2.1, (congrArg PortfolioHeader.dex n.2.1).trans g.2.2.2⟩
      rw [Money.recorded_portfolio g', Money.recorded_portfolio g, n.2.1]
      have add := MathAuto.toNat_add_eq n.1
      split
      · simp only [add]
        exact Nat.add_right_comm ..
      · rfl
    | insurance =>
      intro g n
      have g' : IsMarket d.after d.pid d.dex.key d.goal.key := ⟨new.1, new.2.2.trans g.1.2.1,
        (congrArg Market.magic n.2).trans g.1.2.2.1, (congrArg Market.dex n.2).trans g.1.2.2.2⟩
      rw [Money.recorded_market g', Money.recorded_market g.1, n.2]
      have add := MathAuto.toNat_add_eq n.1
      split
      · simp only [add]
        simp only [Call.market]
        omega
      · rfl
    | buffer =>
      intro g n
      have g' : IsMarket d.after d.pid d.dex.key d.goal.key := ⟨new.1, new.2.2.trans g.1.2.1,
        (congrArg Market.magic n.2).trans g.1.2.2.1, (congrArg Market.dex n.2).trans g.1.2.2.2⟩
      rw [Money.recorded_market g', Money.recorded_market g.1, n.2]
      have add := MathAuto.toNat_add_eq n.1
      split
      · simp only [add]
        simp only [Call.market]
        omega
      · rfl
  refine ⟨⟨?_, fun k hk => others _ k (by simpa using hk)⟩, fun dex' vault' nd nv lock => ⟨?_, fun k _ => ?_⟩⟩
  · simp only [recordedIn, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
    rw [grows, ite_eq_left rfl, arrive]
    omega
  · have clean : vault' ∉ [d.goal.key, d.dex.key, d.from_.key, d.vault.key] := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]
      refine ⟨fun e => lock.1 (e ▸ ?_), fun e => lock.1 (e ▸ dexIs.1), fun e => ?_, nv⟩
      · revert goalIs
        cases d.kind with
        | portfolio => exact fun g => g.1
        | insurance => exact fun g => g.1.1
        | buffer => exact fun g => g.1.1
      · subst e
        rcases allowed with ⟨o, -⟩ | ⟨o, -⟩
        · exact lock.2.2.2 (lock.2.1.symm.trans o ▸ (onlyWithPermission d h).1)
        · exact absurd (lock.2.2.1.symm.trans o) (by decide)
    simp only [recordedIn, List.map_nil, List.sum_nil, tokens, sameAcct _ clean]
  · by_cases hk : k = d.goal.key
    · subst hk
      rw [grows, ite_eq_right nd.symm]
      rfl
    · exact others dex' k hk

end Percolator.Core.Proofs.Deposit
