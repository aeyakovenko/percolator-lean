import Percolator.Core.Proofs.TradeSentence9

/-!
# What a trade books, for the sentences over histories

A trade moves no money: for every DEX, its records keep their sum and the vault is the account it was. So the vaults
that covered the records cover them still.
-/
set_option autoImplicit false

namespace Percolator.Core.Proofs.TradeDone

open LeanSVM LeanSVM.Verify LeanSVM.Verify.Query LeanSVM.Verify.DslArith Percolator Percolator.Core
open Percolator.Core.Audit Percolator.Core.Audit.Positions Percolator.Core.Audit.TradeText
open Percolator.Core.Impl.TradeFill

/-- The accounts whose records a trade changes. -/
def changed (d : Deal) : List Pubkey := d.a :: d.b :: d.fills.map (·.market)

theorem changed_nodup {d : Deal} {matcher : List Pubkey} (done : Done d matcher) : (changed d).Nodup := by
  have sizes : Rec.Portfolio.accountSize.toNat ≠ Rec.Market.size.toNat := by decide
  have notMarket (p : Pubkey) (is : PortfolioOf d.before d.pid d.dex p) : p ∉ d.fills.map (·.market) := fun h => by
    obtain ⟨f, mem, e⟩ := List.mem_map.mp h
    have isM := (done.markets f mem).1
    rw [e] at isM
    exact sizes (is.2.1.symm.trans isM.2.1)
  unfold changed
  rw [List.nodup_cons, List.nodup_cons, List.mem_cons]
  exact ⟨fun h => h.elim done.two (notMarket _ done.records.1), notMarket _ done.records.2, done.apart⟩

/-- A trade writes no token account. `plain`: the matcher's accounts belong to no token program. -/
theorem token_account_kept {d : Deal} {matcher : List Pubkey} (done : Done d matcher)
    (notToken : NotATokenProgram d.pid)
    (plain : ∀ k ∈ matcher, (d.before.acctOrEmpty k).owner ≠ splTokenProgId ∧
      (d.before.acctOrEmpty k).owner ≠ splToken2022ProgId)
    {v : Pubkey} (token : (d.before.acctOrEmpty v).owner = splTokenProgId ∨
      (d.before.acctOrEmpty v).owner = splToken2022ProgId) : d.after.acctOrEmpty v = d.before.acctOrEmpty v := by
  have ours : (d.before.acctOrEmpty v).owner ≠ d.pid := fun e => by
    rw [e] at token
    exact token.elim notToken.1 notToken.2
  have a : v ≠ d.a := fun e => ours (e ▸ done.records.1.1)
  have b : v ≠ d.b := fun e => ours (e ▸ done.records.2.1)
  have m : v ∉ d.fills.map (·.market) := fun h => by
    obtain ⟨f, mem, e⟩ := List.mem_map.mp h
    exact ours (e ▸ (done.markets f mem).1.1)
  have other : v ∉ matcher := fun h => token.elim (plain v h).1 (plain v h).2
  obtain ⟨_, _, rs, pa, pb, -, -, -, written⟩ := done.calculation
  refine written.only v fun h => ?_
  rcases List.mem_append.mp h with h | h
  · rcases List.mem_cons.mp h with h | h
    · exact a h
    rcases List.mem_cons.mp h with h | h
    · exact b h
    exact other h
  · exact m h

/-- For every DEX `dex`, the records of the changed accounts keep their sum, and no other account's record changes. -/
theorem records_booked {d : Deal} {matcher : List Pubkey} (done : Done d matcher)
    (sane : Sane d.before d.pid d.dex) (dex : Pubkey) :
    owedByAll d.after d.pid dex (changed d) = owedByAll d.before d.pid dex (changed d) ∧
    ∀ k ∉ changed d, owedBy d.after d.pid dex k = owedBy d.before d.pid dex k := by
  refine ⟨?_, fun k out => ?_⟩
  · by_cases is : dex = d.dex
    · rw [is]
      exact records_kept done sane
    have zero (c : Chain) (k : Pubkey) (rec_ : MarketOf c d.pid d.dex k ∨ PortfolioOf c d.pid d.dex k) :
        owedBy c d.pid dex k = 0 := by
      have sizes : Rec.Portfolio.accountSize.toNat ≠ Rec.Market.size.toNat := by decide
      have noM : ¬ MarketOf c d.pid dex k := fun h => rec_.elim
        (fun m => is (h.2.2.2.symm.trans m.2.2.2)) (fun p => sizes (p.2.1.symm.trans h.2.1))
      have noP : ¬ PortfolioOf c d.pid dex k := fun h => rec_.elim
        (fun m => sizes (h.2.1.symm.trans m.2.1)) (fun p => is (h.2.2.2.symm.trans p.2.2.2))
      unfold owedBy
      dsimp only
      rw [ite_eq_right noM, ite_eq_right noP]
    refine congrArg List.sum (List.map_congr_left fun k hk => ?_)
    have rec_ : MarketOf d.before d.pid d.dex k ∨ PortfolioOf d.before d.pid d.dex k := by
      rcases List.mem_cons.mp hk with rfl | hk
      · exact .inr done.records.1
      rcases List.mem_cons.mp hk with rfl | hk
      · exact .inr done.records.2
      obtain ⟨f, mem, rfl⟩ := List.mem_map.mp hk
      exact .inl (done.markets f mem).1
    rw [zero _ _ rec_, zero _ _ (rec_.imp (kinds_after done k).1.mpr (kinds_after done k).2.1.mpr)]
  · have a : k ≠ d.a := fun h => out (h ▸ List.mem_cons_self)
    have b : k ≠ d.b := fun h => out (h ▸ List.mem_cons_of_mem _ List.mem_cons_self)
    have m : k ∉ d.fills.map (·.market) := fun h => out (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h))
    rcases stranger_of done a b m with keep | ⟨o1, o2⟩
    · simp only [owedBy, MarketOf, PortfolioOf, marketAt, portfolioAt, keep]
      rfl
    · have zero (c : Chain) (o : (c.acctOrEmpty k).owner ≠ d.pid) : owedBy c d.pid dex k = 0 := by
        unfold owedBy
        dsimp only
        rw [ite_eq_right (fun h : MarketOf c d.pid dex k => o h.1),
          ite_eq_right (fun h : PortfolioOf c d.pid dex k => o h.1)]
      rw [zero _ o2, zero _ o1]

/-- **A trade books nothing**: what `MoneyStep` over histories asks of one call, for every DEX and every vault that is
    a token account. -/
theorem booked {d : Deal} {matcher : List Pubkey} (done : Done d matcher) (sane : Sane d.before d.pid d.dex)
    (notToken : NotATokenProgram d.pid)
    (plain : ∀ k ∈ matcher, (d.before.acctOrEmpty k).owner ≠ splTokenProgId ∧
      (d.before.acctOrEmpty k).owner ≠ splToken2022ProgId)
    (dex : Pubkey) {vault : Pubkey} (token : (d.before.acctOrEmpty vault).owner = splTokenProgId ∨
      (d.before.acctOrEmpty vault).owner = splToken2022ProgId) :
    (changed d).Nodup ∧ MoneyBooked d.pid dex vault (changed d) d.before d.after ∧
      d.after.acctOrEmpty vault = d.before.acctOrEmpty vault := by
  have keep := token_account_kept done notToken plain token
  have money := records_booked done sane dex
  have same : tokens d.after vault = tokens d.before vault := by unfold tokens; rw [keep]
  exact ⟨changed_nodup done, ⟨by rw [money.1, same], money.2⟩, keep⟩

end Percolator.Core.Proofs.TradeDone
