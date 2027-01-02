import Percolator.Core.Proofs.CrossMarginRoundOne

/-!
# Cross margin in full (4): a second refresh per trader leaves everybody up to date

Every price change is booked. A refresh now only pays gains, and in no market can a gain that could not be paid be paid
afterwards.
-/
set_option autoImplicit false

namespace Percolator.Core.Proofs.CrossMarginFull
open LeanSVM LeanSVM.Verify Percolator Percolator.Core
open Percolator.Core.Audit Percolator.Core.Audit.Positions Percolator.Core.Audit.Headline
open Percolator.Core.Audit.Exit (Unsigned)
open Percolator.Core.Audit.PortfolioText (Call)

attribute [local irreducible] positions moved

/-- One refresh in a DEX where every price change is booked. -/
theorem round_two_step {c : Chain} {pid dex vault p : Pubkey} {w : Pubkey → Rat} (h : Exit.Holder c pid dex vault p)
    (settled : ∀ q, PortfolioOf c pid dex q → SettledAt c q) (good : Good c pid dex w) :
    ∃ c', (∀ m c'', Unsigned pid c' m c'' → Unsigned pid c (m + 1) c'') ∧ Kept c c' pid dex vault w ∧
      (∀ q, PortfolioOf c' pid dex q → SettledAt c' q) ∧ UpToDate c' p ∧
      (∀ q, PortfolioOf c pid dex q → UpToDate c q → UpToDate c' q) ∧
      (∀ q, PortfolioOf c pid dex q →
        (money c' q + ((positions c' q).map (·.posPnl.toNat)).sum : Int) =
          money c q + ((positions c q).map (·.posPnl.toNat)).sum) := by
  have mineSettled := settled p h.is
  obtain ⟨c', path, ready, move, up, worth, idx, only, unpaid, owes, fwd, bwd⟩ := refresh_settled h mineSettled
  have holder := h.move ready move h.is
  have others : ∀ q, q ≠ p → PortfolioOf c pid dex q → positions c' q = positions c q :=
    fun q ne is => positions_eq_of_acct (move.others q ne is)
  have done : SettledAt c' p := fun l inside =>
    ((up.1 l (List.mem_filter.mp inside).1) (of_decide_eq_true (List.mem_filter.mp inside).2)).1
  have settled' : ∀ q, PortfolioOf c' pid dex q → SettledAt c' q := by
    intro q is l inside
    by_cases mine : q = p
    · subst mine
      exact done l inside
    have was := (move.portfolio q).mp is
    rw [sided_eq_of_acct (move.others q mine was)] at inside
    rw [idx _ (leg_market h.ready.sane was (List.mem_filter.mp inside).1)]
    exact settled q was l inside
  have good' : Good c' pid dex w := by
    intro q is l inside
    have was := (move.portfolio q).mp is
    have old : ∃ l0 ∈ positions c q, l0.market = l.market := by
      by_cases mine : q = p
      · subst mine
        obtain ⟨l0, in0, -, same, -⟩ := bwd l inside
        exact ⟨l0, in0, same⟩
      · exact ⟨l, by rw [← others q mine was]; exact inside, rfl⟩
    obtain ⟨l0, in0, same⟩ := old
    obtain ⟨active, fit, owed⟩ := good q was l0 in0
    rw [same] at active fit owed
    have market := same ▸ leg_market h.ready.sane was in0
    refine ⟨?_, fun q' is' l' inside' here => ?_, owes _ fit _ owed⟩
    · rw [only _ market]
      exact active
    have still := settled' q' is' l' inside'
    rw [here] at still
    have nothing : moved l' (index (marketAt c' l.market) l'.side) = 0 := by
      unfold moved
      rw [← still, Int.sub_self, Int.zero_mul, Int.zero_ediv]
      rfl
    rw [nothing, Int.mul_zero, Int.zero_ediv]
    omega
  have kept : Kept c c' pid dex vault w := by
    refine ⟨ready, holder.there, holder.lives, holder.numbered, move.portfolio,
      fun k => ⟨move.back k, fun m => (move.market k m).1⟩, idx, good', fun q is l inside => ?_,
      fun q is l inside => ?_⟩
    · by_cases mine : q = p
      · subst mine
        exact fwd l inside
      · exact ⟨l, by rw [others q mine is]; exact (List.mem_filter.mp inside).1, rfl, rfl, rfl, rfl⟩
    · by_cases mine : q = p
      · subst mine
        exact bwd l inside
      · exact ⟨l, by rw [← others q mine is]; exact inside, rfl, rfl, rfl, rfl, rfl⟩
  refine ⟨c', path, kept, settled', up, fun q is was => ?_, fun q is => ?_⟩
  · by_cases mine : q = p
    · exact mine ▸ up
    have same := move.others q mine is
    have places := others q mine is
    have record : portfolioAt c' q = portfolioAt c q := by unfold portfolioAt; rw [same]
    have market : ∀ l ∈ positions c q, MarketOf c pid dex l.market := fun l m => leg_market h.ready.sane is m
    refine ⟨fun l inside side => ?_, fun l inside => ?_, ?_⟩
    · rw [places] at inside
      have old := was.1 l inside side
      dsimp only at old ⊢
      rw [only _ (market l inside)]
      exact old
    · rw [places] at inside
      obtain ⟨nothing, lock⟩ := was.2.1 l inside
      exact ⟨unpaid _ (market l inside) _ nothing, lock⟩
    · rw [record, places]
      exact was.2.2
  · by_cases mine : q = p
    · subst mine
      rw [worth]
      exact settled_worthNow_eq mineSettled
    have same := move.others q mine is
    rw [money_eq_of_acct same, positions_eq_of_acct same]

/-- **Round two.** -/
theorem round_two {pid dex vault : Pubkey} {w : Pubkey → Rat} : ∀ (todo : List Pubkey) {c : Chain},
    Exit.Ready c pid dex vault → DexOf c pid dex → (c.acctOrEmpty dex).lamports ≠ 0 → Exit.Numbers c pid dex →
    (∀ p ∈ todo, PortfolioOf c pid dex p) → (∀ q, PortfolioOf c pid dex q → SettledAt c q) → Good c pid dex w →
    ∃ n c2, n ≤ todo.length ∧ Unsigned pid c n c2 ∧ (∀ m c'', Unsigned pid c2 m c'' → Unsigned pid c (n + m) c'') ∧
      Kept c c2 pid dex vault w ∧ (∀ q, PortfolioOf c2 pid dex q → SettledAt c2 q) ∧ (∀ p ∈ todo, UpToDate c2 p) ∧
      (∀ q, PortfolioOf c pid dex q → UpToDate c q → UpToDate c2 q) ∧
      (∀ q, PortfolioOf c pid dex q →
        (money c2 q + ((positions c2 q).map (·.posPnl.toNat)).sum : Int) =
          money c q + ((positions c q).map (·.posPnl.toNat)).sum)
  | [], c, ready, there, lives, numbers, _, settled, good =>
    ⟨0, c, Nat.le_refl _, Unsigned.done c, fun m c'' next => (Nat.zero_add m).symm ▸ next,
      Kept.refl ready there lives numbers good, settled, fun _ m => absurd m List.not_mem_nil,
      fun _ _ up => up, fun _ _ => rfl⟩
  | p :: rest, c, ready, there, lives, numbers, are, settled, good => by
    have mine := are p List.mem_cons_self
    obtain ⟨c', step, kept, settled', up, stays, worth⟩ :=
      round_two_step ⟨ready, mine, there, lives, numbers⟩ settled good
    obtain ⟨n, c2, few, -, path, kept2, all, ups, stays2, worth2⟩ :=
      round_two rest kept.ready kept.there kept.lives kept.numbers
        (fun r m => (kept.portfolios r).mpr (are r (List.mem_cons_of_mem _ m))) settled' kept.good
    have both : ∀ m c'', Unsigned pid c2 m c'' → Unsigned pid c (n + 1 + m) c'' := fun m c'' next => by
      have := step (n + m) c'' (path m c'' next)
      rwa [show n + 1 + m = n + m + 1 by omega]
    refine ⟨n + 1, c2, by rw [List.length_cons]; omega, both 0 c2 (Unsigned.done c2), both, kept.trans kept2, all,
      fun q member => ?_, fun q is was => stays2 q ((kept.portfolios q).mpr is) (stays q is was),
      fun q is => (worth2 q ((kept.portfolios q).mpr is)).trans (worth q is)⟩
    · rcases List.mem_cons.mp member with rfl | member
      · exact stays2 q ((kept.portfolios q).mpr mine) up
      · exact ups q member

end Percolator.Core.Proofs.CrossMarginFull
