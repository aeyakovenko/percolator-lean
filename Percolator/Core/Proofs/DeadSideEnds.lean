import Percolator.Core.Proofs.DeadSideRelease

/-!
# A market without contracts opens again (5): `MarketOpensAgain` (`Audit/Exit.lean`)
-/
set_option autoImplicit false

namespace Percolator.Core.Proofs.DeadSideEnds
open LeanSVM LeanSVM.Verify Percolator Percolator.Core
open Percolator.Core.Audit Percolator.Core.Audit.Positions Percolator.Core.Audit.Exact
open Percolator.Core.Audit.Exit (Unsigned OthersAreYoung lossNow NoContracts UnitHolders Reopened WindsDown
  MarketOpensAgain)
open Percolator.Core.Audit.PortfolioText (Call)
open Percolator.Core.Proofs.Exit

theorem release_units {pid dex vault mkt : Pubkey} : ∀ (todo : List Pubkey) {c : Chain},
    todo.Nodup → Ready c pid dex vault → DexOf c pid dex → (c.acctOrEmpty dex).lamports ≠ 0 →
    Exit.Numbers c pid dex → MarketOf c pid dex mkt → NoContracts (marketAt c mkt) →
    Young c (marketAt c mkt) → (∀ p ∈ todo, PortfolioOf c pid dex p ∧ Settles c p) →
    ∃ n c', n ≤ 2 * todo.length ∧ (∀ m c'', Unsigned pid c' m c'' → Unsigned pid c (n + m) c'') ∧
      (∀ k, PortfolioOf c' pid dex k ↔ PortfolioOf c pid dex k) ∧
      (∀ q, q ∉ todo → PortfolioOf c pid dex q → c'.acctOrEmpty q = c.acctOrEmpty q) ∧
      (∀ p ∈ todo, Headline.money c p ≤ Headline.money c' p + lossNow c p) ∧
      ((Ready c' pid dex vault ∧ MarketOf c' pid dex mkt ∧ NoContracts (marketAt c' mkt) ∧
        Young c' (marketAt c' mkt) ∧ ∀ p ∈ todo, Freed c' mkt p) ∨ WindsDown c' mkt) := by
  intro todo
  intro c
  intro _
  intro _
  intro _
  intro _
  intro _
  intro _
  intro _
  intro _
  intro _
  set_option tactic.hygienic false in induction todo generalizing c
  · have h_lem := @release_units_nil
    have h_lem_1 := @release_units_cons
    rename_i a_1 a_2 a_3 a_4 a_5 a_6 a_7 a_8
    have fwd :
      ∃ (n : Nat),
        ∃ (c' : Chain),
          n ≤ 2 * List.length (α := Pubkey) [] ∧
            (∀ (m : Nat) (c'' : Chain), Unsigned pid c' m c'' → Unsigned pid c (n + m) c'') ∧
              (∀ (k : Pubkey), PortfolioOf c' pid dex k ↔ PortfolioOf c pid dex k) ∧
                (∀ (q : Pubkey),
                    ¬Membership.mem (γ := List Pubkey) [] q →
                      PortfolioOf c pid dex q → c'.acctOrEmpty q = c.acctOrEmpty q) ∧
                  (∀ (p : Pubkey),
                      Membership.mem (γ := List Pubkey) [] p →
                        Headline.money c p ≤ Headline.money c' p + lossNow c p) ∧
                    ((Ready c' pid dex vault ∧
                        MarketOf c' pid dex mkt ∧
                          NoContracts (marketAt c' mkt) ∧
                            Young c' (marketAt c' mkt) ∧
                              ∀ (p : Pubkey),
                                Membership.mem (γ := List Pubkey) [] p → Freed c' mkt p) ∨
                      WindsDown c' mkt) :=
      release_units_nil a_1 a_5 a_6 a_7
    simp_all only [List.nodup_nil, ne_eq, List.not_mem_nil, false_implies, implies_true,
      List.length_nil, Nat.mul_zero, Nat.le_zero_eq, not_false_eq_true, forall_const, and_true,
      true_and, exists_and_left, exists_eq_left, Nat.zero_add, List.nodup_cons, List.mem_cons,
      forall_eq_or_imp, List.length_cons, not_or, and_imp]
  · have h_lem := @release_units_nil
    have h_lem_1 := @release_units_cons
    rename_i a a_1 a_2 a_3 a_4 a_5 a_6 a_7 a_8
    have fwd :
      ∃ (n' : Nat),
        ∃ (c' : Chain),
          n' ≤ 2 * (head :: tail).length ∧
            (∀ (m : Nat) (c'' : Chain), Unsigned pid c' m c'' → Unsigned pid c (n' + m) c'') ∧
              (∀ (k : Pubkey), PortfolioOf c' pid dex k ↔ PortfolioOf c pid dex k) ∧
                (∀ (q : Pubkey),
                    ¬q ∈ head :: tail →
                      PortfolioOf c pid dex q → c'.acctOrEmpty q = c.acctOrEmpty q) ∧
                  (∀ (q : Pubkey),
                      q ∈ head :: tail → Headline.money c q ≤ Headline.money c' q + lossNow c q) ∧
                    ((Ready c' pid dex vault ∧
                        MarketOf c' pid dex mkt ∧
                          NoContracts (marketAt c' mkt) ∧
                            Young c' (marketAt c' mkt) ∧
                              ∀ (q : Pubkey), q ∈ head :: tail → Freed c' mkt q) ∨
                      WindsDown c' mkt) :=
      release_units_cons a a_1 a_2 a_3 a_4 a_5 a_6 a_7 a_8 @tail_ih
    have fwd_1 :
      ∃ (n : Nat),
        ∃ (c' : Chain),
          n ≤ 2 * List.length (α := Pubkey) [] ∧
            (∀ (m : Nat) (c'' : Chain), Unsigned pid c' m c'' → Unsigned pid c (n + m) c'') ∧
              (∀ (k : Pubkey), PortfolioOf c' pid dex k ↔ PortfolioOf c pid dex k) ∧
                (∀ (q : Pubkey),
                    ¬Membership.mem (γ := List Pubkey) [] q →
                      PortfolioOf c pid dex q → c'.acctOrEmpty q = c.acctOrEmpty q) ∧
                  (∀ (p : Pubkey),
                      Membership.mem (γ := List Pubkey) [] p →
                        Headline.money c p ≤ Headline.money c' p + lossNow c p) ∧
                    ((Ready c' pid dex vault ∧
                        MarketOf c' pid dex mkt ∧
                          NoContracts (marketAt c' mkt) ∧
                            Young c' (marketAt c' mkt) ∧
                              ∀ (p : Pubkey),
                                Membership.mem (γ := List Pubkey) [] p → Freed c' mkt p) ∨
                      WindsDown c' mkt) :=
      release_units_nil a_1 a_5 a_6 a_7
    simp_all only [ne_eq, exists_and_left, List.nodup_cons, List.mem_cons, forall_eq_or_imp,
      List.length_nil, Nat.mul_zero, Nat.le_zero_eq, List.not_mem_nil, not_false_eq_true,
      forall_const, false_implies, implies_true, and_true, true_and, exists_eq_left, Nat.zero_add,
      List.length_cons, not_or, and_imp, and_self]

theorem marketOpensAgain_settles_leg {dep : Deployment} {c : Chain} {dex mkt : Pubkey} {holders : List Pubkey}
    (statuses : Exit.Statuses) (reached : Reached Percolator.Core.program dep c)
    (ready : Ready c dep.progId dex (dexAt c dex).vaultPda)
    (none : NoContracts (marketAt c mkt)) (young : Young c (marketAt c mkt))
    (uh : UnitHolders c dep.progId dex mkt holders) (others : ∀ p ∈ holders, OthersAreYoung c mkt p)
    {p : Pubkey} (hp : p ∈ holders) {l : Rec.Leg} (hl : l ∈ positions c p) :
    (marketAt c l.market).status = STATUS_WINDDOWN ∨ (marketAt c l.market).status = STATUS_RESOLVED ∨
      ((marketAt c l.market).status = STATUS_ACTIVE ∧ Young c (marketAt c l.market)) := by
  have isP : PortfolioOf c dep.progId dex p :=
    by
    have h_use := uh.2.1 p hp
    have fwd : OthersAreYoung c mkt p := others p hp
    simp_all only [NoContracts, OthersAreYoung, ne_eq]
  have h_use := Exit.reachedSettles statuses reached ready isP (others p hp)
  have h_use_1 := none.1
  have h_use_2 := young
  by_cases h_case_10 : l.market = mkt
  · subst h_case_10
    have fwd : OthersAreYoung c l.market p := others p hp
    simp_all only [NoContracts, true_and, OthersAreYoung, ne_eq, and_self, or_true]
  · have fwd : OthersAreYoung c mkt p := others p hp
    have fwd_1 :
      (marketAt c l.market).status = STATUS_WINDDOWN ∨
        (marketAt c l.market).status = STATUS_RESOLVED ∨
          (marketAt c l.market).status = STATUS_ACTIVE ∧ Young c (marketAt c l.market) :=
      h_use l hl h_case_10
    simp_all only [NoContracts, true_and, OthersAreYoung, ne_eq, not_false_eq_true]

theorem marketOpensAgain_settles {dep : Deployment} {c : Chain} {dex mkt : Pubkey} {holders : List Pubkey}
    (statuses : Exit.Statuses) (reached : Reached Percolator.Core.program dep c)
    (ready : Ready c dep.progId dex (dexAt c dex).vaultPda)
    (none : NoContracts (marketAt c mkt)) (young : Young c (marketAt c mkt))
    (uh : UnitHolders c dep.progId dex mkt holders) (others : ∀ p ∈ holders, OthersAreYoung c mkt p) :
    ∀ p ∈ holders, PortfolioOf c dep.progId dex p ∧ Settles c p := by
  intro p
  intro _
  have h_use := uh.2.1
  have h_use_1 :
    ∀ {x_0 : Pubkey},
      x_0 ∈ holders →
        ∀ {l : Rec.Leg},
          l ∈ positions c x_0 →
            (marketAt c l.market).status = STATUS_WINDDOWN ∨
              (marketAt c l.market).status = STATUS_RESOLVED ∨
                (marketAt c l.market).status = STATUS_ACTIVE ∧ Young c (marketAt c l.market) :=
    marketOpensAgain_settles_leg statuses reached ready none young uh others
  rename_i a
  have fwd : OthersAreYoung c mkt p := others p a
  have fwd_1 : PortfolioOf c dep.progId dex p := h_use p a
  simp_all only [Settles, true_and]
  intro l a_1
  have fwd :
    (marketAt c l.market).status = STATUS_WINDDOWN ∨
      (marketAt c l.market).status = STATUS_RESOLVED ∨
        (marketAt c l.market).status = STATUS_ACTIVE ∧ Young c (marketAt c l.market) :=
    h_use_1 a a_1
  simp_all only

theorem marketOpensAgain_flat {c c' : Chain} {pid dex mkt : Pubkey} {holders : List Pubkey}
    (uh : UnitHolders c pid dex mkt holders)
    (portfolios : ∀ k, PortfolioOf c' pid dex k ↔ PortfolioOf c pid dex k)
    (untouched : ∀ q, q ∉ holders → PortfolioOf c pid dex q → c'.acctOrEmpty q = c.acctOrEmpty q)
    (freed' : ∀ p ∈ holders, Freed c' mkt p)
    (p : Pubkey) (isP : PortfolioOf c' pid dex p) (l : Rec.Leg) (inside : l ∈ positions c' p)
    (here : l.market = mkt) : l.side = SIDE_FLAT := by
  have h_use := uh.2.2
  have h_use_1 := portfolios
  have h_use_2 := untouched
  have h_use_3 := freed'
  by_cases h_case_15 : p ∈ holders
  · subst here
    have fwd : Freed c' l.market p := freed' p h_case_15
    simp_all only [implies_true, not_false_eq_true, positions, ne_eq, decide_not, List.mem_filter,
      List.mem_map, List.mem_range, Bool.not_eq_eq_eq_not, Bool.not_true, decide_eq_false_iff_not,
      UnitHolders, and_true, Freed, and_imp, forall_exists_index, forall_apply_eq_imp_iff₂,
      and_self]
    obtain ⟨left, right⟩ := inside
    obtain ⟨left_1, right_1⟩ := uh
    obtain ⟨w, h⟩ := left
    obtain ⟨left, right_2⟩ := h
    subst right_2
    simp_all only [not_false_eq_true]
  · subst here
    (grind [UnitHolders, Freed, positions])

theorem marketOpensAgain_reopened {c c' : Chain} {pid dex vault mkt : Pubkey} {holders : List Pubkey}
    (uh : UnitHolders c pid dex mkt holders)
    (portfolios : ∀ k, PortfolioOf c' pid dex k ↔ PortfolioOf c pid dex k)
    (untouched : ∀ q, q ∉ holders → PortfolioOf c pid dex q → c'.acctOrEmpty q = c.acctOrEmpty q)
    (ready' : Ready c' pid dex vault) (is' : MarketOf c' pid dex mkt) (none' : NoContracts (marketAt c' mkt))
    (young' : Young c' (marketAt c' mkt)) (freed' : ∀ p ∈ holders, Freed c' mkt p) :
    Reopened c' mkt := by
  have bases : (marketAt c' mkt).rawBasisLong = 0 ∧ (marketAt c' mkt).rawBasisShort = 0 :=
    by
    have h_use :=
      nobody_left ready'.exact is' (marketOpensAgain_flat uh portfolios untouched freed')
    simp_all only [and_self]
  have h_use := none'.1
  have h_use_1 := young'
  have h_use_2 := bases
  simp_all only [and_self, Reopened]

theorem marketOpensAgain_after_done {dep : Deployment} {c c' : Chain} {dex mkt : Pubkey} {holders : List Pubkey}
    {calls : Nat}
    (uh : UnitHolders c dep.progId dex mkt holders)
    (small : calls ≤ 2 * holders.length)
    (path : ∀ m c'', Unsigned dep.progId c' m c'' → Unsigned dep.progId c (calls + m) c'')
    (portfolios : ∀ k, PortfolioOf c' dep.progId dex k ↔ PortfolioOf c dep.progId dex k)
    (untouched : ∀ q, q ∉ holders → PortfolioOf c dep.progId dex q → c'.acctOrEmpty q = c.acctOrEmpty q)
    (money : ∀ p ∈ holders, Headline.money c p ≤ Headline.money c' p + lossNow c p)
    (done_ : Ready c' dep.progId dex (dexAt c dex).vaultPda ∧ MarketOf c' dep.progId dex mkt ∧
      NoContracts (marketAt c' mkt) ∧ Young c' (marketAt c' mkt) ∧ ∀ p ∈ holders, Freed c' mkt p) :
    ∃ calls c', calls ≤ 2 * holders.length ∧ Unsigned dep.progId c calls c' ∧
      (Reopened c' mkt ∨ WindsDown c' mkt) ∧
      ∀ p ∈ holders, Headline.money c p ≤ Headline.money c' p + lossNow c p := by
  have h_use := path 0 c' (Unsigned.done c')
  have h_use_1 :
    ∀ {x_0 : Pubkey},
      Ready c' dep.progId dex x_0 →
        MarketOf c' dep.progId dex mkt →
          NoContracts (marketAt c' mkt) →
            Young c' (marketAt c' mkt) →
              (∀ (p : Pubkey), p ∈ holders → Freed c' mkt p) → Reopened c' mkt :=
    marketOpensAgain_reopened uh portfolios untouched
  simp_all only [Nat.add_zero, implies_true, forall_const, exists_and_left]
  obtain ⟨left, right⟩ := done_
  obtain ⟨left_1, right⟩ := right
  obtain ⟨left_2, right⟩ := right
  obtain ⟨left_3, right⟩ := right
  (grind [])

theorem marketOpensAgain_after_winds {dep : Deployment} {c c' : Chain} {mkt : Pubkey} {holders : List Pubkey}
    {calls : Nat}
    (small : calls ≤ 2 * holders.length)
    (path : ∀ m c'', Unsigned dep.progId c' m c'' → Unsigned dep.progId c (calls + m) c'')
    (money : ∀ p ∈ holders, Headline.money c p ≤ Headline.money c' p + lossNow c p)
    (winds : WindsDown c' mkt) :
    ∃ calls c', calls ≤ 2 * holders.length ∧ Unsigned dep.progId c calls c' ∧
      (Reopened c' mkt ∨ WindsDown c' mkt) ∧
      ∀ p ∈ holders, Headline.money c p ≤ Headline.money c' p + lossNow c p := by
  have h_use := path 0 c' (Unsigned.done c')
  simp_all only [Nat.add_zero, exists_and_left]
  (grind [])

theorem marketOpensAgain_after {dep : Deployment} {c c' : Chain} {dex mkt : Pubkey} {holders : List Pubkey}
    {calls : Nat}
    (uh : UnitHolders c dep.progId dex mkt holders)
    (small : calls ≤ 2 * holders.length)
    (path : ∀ m c'', Unsigned dep.progId c' m c'' → Unsigned dep.progId c (calls + m) c'')
    (portfolios : ∀ k, PortfolioOf c' dep.progId dex k ↔ PortfolioOf c dep.progId dex k)
    (untouched : ∀ q, q ∉ holders → PortfolioOf c dep.progId dex q → c'.acctOrEmpty q = c.acctOrEmpty q)
    (money : ∀ p ∈ holders, Headline.money c p ≤ Headline.money c' p + lossNow c p)
    (end_ : (Ready c' dep.progId dex (dexAt c dex).vaultPda ∧ MarketOf c' dep.progId dex mkt ∧
      NoContracts (marketAt c' mkt) ∧ Young c' (marketAt c' mkt) ∧ ∀ p ∈ holders, Freed c' mkt p) ∨
      WindsDown c' mkt) :
    ∃ calls c', calls ≤ 2 * holders.length ∧ Unsigned dep.progId c calls c' ∧
      (Reopened c' mkt ∨ WindsDown c' mkt) ∧
      ∀ p ∈ holders, Headline.money c p ≤ Headline.money c' p + lossNow c p := by
  have h_use := marketOpensAgain_after_winds (mkt := mkt) small path money
  have h_use_1 := marketOpensAgain_after_done uh small path portfolios untouched money
  set_option tactic.hygienic false in cases h_case_1 : end_
  · subst h_case_1
    have fwd :
      ∃ (calls : Nat),
        ∃ (c' : Chain),
          calls ≤ 2 * holders.length ∧
            Unsigned dep.progId c calls c' ∧
              (Reopened c' mkt ∨ WindsDown c' mkt) ∧
                ∀ (p : Pubkey),
                  p ∈ holders → Headline.money c p ≤ Headline.money c' p + lossNow c p :=
      h_use_1 h
    simp_all only [exists_and_left, implies_true, and_self, forall_const]
  · subst h_case_1
    have fwd :
      ∃ (calls : Nat),
        ∃ (c' : Chain),
          calls ≤ 2 * holders.length ∧
            Unsigned dep.progId c calls c' ∧
              (Reopened c' mkt ∨ WindsDown c' mkt) ∧
                ∀ (p : Pubkey),
                  p ∈ holders → Headline.money c p ≤ Headline.money c' p + lossNow c p :=
      h_use h
    simp_all only [exists_and_left, forall_const, implies_true]

theorem marketOpensAgain_rel {dep : Deployment} {c : Chain} {dex mkt : Pubkey} {holders : List Pubkey}
    (there : DexOf c dep.progId dex) (is : MarketOf c dep.progId dex mkt)
    (none : NoContracts (marketAt c mkt)) (young : Young c (marketAt c mkt))
    (uh : UnitHolders c dep.progId dex mkt holders)
    (ready : Ready c dep.progId dex (dexAt c dex).vaultPda)
    (each : ∀ p ∈ holders, PortfolioOf c dep.progId dex p ∧ Settles c p) :
    ∃ calls c', calls ≤ 2 * holders.length ∧ Unsigned dep.progId c calls c' ∧
      (Reopened c' mkt ∨ WindsDown c' mkt) ∧
      ∀ p ∈ holders, Headline.money c p ≤ Headline.money c' p + lossNow c p := by
  have h_use :
    ∀ {x_0 : Nat} {x_1 : Chain},
      x_0 ≤ 2 * holders.length →
        (∀ (m : Nat) (c'' : Chain),
            Unsigned dep.progId x_1 m c'' → Unsigned dep.progId c (x_0 + m) c'') →
          (∀ (k : Pubkey), PortfolioOf x_1 dep.progId dex k ↔ PortfolioOf c dep.progId dex k) →
            (∀ (q : Pubkey),
                ¬q ∈ holders →
                  PortfolioOf c dep.progId dex q → x_1.acctOrEmpty q = c.acctOrEmpty q) →
              (∀ (p : Pubkey),
                  p ∈ holders → Headline.money c p ≤ Headline.money x_1 p + lossNow c p) →
                (Ready x_1 dep.progId dex (dexAt c dex).vaultPda ∧
                      MarketOf x_1 dep.progId dex mkt ∧
                        NoContracts (marketAt x_1 mkt) ∧
                          Young x_1 (marketAt x_1 mkt) ∧
                            ∀ (p : Pubkey), p ∈ holders → Freed x_1 mkt p) ∨
                    WindsDown x_1 mkt →
                  ∃ (calls : Nat),
                    ∃ (c' : Chain),
                      calls ≤ 2 * holders.length ∧
                        Unsigned dep.progId c calls c' ∧
                          (Reopened c' mkt ∨ WindsDown c' mkt) ∧
                            ∀ (p : Pubkey),
                              p ∈ holders →
                                Headline.money c p ≤ Headline.money c' p + lossNow c p :=
    marketOpensAgain_after uh
  set_option tactic.hygienic false in
    cases h_case_10 :
      release_units holders uh.1 ready there (ready.sane.2.2.2 dex (.inl ⟨rfl, there⟩))
        (fun k isK => numbered ready.sane isK) is none young each
  simp_all only [exists_and_left]
  simp_all only [exists_and_left]
  obtain ⟨left, right⟩ := h
  obtain ⟨w_1, h⟩ := right
  obtain ⟨left_1, right⟩ := h
  obtain ⟨left_2, right⟩ := right
  obtain ⟨left_3, right⟩ := right
  obtain ⟨left_4, right⟩ := right
  (grind [])

theorem marketOpensAgain_proved (dep : Deployment) (c : Chain) (dex mkt : Pubkey) (holders : List Pubkey)
    (reached : Reached Percolator.Core.program dep c) (there : DexOf c dep.progId dex)
    (only : OnlyItSigns dep (dexAt c dex).vaultPda) (few : tokens c (dexAt c dex).vaultPda < most)
    (sizes : ∀ k, (c.acctOrEmpty k).data.size ≤ MAX_PERMITTED_DATA_LENGTH)
    (is : MarketOf c dep.progId dex mkt) (none : NoContracts (marketAt c mkt))
    (young : Young c (marketAt c mkt)) (uh : UnitHolders c dep.progId dex mkt holders)
    (others : ∀ p ∈ holders, OthersAreYoung c mkt p) :
    ∃ calls c', calls ≤ 2 * holders.length ∧ Unsigned dep.progId c calls c' ∧
      (Reopened c' mkt ∨ WindsDown c' mkt) ∧
      ∀ p ∈ holders, Headline.money c p ≤ Headline.money c' p + lossNow c p := by
  have statuses : Exit.Statuses := by
    intro dep
    intro c
    intro _
    intro dex
    intro k
    intro _
    have h_use :
      ∀ {x_0 : Deployment} {x_1 : Chain}, Reached program x_0 x_1 → Never.Statuses x_1 x_0.progId :=
      Never.reached_statuses MarketEach.marketOpSteps
    rename_i dep_1 c_1 dex_1 a a_1
    have fwd : Never.Statuses c_1 dep_1.progId := h_use reached
    have fwd_1 : Never.Statuses c dep.progId := h_use a
    simp_all only [ge_iff_le]
    apply @h_use
    · (omega)
    · exact a_1
  have ready : Ready c dep.progId dex (dexAt c dex).vaultPda :=
    by
    have h_use := Exit.reachedReady Never.opsStep reached there only few sizes
    simp_all only
  have each : ∀ p ∈ holders, PortfolioOf c dep.progId dex p ∧ Settles c p :=
    by
    intro p
    intro _
    have h_use := marketOpensAgain_settles statuses reached ready none young uh others
    rename_i a
    have fwd : OthersAreYoung c mkt p := others p a
    have fwd_1 : PortfolioOf c dep.progId dex p ∧ Settles c p := h_use p a
    simp_all only [and_self]
  have h_use := marketOpensAgain_rel there is none young uh ready each
  simp_all only [exists_and_left]

theorem marketOpensAgain : MarketOpensAgain := by
  intro dep
  intro c
  intro dex
  intro mkt
  intro holders
  intro _
  intro _
  intro vault
  intro _
  intro _
  intro _
  intro _
  intro _
  intro _
  intro _
  intro _
  have h_lem := @marketOpensAgain_proved
  rename_i a a_1 a_2 a_3 a_4 a_5 a_6 a_7 a_8 a_9
  have fwd :
    ∃ (calls : Nat),
      ∃ (c' : Chain),
        calls ≤ 2 * holders.length ∧
          Unsigned dep.progId c calls c' ∧
            (Reopened c' mkt ∨ WindsDown c' mkt) ∧
              ∀ (p : Pubkey),
                p ∈ holders → Headline.money c p ≤ Headline.money c' p + lossNow c p :=
    marketOpensAgain_proved dep c dex mkt holders a a_1 a_2 a_3 a_4 a_5 a_6 a_7 a_8 a_9
  simp_all only [exists_and_left, vault]

end Percolator.Core.Proofs.DeadSideEnds
