import Percolator.Core.Proofs.DeadSideOne

/-!
# A market without contracts opens again (4): the holders one after another
-/
set_option autoImplicit false

namespace Percolator.Core.Proofs.DeadSideEnds
open LeanSVM LeanSVM.Verify Percolator Percolator.Core
open Percolator.Core.Audit Percolator.Core.Audit.Positions Percolator.Core.Audit.Exact
open Percolator.Core.Audit.Exit (Unsigned OthersAreYoung lossNow NoContracts UnitHolders Reopened WindsDown
  MarketOpensAgain)
open Percolator.Core.Audit.PortfolioText (Call)
open Percolator.Core.Proofs.Exit

theorem marketOpSteps : ∀ op ∈ Percolator.Core.rows.map Prod.fst, Never.MarketOpStep op := by
  intro op
  intro _
  have h_use := (id MarketEach.initDex_market)
  have h_use_1 := (id MarketEach.createMarket_market)
  have h_use_2 := (id MarketEach.price_market)
  have h_use_3 := (id MarketEach.newPfl_market)
  have h_use_4 := (id (MarketEach.deposit_market .portfolio))
  have h_use_5 := (id MarketEach.withdraw_market)
  have h_use_6 := (id (MarketEach.deposit_market .insurance))
  have h_use_7 := (id (MarketEach.potPayout_market .insurance))
  have h_use_8 := (id MarketEach.refresh_market)
  have h_use_9 := TradeSignedAttempts.laterRows.market
  have h_use_10 := (id MarketEach.liquidate_market)
  have h_use_11 := (id MarketEach.clear_market)
  have h_use_12 := (id MarketEach.windDown_market)
  have h_use_13 := TakeoverAttempts.laterRows.market
  have h_use_14 := (id MarketEach.resolve_market)
  have h_use_15 := (id MarketEach.claim_market)
  have h_use_16 := (id MarketEach.closePortfolio_market)
  have h_use_17 := (id MarketEach.claimReward_market)
  have h_use_18 := (id MarketEach.matcher_market)
  have h_use_19 := TradeWithMatcherAttempts.laterRows.market
  have h_use_20 := (id (MarketEach.deposit_market .buffer))
  have h_use_21 := (id (MarketEach.potPayout_market .buffer))
  have h_use_22 := (id MarketEach.closeMarket_market)
  rename_i a
  simp_all only [rows, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false,
    PayIn.Goal.op, PotPayout.Pot.op]
  cases a with
  | inl h =>
    subst h
    simp_all only
  | inr h_1 =>
    cases h_1 with
    | inl h =>
      subst h
      simp_all only
    | inr h_2 =>
      cases h_2 with
      | inl h =>
        subst h
        simp_all only
      | inr h_1 =>
        cases h_1 with
        | inl h =>
          subst h
          simp_all only
        | inr h_2 =>
          cases h_2 with
          | inl h =>
            subst h
            simp_all only
          | inr h_1 =>
            cases h_1 with
            | inl h =>
              subst h
              simp_all only
            | inr h_2 =>
              cases h_2 with
              | inl h =>
                subst h
                simp_all only
              | inr h_1 =>
                cases h_1 with
                | inl h =>
                  subst h
                  simp_all only
                | inr h_2 =>
                  cases h_2 with
                  | inl h =>
                    subst h
                    simp_all only
                  | inr h_1 =>
                    cases h_1 with
                    | inl h =>
                      subst h
                      simp_all only
                    | inr h_2 =>
                      cases h_2 with
                      | inl h =>
                        subst h
                        simp_all only
                      | inr h_1 =>
                        cases h_1 with
                        | inl h =>
                          subst h
                          simp_all only
                        | inr h_2 =>
                          cases h_2 with
                          | inl h =>
                            subst h
                            simp_all only
                          | inr h_1 =>
                            cases h_1 with
                            | inl h =>
                              subst h
                              simp_all only
                            | inr h_2 =>
                              cases h_2 with
                              | inl h =>
                                subst h
                                simp_all only
                              | inr h_1 =>
                                cases h_1 with
                                | inl h =>
                                  subst h
                                  simp_all only
                                | inr h_2 =>
                                  cases h_2 with
                                  | inl h =>
                                    subst h
                                    simp_all only
                                  | inr h_1 =>
                                    cases h_1 with
                                    | inl h =>
                                      subst h
                                      simp_all only
                                    | inr h_2 =>
                                      cases h_2 with
                                      | inl h =>
                                        subst h
                                        simp_all only
                                      | inr h_1 =>
                                        cases h_1 with
                                        | inl h =>
                                          subst h
                                          simp_all only
                                        | inr h_2 =>
                                          cases h_2 with
                                          | inl h =>
                                            subst h
                                            simp_all only
                                          | inr h_1 =>
                                            cases h_1 with
                                            | inl h =>
                                              subst h
                                              simp_all only
                                            | inr h_2 =>
                                              subst h_2
                                              simp_all only

theorem release_units_winds_money {c c1 : Chain} {pid dex p q : Pubkey} {rest : List Pubkey}
    (each : ∀ a ∈ p :: rest, PortfolioOf c pid dex a ∧ Settles c a)
    (move1 : Move c c1 pid dex p) (money1 : Headline.money c p ≤ Headline.money c1 p + lossNow c p)
    (hq : q ∈ p :: rest) :
    Headline.money c q ≤ Headline.money c1 q + lossNow c q := by
  have h_use := move1.others
  have h_use_1 := each
  have h_use_2 := money1
  by_cases h_case_2 : q = p
  · subst h_case_2
    simp_all only [List.mem_cons, and_self, implies_true, Headline.money, portfolioAt, true_or,
      ne_eq, forall_eq_or_imp]
  · have fwd : PortfolioOf c pid dex q ∧ Settles c q := each q hq
    simp_all only [List.mem_cons, and_self, implies_true, Headline.money, portfolioAt, false_or,
      ne_eq, forall_eq_or_imp, not_false_eq_true, Nat.le_add_right]

theorem release_units_winds {c c1 : Chain} {pid dex mkt p : Pubkey} {rest : List Pubkey}
    (each : ∀ q ∈ p :: rest, PortfolioOf c pid dex q ∧ Settles c q)
    {n : Nat} (small : n ≤ 2) (path1 : ∀ m c'', Unsigned pid c1 m c'' → Unsigned pid c (n + m) c'')
    (move1 : Move c c1 pid dex p) (money1 : Headline.money c p ≤ Headline.money c1 p + lossNow c p)
    (winds1 : WindsDown c1 mkt) :
    ∃ n' c', n' ≤ 2 * (p :: rest).length ∧ (∀ m c'', Unsigned pid c' m c'' → Unsigned pid c (n' + m) c'') ∧
      (∀ k, PortfolioOf c' pid dex k ↔ PortfolioOf c pid dex k) ∧
      (∀ q, q ∉ p :: rest → PortfolioOf c pid dex q → c'.acctOrEmpty q = c.acctOrEmpty q) ∧
      (∀ q ∈ p :: rest, Headline.money c q ≤ Headline.money c' q + lossNow c q) ∧
      WindsDown c' mkt := by
  have out_c : ∀ q, q ∉ p :: rest → PortfolioOf c pid dex q → c1.acctOrEmpty q = c.acctOrEmpty q :=
    by
    intro q
    intro _
    intro _
    have h_use := move1.others
    have h_lem := @List.mem_cons.{0}
    have h_lem_1 := @List.length_cons.{0}
    simp_all only [forall_eq_or_imp, not_or, ne_eq, List.mem_cons, implies_true, List.length_cons,
      not_false_eq_true]
  have all_money : ∀ q ∈ p :: rest, Headline.money c q ≤ Headline.money c1 q + lossNow c q :=
    by
    intro q
    intro _
    have h_use :
      ∀ {x_0 : Pubkey},
        x_0 ∈ p :: rest → Headline.money c x_0 ≤ Headline.money c1 x_0 + lossNow c x_0 :=
      release_units_winds_money each move1 money1
    have h_lem := @List.length_cons.{0}
    rename_i a
    have fwd : PortfolioOf c pid dex q ∧ Settles c q := each q a
    have fwd_1 : Headline.money c q ≤ Headline.money c1 q + lossNow c q := h_use a
    simp_all only [List.mem_cons, forall_eq_or_imp, true_or, not_or, and_imp, List.length_cons,
      implies_true]
  have h_use := move1.portfolio
  have h_lem := @List.length_cons.{0}
  simp_all only [List.mem_cons, forall_eq_or_imp, true_or, not_or, and_imp, List.length_cons,
    implies_true, exists_and_left]
  obtain ⟨left, right⟩ := each
  obtain ⟨left_1, right_1⟩ := all_money
  obtain ⟨left, right_2⟩ := left
  apply Exists.intro
  · apply And.intro
    (rotate_left 1; (focus apply Exists.intro); rotate_right 1)
    (rotate_left 1; (focus apply And.intro); rotate_right 1)
    (rotate_left 1; (focus intro m c'' a); rotate_right 1)
    (rotate_left 1; (focus apply path1); rotate_right 1)
    · (omega)
    exact a
    · simp_all only [implies_true, not_false_eq_true, and_self]

theorem release_units_ih_hyps {c c1 : Chain} {pid dex vault mkt p : Pubkey} {rest : List Pubkey}
    (once : (p :: rest).Nodup) (ready : Ready c pid dex vault) (there : DexOf c pid dex)
    (lives : (c.acctOrEmpty dex).lamports ≠ 0) (numbers : Exit.Numbers c pid dex)
    (is : MarketOf c pid dex mkt) (young : Young c (marketAt c mkt))
    (each : ∀ q ∈ p :: rest, PortfolioOf c pid dex q ∧ Settles c q)
    (ready1 : Ready c1 pid dex vault) (move1 : Move c c1 pid dex p) :
    rest.Nodup ∧ Ready c1 pid dex vault ∧ DexOf c1 pid dex ∧ (c1.acctOrEmpty dex).lamports ≠ 0 ∧
      Exit.Numbers c1 pid dex ∧ MarketOf c1 pid dex mkt ∧ Young c1 (marketAt c1 mkt) ∧
      (∀ q ∈ rest, PortfolioOf c1 pid dex q ∧ Settles c1 q) := by
  have apart : p ∉ rest ∧ rest.Nodup :=
    by
    have h_use := List.nodup_cons.mp once
    have h_lem := @Exit.Move.keeps
    simp_all only [List.nodup_cons, not_false_eq_true, and_self, DexOf, ne_eq, Numbers, Young,
      List.mem_cons, forall_eq_or_imp]
  have h_all : ∀ q ∈ rest, Exit.Holder c pid dex vault q :=
    by
    intro q
    intro _
    have h_use := ready
    have h_use_1 := there
    have h_use_2 := lives
    have h_use_3 := numbers
    have h_use_4 := each
    have h_lem := @Exit.Holder.mk
    have h_lem_1 := @Exit.Move.keeps
    simp_all only [List.nodup_cons, not_false_eq_true, and_self, DexOf, ne_eq, Numbers, Young,
      List.mem_cons, implies_true, forall_eq_or_imp, and_imp]
  have h_use := apart.2
  have h_use_1 := move1.dexSame
  have h_use_2 := lives
  have h_use_3 := move1.back
  have h_use_4 := move1.market
  have h_use_5 := move1.slot
  have h_use_6 := move1.portfolio
  have h_use_7 := numbers
  have h_use_8 := each
  have h_lem := @Exit.Move.keeps
  simp_all only [List.nodup_cons, not_false_eq_true, and_self, DexOf, ne_eq, Numbers, Young,
    List.mem_cons, implies_true, and_true, Calm, forall_eq_or_imp, true_and]
  intro q a
  have fwd : Holder c pid dex vault q := h_all q a
  simp_all only
  obtain ⟨left, right⟩ := there
  obtain ⟨left_1, right_1⟩ := young
  obtain ⟨left_2, right_2⟩ := h_use_8
  obtain ⟨left_3, right⟩ := right
  obtain ⟨left_2, right_3⟩ := left_2
  subst left
  (grind [Exit.Move.keeps, DexOf, Exit.Numbers, Young, Exit.Calm])

theorem release_units_rest_loss {c c1 : Chain} {pid dex vault p q : Pubkey} {rest : List Pubkey}
    (once : (p :: rest).Nodup) (ready : Ready c pid dex vault) (there : DexOf c pid dex)
    (lives : (c.acctOrEmpty dex).lamports ≠ 0) (numbers : Exit.Numbers c pid dex)
    (each : ∀ a ∈ p :: rest, PortfolioOf c pid dex a ∧ Settles c a) (move1 : Move c c1 pid dex p)
    (hq : q ∈ rest) :
    c1.acctOrEmpty q = c.acctOrEmpty q ∧ lossNow c1 q = lossNow c q := by
  have apart : p ∉ rest := by
    have h_use := List.nodup_cons.mp once
    simp_all only [List.nodup_cons, not_false_eq_true, and_self, ne_eq, List.mem_cons,
      forall_eq_or_imp]
  have isQ : PortfolioOf c pid dex q := by
    have h_use := each
    simp_all only [List.nodup_cons, not_false_eq_true, true_and, ne_eq, List.mem_cons, and_self,
      implies_true, forall_eq_or_imp]
  have ne : q ≠ p := by
    have h_use := apart
    simp_all only [List.nodup_cons, not_false_eq_true, true_and, ne_eq, List.mem_cons,
      forall_eq_or_imp]
    obtain ⟨left, right⟩ := each
    obtain ⟨left, right_1⟩ := left
    apply Not.intro
    intro a
    subst a
    simp_all only
  have same : c1.acctOrEmpty q = c.acctOrEmpty q :=
    by
    have h_use := move1.others q ne isQ
    simp_all only [List.nodup_cons, not_false_eq_true, true_and, ne_eq, List.mem_cons,
      forall_eq_or_imp]
  have pos : positions c1 q = positions c q :=
    by
    have h_use := same
    simp_all only [List.nodup_cons, not_false_eq_true, true_and, ne_eq, List.mem_cons,
      forall_eq_or_imp, positions, decide_not]
  have hq_holder : Exit.Holder c pid dex vault q :=
    by
    have h_use := ready
    have h_use_1 := isQ
    have h_use_2 := there
    have h_use_3 := lives
    have h_use_4 := numbers
    have h_lem := @Exit.Holder.mk
    simp_all only [List.nodup_cons, not_false_eq_true, true_and, ne_eq, List.mem_cons,
      forall_eq_or_imp]
    obtain ⟨left, right⟩ := each
    obtain ⟨left, right_1⟩ := left
    apply @h_lem
    · simp_all only
    · simp_all only
    · simp_all only
    · simp_all only [not_false_eq_true]
    · intro k a
      apply Not.intro
      intro a_1
      apply h_use_4
      · exact a
      · simp_all only
  have idx :
    ∀ l ∈ positions c q, index (marketAt c1 l.market) l.side = index (marketAt c l.market) l.side :=
    by
    intro l
    intro _
    have h_use := move1.market
    have h_use_1 :
      ∀ {x_0 : Rec.Leg},
        x_0 ∈ positions c q →
          MarketOf c pid dex x_0.market ∧ x_0.marketId = (marketAt c x_0.market).marketId :=
      hq_holder.leg
    rename_i a
    have fwd : MarketOf c pid dex l.market ∧ l.marketId = (marketAt c l.market).marketId :=
      h_use_1 a
    simp_all only [List.nodup_cons, not_false_eq_true, true_and, ne_eq, List.mem_cons,
      forall_eq_or_imp, Calm, and_self]
  have h_use := Exit.lossNow_same pos idx
  simp_all only [List.nodup_cons, not_false_eq_true, true_and, ne_eq, List.mem_cons,
    forall_eq_or_imp, and_self]

theorem release_units_rest_money {c c1 c' : Chain} {pid dex vault p : Pubkey} {rest : List Pubkey}
    (once : (p :: rest).Nodup) (ready : Ready c pid dex vault) (there : DexOf c pid dex)
    (lives : (c.acctOrEmpty dex).lamports ≠ 0) (numbers : Exit.Numbers c pid dex)
    (each : ∀ a ∈ p :: rest, PortfolioOf c pid dex a ∧ Settles c a) (move1 : Move c c1 pid dex p)
    (money' : ∀ q ∈ rest, Headline.money c1 q ≤ Headline.money c' q + lossNow c1 q)
    (q : Pubkey) (hq : q ∈ rest) :
    Headline.money c q ≤ Headline.money c' q + lossNow c q := by
  have h_use := release_units_rest_loss once ready there lives numbers each move1 hq
  have h_use_1 := money' q hq
  simp_all only [List.nodup_cons, ne_eq, List.mem_cons, forall_eq_or_imp, Headline.money,
    portfolioAt]

theorem mem_cons_all {P : Pubkey → Prop} {p : Pubkey} {rest : List Pubkey}
    (hp : P p) (hrest : ∀ q ∈ rest, P q) (q : Pubkey) (hq : q ∈ p :: rest) : P q := by
  by_cases h_case_2 : q = p
  · have h_lem := @List.mem_cons.{0}
    subst h_case_2
    simp_all only [List.mem_cons, implies_true, true_or]
  · have h_lem := @List.mem_cons.{0}
    simp_all only [false_or, List.mem_cons, implies_true]

theorem release_units_p_same {c c1 c' : Chain} {pid dex p : Pubkey} {rest : List Pubkey}
    (once : (p :: rest).Nodup) (each : ∀ a ∈ p :: rest, PortfolioOf c pid dex a ∧ Settles c a)
    (move1 : Move c c1 pid dex p)
    (untouched' : ∀ q, q ∉ rest → PortfolioOf c1 pid dex q → c'.acctOrEmpty q = c1.acctOrEmpty q) :
    c'.acctOrEmpty p = c1.acctOrEmpty p := by
  have h_use := untouched'
  have h_use_1 := List.nodup_cons.mp once
  have h_use_2 := move1.portfolio
  have h_use_3 := each
  simp_all only [List.nodup_cons, not_false_eq_true, and_self, List.mem_cons, implies_true,
    forall_eq_or_imp]

theorem release_units_p_money {c c1 c' : Chain} {pid dex p : Pubkey} {rest : List Pubkey}
    (once : (p :: rest).Nodup) (each : ∀ a ∈ p :: rest, PortfolioOf c pid dex a ∧ Settles c a)
    (move1 : Move c c1 pid dex p) (money1 : Headline.money c p ≤ Headline.money c1 p + lossNow c p)
    (untouched' : ∀ q, q ∉ rest → PortfolioOf c1 pid dex q → c'.acctOrEmpty q = c1.acctOrEmpty q) :
    Headline.money c p ≤ Headline.money c' p + lossNow c p := by
  have h_use := release_units_p_same once each move1 untouched'
  have h_use_1 := money1
  simp_all only [List.nodup_cons, List.mem_cons, forall_eq_or_imp, Headline.money, portfolioAt,
    not_false_eq_true]

theorem release_units_p_freed {c c1 c' : Chain} {pid dex mkt p : Pubkey} {rest : List Pubkey}
    (once : (p :: rest).Nodup) (each : ∀ a ∈ p :: rest, PortfolioOf c pid dex a ∧ Settles c a)
    (move1 : Move c c1 pid dex p) (freed1 : Freed c1 mkt p)
    (untouched' : ∀ q, q ∉ rest → PortfolioOf c1 pid dex q → c'.acctOrEmpty q = c1.acctOrEmpty q) :
    Freed c' mkt p := by
  intro l
  intro _
  intro _
  have h_use := release_units_p_same once each move1 untouched'
  have h_use_1 := freed1
  rename_i a a_1
  subst a_1
  simp_all only [List.nodup_cons, List.mem_cons, forall_eq_or_imp, positions, ne_eq, decide_not,
    not_false_eq_true, List.mem_filter, List.mem_map, List.mem_range, Bool.not_eq_eq_eq_not,
    Bool.not_true, decide_eq_false_iff_not, Freed, and_imp, forall_exists_index,
    forall_apply_eq_imp_iff₂, and_self, implies_true]
  obtain ⟨left, right⟩ := once
  obtain ⟨left_1, right_1⟩ := each
  obtain ⟨left_2, right_2⟩ := a
  obtain ⟨left_1, right_3⟩ := left_1
  obtain ⟨w, h⟩ := left_2
  obtain ⟨left_2, right_4⟩ := h
  subst right_4
  simp_all only [not_false_eq_true, and_self]

theorem release_units_out_c {c c1 c' : Chain} {pid dex p : Pubkey} {rest : List Pubkey}
    (move1 : Move c c1 pid dex p)
    (untouched' : ∀ q, q ∉ rest → PortfolioOf c1 pid dex q → c'.acctOrEmpty q = c1.acctOrEmpty q)
    (q : Pubkey) (hq : q ∉ p :: rest) (isQ : PortfolioOf c pid dex q) :
    c'.acctOrEmpty q = c.acctOrEmpty q := by
  have h_use := untouched'
  have h_use_1 := move1.portfolio
  have h_use_2 := move1.others
  have h_lem := @List.mem_cons.{0}
  simp_all only [not_false_eq_true, implies_true, not_or, ne_eq, List.mem_cons]

theorem release_units_pf_iff {c c1 c' : Chain} {pid dex p : Pubkey}
    (move1 : Move c c1 pid dex p)
    (portfolios' : ∀ k, PortfolioOf c' pid dex k ↔ PortfolioOf c1 pid dex k)
    (k : Pubkey) :
    PortfolioOf c' pid dex k ↔ PortfolioOf c pid dex k := by
  have h_use := portfolios'
  have h_use_1 := move1.portfolio
  simp_all only [implies_true]

theorem release_units_le_comb {n n' : Nat} {p : Pubkey} {rest : List Pubkey}
    (small : n ≤ 2) (small' : n' ≤ 2 * rest.length) : n + n' ≤ 2 * (p :: rest).length := by
  have h_lem := @List.length_cons.{0}
  simp_all only [List.length_cons, implies_true, ge_iff_le]
  (omega)

theorem release_units_path_comb {c c1 c' : Chain} {pid : Pubkey} {n n' : Nat}
    (path : ∀ m c'', Unsigned pid c1 m c'' → Unsigned pid c (n + m) c'')
    (path' : ∀ m c'', Unsigned pid c' m c'' → Unsigned pid c1 (n' + m) c'') :
    ∀ m c2, Unsigned pid c' m c2 → Unsigned pid c (n + n' + m) c2 := by
  intro m
  intro c2
  intro _
  have h_lem := @Nat.add_assoc
  rename_i a
  have fwd : Unsigned pid c1 (n' + m) c2 := path' m c2 a
  have fwd_1 : Unsigned pid c (n + (n' + m)) c2 := path (n' + m) c2 fwd
  simp_all only

theorem release_units_combine_head {c c1 c' : Chain} {pid dex p : Pubkey} {rest : List Pubkey}
    {n n' : Nat} (small : n ≤ 2) (small' : n' ≤ 2 * rest.length)
    (path : ∀ m c'', Unsigned pid c1 m c'' → Unsigned pid c (n + m) c'')
    (path' : ∀ m c'', Unsigned pid c' m c'' → Unsigned pid c1 (n' + m) c'')
    (move1 : Move c c1 pid dex p)
    (portfolios' : ∀ k, PortfolioOf c' pid dex k ↔ PortfolioOf c1 pid dex k)
    (untouched' : ∀ q, q ∉ rest → PortfolioOf c1 pid dex q → c'.acctOrEmpty q = c1.acctOrEmpty q) :
    n + n' ≤ 2 * (p :: rest).length ∧ (∀ m c2, Unsigned pid c' m c2 → Unsigned pid c (n + n' + m) c2) ∧
      (∀ k, PortfolioOf c' pid dex k ↔ PortfolioOf c pid dex k) ∧
      (∀ q, q ∉ p :: rest → PortfolioOf c pid dex q → c'.acctOrEmpty q = c.acctOrEmpty q) := by
  have h_use : ∀ {x_0 : Pubkey}, n + n' ≤ 2 * (x_0 :: rest).length :=
    release_units_le_comb small small'
  have h_use_1 := release_units_path_comb path path'
  have h_use_2 := release_units_pf_iff move1 portfolios'
  have h_use_3 := release_units_out_c move1 untouched'
  simp_all only [List.length_cons, forall_const, List.mem_cons, not_or, not_false_eq_true, and_imp,
    implies_true, and_self]

theorem release_units_combine_done_tail {c c1 c' : Chain} {pid dex vault mkt p : Pubkey} {rest : List Pubkey}
    (once : (p :: rest).Nodup) (ready : Ready c pid dex vault) (there : DexOf c pid dex)
    (lives : (c.acctOrEmpty dex).lamports ≠ 0) (numbers : Exit.Numbers c pid dex)
    (each : ∀ q ∈ p :: rest, PortfolioOf c pid dex q ∧ Settles c q)
    (move1 : Move c c1 pid dex p) (money1 : Headline.money c p ≤ Headline.money c1 p + lossNow c p)
    (freed1 : Freed c1 mkt p)
    (untouched' : ∀ q, q ∉ rest → PortfolioOf c1 pid dex q → c'.acctOrEmpty q = c1.acctOrEmpty q)
    (money' : ∀ q ∈ rest, Headline.money c1 q ≤ Headline.money c' q + lossNow c1 q)
    (done' : Ready c' pid dex vault ∧ MarketOf c' pid dex mkt ∧ NoContracts (marketAt c' mkt) ∧
        Young c' (marketAt c' mkt) ∧ ∀ q ∈ rest, Freed c' mkt q) :
    (∀ q ∈ p :: rest, Headline.money c q ≤ Headline.money c' q + lossNow c q) ∧
      ((Ready c' pid dex vault ∧ MarketOf c' pid dex mkt ∧ NoContracts (marketAt c' mkt) ∧
        Young c' (marketAt c' mkt) ∧ ∀ q ∈ p :: rest, Freed c' mkt q) ∨ WindsDown c' mkt) := by
  have h_use :=
    mem_cons_all (P := fun q => Headline.money c q ≤ Headline.money c' q + lossNow c q)
      (release_units_p_money once each move1 money1 untouched')
      (release_units_rest_money once ready there lives numbers each move1 money')
  have h_use_1 :=
    mem_cons_all (P := fun q => Freed c' mkt q)
      (release_units_p_freed once each move1 freed1 untouched') done'.2.2.2.2
  simp_all only [List.nodup_cons, ne_eq, List.mem_cons, forall_eq_or_imp, or_true, implies_true,
    and_true, and_self, true_or]

theorem release_units_combine_winds_tail {c c1 c' : Chain} {pid dex vault mkt p : Pubkey} {rest : List Pubkey}
    (once : (p :: rest).Nodup) (ready : Ready c pid dex vault) (there : DexOf c pid dex)
    (lives : (c.acctOrEmpty dex).lamports ≠ 0) (numbers : Exit.Numbers c pid dex)
    (each : ∀ q ∈ p :: rest, PortfolioOf c pid dex q ∧ Settles c q)
    (move1 : Move c c1 pid dex p) (money1 : Headline.money c p ≤ Headline.money c1 p + lossNow c p)
    (untouched' : ∀ q, q ∉ rest → PortfolioOf c1 pid dex q → c'.acctOrEmpty q = c1.acctOrEmpty q)
    (money' : ∀ q ∈ rest, Headline.money c1 q ≤ Headline.money c' q + lossNow c1 q)
    (winds' : WindsDown c' mkt) :
    (∀ q ∈ p :: rest, Headline.money c q ≤ Headline.money c' q + lossNow c q) ∧
      ((Ready c' pid dex vault ∧ MarketOf c' pid dex mkt ∧ NoContracts (marketAt c' mkt) ∧
        Young c' (marketAt c' mkt) ∧ ∀ q ∈ p :: rest, Freed c' mkt q) ∨ WindsDown c' mkt) := by
  have h_use :=
    mem_cons_all (P := fun q => Headline.money c q ≤ Headline.money c' q + lossNow c q)
      (release_units_p_money once each move1 money1 untouched')
      (release_units_rest_money once ready there lives numbers each move1 money')
  simp_all only [List.nodup_cons, ne_eq, List.mem_cons, forall_eq_or_imp, implies_true, and_self,
    or_true]

theorem release_units_combine_done {c c1 c' : Chain} {pid dex vault mkt p : Pubkey} {rest : List Pubkey}
    (once : (p :: rest).Nodup) (ready : Ready c pid dex vault) (there : DexOf c pid dex)
    (lives : (c.acctOrEmpty dex).lamports ≠ 0) (numbers : Exit.Numbers c pid dex)
    (each : ∀ q ∈ p :: rest, PortfolioOf c pid dex q ∧ Settles c q)
    {n n' : Nat} (small : n ≤ 2) (small' : n' ≤ 2 * rest.length)
    (path : ∀ m c'', Unsigned pid c1 m c'' → Unsigned pid c (n + m) c'')
    (path' : ∀ m c'', Unsigned pid c' m c'' → Unsigned pid c1 (n' + m) c'')
    (move1 : Move c c1 pid dex p) (money1 : Headline.money c p ≤ Headline.money c1 p + lossNow c p)
    (freed1 : Freed c1 mkt p)
    (portfolios' : ∀ k, PortfolioOf c' pid dex k ↔ PortfolioOf c1 pid dex k)
    (untouched' : ∀ q, q ∉ rest → PortfolioOf c1 pid dex q → c'.acctOrEmpty q = c1.acctOrEmpty q)
    (money' : ∀ q ∈ rest, Headline.money c1 q ≤ Headline.money c' q + lossNow c1 q)
    (done' : Ready c' pid dex vault ∧ MarketOf c' pid dex mkt ∧ NoContracts (marketAt c' mkt) ∧
        Young c' (marketAt c' mkt) ∧ ∀ q ∈ rest, Freed c' mkt q) :
    ∃ n'' c'', n'' ≤ 2 * (p :: rest).length ∧ (∀ m c2, Unsigned pid c'' m c2 → Unsigned pid c (n'' + m) c2) ∧
      (∀ k, PortfolioOf c'' pid dex k ↔ PortfolioOf c pid dex k) ∧
      (∀ q, q ∉ p :: rest → PortfolioOf c pid dex q → c''.acctOrEmpty q = c.acctOrEmpty q) ∧
      (∀ q ∈ p :: rest, Headline.money c q ≤ Headline.money c'' q + lossNow c q) ∧
      ((Ready c'' pid dex vault ∧ MarketOf c'' pid dex mkt ∧ NoContracts (marketAt c'' mkt) ∧
        Young c'' (marketAt c'' mkt) ∧ ∀ q ∈ p :: rest, Freed c'' mkt q) ∨ WindsDown c'' mkt) := by
  have h_use := release_units_combine_head small small' path path' move1 portfolios' untouched'
  have h_use_1 :=
    release_units_combine_done_tail once ready there lives numbers each move1 money1 freed1
      untouched' money' done'
  simp_all only [List.nodup_cons, ne_eq, List.mem_cons, forall_eq_or_imp, List.length_cons, not_or,
    not_false_eq_true, and_imp, implies_true, and_true, true_and, exists_and_left, and_self]
  obtain ⟨left, right⟩ := once
  obtain ⟨left_1, right_1⟩ := done'
  obtain ⟨left_2, right_2⟩ := h_use
  obtain ⟨left_3, right_3⟩ := h_use_1
  obtain ⟨left_4, right_1⟩ := right_1
  obtain ⟨left_5, right_2⟩ := right_2
  obtain ⟨left_3, right_4⟩ := left_3
  obtain ⟨left_6, right_1⟩ := right_1
  obtain ⟨left_7, right_2⟩ := right_2
  obtain ⟨left_8, right_1⟩ := right_1
  apply Exists.intro
  · apply And.intro
    · exact left_2
    · (grind [])

theorem release_units_pack {c c' : Chain} {pid dex vault mkt : Pubkey} {todo : List Pubkey} {n : Nat}
    (head : n ≤ 2 * todo.length ∧ (∀ m c2, Unsigned pid c' m c2 → Unsigned pid c (n + m) c2) ∧
      (∀ k, PortfolioOf c' pid dex k ↔ PortfolioOf c pid dex k) ∧
      (∀ q, q ∉ todo → PortfolioOf c pid dex q → c'.acctOrEmpty q = c.acctOrEmpty q))
    (tail : (∀ q ∈ todo, Headline.money c q ≤ Headline.money c' q + lossNow c q) ∧
      ((Ready c' pid dex vault ∧ MarketOf c' pid dex mkt ∧ NoContracts (marketAt c' mkt) ∧
        Young c' (marketAt c' mkt) ∧ ∀ q ∈ todo, Freed c' mkt q) ∨ WindsDown c' mkt)) :
    ∃ n'' c'', n'' ≤ 2 * todo.length ∧ (∀ m c2, Unsigned pid c'' m c2 → Unsigned pid c (n'' + m) c2) ∧
      (∀ k, PortfolioOf c'' pid dex k ↔ PortfolioOf c pid dex k) ∧
      (∀ q, q ∉ todo → PortfolioOf c pid dex q → c''.acctOrEmpty q = c.acctOrEmpty q) ∧
      (∀ q ∈ todo, Headline.money c q ≤ Headline.money c'' q + lossNow c q) ∧
      ((Ready c'' pid dex vault ∧ MarketOf c'' pid dex mkt ∧ NoContracts (marketAt c'' mkt) ∧
        Young c'' (marketAt c'' mkt) ∧ ∀ q ∈ todo, Freed c'' mkt q) ∨ WindsDown c'' mkt) := by
  simp_all only [exists_and_left]
  obtain ⟨left, right⟩ := head
  obtain ⟨left_1, right_1⟩ := tail
  obtain ⟨left_2, right⟩ := right
  obtain ⟨left_3, right⟩ := right
  apply Exists.intro
  · apply And.intro
    · exact left
    · (grind [])

theorem release_units_combine_winds {c c1 c' : Chain} {pid dex vault mkt p : Pubkey} {rest : List Pubkey}
    (once : (p :: rest).Nodup) (ready : Ready c pid dex vault) (there : DexOf c pid dex)
    (lives : (c.acctOrEmpty dex).lamports ≠ 0) (numbers : Exit.Numbers c pid dex)
    (each : ∀ q ∈ p :: rest, PortfolioOf c pid dex q ∧ Settles c q)
    {n n' : Nat} (small : n ≤ 2) (small' : n' ≤ 2 * rest.length)
    (path : ∀ m c'', Unsigned pid c1 m c'' → Unsigned pid c (n + m) c'')
    (path' : ∀ m c'', Unsigned pid c' m c'' → Unsigned pid c1 (n' + m) c'')
    (move1 : Move c c1 pid dex p) (money1 : Headline.money c p ≤ Headline.money c1 p + lossNow c p)
    (portfolios' : ∀ k, PortfolioOf c' pid dex k ↔ PortfolioOf c1 pid dex k)
    (untouched' : ∀ q, q ∉ rest → PortfolioOf c1 pid dex q → c'.acctOrEmpty q = c1.acctOrEmpty q)
    (money' : ∀ q ∈ rest, Headline.money c1 q ≤ Headline.money c' q + lossNow c1 q)
    (winds' : WindsDown c' mkt) :
    ∃ n'' c'', n'' ≤ 2 * (p :: rest).length ∧ (∀ m c2, Unsigned pid c'' m c2 → Unsigned pid c (n'' + m) c2) ∧
      (∀ k, PortfolioOf c'' pid dex k ↔ PortfolioOf c pid dex k) ∧
      (∀ q, q ∉ p :: rest → PortfolioOf c pid dex q → c''.acctOrEmpty q = c.acctOrEmpty q) ∧
      (∀ q ∈ p :: rest, Headline.money c q ≤ Headline.money c'' q + lossNow c q) ∧
      ((Ready c'' pid dex vault ∧ MarketOf c'' pid dex mkt ∧ NoContracts (marketAt c'' mkt) ∧
        Young c'' (marketAt c'' mkt) ∧ ∀ q ∈ p :: rest, Freed c'' mkt q) ∨ WindsDown c'' mkt) := by
  have h_use :=
    release_units_pack
      (release_units_combine_head small small' path path' move1 portfolios' untouched')
      (release_units_combine_winds_tail once ready there lives numbers each move1 money1 untouched'
        money' winds')
  simp_all only [List.nodup_cons, ne_eq, List.mem_cons, forall_eq_or_imp, List.length_cons, not_or,
    and_imp, exists_and_left]

theorem release_units_combine {c c1 c' : Chain} {pid dex vault mkt p : Pubkey} {rest : List Pubkey}
    (once : (p :: rest).Nodup) (ready : Ready c pid dex vault) (there : DexOf c pid dex)
    (lives : (c.acctOrEmpty dex).lamports ≠ 0) (numbers : Exit.Numbers c pid dex)
    (each : ∀ q ∈ p :: rest, PortfolioOf c pid dex q ∧ Settles c q)
    {n n' : Nat} (small : n ≤ 2) (small' : n' ≤ 2 * rest.length)
    (path : ∀ m c'', Unsigned pid c1 m c'' → Unsigned pid c (n + m) c'')
    (path' : ∀ m c'', Unsigned pid c' m c'' → Unsigned pid c1 (n' + m) c'')
    (move1 : Move c c1 pid dex p) (money1 : Headline.money c p ≤ Headline.money c1 p + lossNow c p)
    (freed1 : Freed c1 mkt p)
    (portfolios' : ∀ k, PortfolioOf c' pid dex k ↔ PortfolioOf c1 pid dex k)
    (untouched' : ∀ q, q ∉ rest → PortfolioOf c1 pid dex q → c'.acctOrEmpty q = c1.acctOrEmpty q)
    (money' : ∀ q ∈ rest, Headline.money c1 q ≤ Headline.money c' q + lossNow c1 q)
    (end' : (Ready c' pid dex vault ∧ MarketOf c' pid dex mkt ∧ NoContracts (marketAt c' mkt) ∧
        Young c' (marketAt c' mkt) ∧ ∀ q ∈ rest, Freed c' mkt q) ∨ WindsDown c' mkt) :
    ∃ n'' c'', n'' ≤ 2 * (p :: rest).length ∧ (∀ m c2, Unsigned pid c'' m c2 → Unsigned pid c (n'' + m) c2) ∧
      (∀ k, PortfolioOf c'' pid dex k ↔ PortfolioOf c pid dex k) ∧
      (∀ q, q ∉ p :: rest → PortfolioOf c pid dex q → c''.acctOrEmpty q = c.acctOrEmpty q) ∧
      (∀ q ∈ p :: rest, Headline.money c q ≤ Headline.money c'' q + lossNow c q) ∧
      ((Ready c'' pid dex vault ∧ MarketOf c'' pid dex mkt ∧ NoContracts (marketAt c'' mkt) ∧
        Young c'' (marketAt c'' mkt) ∧ ∀ q ∈ p :: rest, Freed c'' mkt q) ∨ WindsDown c'' mkt) := by
  have h_use :=
    release_units_combine_done once ready there lives numbers each small small' path path' move1
      money1 freed1 portfolios' untouched' money'
  have h_use_1 :
    ∀ {x_0 : Pubkey},
      WindsDown c' x_0 →
        ∃ (n'' : Nat),
          ∃ (c'' : Chain),
            n'' ≤ 2 * (p :: rest).length ∧
              (∀ (m : Nat) (c2 : Chain), Unsigned pid c'' m c2 → Unsigned pid c (n'' + m) c2) ∧
                (∀ (k : Pubkey), PortfolioOf c'' pid dex k ↔ PortfolioOf c pid dex k) ∧
                  (∀ (q : Pubkey),
                      ¬q ∈ p :: rest →
                        PortfolioOf c pid dex q → c''.acctOrEmpty q = c.acctOrEmpty q) ∧
                    (∀ (q : Pubkey),
                        q ∈ p :: rest → Headline.money c q ≤ Headline.money c'' q + lossNow c q) ∧
                      ((Ready c'' pid dex vault ∧
                          MarketOf c'' pid dex x_0 ∧
                            NoContracts (marketAt c'' x_0) ∧
                              Young c'' (marketAt c'' x_0) ∧
                                ∀ (q : Pubkey), q ∈ p :: rest → Freed c'' x_0 q) ∨
                        WindsDown c'' x_0) :=
    release_units_combine_winds once ready there lives numbers each small small' path path' move1
      money1 portfolios' untouched' money'
  set_option tactic.hygienic false in cases h_case_51 : end'
  · subst h_case_51
    have fwd :
      ∃ (n'' : Nat),
        ∃ (c'' : Chain),
          n'' ≤ 2 * (p :: rest).length ∧
            (∀ (m : Nat) (c2 : Chain), Unsigned pid c'' m c2 → Unsigned pid c (n'' + m) c2) ∧
              (∀ (k : Pubkey), PortfolioOf c'' pid dex k ↔ PortfolioOf c pid dex k) ∧
                (∀ (q : Pubkey),
                    ¬q ∈ p :: rest →
                      PortfolioOf c pid dex q → c''.acctOrEmpty q = c.acctOrEmpty q) ∧
                  (∀ (q : Pubkey),
                      q ∈ p :: rest → Headline.money c q ≤ Headline.money c'' q + lossNow c q) ∧
                    ((Ready c'' pid dex vault ∧
                        MarketOf c'' pid dex mkt ∧
                          NoContracts (marketAt c'' mkt) ∧
                            Young c'' (marketAt c'' mkt) ∧
                              ∀ (q : Pubkey), q ∈ p :: rest → Freed c'' mkt q) ∨
                      WindsDown c'' mkt) :=
      h_use h
    simp_all only [List.nodup_cons, ne_eq, List.mem_cons, forall_eq_or_imp, implies_true, and_self,
      List.length_cons, not_or, and_imp, exists_and_left, forall_const]
  · subst h_case_51
    have fwd :
      ∃ (n'' : Nat),
        ∃ (c'' : Chain),
          n'' ≤ 2 * (p :: rest).length ∧
            (∀ (m : Nat) (c2 : Chain), Unsigned pid c'' m c2 → Unsigned pid c (n'' + m) c2) ∧
              (∀ (k : Pubkey), PortfolioOf c'' pid dex k ↔ PortfolioOf c pid dex k) ∧
                (∀ (q : Pubkey),
                    ¬q ∈ p :: rest →
                      PortfolioOf c pid dex q → c''.acctOrEmpty q = c.acctOrEmpty q) ∧
                  (∀ (q : Pubkey),
                      q ∈ p :: rest → Headline.money c q ≤ Headline.money c'' q + lossNow c q) ∧
                    ((Ready c'' pid dex vault ∧
                        MarketOf c'' pid dex mkt ∧
                          NoContracts (marketAt c'' mkt) ∧
                            Young c'' (marketAt c'' mkt) ∧
                              ∀ (q : Pubkey), q ∈ p :: rest → Freed c'' mkt q) ∨
                      WindsDown c'' mkt) :=
      h_use_1 h
    simp_all only [List.nodup_cons, ne_eq, List.mem_cons, forall_eq_or_imp, List.length_cons,
      not_or, and_imp, exists_and_left]

theorem release_units_nil {c : Chain} {pid dex vault mkt : Pubkey}
    (ready : Ready c pid dex vault) (is : MarketOf c pid dex mkt) (none : NoContracts (marketAt c mkt))
    (young : Young c (marketAt c mkt)) :
    ∃ n c', n ≤ 2 * ([] : List Pubkey).length ∧ (∀ m c'', Unsigned pid c' m c'' → Unsigned pid c (n + m) c'') ∧
      (∀ k, PortfolioOf c' pid dex k ↔ PortfolioOf c pid dex k) ∧
      (∀ q, q ∉ ([] : List Pubkey) → PortfolioOf c pid dex q → c'.acctOrEmpty q = c.acctOrEmpty q) ∧
      (∀ p ∈ ([] : List Pubkey), Headline.money c p ≤ Headline.money c' p + lossNow c p) ∧
      ((Ready c' pid dex vault ∧ MarketOf c' pid dex mkt ∧ NoContracts (marketAt c' mkt) ∧
        Young c' (marketAt c' mkt) ∧ ∀ p ∈ ([] : List Pubkey), Freed c' mkt p) ∨ WindsDown c' mkt) := by
  have h_lem := @Nat.zero_add
  have h_lem_1 := @List.not_mem_nil.{0}
  have fwd : ¬Membership.mem (γ := List Chain) [] c := List.not_mem_nil
  have fwd_1 : ¬Membership.mem (γ := List Pubkey) [] pid := List.not_mem_nil
  have fwd_2 : ¬Membership.mem (γ := List Pubkey) [] vault := List.not_mem_nil
  have fwd_3 : ¬Membership.mem (γ := List Pubkey) [] dex := List.not_mem_nil
  have fwd_4 : ¬Membership.mem (γ := List Pubkey) [] mkt := List.not_mem_nil
  simp_all only [Nat.zero_add, implies_true, List.not_mem_nil, not_false_eq_true, List.length_nil,
    Nat.mul_zero, Nat.le_zero_eq, forall_const, false_implies, Freed, and_true, true_and,
    exists_and_left, exists_eq_left]
  (grind [Freed])

theorem release_units_ih_call {c c1 : Chain} {pid dex vault mkt p : Pubkey} {rest : List Pubkey}
    (once : (p :: rest).Nodup) (ready : Ready c pid dex vault) (there : DexOf c pid dex)
    (lives : (c.acctOrEmpty dex).lamports ≠ 0) (numbers : Exit.Numbers c pid dex)
    (is : MarketOf c pid dex mkt) (young : Young c (marketAt c mkt))
    (each : ∀ q ∈ p :: rest, PortfolioOf c pid dex q ∧ Settles c q)
    (ih : ∀ {c : Chain}, rest.Nodup → Ready c pid dex vault → DexOf c pid dex → (c.acctOrEmpty dex).lamports ≠ 0 →
      Exit.Numbers c pid dex → MarketOf c pid dex mkt → NoContracts (marketAt c mkt) →
      Young c (marketAt c mkt) → (∀ q ∈ rest, PortfolioOf c pid dex q ∧ Settles c q) →
      ∃ n c', n ≤ 2 * rest.length ∧ (∀ m c'', Unsigned pid c' m c'' → Unsigned pid c (n + m) c'') ∧
        (∀ k, PortfolioOf c' pid dex k ↔ PortfolioOf c pid dex k) ∧
        (∀ q, q ∉ rest → PortfolioOf c pid dex q → c'.acctOrEmpty q = c.acctOrEmpty q) ∧
        (∀ q ∈ rest, Headline.money c q ≤ Headline.money c' q + lossNow c q) ∧
        ((Ready c' pid dex vault ∧ MarketOf c' pid dex mkt ∧ NoContracts (marketAt c' mkt) ∧
          Young c' (marketAt c' mkt) ∧ ∀ q ∈ rest, Freed c' mkt q) ∨ WindsDown c' mkt))
    (ready1 : Ready c1 pid dex vault) (move1 : Move c c1 pid dex p)
    (none1 : NoContracts (marketAt c1 mkt)) :
    ∃ n' c', n' ≤ 2 * rest.length ∧ (∀ m c'', Unsigned pid c' m c'' → Unsigned pid c1 (n' + m) c'') ∧
      (∀ k, PortfolioOf c' pid dex k ↔ PortfolioOf c1 pid dex k) ∧
      (∀ q, q ∉ rest → PortfolioOf c1 pid dex q → c'.acctOrEmpty q = c1.acctOrEmpty q) ∧
      (∀ q ∈ rest, Headline.money c1 q ≤ Headline.money c' q + lossNow c1 q) ∧
      ((Ready c' pid dex vault ∧ MarketOf c' pid dex mkt ∧ NoContracts (marketAt c' mkt) ∧
        Young c' (marketAt c' mkt) ∧ ∀ q ∈ rest, Freed c' mkt q) ∨ WindsDown c' mkt) := by
  have h_use :=
    ih (release_units_ih_hyps once ready there lives numbers is young each ready1 move1).1
      (release_units_ih_hyps once ready there lives numbers is young each ready1 move1).2.1
      (release_units_ih_hyps once ready there lives numbers is young each ready1 move1).2.2.1
      (release_units_ih_hyps once ready there lives numbers is young each ready1 move1).2.2.2.1
      (release_units_ih_hyps once ready there lives numbers is young each ready1 move1).2.2.2.2.1
      (release_units_ih_hyps once ready there lives numbers is young each ready1 move1).2.2.2.2.2.1
      none1
      (release_units_ih_hyps once ready there lives numbers is young each ready1
                      move1).2.2.2.2.2.2.1
      (release_units_ih_hyps once ready there lives numbers is young each ready1
                      move1).2.2.2.2.2.2.2
  simp_all only [List.nodup_cons, ne_eq, List.mem_cons, forall_eq_or_imp, exists_and_left,
    forall_const]

theorem release_units_after_one_cont {c c1 : Chain} {pid dex vault mkt p : Pubkey} {rest : List Pubkey}
    (once : (p :: rest).Nodup) (ready : Ready c pid dex vault) (there : DexOf c pid dex)
    (lives : (c.acctOrEmpty dex).lamports ≠ 0) (numbers : Exit.Numbers c pid dex)
    (is : MarketOf c pid dex mkt) (young : Young c (marketAt c mkt))
    (each : ∀ q ∈ p :: rest, PortfolioOf c pid dex q ∧ Settles c q)
    (ih : ∀ {c : Chain}, rest.Nodup → Ready c pid dex vault → DexOf c pid dex → (c.acctOrEmpty dex).lamports ≠ 0 →
      Exit.Numbers c pid dex → MarketOf c pid dex mkt → NoContracts (marketAt c mkt) →
      Young c (marketAt c mkt) → (∀ q ∈ rest, PortfolioOf c pid dex q ∧ Settles c q) →
      ∃ n c', n ≤ 2 * rest.length ∧ (∀ m c'', Unsigned pid c' m c'' → Unsigned pid c (n + m) c'') ∧
        (∀ k, PortfolioOf c' pid dex k ↔ PortfolioOf c pid dex k) ∧
        (∀ q, q ∉ rest → PortfolioOf c pid dex q → c'.acctOrEmpty q = c.acctOrEmpty q) ∧
        (∀ q ∈ rest, Headline.money c q ≤ Headline.money c' q + lossNow c q) ∧
        ((Ready c' pid dex vault ∧ MarketOf c' pid dex mkt ∧ NoContracts (marketAt c' mkt) ∧
          Young c' (marketAt c' mkt) ∧ ∀ q ∈ rest, Freed c' mkt q) ∨ WindsDown c' mkt))
    {n : Nat} (small : n ≤ 2) (path1 : ∀ m c'', Unsigned pid c1 m c'' → Unsigned pid c (n + m) c'')
    (ready1 : Ready c1 pid dex vault) (move1 : Move c c1 pid dex p)
    (money1 : Headline.money c p ≤ Headline.money c1 p + lossNow c p)
    (none1 : NoContracts (marketAt c1 mkt)) (freed1 : Freed c1 mkt p) :
    ∃ n' c', n' ≤ 2 * (p :: rest).length ∧ (∀ m c'', Unsigned pid c' m c'' → Unsigned pid c (n' + m) c'') ∧
      (∀ k, PortfolioOf c' pid dex k ↔ PortfolioOf c pid dex k) ∧
      (∀ q, q ∉ p :: rest → PortfolioOf c pid dex q → c'.acctOrEmpty q = c.acctOrEmpty q) ∧
      (∀ q ∈ p :: rest, Headline.money c q ≤ Headline.money c' q + lossNow c q) ∧
      ((Ready c' pid dex vault ∧ MarketOf c' pid dex mkt ∧ NoContracts (marketAt c' mkt) ∧
        Young c' (marketAt c' mkt) ∧ ∀ q ∈ p :: rest, Freed c' mkt q) ∨ WindsDown c' mkt) := by
  have h_use :=
    release_units_ih_call once ready there lives numbers is young each ih ready1 move1 none1
  have h_use_1 :
    ∀ (x_0 : Chain) (x_1 : Nat),
      x_1 ≤ 2 * rest.length →
        (∀ (m : Nat) (c'' : Chain), Unsigned pid x_0 m c'' → Unsigned pid c1 (x_1 + m) c'') →
          (∀ (k : Pubkey), PortfolioOf x_0 pid dex k ↔ PortfolioOf c1 pid dex k) →
            (∀ (q : Pubkey),
                ¬q ∈ rest → PortfolioOf c1 pid dex q → x_0.acctOrEmpty q = c1.acctOrEmpty q) →
              (∀ (q : Pubkey),
                  q ∈ rest → Headline.money c1 q ≤ Headline.money x_0 q + lossNow c1 q) →
                (Ready x_0 pid dex vault ∧
                      MarketOf x_0 pid dex mkt ∧
                        NoContracts (marketAt x_0 mkt) ∧
                          Young x_0 (marketAt x_0 mkt) ∧
                            ∀ (q : Pubkey), q ∈ rest → Freed x_0 mkt q) ∨
                    WindsDown x_0 mkt →
                  ∃ (n'' : Nat),
                    ∃ (c'' : Chain),
                      n'' ≤ 2 * (p :: rest).length ∧
                        (∀ (m : Nat) (c2 : Chain),
                            Unsigned pid c'' m c2 → Unsigned pid c (n'' + m) c2) ∧
                          (∀ (k : Pubkey), PortfolioOf c'' pid dex k ↔ PortfolioOf c pid dex k) ∧
                            (∀ (q : Pubkey),
                                ¬q ∈ p :: rest →
                                  PortfolioOf c pid dex q → c''.acctOrEmpty q = c.acctOrEmpty q) ∧
                              (∀ (q : Pubkey),
                                  q ∈ p :: rest →
                                    Headline.money c q ≤ Headline.money c'' q + lossNow c q) ∧
                                ((Ready c'' pid dex vault ∧
                                    MarketOf c'' pid dex mkt ∧
                                      NoContracts (marketAt c'' mkt) ∧
                                        Young c'' (marketAt c'' mkt) ∧
                                          ∀ (q : Pubkey), q ∈ p :: rest → Freed c'' mkt q) ∨
                                  WindsDown c'' mkt) :=
    fun (x_0 : Chain) (x_1 : Nat) (x_2 : x_1 ≤ 2 * rest.length)
      (x_3 : ∀ (m : Nat) (c'' : Chain), Unsigned pid x_0 m c'' → Unsigned pid c1 (x_1 + m) c'') =>
    release_units_combine once ready there lives numbers each small x_2 path1 x_3 move1 money1
      freed1
  simp_all only [List.nodup_cons, ne_eq, List.mem_cons, forall_eq_or_imp, exists_and_left,
    forall_const, List.length_cons, not_or, and_imp]
  obtain ⟨left, right⟩ := once
  obtain ⟨left_1, right_1⟩ := each
  obtain ⟨w, h⟩ := h_use
  obtain ⟨left_1, right_2⟩ := left_1
  obtain ⟨left_2, right_3⟩ := h
  obtain ⟨w_1, h⟩ := right_3
  obtain ⟨left_3, right_3⟩ := h
  obtain ⟨left_4, right_3⟩ := right_3
  obtain ⟨left_5, right_3⟩ := right_3
  obtain ⟨left_6, right_3⟩ := right_3
  have fwd :
    ∃ (n'' : Nat),
      n'' ≤ 2 * (rest.length + 1) ∧
        ∃ (x : Chain),
          (∀ (m : Nat) (c2 : Chain), Unsigned pid x m c2 → Unsigned pid c (n'' + m) c2) ∧
            (∀ (k : Pubkey), PortfolioOf x pid dex k ↔ PortfolioOf c pid dex k) ∧
              (∀ (q : Pubkey),
                  ¬q = p →
                    ¬q ∈ rest → PortfolioOf c pid dex q → x.acctOrEmpty q = c.acctOrEmpty q) ∧
                (Headline.money c p ≤ Headline.money x p + lossNow c p ∧
                    ∀ (a : Pubkey),
                      a ∈ rest → Headline.money c a ≤ Headline.money x a + lossNow c a) ∧
                  ((Ready x pid dex vault ∧
                      MarketOf x pid dex mkt ∧
                        NoContracts (marketAt x mkt) ∧
                          Young x (marketAt x mkt) ∧
                            Freed x mkt p ∧ ∀ (a : Pubkey), a ∈ rest → Freed x mkt a) ∨
                    WindsDown x mkt) :=
    h_use_1 w_1 w left_2 left_3 left_4 left_5 left_6 right_3
  simp_all only [implies_true]

theorem release_units_after_one_winds {c c1 : Chain} {pid dex vault mkt p : Pubkey} {rest : List Pubkey}
    (each : ∀ q ∈ p :: rest, PortfolioOf c pid dex q ∧ Settles c q)
    {n : Nat} (small : n ≤ 2) (path1 : ∀ m c'', Unsigned pid c1 m c'' → Unsigned pid c (n + m) c'')
    (move1 : Move c c1 pid dex p) (money1 : Headline.money c p ≤ Headline.money c1 p + lossNow c p)
    (winds1 : WindsDown c1 mkt) :
    ∃ n' c', n' ≤ 2 * (p :: rest).length ∧ (∀ m c'', Unsigned pid c' m c'' → Unsigned pid c (n' + m) c'') ∧
      (∀ k, PortfolioOf c' pid dex k ↔ PortfolioOf c pid dex k) ∧
      (∀ q, q ∉ p :: rest → PortfolioOf c pid dex q → c'.acctOrEmpty q = c.acctOrEmpty q) ∧
      (∀ q ∈ p :: rest, Headline.money c q ≤ Headline.money c' q + lossNow c q) ∧
      ((Ready c' pid dex vault ∧ MarketOf c' pid dex mkt ∧ NoContracts (marketAt c' mkt) ∧
        Young c' (marketAt c' mkt) ∧ ∀ q ∈ p :: rest, Freed c' mkt q) ∨ WindsDown c' mkt) := by
  have h_use := release_units_winds each small path1 move1 money1 winds1
  simp_all only [List.mem_cons, forall_eq_or_imp, List.length_cons, not_or, and_imp,
    exists_and_left]
  obtain ⟨left, right⟩ := each
  obtain ⟨w, h⟩ := h_use
  obtain ⟨left, right_1⟩ := left
  obtain ⟨left_1, right_2⟩ := h
  obtain ⟨w_1, h⟩ := right_2
  obtain ⟨left_2, right_2⟩ := h
  obtain ⟨left_3, right_2⟩ := right_2
  obtain ⟨left_4, right_2⟩ := right_2
  obtain ⟨left_5, right_2⟩ := right_2
  obtain ⟨left_5, right_3⟩ := left_5
  apply Exists.intro
  · apply And.intro
    · exact left_1
    · (grind [])

theorem release_units_after_one {c c1 : Chain} {pid dex vault mkt p : Pubkey} {rest : List Pubkey}
    (once : (p :: rest).Nodup) (ready : Ready c pid dex vault) (there : DexOf c pid dex)
    (lives : (c.acctOrEmpty dex).lamports ≠ 0) (numbers : Exit.Numbers c pid dex)
    (is : MarketOf c pid dex mkt) (young : Young c (marketAt c mkt))
    (each : ∀ q ∈ p :: rest, PortfolioOf c pid dex q ∧ Settles c q)
    (ih : ∀ {c : Chain}, rest.Nodup → Ready c pid dex vault → DexOf c pid dex → (c.acctOrEmpty dex).lamports ≠ 0 →
      Exit.Numbers c pid dex → MarketOf c pid dex mkt → NoContracts (marketAt c mkt) →
      Young c (marketAt c mkt) → (∀ q ∈ rest, PortfolioOf c pid dex q ∧ Settles c q) →
      ∃ n c', n ≤ 2 * rest.length ∧ (∀ m c'', Unsigned pid c' m c'' → Unsigned pid c (n + m) c'') ∧
        (∀ k, PortfolioOf c' pid dex k ↔ PortfolioOf c pid dex k) ∧
        (∀ q, q ∉ rest → PortfolioOf c pid dex q → c'.acctOrEmpty q = c.acctOrEmpty q) ∧
        (∀ q ∈ rest, Headline.money c q ≤ Headline.money c' q + lossNow c q) ∧
        ((Ready c' pid dex vault ∧ MarketOf c' pid dex mkt ∧ NoContracts (marketAt c' mkt) ∧
          Young c' (marketAt c' mkt) ∧ ∀ q ∈ rest, Freed c' mkt q) ∨ WindsDown c' mkt))
    {n : Nat} (small : n ≤ 2) (path1 : ∀ m c'', Unsigned pid c1 m c'' → Unsigned pid c (n + m) c'')
    (ready1 : Ready c1 pid dex vault) (move1 : Move c c1 pid dex p)
    (money1 : Headline.money c p ≤ Headline.money c1 p + lossNow c p)
    (end1 : (NoContracts (marketAt c1 mkt) ∧ Freed c1 mkt p) ∨ WindsDown c1 mkt) :
    ∃ n' c', n' ≤ 2 * (p :: rest).length ∧ (∀ m c'', Unsigned pid c' m c'' → Unsigned pid c (n' + m) c'') ∧
      (∀ k, PortfolioOf c' pid dex k ↔ PortfolioOf c pid dex k) ∧
      (∀ q, q ∉ p :: rest → PortfolioOf c pid dex q → c'.acctOrEmpty q = c.acctOrEmpty q) ∧
      (∀ q ∈ p :: rest, Headline.money c q ≤ Headline.money c' q + lossNow c q) ∧
      ((Ready c' pid dex vault ∧ MarketOf c' pid dex mkt ∧ NoContracts (marketAt c' mkt) ∧
        Young c' (marketAt c' mkt) ∧ ∀ q ∈ p :: rest, Freed c' mkt q) ∨ WindsDown c' mkt) := by
  have h_use :
    ∀ {x_0 x_1 : Pubkey},
      WindsDown c1 x_0 →
        ∃ (n' : Nat),
          ∃ (c' : Chain),
            n' ≤ 2 * (p :: rest).length ∧
              (∀ (m : Nat) (c'' : Chain), Unsigned pid c' m c'' → Unsigned pid c (n' + m) c'') ∧
                (∀ (k : Pubkey), PortfolioOf c' pid dex k ↔ PortfolioOf c pid dex k) ∧
                  (∀ (q : Pubkey),
                      ¬q ∈ p :: rest →
                        PortfolioOf c pid dex q → c'.acctOrEmpty q = c.acctOrEmpty q) ∧
                    (∀ (q : Pubkey),
                        q ∈ p :: rest → Headline.money c q ≤ Headline.money c' q + lossNow c q) ∧
                      ((Ready c' pid dex x_1 ∧
                          MarketOf c' pid dex x_0 ∧
                            NoContracts (marketAt c' x_0) ∧
                              Young c' (marketAt c' x_0) ∧
                                ∀ (q : Pubkey), q ∈ p :: rest → Freed c' x_0 q) ∨
                        WindsDown c' x_0) :=
    release_units_after_one_winds each small path1 move1 money1
  have h_use_1 :=
    release_units_after_one_cont once ready there lives numbers is young each ih small path1 ready1
      move1 money1
  set_option tactic.hygienic false in cases h_case_26 : end1
  · subst h_case_26
    simp_all only [List.nodup_cons, ne_eq, List.mem_cons, forall_eq_or_imp, exists_and_left,
      forall_const, List.length_cons, not_or, and_imp]
  · subst h_case_26
    have fwd :
      ∃ (n' : Nat),
        ∃ (c' : Chain),
          n' ≤ 2 * (p :: rest).length ∧
            (∀ (m : Nat) (c'' : Chain), Unsigned pid c' m c'' → Unsigned pid c (n' + m) c'') ∧
              (∀ (k : Pubkey), PortfolioOf c' pid dex k ↔ PortfolioOf c pid dex k) ∧
                (∀ (q : Pubkey),
                    ¬q ∈ p :: rest → PortfolioOf c pid dex q → c'.acctOrEmpty q = c.acctOrEmpty q) ∧
                  (∀ (q : Pubkey),
                      q ∈ p :: rest → Headline.money c q ≤ Headline.money c' q + lossNow c q) ∧
                    ((Ready c' pid dex dex ∧
                        MarketOf c' pid dex mkt ∧
                          NoContracts (marketAt c' mkt) ∧
                            Young c' (marketAt c' mkt) ∧
                              ∀ (q : Pubkey), q ∈ p :: rest → Freed c' mkt q) ∨
                      WindsDown c' mkt) :=
      h_use h
    have fwd_1 :
      ∃ (n' : Nat),
        ∃ (c' : Chain),
          n' ≤ 2 * (p :: rest).length ∧
            (∀ (m : Nat) (c'' : Chain), Unsigned pid c' m c'' → Unsigned pid c (n' + m) c'') ∧
              (∀ (k : Pubkey), PortfolioOf c' pid dex k ↔ PortfolioOf c pid dex k) ∧
                (∀ (q : Pubkey),
                    ¬q ∈ p :: rest → PortfolioOf c pid dex q → c'.acctOrEmpty q = c.acctOrEmpty q) ∧
                  (∀ (q : Pubkey),
                      q ∈ p :: rest → Headline.money c q ≤ Headline.money c' q + lossNow c q) ∧
                    ((Ready c' pid dex pid ∧
                        MarketOf c' pid dex mkt ∧
                          NoContracts (marketAt c' mkt) ∧
                            Young c' (marketAt c' mkt) ∧
                              ∀ (q : Pubkey), q ∈ p :: rest → Freed c' mkt q) ∨
                      WindsDown c' mkt) :=
      h_use h
    have fwd_2 :
      ∃ (n' : Nat),
        ∃ (c' : Chain),
          n' ≤ 2 * (p :: rest).length ∧
            (∀ (m : Nat) (c'' : Chain), Unsigned pid c' m c'' → Unsigned pid c (n' + m) c'') ∧
              (∀ (k : Pubkey), PortfolioOf c' pid dex k ↔ PortfolioOf c pid dex k) ∧
                (∀ (q : Pubkey),
                    ¬q ∈ p :: rest → PortfolioOf c pid dex q → c'.acctOrEmpty q = c.acctOrEmpty q) ∧
                  (∀ (q : Pubkey),
                      q ∈ p :: rest → Headline.money c q ≤ Headline.money c' q + lossNow c q) ∧
                    ((Ready c' pid dex vault ∧
                        MarketOf c' pid dex mkt ∧
                          NoContracts (marketAt c' mkt) ∧
                            Young c' (marketAt c' mkt) ∧
                              ∀ (q : Pubkey), q ∈ p :: rest → Freed c' mkt q) ∨
                      WindsDown c' mkt) :=
      h_use h
    have fwd_3 :
      ∃ (n' : Nat),
        ∃ (c' : Chain),
          n' ≤ 2 * (p :: rest).length ∧
            (∀ (m : Nat) (c'' : Chain), Unsigned pid c' m c'' → Unsigned pid c (n' + m) c'') ∧
              (∀ (k : Pubkey), PortfolioOf c' pid dex k ↔ PortfolioOf c pid dex k) ∧
                (∀ (q : Pubkey),
                    ¬q ∈ p :: rest → PortfolioOf c pid dex q → c'.acctOrEmpty q = c.acctOrEmpty q) ∧
                  (∀ (q : Pubkey),
                      q ∈ p :: rest → Headline.money c q ≤ Headline.money c' q + lossNow c q) ∧
                    ((Ready c' pid dex mkt ∧
                        MarketOf c' pid dex mkt ∧
                          NoContracts (marketAt c' mkt) ∧
                            Young c' (marketAt c' mkt) ∧
                              ∀ (q : Pubkey), q ∈ p :: rest → Freed c' mkt q) ∨
                      WindsDown c' mkt) :=
      h_use h
    have fwd_4 :
      ∃ (n' : Nat),
        ∃ (c' : Chain),
          n' ≤ 2 * (p :: rest).length ∧
            (∀ (m : Nat) (c'' : Chain), Unsigned pid c' m c'' → Unsigned pid c (n' + m) c'') ∧
              (∀ (k : Pubkey), PortfolioOf c' pid dex k ↔ PortfolioOf c pid dex k) ∧
                (∀ (q : Pubkey),
                    ¬q ∈ p :: rest → PortfolioOf c pid dex q → c'.acctOrEmpty q = c.acctOrEmpty q) ∧
                  (∀ (q : Pubkey),
                      q ∈ p :: rest → Headline.money c q ≤ Headline.money c' q + lossNow c q) ∧
                    ((Ready c' pid dex p ∧
                        MarketOf c' pid dex mkt ∧
                          NoContracts (marketAt c' mkt) ∧
                            Young c' (marketAt c' mkt) ∧
                              ∀ (q : Pubkey), q ∈ p :: rest → Freed c' mkt q) ∨
                      WindsDown c' mkt) :=
      h_use h
    simp_all only [List.nodup_cons, ne_eq, List.mem_cons, forall_eq_or_imp, exists_and_left,
      forall_const, List.length_cons, not_or, and_imp, implies_true]

theorem release_units_one {c : Chain} {pid dex vault mkt p : Pubkey} {rest : List Pubkey}
    (ready : Ready c pid dex vault) (there : DexOf c pid dex)
    (lives : (c.acctOrEmpty dex).lamports ≠ 0) (numbers : Exit.Numbers c pid dex)
    (is : MarketOf c pid dex mkt) (none : NoContracts (marketAt c mkt))
    (each : ∀ q ∈ p :: rest, PortfolioOf c pid dex q ∧ Settles c q) :
    ∃ n c1, n ≤ 2 ∧ (∀ m c'', Unsigned pid c1 m c'' → Unsigned pid c (n + m) c'') ∧
      Ready c1 pid dex vault ∧ Move c c1 pid dex p ∧
      Headline.money c p ≤ Headline.money c1 p + lossNow c p ∧
      ((NoContracts (marketAt c1 mkt) ∧ Freed c1 mkt p) ∨ WindsDown c1 mkt) := by
  have h_use :=
    one_holder (Exit.Holder.mk ready (each p (List.mem_cons_self ..)).1 there lives numbers)
      (each p (List.mem_cons_self ..)).2 is none
  simp_all only [ne_eq, List.mem_cons, forall_eq_or_imp, exists_and_left]

theorem release_units_cons {c : Chain} {pid dex vault mkt p : Pubkey} {rest : List Pubkey}
    (once : (p :: rest).Nodup) (ready : Ready c pid dex vault) (there : DexOf c pid dex)
    (lives : (c.acctOrEmpty dex).lamports ≠ 0) (numbers : Exit.Numbers c pid dex)
    (is : MarketOf c pid dex mkt) (none : NoContracts (marketAt c mkt)) (young : Young c (marketAt c mkt))
    (each : ∀ q ∈ p :: rest, PortfolioOf c pid dex q ∧ Settles c q)
    (ih : ∀ {c : Chain}, rest.Nodup → Ready c pid dex vault → DexOf c pid dex → (c.acctOrEmpty dex).lamports ≠ 0 →
      Exit.Numbers c pid dex → MarketOf c pid dex mkt → NoContracts (marketAt c mkt) →
      Young c (marketAt c mkt) → (∀ q ∈ rest, PortfolioOf c pid dex q ∧ Settles c q) →
      ∃ n c', n ≤ 2 * rest.length ∧ (∀ m c'', Unsigned pid c' m c'' → Unsigned pid c (n + m) c'') ∧
        (∀ k, PortfolioOf c' pid dex k ↔ PortfolioOf c pid dex k) ∧
        (∀ q, q ∉ rest → PortfolioOf c pid dex q → c'.acctOrEmpty q = c.acctOrEmpty q) ∧
        (∀ q ∈ rest, Headline.money c q ≤ Headline.money c' q + lossNow c q) ∧
        ((Ready c' pid dex vault ∧ MarketOf c' pid dex mkt ∧ NoContracts (marketAt c' mkt) ∧
          Young c' (marketAt c' mkt) ∧ ∀ q ∈ rest, Freed c' mkt q) ∨ WindsDown c' mkt)) :
    ∃ n' c', n' ≤ 2 * (p :: rest).length ∧ (∀ m c'', Unsigned pid c' m c'' → Unsigned pid c (n' + m) c'') ∧
      (∀ k, PortfolioOf c' pid dex k ↔ PortfolioOf c pid dex k) ∧
      (∀ q, q ∉ p :: rest → PortfolioOf c pid dex q → c'.acctOrEmpty q = c.acctOrEmpty q) ∧
      (∀ q ∈ p :: rest, Headline.money c q ≤ Headline.money c' q + lossNow c q) ∧
      ((Ready c' pid dex vault ∧ MarketOf c' pid dex mkt ∧ NoContracts (marketAt c' mkt) ∧
        Young c' (marketAt c' mkt) ∧ ∀ q ∈ p :: rest, Freed c' mkt q) ∨ WindsDown c' mkt) := by
  have h_use :=
    release_units_after_one once ready there lives numbers is young each ih
      (Classical.choose_spec
          (Classical.choose_spec (release_units_one ready there lives numbers is none each))).1
      (Classical.choose_spec
            (Classical.choose_spec (release_units_one ready there lives numbers is none each))).2.1
      (Classical.choose_spec
              (Classical.choose_spec
                (release_units_one ready there lives numbers is none each))).2.2.1
      (Classical.choose_spec
                (Classical.choose_spec
                  (release_units_one ready there lives numbers is none each))).2.2.2.1
      (Classical.choose_spec
                  (Classical.choose_spec
                    (release_units_one ready there lives numbers is none each))).2.2.2.2.1
      (Classical.choose_spec
                  (Classical.choose_spec
                    (release_units_one ready there lives numbers is none each))).2.2.2.2.2
  simp_all only [List.nodup_cons, ne_eq, List.mem_cons, forall_eq_or_imp, exists_and_left,
    forall_const, List.length_cons, not_or, and_imp]

end Percolator.Core.Proofs.DeadSideEnds
