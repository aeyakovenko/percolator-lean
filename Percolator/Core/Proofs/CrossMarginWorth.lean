import Percolator.Core.Proofs.CrossMarginCap

/-!
# Cross margin in full (2): below 2^64 - 1 no gain is cut, and one refresh keeps it so
-/
set_option autoImplicit false

namespace Percolator.Core.Proofs.CrossMarginFull
open LeanSVM LeanSVM.Verify Percolator Percolator.Core
open Percolator.Core.Audit Percolator.Core.Audit.Positions Percolator.Core.Audit.Headline
open Percolator.Core.Audit.Exit (Unsigned)
open Percolator.Core.Audit.PortfolioText (Call)

theorem positions_eq_of_acct {c c' : Chain} {q : Pubkey} (h : c'.acctOrEmpty q = c.acctOrEmpty q) :
    positions c' q = positions c q := by
  unfold positions
  rw [h]

theorem money_eq_of_acct {c c' : Chain} {q : Pubkey} (h : c'.acctOrEmpty q = c.acctOrEmpty q) :
    money c' q = money c q := by
  unfold money portfolioAt
  rw [h]

theorem sided_eq_of_acct {c c' : Chain} {q : Pubkey} (h : c'.acctOrEmpty q = c.acctOrEmpty q) :
    sided c' q = sided c q := by
  unfold sided
  rw [positions_eq_of_acct h]

theorem leg_market {c : Chain} {pid dex q : Pubkey} (sane : Sane c pid dex) (isQ : PortfolioOf c pid dex q)
    {l : Rec.Leg} (hl : l ∈ positions c q) : MarketOf c pid dex l.market :=
  ((sane.2.1 q isQ).2.2.2 l hl).1

theorem openResult_eq_of_index {c c' : Chain} {l : Rec.Leg}
    (same : index (marketAt c' l.market) l.side = index (marketAt c l.market) l.side) :
    openResult c' l = openResult c l := by
  unfold openResult rawResult
  rw [same]

theorem result_toNat_le_openResult (c : Chain) (l : Rec.Leg) : (result c l).toNat ≤ openResult c l := by
  unfold result PortfolioText.resultOf openResult rawResult
  by_cases flat : l.side = SIDE_FLAT
  · rw [ite_eq_left flat, ite_eq_left flat]
    exact Nat.le_refl _
  rw [ite_eq_right flat, ite_eq_right flat]
  dsimp only
  omega

/-- One refresh raises what a market owes by at most the open result of the position that it settles. -/
theorem refresh_owed (r : Call IxOp.refreshLeg) (happ : r.Happened) {l : Rec.Leg} (member : l ∈ r.mine) :
    (marketAt r.after l.market).totalPosPnl.toNat ≤ (r.m l).totalPosPnl.toNat + openResult r.c l := by
  obtain ⟨-, q, after, b⟩ := (Proofs.PortfolioMoney.refresh_each happ).2 l member
  have owed := b.owed
  rw [Proofs.PortfolioMoney.gain_eq, at_unpaid r l] at owed
  have pool : (Proofs.PortfolioMoney.at_ r l).pool.owed = (r.m l).totalPosPnl := by rw [at_pool]
  rw [pool] at owed
  have same : (marketAt r.after l.market).totalPosPnl = q.pool.owed := by
    rw [after]
    rfl
  rw [same]
  have res : r.result l = result r.c l := call_result_eq r rfl l
  have le := result_toNat_le_openResult r.c l
  unfold Call.gain at owed
  rw [res] at owed
  omega

theorem le_sum_of_mem {α : Type} (f : α → Nat) {x : α} : ∀ {ls : List α}, x ∈ ls → f x ≤ (ls.map f).sum
  | a :: ls, m => by
    rw [List.map_cons, List.sum_cons]
    rcases List.mem_cons.mp m with rfl | m
    · omega
    · have := le_sum_of_mem f m
      omega

theorem heldIn_cons (c : Chain) (p : Pubkey) (rest : List Pubkey) (k : Pubkey) (f : Rec.Leg → Nat) :
    heldIn c (p :: rest) k f = (((positions c p).filter (·.market = k)).map f).sum + heldIn c rest k f := by
  unfold heldIn
  rw [List.map_cons, List.sum_cons]

theorem noGainCap_step {c : Chain} {pid dex vault p : Pubkey} {rest : List Pubkey}
    (h : Exit.Holder c pid dex vault p) (ok : (refreshCall h).ok)
    (notMem : p ∉ rest) (restAre : ∀ r ∈ rest, PortfolioOf c pid dex r)
    (mv : Exit.Move c (refreshCall h).after pid dex p)
    (idx : ∀ k, MarketOf c pid dex k → ∀ s, index (marketAt (refreshCall h).after k) s = index (marketAt c k) s)
    (cap : NoGainCap c pid dex (p :: rest)) :
    NoGainCap (refreshCall h).after pid dex rest := by
  intro k after
  have market : MarketOf c pid dex k := mv.back k after
  have others : heldIn (refreshCall h).after rest k (openResult (refreshCall h).after) =
      heldIn c rest k (openResult c) := by
    unfold heldIn
    refine congrArg List.sum (List.map_congr_left fun q inRest => ?_)
    have ne : q ≠ p := fun e => notMem (e ▸ inRest)
    have same := mv.others q ne (restAre q inRest)
    rw [positions_eq_of_acct same]
    refine congrArg List.sum (List.map_congr_left fun l inside => ?_)
    have position := (List.mem_filter.mp inside).1
    exact openResult_eq_of_index (idx _ (leg_market h.ready.sane (restAre q inRest) position) _)
  have mine : (marketAt (refreshCall h).after k).totalPosPnl.toNat ≤ (marketAt c k).totalPosPnl.toNat +
      (((positions c p).filter (·.market = k)).map (openResult c)).sum := by
    have happ : (refreshCall h).Happened := by
      refine ⟨ok, ?_⟩
      rw [refreshCall_c, refreshCall_pid, refreshCall_dex]
      exact h.ready.sane
    by_cases held : ∃ l ∈ positions c p, l.market = k
    · obtain ⟨l, inside, rfl⟩ := held
      have mem : l ∈ (refreshCall h).mine := by
        rw [call_mine, refreshCall_c, refreshCall_portfolio]
        exact inside
      have step := refresh_owed (refreshCall h) happ mem
      unfold Call.m at step
      rw [refreshCall_c] at step
      have one : openResult c l ≤ (((positions c p).filter (·.market = l.market)).map (openResult c)).sum :=
        le_sum_of_mem (openResult c)
          (List.mem_filter.mpr ⟨inside, decide_eq_true rfl⟩)
      omega
    · have notKey : k ∉ Exit.keysOf c p := fun key => held (h.mem_keys key)
      have unchanged : (refreshCall h).after.acctOrEmpty k = (refreshCall h).c.acctOrEmpty k :=
        call_acct_not_in_keys (refreshCall h) (refreshCall_holder h) (refreshCall_keys h) ok
          (by rw [refreshCall_c, refreshCall_pid, refreshCall_dex]; exact market)
          (by rw [refreshCall_c, refreshCall_portfolio]; exact notKey)
      have sameMarket : marketAt (refreshCall h).after k = marketAt c k := by
        unfold marketAt
        rw [unchanged, refreshCall_c]
      rw [sameMarket]
      omega
  have before := cap k market
  rw [heldIn_cons] at before
  rw [others]
  omega

end Percolator.Core.Proofs.CrossMarginFull
