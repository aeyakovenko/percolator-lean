import Percolator.Core.Proofs.HeldStep
import Percolator.Core.Proofs.HistoryRun
import Percolator.Core.Proofs.PaysStep

/-!
# In a market that never had a bankruptcy nothing was won

`NothingWonWithoutABankruptcy` from one `HeldOpStep` for each operation but the price update.
-/
set_option autoImplicit false

namespace Percolator.Core.Proofs.Lent

open LeanSVM LeanSVM.Verify Percolator Percolator.Core
open Percolator.Core.Audit Percolator.Core.Audit.Positions Percolator.Core.Audit.Headline
open Percolator.Core.Proofs.Never

/-- The end of a transaction removes accounts without SOL; `Sane` says no record is one. -/
theorem committed_acct {c c' : Chain} {pid dex a : Pubkey} (sane : Sane c' pid dex)
    (is : MarketOf c' pid dex a ∨ PortfolioOf c' pid dex a ∨ MarketOf (removeEmptied c c') pid dex a ∨
      PortfolioOf (removeEmptied c c') pid dex a) : c'.acctOrEmpty a = (removeEmptied c c').acctOrEmpty a := by
  have each : (removeEmptied c c').acctOrEmpty a = c'.acctOrEmpty a ∨
      ((removeEmptied c c').acctOrEmpty a).data.size = 0 ∧ (c'.acctOrEmpty a).lamports = 0 := by
    cases get : c'.accts a with
    | none => exact .inl (by simp only [Chain.acctOrEmpty, removeEmptied, get])
    | some x =>
      by_cases gone : x.lamports = 0 ∧ ¬ SameAcct (c'.acctOrEmpty a) (c.acctOrEmpty a)
      · have removed : (removeEmptied c c').accts a = none := by
          simp only [removeEmptied, get, gone, not_false_eq_true, and_self, ↓reduceIte]
        refine .inr ⟨by simp only [Chain.acctOrEmpty, removed]; rfl, ?_⟩
        have now : c'.acctOrEmpty a = x := by simp only [Chain.acctOrEmpty, get]
        rw [now]
        exact gone.1
      · have found : (removeEmptied c c').accts a = some x := by
          simp only [removeEmptied, get, gone, ↓reduceIte]
        exact .inl (by simp only [Chain.acctOrEmpty, found, get])
  rcases each with eq | ⟨empty, broke⟩
  · exact eq.symm
  have none : ∀ n : Nat, ((removeEmptied c c').acctOrEmpty a).data.size = n → n = 0 := fun n h => h.symm.trans empty
  rcases is with h | h | h | h
  · exact absurd broke (sane.2.2.2 a (.inr (.inl h)))
  · exact absurd broke (sane.2.2.2 a (.inr (.inr h)))
  · exact absurd (none _ h.2.1) (by decide)
  · exact absurd (none _ h.2.1) (by decide)
/-- So the same was won. -/
theorem unrounded_committed {c c' : Chain} {pid dex k : Pubkey} (sane : Sane c' pid dex)
    (market : MarketOf c' pid dex k) (p : Pubkey) :
    unrounded (removeEmptied c c') pid dex k p = unrounded c' pid dex k p := by
  have same : marketAt (removeEmptied c c') k = marketAt c' k := by
    unfold marketAt
    rw [committed_acct (c := c) sane (.inl market)]
  by_cases is : PortfolioOf c' pid dex p ∨ PortfolioOf (removeEmptied c c') pid dex p
  · have eq := committed_acct (c := c) sane (is.elim (fun h => .inr (.inl h)) (fun h => .inr (.inr (.inr h))))
    unfold unrounded PortfolioOf portfolioAt positions
    simp only [same, eq]
  · have before : ¬ PortfolioOf (removeEmptied c c') pid dex p := fun h => is (.inr h)
    have later : ¬ PortfolioOf c' pid dex p := fun h => is (.inl h)
    exact (ite_eq_left before).trans (ite_eq_left later).symm

/-- A step without a call of this program keeps every market. -/
theorem quiet_market {pid dex k : Pubkey} {c c' : Chain} (quiet : Quiet pid c c') (sane : Sane c pid dex)
    (is : MarketOf c pid dex k) : MarketOf c' pid dex k := by
  obtain ⟨owner, data, -⟩ := quiet.stays k is.1 (sane.2.2.2 k (.inr (.inl is)))
  have same : marketAt c' k = marketAt c k := by
    unfold marketAt
    rw [data]
  exact ⟨owner, by rw [data]; exact is.2.1, by rw [data]; exact is.2.2.1, same ▸ is.2.2.2⟩

/-- A market that is there after such a step was there before, with the same record. -/
theorem quiet_back {pid dex k : Pubkey} {c c' : Chain} (quiet : Quiet pid c c') (is : MarketOf c' pid dex k) :
    MarketOf c pid dex k ∧ marketAt c' k = marketAt c k := by
  have owner := (quiet.records dex k (.inl is)).symm.trans is.1
  have data := quiet.data k owner is.1
  have same : marketAt c' k = marketAt c k := by
    unfold marketAt
    rw [data]
  refine ⟨⟨owner, ?_, ?_, same ▸ is.2.2.2⟩, same⟩
  · rw [← data]
    exact is.2.1
  · rw [← data]
    exact is.2.2.1

theorem held_quiet {pid dex k : Pubkey} {c c' : Chain} (quiet : Quiet pid c c') (sane : Sane c pid dex)
    (uncut : MarketOf c pid dex k → Uncut (marketAt c k)) (was : Held c pid dex k) : Held c' pid dex k := by
  have portfolios : ∀ a, PortfolioOf c' pid dex a → PortfolioOf c pid dex a ∧ held c' a k = held c a k := by
    intro a now
    have owner := (quiet.records dex a (.inr (.inl now))).symm.trans now.1
    have data := quiet.data a owner now.1
    have header : portfolioAt c' a = portfolioAt c a := by
      unfold portfolioAt
      rw [data]
    exact ⟨⟨owner, by rw [← data]; exact now.2.1, by rw [← data]; exact now.2.2.1, header ▸ now.2.2.2⟩,
      held_of (by unfold positions; rw [data])⟩
  refine held_keeps was (fun is => ?_) uncut (fun is => ?_) fun a => ⟨fun old _ => ?_, fun now _ => portfolios a now⟩
  · have both := quiet_back quiet is
    exact ⟨both.1, by rw [both.2], by rw [both.2]⟩
  · have both := quiet_back quiet is
    rw [both.2]
    exact uncut both.1
  · obtain ⟨owner, data, -⟩ := quiet.stays a old.1 (sane.2.2.2 a (.inr (.inr old)))
    have header : portfolioAt c' a = portfolioAt c a := by
      unfold portfolioAt
      rw [data]
    exact ⟨⟨owner, by rw [data]; exact old.2.1, by rw [data]; exact old.2.2.1, header ▸ old.2.2.2⟩,
      held_of (by unfold positions; rw [data])⟩

theorem held_committed {c c' : Chain} {pid dex k : Pubkey} (sane : Sane c' pid dex)
    (uncut : MarketOf (removeEmptied c c') pid dex k → Uncut (marketAt (removeEmptied c c') k))
    (was : Held (removeEmptied c c') pid dex k) : Held c' pid dex k := by
  have market : MarketOf c' pid dex k → MarketOf (removeEmptied c c') pid dex k ∧
      marketAt c' k = marketAt (removeEmptied c c') k := by
    intro is
    have eq := committed_acct (c := c) sane (.inl is)
    have same : marketAt c' k = marketAt (removeEmptied c c') k := by
      unfold marketAt
      rw [eq]
    refine ⟨?_, same⟩
    unfold MarketOf at is ⊢
    rwa [eq, same] at is
  refine held_keeps was (fun is => ?_) uncut (fun is => ?_) fun a => ?_
  · have both := market is
    exact ⟨both.1, by rw [both.2], by rw [both.2]⟩
  · have both := market is
    rw [both.2]
    exact uncut both.1
  by_cases is : PortfolioOf c' pid dex a ∨ PortfolioOf (removeEmptied c c') pid dex a
  · exact Keeps.unchanged (committed_acct (c := c) sane (is.elim (fun h => .inr (.inl h)) (fun h => .inr (.inr (.inr h)))))
  · exact ⟨fun h => absurd (.inr h) is, fun h => absurd (.inl h) is⟩

/-- A price update: the market keeps a holder for every contract, and nothing is won. -/
theorem price_held {dep : Deployment} {dex k : Pubkey} {c c' : Chain} {metas sg data calls} {ps : List Pubkey}
    (entry : dep.entrypoint = Percolator.Core.program) (sane : ∀ x, Sane c dep.progId x)
    (sane' : ∀ x, Sane c' dep.progId x) (byte : byteArrayRead data 0 = IxOp.updateOracle)
    (step : EntryStep dep c (.ours metas sg data calls) c') (once : ps.Nodup)
    (covers : ∀ p, PortfolioOf c dep.progId dex p → (∃ l ∈ positions c p, l.market = k) → p ∈ ps)
    (uncut : MarketOf c dep.progId dex k → Uncut (marketAt c k))
    (held_ : Held c dep.progId dex k) (market : MarketOf c' dep.progId dex k) (new : Uncut (marketAt c' k)) :
    Held c' dep.progId dex k ∧
      (ps.map (unrounded c' dep.progId dex k)).sum - (ps.map (unrounded c dep.progId dex k)).sum = 0 := by
  refine Pays.of_call (op := IxOp.updateOracle) (run := Percolator.Core.program) (fun _ _ _ _ _ _ _ _ _ _ => rfl) (Q := fun b => (∀ x, Sane b dep.progId x) →
    MarketOf b dep.progId dex k → Uncut (marketAt b k) → Held b dep.progId dex k ∧
      (ps.map (unrounded b dep.progId dex k)).sum - (ps.map (unrounded c dep.progId dex k)).sum = 0)
    entry byte step (fun d ok pid same _ _ => ?_) sane' market new
  intro saneAfter marketAfter uncutAfter
  obtain ⟨_, _, mem, _, _, _, _, _, _, _, _, _, _, ran, _, _⟩ := d.ran_routed Cranks.routes_price ok
  have count := (CheckedDispatch.exactly_ok d.fits mem ran).1
  let call : Audit.Cranks.Price := { d with enough := Nat.le_of_eq count.symm }
  have done : call.ok := ok
  have after : call.after = removeEmptied c d.committed := by
    rw [← same]
    exact d.after_eq ok
  have pid' : call.pid = dep.progId := pid
  have same' : call.c = c := same
  have eq := committed_acct (c := c) (saneAfter dex) (.inl marketAfter)
  have market' : marketAt (removeEmptied c d.committed) k = marketAt d.committed k := by
    unfold marketAt
    rw [eq]
  have there : MarketOf (removeEmptied c d.committed) dep.progId dex k := by
    unfold MarketOf at marketAfter ⊢
    rwa [eq, ← market'] at marketAfter
  have still := price_still call done dex k
  have nothing := price_won_nothing call done dex k (by rw [same', pid']; exact sane dex)
    (by rw [same', pid']; exact held_) (by rw [same', pid']; exact uncut) ps once
    (by rw [same', pid']; exact covers) (by rw [after, pid']; exact there)
  rw [after, pid', same'] at still nothing
  refine ⟨held_committed (c := c) (saneAfter dex) (fun _ => market' ▸ uncutAfter)
    (still.held held_ uncut fun _ => market' ▸ uncutAfter), ?_⟩
  rw [funext (unrounded_committed (c := c) (saneAfter dex) marketAfter)] at nothing
  exact nothing

/-- **In a market that never had a bankruptcy, nothing was won**, once every operation but the price update keeps a
holder for every contract. -/
theorem nothingWon_of (ops : OpsStep)
    (rows : ∀ op ∈ Percolator.Core.rows.map Prod.fst, op ≠ IxOp.updateOracle → HeldOpStep op) :
    NothingWonWithoutABankruptcy := by
  intro dep dex k c w history
  obtain ⟨entry, ne, ps, c₀, es, once, fresh, way⟩ := history
  have ours : dep.progId ≠ Pubkey.zero := ne
  have kept := counted_keeps (P := fun c w cut => Reached Percolator.Core.program dep c ∧ (cut = false → w = 0 ∧
      (MarketOf c dep.progId dex k → Uncut (marketAt c k)) ∧ Held c dep.progId dex k))
    (fun a e b w cut _ one covers was => ?_) (fun a w cut was => ?_) (fun a b w cut _ accts was => ?_) way
    ⟨⟨entry, ne, c₀, [], fresh, .nil _⟩, fun _ => ⟨rfl, fun is => absurd is.1 (fresh.unowned k),
      fun is => absurd is.1 (fresh.unowned k)⟩⟩
  · exact (kept.2 rfl).1
  · obtain ⟨reached, holds_⟩ := was
    have after : Reached Percolator.Core.program dep b := by
      obtain ⟨e1, ne1, c1, h1, fresh1, before⟩ := reached
      exact ⟨e1, ne1, c1, _, fresh1, path_append before (.entry one (.nil _))⟩
    have sane := (Never.reached_sane ops reached).2
    have sane' := (Never.reached_sane ops after).2
    refine ⟨after, ?_⟩
    by_cases market : MarketOf b dep.progId dex k
    rotate_left
    · exact fun _ => ⟨ite_eq_right market, fun is => absurd is market, fun is => absurd is market⟩
    rw [ite_eq_left market, ite_eq_left market]
    intro never
    have never := Bool.or_eq_false_iff.mp never
    have new : Uncut (marketAt b k) := by
      have := never.2
      simpa using this
    obtain ⟨zero, uncut, held_⟩ := holds_ never.1
    rw [zero, Rat.zero_add]
    suffices Held b dep.progId dex k ∧ (if UpdatesPrice k e then
        (ps.map (unrounded b dep.progId dex k)).sum - (ps.map (unrounded a dep.progId dex k)).sum else 0) = 0 from
      ⟨this.2, fun _ => new, this.1⟩
    cases e with
    | other p =>
      exact ⟨held_quiet (quiet_other ours one) (sane dex) uncut held_, ite_eq_right Bool.false_ne_true⟩
    | ours metas sg data calls =>
      obtain ⟨bounds, ran⟩ := one.ran
      rw [entry] at ran
      have listed := (Percolator.Core.onlyListed _ _ _ _ _ _ bounds ran).2
      by_cases price : byteArrayRead data 0 = IxOp.updateOracle
      · have both := price_held entry sane sane' price one once covers uncut held_ market new
        refine ⟨both.1, ?_⟩
        split
        · exact both.2
        · rfl
      have no : UpdatesPrice k (.ours metas sg data calls) = false := decide_eq_false fun h => price h.1
      have covered : Listed a dep.progId dex k := by
        refine ⟨ps.filter (PortfolioOf a dep.progId dex ·), once.sublist List.filter_sublist,
          fun p m => of_decide_eq_true (List.mem_filter.mp m).2, fun p isP nonempty => ?_⟩
        obtain ⟨l, member⟩ := List.exists_mem_of_ne_nil _ nonempty
        obtain ⟨side, here⟩ := List.mem_filter.mp member
        exact List.mem_filter.mpr
          ⟨covers p isP ⟨l, (List.mem_filter.mp side).1, of_decide_eq_true here⟩, decide_eq_true isP⟩
      exact ⟨rows _ listed price dep dex k a b metas sg data calls entry sane sane' rfl one covered uncut
          (fun _ => new) held_,
        by rw [no]; exact ite_eq_right Bool.false_ne_true⟩
  · obtain ⟨reached, holds_⟩ := was
    have sane := (Never.reached_sane ops reached).2
    have quiet := quiet_reap (c := a) ours
    refine ⟨?_, fun never => ?_⟩
    · obtain ⟨e1, ne1, c1, h1, fresh1, before⟩ := reached
      exact ⟨e1, ne1, c1, _, fresh1, path_append before (.reap (.nil _))⟩
    obtain ⟨zero, uncut, held_⟩ := holds_ never
    refine ⟨zero, fun is => ?_, held_quiet quiet (sane dex) uncut held_⟩
    have both := quiet_back quiet is
    rw [both.2]
    exact uncut both.1
  · obtain ⟨reached, holds_⟩ := was
    have sane := (Never.reached_sane ops reached).2
    have quiet : Quiet dep.progId a b := quiet_time accts
    refine ⟨?_, fun never => ?_⟩
    · obtain ⟨e1, ne1, c1, h1, fresh1, before⟩ := reached
      exact ⟨e1, ne1, c1, _, fresh1, path_append before (.time ‹_› accts (.nil _))⟩
    obtain ⟨zero, uncut, held_⟩ := holds_ never
    refine ⟨zero, fun is => ?_, held_quiet quiet (sane dex) uncut held_⟩
    have both := quiet_back quiet is
    rw [both.2]
    exact uncut both.1

end Percolator.Core.Proofs.Lent
