import Percolator.Core.Proofs.TradeFolds

/-!
# What Op 11 and Op 23 know after the checks before the call

`before_ok`: everything that `OfferCall.before` asks. `all_passed`: every position of a covered portfolio is in one of
the passed markets.
-/
set_option autoImplicit false

namespace Percolator.Core.Proofs.TradeBefore

open LeanSVM LeanSVM.Verify LeanSVM.Verify.Query LeanSVM.Verify.VerifiedHandler
open LeanSVM.Verify.OfferCall (OfferCall maxOffers)
open LeanSVM.Verify.OfferCall.OfferCall (Asked inUse)
open Percolator Percolator.Core Percolator.Core.Audit
open Percolator.Core.Impl.TradeRecords (holdings)
open Percolator.Core.Proofs.TradeFolds (ok_bind idAt)
open Percolator.Core.Proofs.TradeTable (find_some inUse_iff)

variable {n : Nat} {len : UInt64} {la lr lm ll : Nat} {α M P L A γ σ o ρ τ φ π μ κ : Type}
  {h : OfferCall n len la lr lm ll α M P L A γ σ o ρ τ φ π μ κ}

theorem forM_ok {β : Type} {f : β → Except UInt64 Unit} : ∀ {l : List β}, l.forM f = .ok () → ∀ e ∈ l, f e = .ok ()
  | [], _, _, mem => absurd mem List.not_mem_nil
  | a :: l, ok, e, mem => by
    rw [List.forM_eq_forM, List.forM_cons] at ok
    obtain ⟨_, first, rest⟩ := ok_bind ok
    rcases List.mem_cons.mp mem with rfl | mem
    · exact first
    · exact forM_ok rest e mem

/-- What a passed account has to be. -/
structure Admitted (h : OfferCall n len la lr lm ll α M P L A γ σ o ρ τ φ π μ κ) (x : Query.Inputs (Fin n))
    (e : TrailEntry) : Prop where
  once : e.dup = false
  spec : h.reads.market.Sat (x.extend e) none
  refs : ∀ r ∈ h.reads.backRefs, byteArrayReadPubkey e.acct.data r.1.toNat = x.key r.2

theorem admit_ok {x : Query.Inputs (Fin n)} {e : TrailEntry} (ok : h.admit x e = .ok ()) : Admitted h x e := by
  unfold OfferCall.admit at ok
  split at ok
  · next dup =>
    obtain ⟨_, no, -⟩ := ok_bind ok
    cases no
  · next dup =>
    obtain ⟨⟨⟩, spec, ok⟩ := ok_bind ok
    refine ⟨by simpa using dup, (AccountSpec.check_eval_ok_iff ..).mp spec, fun r mem => ?_⟩
    obtain ⟨⟨⟩, loop, -⟩ := ok_bind ok
    have all : ∀ (l : List (UInt64 × Fin n)), (forIn l PUnit.unit fun r _ =>
        (if (byteArrayReadPubkey e.acct.data r.1.toNat != x.key r.2) = true then
          (do
            (Except.error Err.invalidAccountData : Except UInt64 PUnit)
            pure (ForInStep.yield PUnit.unit))
          else pure (ForInStep.yield PUnit.unit) : Except UInt64 (ForInStep PUnit)))
        = .ok PUnit.unit → ∀ r ∈ l, byteArrayReadPubkey e.acct.data r.1.toNat = x.key r.2 := by
      intro l
      induction l with
      | nil => exact fun _ _ mem => absurd mem List.not_mem_nil
      | cons a l ih =>
        intro run r mem
        rw [List.forIn_cons] at run
        obtain ⟨s, first, run⟩ := ok_bind run
        split at first
        · obtain ⟨_, no, -⟩ := ok_bind first
          cases no
        · next same =>
          cases first
          rcases List.mem_cons.mp mem with rfl | mem
          · simpa using same
          · exact ih run r mem
    exact all _ loop r mem

/-- Everything before the call. -/
structure Checked (h : OfferCall n len la lr lm ll α M P L A γ σ o ρ τ φ π μ κ) (x : Query.Inputs (Fin n))
    (slot : UInt64) (b : Asked α σ) : Prop where
  few : x.rest.length ≤ h.reads.max
  long : h.reads.legFirst + x.rest.length * ll ≤ x.ix.size
  specs : ∀ p ∈ h.reads.specs, p.2.Sat x p.1
  distinct : ∀ p ∈ h.reads.distinct, x.key p.1 ≠ x.key p.2
  admitted : ∀ e ∈ x.rest, Admitted h x e
  ids : ∀ e ∈ x.rest, h.idOf e ≠ 0
  ascending : (x.rest.map h.idOf).Pairwise fun a b => a.toNat < b.toNat
  takerAll : h.reads.takerAll = true → h.covered x h.reads.taker = .ok ()
  makerAll : h.reads.makerAll = true → h.covered x h.reads.maker = .ok ()
  offers : b.offers.length ≤ maxOffers
  pass : ∃ a, h.reads.read.eval x = .ok a ∧
    x.rest.zipIdx.foldlM (h.askOne x) ⟨a, [], h.asks.start a slot⟩ = .ok b

theorem before_ok {x : Query.Inputs (Fin n)} {slot : UInt64} {b : Asked α σ} (ok : h.before x slot = .ok b) :
    Checked h x slot b := by
  unfold OfferCall.before at ok
  dsimp only at ok
  split at ok
  · obtain ⟨_, no, -⟩ := ok_bind ok
    cases no
  next few =>
  split at ok
  · obtain ⟨_, no, -⟩ := ok_bind ok
    cases no
  next long =>
  obtain ⟨a, read, ok⟩ := ok_bind ok
  obtain ⟨⟨⟩, admitted, ok⟩ := ok_bind ok
  obtain ⟨specs, distinct, read⟩ := (guardedRead_eval_ok_iff ..).mp read
  split at ok
  · obtain ⟨_, no, -⟩ := ok_bind ok
    cases no
  next ids =>
  obtain ⟨takerAll, ok⟩ : (h.reads.takerAll = true → h.covered x h.reads.taker = .ok ()) ∧ _ := by
    split at ok
    · obtain ⟨⟨⟩, covered, ok⟩ := ok_bind ok
      exact ⟨fun _ => covered, ok⟩
    · next no => exact ⟨fun yes => absurd yes no, ok⟩
  obtain ⟨makerAll, ok⟩ : (h.reads.makerAll = true → h.covered x h.reads.maker = .ok ()) ∧ _ := by
    split at ok
    · obtain ⟨⟨⟩, covered, ok⟩ := ok_bind ok
      exact ⟨fun _ => covered, ok⟩
    · next no => exact ⟨fun yes => absurd yes no, ok⟩
  obtain ⟨b', pass, ok⟩ := ok_bind ok
  split at ok
  · obtain ⟨_, no, -⟩ := ok_bind ok
    cases no
  next offers =>
  cases ok
  rw [Bool.not_eq_true', Bool.not_eq_false, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at ids
  exact ⟨by omega, by omega, specs, distinct, fun e mem => admit_ok (forM_ok admitted e mem),
    fun e mem => by simpa using ids.1 _ (List.mem_map_of_mem mem), ids.2, takerAll, makerAll, by omega, a, read, pass⟩

/-! ### The covered portfolios -/

theorem mapM_ok {β γ : Type} {f : β → Except UInt64 γ} : ∀ {l : List β} {r : List γ}, l.mapM f = .ok r →
    (∀ y ∈ r, ∃ e ∈ l, f e = .ok y) ∧ r.length = l.length ∧ ∀ i (hi : i < l.length) (hr : i < r.length),
      f l[i] = .ok r[i]
  | [], r, ok => by
    cases ok
    exact ⟨fun _ m => absurd m List.not_mem_nil, rfl, fun i hi => absurd hi (Nat.not_lt_zero i)⟩
  | a :: l, r, ok => by
    rw [List.mapM_cons] at ok
    obtain ⟨y, first, ok⟩ := ok_bind ok
    obtain ⟨ys, rest, ok⟩ := ok_bind ok
    cases ok
    obtain ⟨from_, long, at_⟩ := mapM_ok rest
    refine ⟨fun z m => ?_, by rw [List.length_cons, long, List.length_cons], fun i hi hr => ?_⟩
    · rcases List.mem_cons.mp m with rfl | m
      · exact ⟨a, List.mem_cons_self, first⟩
      · obtain ⟨e, me, is⟩ := from_ z m
        exact ⟨e, List.mem_cons_of_mem _ me, is⟩
    · cases i with
      | zero => exact first
      | succ i => exact at_ i (Nat.lt_of_succ_lt_succ hi) (Nat.lt_of_succ_lt_succ hr)

theorem countP_isSome {β : Type} (l : List (Option β)) : l.countP Option.isSome = (l.filterMap id).length := by
  induction l with
  | nil => rfl
  | cons a l ih => cases a <;> simp [ih]

theorem length_le {β : Type} [DecidableEq β] : ∀ {l b : List β}, l.Nodup → l ⊆ b → l.length ≤ b.length
  | [], _, _, _ => Nat.zero_le _
  | x :: l, b, nodup, sub => by
    obtain ⟨no, nodup⟩ := List.nodup_cons.mp nodup
    have mem : x ∈ b := sub List.mem_cons_self
    have := length_le (b := b.erase x) nodup fun y my =>
      (List.mem_erase_of_ne fun (e : y = x) => no (by rw [← e]; exact my)).mpr (sub (List.mem_cons_of_mem _ my))
    rw [List.length_erase_of_mem mem] at this
    have := List.length_pos_of_mem mem
    rw [List.length_cons]
    omega

/-- **All held positions are in passed markets.** -/
theorem all_passed {x : Query.Inputs (Fin n)} {a : Fin n}
    (covered : h.covered x (holdings a) = .ok ()) (ids : (x.rest.map h.idOf).Nodup) :
    ∀ j < 8, (positionIn (x.acct a).data j).active ≠ 0 → ∃ e ∈ x.rest,
      (positionIn (x.acct a).data j).marketId = h.idOf e ∧ (positionIn (x.acct a).data j).market = e.key := by
  intro j lt used
  unfold OfferCall.covered at covered
  obtain ⟨found, each, covered⟩ := ok_bind covered
  change x.rest.mapM (fun e => h.find (holdings a) (x.acct a).data (h.idOf e) e.key) = .ok found at each
  change (if (found.countP Option.isSome !=
    (List.range 8).countP (inUse (holdings a) (x.acct a).data)) = true then _ else _) = _ at covered
  split at covered
  · cases covered
  next same =>
  obtain ⟨from_, long, at_⟩ := mapM_ok each
  have places : ∀ k ∈ found.filterMap id, ∃ e ∈ x.rest, k < 8 ∧
      (positionIn (x.acct a).data k).active ≠ 0 ∧ (positionIn (x.acct a).data k).marketId = h.idOf e ∧
      (positionIn (x.acct a).data k).market = e.key := fun k mem => by
    obtain ⟨y, my, rfl⟩ := List.mem_filterMap.mp mem
    obtain ⟨e, me, is⟩ := from_ _ my
    exact ⟨e, me, find_some is⟩
  have nodup : (found.filterMap id).Nodup := by
    rw [List.Nodup, List.pairwise_filterMap, List.pairwise_iff_getElem]
    intro i k hi hk less p first q second eq
    subst eq
    have hi' : i < x.rest.length := long ▸ hi
    have hk' : k < x.rest.length := long ▸ hk
    have one := at_ i hi' hi
    have two := at_ k hk' hk
    rw [show found[i] = some p from first] at one
    rw [show found[k] = some p from second] at two
    have distinct := (List.pairwise_iff_getElem.mp ids) i k (by simpa using hi') (by simpa using hk') less
    simp only [List.getElem_map] at distinct
    exact distinct ((find_some one).2.2.1.symm.trans (find_some two).2.2.1)
  have sub : found.filterMap id ⊆ (List.range 8).filter (inUse (holdings a) (x.acct a).data) := fun k mem => by
    obtain ⟨-, -, small, is, -⟩ := places k mem
    exact List.mem_filter.mpr ⟨List.mem_range.mpr small, inUse_iff.mpr is⟩
  have mem : j ∈ found.filterMap id := by
    refine Decidable.byContradiction fun no => ?_
    have more := length_le (List.nodup_cons.mpr ⟨no, nodup⟩) (b := (List.range 8).filter (inUse (holdings a)
      (x.acct a).data)) (List.cons_subset.mpr ⟨List.mem_filter.mpr ⟨List.mem_range.mpr lt, inUse_iff.mpr used⟩, sub⟩)
    rw [List.length_cons, ← countP_isSome, ← List.countP_eq_length_filter] at more
    have : found.countP Option.isSome = (List.range 8).countP (inUse (holdings a) (x.acct a).data) := by
      simpa using same
    omega
  obtain ⟨e, me, -, -, is, key⟩ := places j mem
  exact ⟨e, me, is, key⟩

end Percolator.Core.Proofs.TradeBefore
