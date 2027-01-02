import Percolator.Core.Proofs.UntouchedStep

/-!
# `LockStaysWithSize` (4c of the headline page) over the rows of the table

Each operation owes: the lock of a position that stays on its side shrinks only by the position's own loss, or with
its contracts.
-/
set_option autoImplicit false

namespace Percolator.Core.Proofs.Lock

open LeanSVM LeanSVM.Verify Percolator Percolator.Core
open Percolator.Core.Audit Percolator.Core.Audit.Positions Percolator.Core.Audit.Headline

/-- The conclusion for one portfolio. -/
def Holds (c c' : Chain) (p : Pubkey) : Prop :=
  ∀ l ∈ sided c p, ∀ l' ∈ sided c' p, l'.market = l.market → l'.side = l.side →
    min ((l.lockedMm.toNat - (-(booked c l)).toNat) * l'.qty.toNat * l.factor.toNat /
        (l.qty.toNat * l'.factor.toNat)) l'.cachedMm.toNat ≤
      l'.lockedMm.toNat

/-- One for each `IxOp`. -/
def LockOpStep (op : UInt8) : Prop := ∀ (dep : Deployment) (dex p : Pubkey) (c c' : Chain) metas sg data calls,
  dep.entrypoint = Percolator.Core.program → Sane c dep.progId dex → byteArrayRead data 0 = op →
  EntryStep dep c (.ours metas sg data calls) c' → PortfolioOf c dep.progId dex p → Holds c c' p

theorem of_handler {op : UInt8} {run : Ptr → SolanaM Unit}
    (routed : Attempt.Routes Percolator.Core.program op run)
    (each : ∀ (d : Attempt run op 0), d.ok → ∀ dex p, Sane d.c d.pid dex → PortfolioOf d.c d.pid dex p →
      Holds d.c d.committed p) :
    LockOpStep op := by
  intro dep dex p c c' metas sg data calls entry sane byte step is
  refine Pays.of_call routed (Q := fun b => Holds c b p) entry byte step (fun d ok pid same _ _ => ?_)
  have := each d ok dex p (by rw [pid, same]; exact sane) (by rw [pid, same]; exact is)
  rwa [same] at this

/-- **4c of the headline page.** -/
theorem lockStaysWithSize (each : ∀ op ∈ Percolator.Core.rows.map Prod.fst, LockOpStep op) : LockStaysWithSize := by
  intro dep dex p c c' metas sg ⟨entry, sane, data, calls, step⟩ is
  obtain ⟨bounds, ran⟩ := step.ran
  rw [entry] at ran
  have listed := (Percolator.Core.onlyListed _ _ _ _ _ _ bounds ran).2
  exact each _ listed dep dex p c c' metas sg data calls entry sane rfl step is

/-- A portfolio holds a market at most once. -/
theorem one_per_market {c : Chain} {pid dex p : Pubkey} (sane : Sane c pid dex) (is : PortfolioOf c pid dex p)
    {l l' : Rec.Leg} (first : l ∈ positions c p) (second : l' ∈ positions c p) (market : l'.market = l.market) :
    l' = l := by
  obtain ⟨-, -, once, each⟩ := sane.2.1 p is
  have number : l'.marketId = l.marketId := by
    rw [(each l first).2.1, (each l' second).2.1, market]
  exact numbered_once once second first number
where
  numbered_once : ∀ {ls : List Rec.Leg}, (ls.map (·.marketId)).Nodup → ∀ {a b : Rec.Leg}, a ∈ ls → b ∈ ls →
      a.marketId = b.marketId → a = b
    | x :: xs, once, a, b, ha, hb, eq => by
      rw [List.map_cons, List.nodup_cons] at once
      rcases List.mem_cons.mp ha with first | ha <;> rcases List.mem_cons.mp hb with second | hb
      · rw [first, second]
      · exact absurd (List.mem_map.mpr ⟨b, hb, by rw [← eq, first]⟩) once.1
      · exact absurd (List.mem_map.mpr ⟨a, ha, by rw [eq, second]⟩) once.1
      · exact numbered_once once.2 ha hb eq

/-- No position is new or changed: every position on a side was there before. -/
theorem of_subset {c c' : Chain} {pid dex p : Pubkey} (sane : Sane c pid dex) (is : PortfolioOf c pid dex p)
    (held : ∀ l' ∈ sided c' p, l' ∈ sided c p) : Holds c c' p := by
  intro l first l' second market _
  have same : l' = l := one_per_market sane is (List.mem_filter.mp first).1
    (List.mem_filter.mp (held l' second)).1 market
  subst same
  refine Nat.le_trans (Nat.min_le_left _ _) ?_
  refine Nat.div_le_of_le_mul ?_
  rw [Nat.mul_assoc, Nat.mul_comm (l'.qty.toNat * l'.factor.toNat)]
  exact Nat.mul_le_mul_right _ (Nat.sub_le _ _)

theorem of_positions {c c' : Chain} {pid dex p : Pubkey} (sane : Sane c pid dex) (is : PortfolioOf c pid dex p)
    (same : positions c' p = positions c p) : Holds c c' p :=
  of_subset sane is fun l' mem => by
    unfold sided at mem ⊢
    rwa [same] at mem

theorem of_same {op : UInt8} (same : Untouch.SameOpStep op) : LockOpStep op :=
  fun dep dex p c c' metas sg data calls entry sane byte step is =>
    of_positions sane is (same dep dex p c c' metas sg data calls entry sane byte step is).1

end Percolator.Core.Proofs.Lock
