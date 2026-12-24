import Percolator.Core.Proofs.StoryPaid

/-!
# One history of Core: the two refreshes, computed

The kernel runs a refresh in small pieces. Each piece starts from numbers, not from the piece before it.
-/
set_option autoImplicit false

namespace Percolator.Core.Proofs.Story

open LeanSVM LeanSVM.Verify LeanSVM.Verify.DslLifecycle LeanSVM.Verify.PassedWalk LeanSVM.Verify.VerifiedHandler
open LeanSVM.Verify.HandlerContract
open LeanSVM.Verify.Query (TrailEntry Inputs trailingInputs)
open Percolator Percolator.Core Percolator.Core.Audit

deriving instance DecidableEq for PassedWalk.State

/-- The pieces of a walk over one account, put together. -/
theorem walk_one {n : Nat} {len : UInt64} {la lr : Nat} {α γ δ ρ : Type} (w : Walk n len la lr α γ δ ρ)
    {x : Inputs (Fin n)} {slot : UInt64} {e : TrailEntry} {a : α} {s s' g : State} {j : Nat} {av rv : Contract.Words}
    {sums : List UInt64} (rest : x.rest = [e]) (long : ¬ x.ix.size < len.toNat)
    (read : (guardedRead w.specs Err.invalidAccountData w.distinct w.read).eval x = .ok a) (few : ¬ w.max.toNat < 1)
    (count : 1 = (List.range w.table.count.toNat).countP (w.inUse (x.acct w.table.acc).data))
    (admitted : w.admit x e = .ok ()) (rising : w.rising [e] = true)
    (looked : w.lookOne (x.acct w.table.acc).data (w.start a slot) e = .ok s) (decided_ : (w.decide a s).eval = .ok s')
    (placed : w.place (x.acct w.table.acc).data e = .ok j)
    (written : w.writeOne s' e.acct.data (w.record (x.acct w.table.acc).data j) = .ok (g, av, rv))
    (summed : (w.sums.mapM fun off => do
      let v := ((List.range w.table.count.toNat).map fun i => (byteArrayReadU64
        (applyWordsBytes (x.acct w.table.acc).data (Walk.shift (w.recAt j) rv)) (w.recAt i + off.toNat)).toNat).sum
      if v < 2 ^ 64 then Except.ok (UInt64.ofNat v) else Except.error Err.arithmeticOverflow) = Except.ok sums) :
    w.eval x slot = .ok [(e.key, av),
      (x.key w.table.acc, Walk.shift (w.recAt j) rv ++ (w.finish a g sums).words)] := by
  have all : [e].forM (w.admit x) = .ok () := by
    change (w.admit x e >>= fun _ => [].forM (w.admit x)) = _
    rw [admitted]
    rfl
  unfold Walk.eval
  rw [ite_eq_right long, read]
  simp only [rest, List.length_singleton]
  simp only [bind, Except.bind, ite_eq_right few, ← count, ne_eq, not_true_eq_false, ite_false, all,
    rising, Bool.not_true, Bool.false_eq_true, List.foldlM_cons, List.foldlM_nil, looked,
    decided_, Walk.writeStep, placed, written, pure, Except.pure, List.nil_append] at summed ⊢
  rw [summed]
  rfl

/-- It succeeds with this value. -/
def gives {α : Type} [DecidableEq α] (e : Except UInt64 α) (v : α) : Bool :=
  match e with
  | .ok a => decide (a = v)
  | .error _ => false

theorem of_gives {α : Type} [DecidableEq α] {e : Except UInt64 α} {v : α} (h : gives e v = true) : e = .ok v := by
  cases e with
  | error _ => cases h
  | ok a => exact congrArg Except.ok (of_decide_eq_true h)

/-! ### Both refreshes -/

section Refresh

/-- What the program reads when `who` is settled. -/
def seenBy (k : Settling) (w : World) (who : Who) : Inputs (Fin 2) :=
  trailingInputs (chain w) (refreshMetas who) [] (settleData k) program
    (prefixIndex 2 (show 2 ≤ (refreshMetas who).length from (show 2 ≤ 3 by decide))) 2

/-- The one market that is passed. -/
def passedMarket (w : World) : TrailEntry := ⟨market, (chain w).acctOrEmpty market, true, false, false⟩

theorem seen_one (k : Settling) (w : World) (who : Who) : (seenBy k w who).rest = [passedMarket w] := by
  cases who
  all_goals rfl

variable (k : Settling) (w : World) (who : Who)

/-- The data of the portfolio. -/
def dataOf : ByteArray := ((seenBy k w who).acct k.walk.table.acc).data

/-- The three sums of the portfolio, after the words are written. -/
def sumsAfter (ws : Contract.Words) : Except UInt64 (List UInt64) :=
  let r := k.walk
  let d := ExampleHistory.applyFast (dataOf k w who) (Walk.shift (r.recAt 0) ws)
  r.sums.mapM fun off => do
    let v := ((List.range r.table.count.toNat).map fun i => (byteArrayReadU64 d (r.recAt i + off.toNat)).toNat).sum
    if v < 2 ^ 64 then Except.ok (UInt64.ofNat v) else Except.error Err.arithmeticOverflow

/-- It from its pieces. `cash` is the free money before, the position is the first one. -/
theorem settle_pieces {cash : UInt64} {s s' g : State} {av rv : Contract.Words} {sums : List UInt64}
    (read : gives ((guardedRead k.walk.specs Err.invalidAccountData
      k.walk.distinct k.walk.read).eval (seenBy k w who)) cash = true)
    (count : 1 = (List.range k.walk.table.count.toNat).countP
      (k.walk.inUse (dataOf k w who)))
    (admitted : gives (k.walk.admit (seenBy k w who) (passedMarket w)) () = true)
    (rising : k.walk.rising [passedMarket w] = true)
    (looked : gives (k.walk.lookOne (dataOf k w who) (k.walk.start cash w.slot)
      (passedMarket w)) s = true)
    (decided_ : gives (k.walk.decide cash s).eval s' = true)
    (placed : gives (k.walk.place (dataOf k w who) (passedMarket w)) 0 = true)
    (written : gives (k.walk.writeOne s' (passedMarket w).acct.data
      (k.walk.record (dataOf k w who) 0)) (g, av, rv) = true)
    (summed : gives (sumsAfter k w who rv) sums = true) :
    k.walk.eval (seenBy k w who) w.slot = .ok [(market, av),
      ((seenBy k w who).key k.walk.table.acc, Walk.shift (k.walk.recAt 0) rv ++
        (k.walk.finish cash g sums).words)] := by
  refine walk_one _ (seen_one k w who) (show ¬ 1 < 1 by decide) (of_gives read) (by
    cases k
    all_goals decide) count
    (of_gives admitted) rising (of_gives looked) (of_gives decided_) (of_gives placed) (of_gives written) ?_
  have := of_gives summed
  unfold sumsAfter at this
  simp only [← ExampleHistory.apply_fast] at this
  exact this

/-- What is written, from the words. -/
theorem settleOut_of {out : List (Pubkey × Contract.Words)}
    (h : k.walk.eval (seenBy k w who) w.slot = .ok out) : settleOut k w who =
      some (out.map fun (p : Pubkey × Contract.Words) =>
        (p.1, ExampleHistory.applyFast ((chain w).acctOrEmpty p.1).data p.2)) := by
  unfold settleOut
  simp only [ExampleHistory.apply_fast]
  change (match k.walk.eval (seenBy k w who) w.slot with
    | .error _ => none
    | .ok out => some (out.map fun (p : Pubkey × Contract.Words) =>
        (p.1, ExampleHistory.applyFast ((chain w).acctOrEmpty p.1).data p.2))) = _
  rw [h]

end Refresh

end Percolator.Core.Proofs.Story

#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Core.Proofs.Story."
