import Percolator.LimitBook.FillProof

/-!
# The loop of `FillOrders`, as a declared step loop (`percolator-lean#277`)

`fillLoop` is the compiled loop: step `j` gives offer `j` to the orders of the book. `refines` says that each step
does what `answer` says. The handler that reads the accounts and makes the checks is not here.
-/
set_option autoImplicit false

namespace Percolator.LimitBook
open LeanSVM LeanSVM.Verify LeanSVM.Verify.PassedWalk LeanSVM.Verify.StepHandler Percolator

/-- A scan that leaves memory as it was until one record answers. -/
theorem scan_once (Q : ByteArray → SvmState → Prop) (one : UInt64 → SolanaM Bool) (count err : UInt64)
    (f : Nat → Except UInt64 (Option ByteArray)) (s : SvmState)
    (each : ∀ i, i < count → match f i.toNat with
      | .ok none => one i s = .ok false s
      | .ok (some next) => ∃ post, one i s = .ok true post ∧ Q next post
      | .error e => one i s = .err e s) :
    StepLoop.Runs Q (StepLoop.scan one count 0 err) s
      ((StepLoop.find f err (List.range count.toNat)).map (((), ·))) := by
  have all : ∀ (left : Nat) (i : UInt64), count.toNat - i.toNat = left →
      StepLoop.Runs Q (StepLoop.scan one count i err) s
        ((StepLoop.find f err (List.range' i.toNat (count.toNat - i.toNat))).map (((), ·))) := by
    intro left
    induction left with
    | zero =>
      intro i none_
      have done : ¬ i < count := fun h => by have := UInt64.lt_iff_toNat_lt.mp h; omega
      rw [none_]
      exact ⟨s, by rw [StepLoop.scan, dite_eq_right done]; rfl⟩
    | succ left ih =>
      intro i more
      have below : i < count := UInt64.lt_iff_toNat_lt.mpr (by omega)
      have next := StepLoop.next_toNat below
      have tried := each i below
      rw [StepLoop.list_from _ _ (UInt64.lt_iff_toNat_lt.mp below), StepLoop.find, StepLoop.scan,
        dite_eq_left below]
      cases result : f i.toNat with
      | error e =>
        rw [result] at tried
        exact ⟨s, by simp only [Bind.bind, SolanaM.bind, tried]⟩
      | ok found =>
        rw [result] at tried
        cases found with
        | none =>
          have rest := ih (i + 1) (by omega)
          rw [next] at rest
          have same : (do if ← one i then return () else StepLoop.scan one count (i + 1) err : SolanaM Unit) s =
              StepLoop.scan one count (i + 1) err s := by
            simp only [Bind.bind, SolanaM.bind, tried, Bool.false_eq_true, ↓reduceIte]
          unfold StepLoop.Runs at rest ⊢
          rw [same]
          exact rest
        | some new =>
          obtain ⟨post, ran, holds⟩ := tried
          exact ⟨post, by simp only [Bind.bind, SolanaM.bind, ran, ↓reduceIte]; rfl, holds⟩
  have := all _ 0 rfl
  rwa [UInt64.toNat_zero, Nat.sub_zero, ← List.range_eq_range'] at this

theorem refines {n : Nat} {α : Type} (book : Fin n) (now count : α → UInt64) :
    (fillLoop book now count).Refines := by
  intro a x p j valid below table s ready
  obtain ⟨sized, few, offers⟩ := valid
  have size : table.size = 896 := by
    have whole : table.size < 2 ^ 64 := by have := ready.room; omega
    have low := congrArg UInt64.toNat sized
    rw [← show table.size = (x.acct book).data.size from ready.size, UInt64.toNat_ofNat', Nat.mod_eq_of_lt whole] at low
    exact low
  have jc : j.toNat < (count a).toNat := UInt64.lt_iff_toNat_lt.mp below
  have j8 : j.toNat < 8 := by omega
  let d := AccountView.dataPtr (p.slot book)
  have m : Held s d table := ⟨ready.holds, Nat.le_of_lt ready.room⟩
  have q : Held s p.ix.ptr x.ix := ⟨ready.ix, ready.ixRoom⟩
  have room : d.toNat + 896 < 2 ^ 64 := size ▸ ready.room
  let at_ : UInt64 := 32 + 48 * j
  let quoteAt : UInt64 := 16 + 16 * j
  have atNat : at_.toNat = 32 + 48 * j.toNat := by
    simp only [at_, UInt64.toNat_add, UInt64.toNat_mul, UInt64.reduceToNat, Nat.reducePow]
    omega
  have quoteNat : quoteAt.toNat = 16 + 16 * j.toNat := by
    simp only [quoteAt, UInt64.toNat_add, UInt64.toNat_mul, UInt64.reduceToNat, Nat.reducePow]
    omega
  have inside : at_.toNat + 48 ≤ x.ix.size := by omega
  have quoteIn : quoteAt.toNat + 16 ≤ 896 := by omega
  have within : ∀ k : UInt64, k.toNat + 8 ≤ 48 → (at_ + k).toNat + 8 ≤ x.ix.size := fun k h => by
    have := q.room
    rw [u64_add_toNat_noWrap (by omega)]
    omega
  have mode := q.load8 at_ 0 (by rw [UInt64.add_zero]; omega)
  have most := q.load64 at_ 16 (within 16 (by decide))
  have mark := q.load64 at_ 32 (within 32 (by decide))
  have item : p.ix.ptr + 32 + j * 48 = p.ix.ptr + at_ := by
    simp only [at_, UInt64.add_assoc, UInt64.mul_comm]
  have quote : d + 16 + j * 16 = d + quoteAt := by
    simp only [quoteAt, UInt64.add_assoc, UInt64.mul_comm]
  have offer : Offer.readBytesAt x.ix (32 + 48 * UInt64.ofNat j.toNat) = Offer.readBytesAt x.ix at_ := by
    rw [UInt64.ofNat_toNat]
  have quoteModel : (16 + 16 * UInt64.ofNat j.toNat : UInt64) = quoteAt := by rw [UInt64.ofNat_toNat]
  have accepted : isOffer (Offer.readBytesAt x.ix at_) =
      ((byteArrayRead x.ix (at_ + 0).toNat == 0 || byteArrayRead x.ix (at_ + 0).toNat == 1 ||
          byteArrayRead x.ix (at_ + 0).toNat == 4) &&
        decide (byteArrayReadU64 x.ix (at_ + 16).toNat > 0) &&
        decide (byteArrayReadU64 x.ix (at_ + 32).toNat > 0)) := by
    rw [UInt64.add_zero]
    rfl
  have body : answerOne d p.ix.ptr (now a) j noMatchingOrder s =
      (if isOffer (Offer.readBytesAt x.ix at_) = true then
        StepLoop.scan (tryRec d (p.ix.ptr + at_) (d + quoteAt) (now a)) 8 0 noMatchingOrder s
      else .err PErr.invalidParams s) := by
    unfold answerOne
    simp only [item, quote, accepted, Bind.bind, SolanaM.bind, mode, most, mark, SolanaM.require]
    generalize ((byteArrayRead x.ix (at_ + 0).toNat == 0 || byteArrayRead x.ix (at_ + 0).toNat == 1 ||
        byteArrayRead x.ix (at_ + 0).toNat == 4) && decide (byteArrayReadU64 x.ix (at_ + 16).toNat > 0) &&
      decide (byteArrayReadU64 x.ix (at_ + 32).toNat > 0)) = accept
    cases accept <;> rfl
  change StepLoop.Runs _ (answerOne d p.ix.ptr (now a) j noMatchingOrder) s ((answer (now a) x.ix j.toNat table).map _)
  unfold StepLoop.Runs answer
  dsimp only
  rw [offer, quoteModel, body]
  cases isOffer (Offer.readBytesAt x.ix at_)
  · exact ⟨s, rfl⟩
  have scanned := scan_once (fun new s' => Stepped d table new s s')
    (tryRec d (p.ix.ptr + at_) (d + quoteAt) (now a)) 8 noMatchingOrder
    (fun i => tryOrder (now a) (Offer.readBytesAt x.ix at_) quoteAt table (UInt64.ofNat i)) s (fun i below8 => by
      rw [UInt64.ofNat_toNat]
      exact tryRec_eval room m q size (now a) i at_ quoteAt below8 inside quoteIn)
  exact scanned

end Percolator.LimitBook
