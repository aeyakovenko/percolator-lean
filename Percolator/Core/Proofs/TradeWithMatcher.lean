import Percolator.Core.Proofs.TradeWithMatcherAsk
import Percolator.Core.Proofs.TradeWithMatcherStep

/-!
# Op 23, as compiled, is what `call` says

`ran`: a run that succeeded did what `OfferCall.Ran` says of `call`. `works`: if the checks and the calculation
succeed, so does the instruction.
-/
set_option autoImplicit false

namespace Percolator.Core.Impl.TradeWithMatcher
open LeanSVM LeanSVM.Verify LeanSVM.Verify.HandlerContract LeanSVM.Verify.OfferCall LeanSVM.Verify.VerifiedHandler
open LeanSVM.Verify.DslArith LeanSVM.Verify.Query LeanSVM.Verify.OfferCall.Rep Percolator

/-! ### The loops -/

theorem askOne_is : askOne = askBody call askWork := by
  funext acc firstT firstM run i
  exact LeanSVM.Verify.DslEvent.verifiedBody_eq ..

theorem stepOne_is : stepOne = stepBody call stepWork := by
  funext acc firstT firstM run i
  exact LeanSVM.Verify.DslEvent.verifiedBody_eq ..

theorem topOne_is : topOne = topBody topUp call := by
  funext acc firstT firstM run i
  exact LeanSVM.Verify.DslEvent.verifiedBody_eq ..

theorem askIs : Loop (askBody call askWork) askLoop := fun acc firstT firstM run i => by
  rw [← askOne_is, askLoop]
  split
  · rfl
  · rfl

theorem stepIs : Loop (stepBody call stepWork) stepLoop := fun acc firstT firstM run i => by
  rw [← stepOne_is, stepLoop]
  split
  · rfl
  · rfl

theorem topIs : ∀ u, call.atEnd.topUp = some u → Loop (topBody u call) topLoop := fun u is => by
  have same : topUp = u := Option.some.inj is
  subst same
  intro acc firstT firstM run i
  rw [← topOne_is, topLoop]
  split
  · rfl
  · rfl

/-! ### Sizes and places -/

theorem tableFits (a : Fin 7) (at_ : a = 1 ∨ a = 3) : TableFits call (holdings a) := by
  rcases at_ with rfl | rfl
  · refine ⟨?_, by decide, _, List.mem_cons_of_mem _ List.mem_cons_self, rfl, rfl, by decide⟩
    constructor
    all_goals decide
  · refine ⟨?_, by decide, _, List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self), rfl, rfl, by decide⟩
    constructor
    all_goals decide

/-- Where `ws` writes does not depend on the values. -/
theorem inside_of {ws : LeanSVM.Writes} {size : Nat} (offs : List UInt64) (are : ws.words.map Prod.fst = offs)
    (fit : (offs.all fun o => decide (o.toNat + 8 ≤ size)) = true) : Inside ws size :=
  fun _ at_ => of_decide_eq_true (List.all_eq_true.mp fit _ (are ▸ List.mem_map_of_mem at_))

theorem spares_of {ws : LeanSVM.Writes} {at_ : Nat} (offs : List UInt64) (are : ws.words.map Prod.fst = offs)
    (clear : (offs.all fun o => decide (o.toNat + 8 ≤ at_ ∨ at_ + 8 ≤ o.toNat)) = true) : Spares ws at_ :=
  fun _ mem => of_decide_eq_true (List.all_eq_true.mp clear _ (are ▸ List.mem_map_of_mem mem))

theorem at_ {x : Query.Inputs (Fin 7)} {i : Fin 7} {size : UInt64} {k : Nat} (off : UInt64)
    (long : size ≤ UInt64.ofNat (x.acct i).data.size) (fit : off.toNat + k ≤ size.toNat) : Query.Fits x i off k :=
  Nat.le_trans fit (UInt64.le_iff_toNat_le.mp long)

theorem fits : Rep.Fits call 944 where
  read := by decide
  state := by decide
  answer := by decide
  backRefs := by decide
  most := by decide
  legs := by decide
  signer := rfl
  magic := rfl
  tag := fun _ _ no => by
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj no)
    decide
  refsIn := by decide
  stack := by decide
  spare := by decide
  taker := tableFits 1 (.inl rfl)
  maker := tableFits 3 (.inr rfl)
  tables := by decide
  notPassed := by decide
  market := ⟨rfl, rfl, by decide, by decide⟩
  listed := by decide
  answerBounded := fun _ y long => by
    refine guardedRead_bounded _ _ _ _ (by decide) (fun x _ sat _ => ?_) y long
    have answer := (sat (5, _) List.mem_cons_self).minSize (by decide)
    exact ⟨Query.requireLamports_bounded .., fun _ _ => ⟨at_ 0 answer (by decide), fun _ _ => ⟨trivial, fun _ _ =>
      ⟨at_ _ answer (by decide), fun _ _ => trivial⟩⟩⟩⟩
  offer := fun _ => inside_of [0, 8, 16, 24, 32, 40] rfl rfl
  head := fun _ _ _ => inside_of [0, 8] rfl rfl
  marketWords := fun v =>
    ⟨inside_of [320, 336, 328, 344, 472, 480, 360, 368, 376, 384, 352, 400, 296, 440, 448, 488] rfl rfl,
      spares_of [320, 336, 328, 344, 472, 480, 360, 368, 376, 384, 352, 400, 296, 440, 448, 488] rfl rfl⟩
  takerWords := fun v => inside_of [0, 48, 96, 56, 64, 72, 80, 88] rfl rfl
  makerWords := fun v => inside_of [0, 48, 96, 56, 64, 72, 80, 88] rfl rfl
  topWords := fun u is v => by
    have same : topUp = u := Option.some.inj is
    subst same
    exact ⟨inside_of [88] rfl rfl, inside_of [88] rfl rfl⟩
  takerSums := by decide
  makerSums := by decide
  takerHead := fun _ => inside_of [104, 112, 120, 128] rfl rfl
  makerHead := fun _ => inside_of [104, 112, 120, 128] rfl rfl

/-! ### What is read -/

theorem readBounded (x : Query.Inputs (Fin 7)) (long : (1 : UInt64).toNat ≤ x.ix.size) :
    (guardedRead call.reads.specs Err.invalidAccountData call.reads.distinct call.reads.read).bounded x := by
  refine guardedRead_bounded _ _ _ _ (by decide) (fun x _ sat _ => ?_) x long
  have taker := (sat (1, _) (List.mem_cons_of_mem _ List.mem_cons_self)).minSize (by decide)
  have maker := (sat (3, _) (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))).minSize (by decide)
  have answer := (sat (5, _) (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
    List.mem_cons_self)))).minSize (by decide)
  refine ⟨trivial, fun _ _ => ⟨trivial, fun _ _ => ?_⟩⟩                      -- the taker signs
  refine ⟨⟨at_ _ taker (by decide), trivial⟩, fun _ _ => ⟨trivial, fun _ _ => ?_⟩⟩
  refine ⟨⟨at_ _ maker (by decide), trivial⟩, fun _ _ => ⟨trivial, fun _ _ => ?_⟩⟩
  refine ⟨⟨at_ _ taker (by decide), trivial⟩, fun _ _ => ⟨trivial, fun _ _ => ?_⟩⟩
  refine ⟨⟨at_ _ maker (by decide), trivial⟩, fun _ _ => ⟨trivial, fun _ _ => ?_⟩⟩
  refine ⟨at_ _ maker (by decide), fun _ _ => ⟨at_ _ maker (by decide), fun _ _ => ?_⟩⟩
  refine ⟨at_ _ maker (by decide), fun _ _ => ⟨at_ _ maker (by decide), fun _ _ => ?_⟩⟩
  refine ⟨trivial, fun _ _ => ?_⟩
  refine ⟨⟨at_ _ maker (by decide), trivial⟩, fun _ _ => ⟨trivial, fun _ _ => ?_⟩⟩
  refine ⟨⟨trivial, trivial⟩, fun _ _ => ⟨trivial, fun _ _ => ?_⟩⟩          -- the matcher's account
  refine ⟨requireLamports_bounded _ _ _, fun _ _ => ?_⟩
  refine ⟨⟨trivial, fun _ _ => ⟨trivial, fun _ _ => trivial⟩⟩, fun _ _ => ?_⟩
  refine ⟨⟨trivial, fun _ _ => ⟨trivial, fun _ _ => ⟨trivial, fun _ _ => ⟨trivial, fun _ _ => trivial⟩⟩⟩⟩,
    fun _ _ => ?_⟩
  exact ⟨at_ _ taker (by decide), fun _ _ => ⟨at_ _ maker (by decide), fun _ _ => ⟨at_ _ answer (by decide),
    fun _ _ => trivial⟩⟩⟩

theorem quoterOwns (x : Query.Inputs (Fin 7)) (a : Read)
    (read : (guardedRead call.reads.specs Err.invalidAccountData call.reads.distinct call.reads.read).eval x = .ok a) :
    (x.acct call.asks.answers).owner = x.key call.asks.program := by
  obtain ⟨-, -, ok⟩ := (guardedRead_eval_ok_iff ..).mp read
  -- before it: five checks of a value, four words, one test, one more check of a value
  iterate 17 obtain ⟨_, -, ok⟩ := query_bind.mp ok
  obtain ⟨owns, is, ok⟩ := query_bind.mp ok
  obtain ⟨_, passed, -⟩ := query_bind.mp ok
  cases is
  exact Classical.byContradiction fun no => by
    change (if decide ((x.acct 5).owner = x.key 4) then Except.ok () else _) = _ at passed
    rw [decide_eq_false (p := (x.acct 5).owner = x.key 4) no] at passed
    cases passed

/-! ### All together -/

theorem entry_is : entry = main call askLoop stepLoop topLoop
    (fun slot data len => callQuoter (slot 4) (slot 5) (slot 3) (slot 6) data len) 944 LeanSVM.getClockSlot := by
  funext input
  exact LeanSVM.Verify.DslEvent.verifiedBody_eq ..

theorem compiled : Join.Compiled call askLoop stepLoop topLoop
    (fun slot data len => callQuoter (slot 4) (slot 5) (slot 3) (slot 6) data len) 944 256 askWork stepWork where
  fits := fits
  readBounded := readBounded
  answers := ⟨_, List.mem_cons_self, by decide⟩
  quoterOwns := quoterOwns
  askIs := askIs
  askWorks := askWork_is
  stepIs := stepIs
  topIs := topIs
  works := stepWork_works
  callIs := fun _ _ _ => rfl
  reserveAligned := by decide
  reserveHolds := by decide
  reserveSmall := by decide

theorem ran : call.Ran entry :=
  entry_is ▸ Join.ran call compiled

theorem works : call.Works entry :=
  entry_is ▸ Join.works call compiled

end Percolator.Core.Impl.TradeWithMatcher

#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Core.Impl.TradeWithMatcher."
