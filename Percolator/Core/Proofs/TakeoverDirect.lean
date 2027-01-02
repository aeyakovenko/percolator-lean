import Percolator.Core.Proofs.TakeoverAsk
import Percolator.Core.Proofs.TakeoverAccepted
import Percolator.Core.Proofs.TradeWithMatcher
import LeanSVM.Verify.OfferCallDirect

/-!
# Op 15, as compiled, is what `call` says

`ran`: a run that succeeded did what `OfferCall.RanDirect` says of `call`. `works`: if the checks and the calculation
succeed, so does the instruction. `ran_takeover`: a run of the compiled program that succeeded is a takeover.
-/
set_option autoImplicit false

namespace Percolator.Core.Impl.TakeoverProgram
open LeanSVM LeanSVM.Verify LeanSVM.Verify.HandlerContract LeanSVM.Verify.OfferCall LeanSVM.Verify.VerifiedHandler
open LeanSVM.Verify.DslArith LeanSVM.Verify.Query LeanSVM.Verify.OfferCall.Rep Percolator
open Percolator.Core.Impl.TradeRecords
open Percolator.Core.Impl.TradeWithMatcher (inside_of spares_of at_)

/-! ### The loops -/

theorem askOne_is : askOne = askBody call askWork := by
  funext acc firstT firstM run i
  exact LeanSVM.Verify.DslEvent.verifiedBody_eq ..

theorem stepOne_is : stepOne = stepBody call (inPlace call) := by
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

theorem stepIs : Loop (stepBody call (inPlace call)) stepLoop := fun acc firstT firstM run i => by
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

theorem tableFits (a : Fin 4) (is : a = 1 ∨ a = 2) : TableFits call (holdings a) := by
  rcases is with rfl | rfl
  · refine ⟨?_, by decide, _, List.mem_cons_of_mem _ List.mem_cons_self, rfl, rfl, by decide⟩
    constructor
    all_goals decide
  · refine ⟨?_, by decide, _, List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self), rfl, rfl, by decide⟩
    constructor
    all_goals decide

theorem fits : Rep.Fits call 960 where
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
  taker := tableFits 2 (.inr rfl)
  maker := tableFits 1 (.inl rfl)
  tables := by decide
  notPassed := by decide
  market := ⟨rfl, rfl, by decide, by decide⟩
  listed := by decide
  answerBounded := fun _ y long => by
    refine guardedRead_bounded _ _ _ _ (by decide) (fun _ _ _ _ => ?_) y long
    exact trivial
  offer := fun _ _ no => nomatch no
  head := fun _ _ _ _ no => nomatch no
  marketWords := fun v =>
    ⟨inside_of [320, 336, 328, 344, 472, 480, 360, 368, 376, 384, 352, 400, 296, 440, 448, 488] rfl rfl,
      spares_of [320, 336, 328, 344, 472, 480, 360, 368, 376, 384, 352, 400, 296, 440, 448, 488] rfl rfl⟩
  takerWords := fun v => inside_of [0, 48, 96, 56, 64, 72, 80, 88] rfl rfl
  makerWords := fun v => inside_of [0, 48, 96, 56, 64, 72, 80, 88] rfl rfl
  topWords := fun u is v => by
    have same : topUp = u := Option.some.inj is
    subst same
    exact ⟨inside_of [] rfl rfl, inside_of [] rfl rfl⟩
  takerSums := by decide
  makerSums := by decide
  takerHead := fun _ => inside_of [104, 112, 120, 128] rfl rfl
  makerHead := fun _ => inside_of [104, 112, 120, 128] rfl rfl

/-! ### What is read -/

theorem readBounded (x : Query.Inputs (Fin 4)) (long : (1 : UInt64).toNat ≤ x.ix.size) :
    (guardedRead call.reads.specs Err.invalidAccountData call.reads.distinct call.reads.read).bounded x := by
  refine guardedRead_bounded _ _ _ _ (by decide) (fun x _ sat _ => ?_) x long
  have loser := (sat (1, _) (List.mem_cons_of_mem _ List.mem_cons_self)).minSize (by decide)
  have taker := (sat (2, _) (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))).minSize (by decide)
  have at_ {i : Fin 4} {size : UInt64} {k : Nat} (off : UInt64) (long : size ≤ UInt64.ofNat (x.acct i).data.size)
      (fit : off.toNat + k ≤ size.toNat) : Query.Fits x i off k := Nat.le_trans fit (UInt64.le_iff_toNat_le.mp long)
  exact ⟨trivial, fun _ _ => ⟨trivial, fun _ _ => ⟨⟨at_ 8 loser (by decide), trivial⟩, fun _ _ => ⟨trivial,
    fun _ _ => ⟨⟨at_ 8 taker (by decide), trivial⟩, fun _ _ => ⟨trivial, fun _ _ => ⟨⟨at_ 40 taker (by decide),
    trivial⟩, fun _ _ => ⟨trivial, fun _ _ => ⟨at_ 104 taker (by decide), fun _ _ => ⟨at_ 112 taker (by decide),
    fun _ _ => ⟨at_ 120 taker (by decide), fun _ _ => ⟨at_ 128 taker (by decide), fun _ _ => ⟨at_ 104 loser
    (by decide), fun _ _ => ⟨at_ 112 loser (by decide), fun _ _ => ⟨at_ 120 loser (by decide), fun _ _ =>
    ⟨at_ 128 loser (by decide), fun _ _ => ⟨trivial, fun _ _ => trivial⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

/-! ### All together -/

theorem entry_is : entry = mainDirect call askLoop stepLoop topLoop 960 LeanSVM.getClockSlot := by
  funext input
  exact LeanSVM.Verify.DslEvent.verifiedBody_eq ..

theorem direct : Join.Direct call askLoop stepLoop topLoop 960 askWork (inPlace call) where
  fits := fits
  readBounded := readBounded
  askIs := askIs
  askWorks := askWork_is
  stepIs := stepIs
  topIs := topIs
  works := Rep.Works.mono call (Nat.zero_le _) (Rep.inPlace_works call)
  noAnswers := by decide

theorem ran : call.RanDirect entry () :=
  entry_is ▸ Join.ranDirect call direct () (fun _ => rfl)

theorem works : call.WorksDirect entry () :=
  entry_is ▸ Join.worksDirect call direct () (fun _ => rfl)

/-- **A run of the compiled program that succeeded is a takeover**, if the chain before it was sound. -/
theorem ran_takeover {c c' : Chain} {ms : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray} {pid : Pubkey}
    {calls : List CpiCall} (cpi : VerifyCpiHandler) (bounds : AgaveTxBounds c ms sg ix)
    (run : RanWith cpi entry c ms sg ix pid c' calls) (sane : ∀ d ∈ ms.head?, Audit.Positions.Sane c pid d.key) :
    calls = [] ∧ ∃ h : Audit.TakeoverText.Hit, h.before = c ∧ h.after = c' ∧ h.pid = pid ∧
      Proofs.TakeoverDone.Done h ∧ Proofs.TakeoverDone.Signed h (.ours ms sg ix []) :=
  Proofs.TakeoverRan.ran_accepted ran cpi bounds run sane

end Percolator.Core.Impl.TakeoverProgram

#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Core.Impl.TakeoverProgram."
