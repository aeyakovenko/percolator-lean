import Percolator.Core.Proofs.OpOutcome
import Percolator.Audit.ExitStepShort
import Percolator.Core.Proofs.AdminAndOracle

/-!
# Percolator.Core.Proofs.OpOutcomeBridge

What every `CoreOpOutcome` instance needs, and the instance for Op 5 (`InitPortfolio`). The other instances are in
`OpOutcomeInstances.lean`.
-/

set_option autoImplicit false

namespace Percolator.Core.Proofs

open LeanSVM LeanSVM.Verify LeanSVM.Verify.HandlerContract LeanSVM.Verify.DslEvent
open LeanSVM.Verify.DslMultiWrite LeanSVM.Verify.DslPubkeyQuery LeanSVM.Verify.DslTrailAndMatcher
open Percolator Percolator.Core Percolator.Core.Impl Percolator.Core.Audit Percolator.Audit
open Percolator.Verify.PromiseCoreWindDownCranksFwd (dispatch_route_slots)
open LeanSVM.Verify.ConstructiveChainAuto

/-! ### 1. One Bridge For All Single-Target Handlers -/

/-- A span list covers every 8-byte store of the word list. -/
def WordsInSpans (spans : List (Nat × Nat)) (fs : Contract.Words) : Prop :=
  ∀ f ∈ fs, ∃ s ∈ spans, s.1 ≤ f.1.toNat ∧ f.1.toNat + 8 ≤ s.1 + s.2

/-- The footprint of a single-target handler. -/
def targetFootprint {ι : Type} (x : Query.Inputs ι) (target : ι) (spans : List (Nat × Nat)) :
    FieldFootprint :=
  ⟨[x.key target], fun _ => spans⟩

theorem storesWithin_words {k : Pubkey} {spans : List (Nat × Nat)} :
    ∀ fs : Contract.Words, WordsInSpans spans fs →
      StoresWithin ⟨[k], fun _ => spans⟩ (Contract.words k fs)
  | [], _ => trivial
  | (off, v) :: rest, h => by
    refine ⟨⟨List.mem_singleton.mpr rfl, fun j lo hi => ?_⟩,
      storesWithin_words rest fun f hf => h f (List.mem_cons_of_mem _ hf)⟩
    obtain ⟨s, hs, hlo, hhi⟩ := h (off, v) List.mem_cons_self
    have hlen : (u64ToLeBytes v).length = 8 := rfl
    dsimp only at hlo hhi
    exact ⟨List.mem_singleton.mpr rfl, s, hs, by omega, by omega⟩

theorem storesWithin_model {ι α β : Type} {len : UInt64} (h : VerifiedHandlerEv ι len α β)
    (spans : List (Nat × Nat)) (x : Query.Inputs ι) (slot : UInt64)
    (inside : ∀ a b, WordsInSpans spans (h.fields a slot b).words) :
    StoresWithin (targetFootprint x h.target spans) (h.model x slot) := by
  change StoresWithin _ (Query.Update.contract (x.key h.target) (h.toUpdateEv.evalWords x slot))
  unfold UpdateEv.evalWords
  cases hEval : h.toUpdateEv.eval x slot with
  | error _ => trivial
  | ok p =>
    obtain ⟨_, a, _, b, _, hfs, _⟩ := (h.toUpdateEv.eval_ok_iff x slot p.1 p.2).mp hEval
    refine storesWithin_words _ ?_
    rw [← hfs]
    exact inside a b

/-! ### 2. Rejection -/

theorem rejected_of_err {c : Chain} {pid : Pubkey} {ms : List TxAccMeta} {sg : List Pubkey}
    {ix : ByteArray}
    (h : ∃ e t, Core.dispatch ACC_MEM_LO (serializeTx c ms sg ix pid) = .err e t) :
    Rejected c pid ms sg ix := by
  obtain ⟨e, t, h⟩ := h
  simp [Rejected, coreOk, runCore, executeChainTxn, h, Contract.succeeded]

theorem dispatch_arm {c : Chain} {pid : Pubkey} {ms : List TxAccMeta} {sg : List Pubkey}
    {ix : ByteArray} {op : UInt8} (hB : AgaveTxBounds c ms sg ix) (hPos : 0 < ix.size)
    (hOp : byteArrayRead ix 0 = op) :
    Core.dispatch ACC_MEM_LO (serializeTx c ms sg ix pid) =
      Percolator.Verify.TypedChainComposition.route op ACC_MEM_LO
        (serializeTx c ms sg ix pid) := by
  have h := dispatch_route_slots (canonical hB pid) hPos
  rw [hOp] at h
  exact h

/-- A handler that starts with a strict parser rejects whenever that parser cannot succeed. -/
theorem rejected_of_parser {α : Type} {c : Chain} {pid : Pubkey} {ms : List TxAccMeta}
    {sg : List Pubkey} {ix : ByteArray} {op : UInt8} (hB : AgaveTxBounds c ms sg ix)
    (hPos : 0 < ix.size) (hOp : byteArrayRead ix 0 = op) {m : SolanaM α} {f : α → SolanaM Unit}
    (arm : Percolator.Verify.TypedChainComposition.route op ACC_MEM_LO
      (serializeTx c ms sg ix pid) = (m >>= f) (serializeTx c ms sg ix pid))
    (no : ∀ r t, m (serializeTx c ms sg ix pid) ≠ .ok r t) : Rejected c pid ms sg ix := by
  refine rejected_of_err ?_
  rw [dispatch_arm hB hPos hOp, arm]
  exact err_of_bind_parse no

/-! ### 3. Op 5 -/

/-- Every one of the first `n` accounts must have its own key. -/
abbrev distinct (n : Nat) : Fin n → DupRole := fun _ => .distinct

/-- On `.distinct` roles the first `n` canonical slots are non-duplicates. -/
theorem prefix_nonDup {n : Nat} {c : Chain} {ms : List TxAccMeta} {sg : List Pubkey}
    {ix : ByteArray} {pid : Pubkey} (S : PrefixWithDup n (distinct n) c ms sg ix pid)
    (i : Fin ms.length) (hi : i.val < n) : S.slots.nonDup i = true :=
  resolvedSlotIdx_nonDup (fun _ => trivial) S ⟨i.val, hi⟩

theorem aliased_of_dup {n : Nat} {ms : List TxAccMeta} (h : DupViolates (distinct n) ms) :
    n ≤ ms.length ∧ StrictInput.Aliased n ms :=
  dupViolates_iff_aliased_distinct.mp h

def initPortfolioSpans : List (Nat × Nat) := [(0, PflOff.size.toNat)]

theorem zeroWordList_bound (n : Nat) (off : UInt64) (hn : off.toNat + 8 * n < 2 ^ 64) :
    ∀ f ∈ zeroWordList n off, f.1.toNat + 8 ≤ off.toNat + 8 * n := by
  induction n generalizing off with
  | zero =>
    intro f hf
    cases hf
  | succ n ih =>
    intro f hf
    rcases List.mem_cons.mp hf with rfl | hf
    · dsimp only
      omega
    have h8 : (off + 8).toNat = off.toNat + 8 := by
      rw [UInt64.toNat_add]
      exact Nat.mod_eq_of_lt (show off.toNat + 8 < 2 ^ 64 by omega)
    have := ih (off + 8) (by omega) f hf
    omega

theorem initPortfolio_opOutcome :
    CoreOpOutcome IxOp.initPortfolio (distinct 3) initPortfolioHandler.model (fun _ => 0)
      (fun m => 3 ≤ m) 3
      (fun x => targetFootprint x initPortfolioHandler.target initPortfolioSpans) := by
  refine ⟨fun c pid ms sg ix S _ hIx hOp => ?_, fun c pid ms sg ix hB hPos hOp _ dup => ?_,
    fun c pid ms sg ix hB hPos hOp short => ?_, fun x slot => storesWithin_model _ _ x slot ?_⟩
  · exact initPortfolio_refines_slots S.slots S.lenLe (prefix_nonDup S) hIx hOp
  · obtain ⟨len, al⟩ := aliased_of_dup dup
    exact rejected_of_parser hB hPos hOp rfl (parseStrict3_alias hB len al _)
  · exact rejected_of_parser hB hPos hOp rfl (parseStrict3_short hB short _ rfl)
  intro a r f hf
  refine ⟨_, List.mem_singleton.mpr rfl, Nat.zero_le _, ?_⟩
  change f.1.toNat + 8 ≤ 0 + PflOff.size.toNat
  change f ∈ zeroWordList (PflOff.size.toNat / 8) 0 ++ _ at hf
  rcases List.mem_append.mp hf with hf | hf
  · have := zeroWordList_bound _ 0 (by decide) f hf
    exact Nat.le_trans this (by decide)
  simp only [putPubkey, LeanSVM.Writes.put, LeanSVM.Writes.nil, List.mem_cons,
    List.not_mem_nil, or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals
    dsimp only
    decide

end Percolator.Core.Proofs
