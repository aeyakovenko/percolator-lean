import Percolator.Matchers.Audit.PropAmmInit

/-!
# Percolator.Matchers.Proofs.PropAmmInit

`Created` from `Handler.ran`.
-/

set_option autoImplicit false

namespace Percolator.Matchers.Proofs.PropAmmInit

open LeanSVM LeanSVM.Verify LeanSVM.Verify.Query Percolator Percolator.Matcher Percolator.Matcher.Dsl
open LeanSVM.Verify.CheckedDispatch LeanSVM.Input HandlerContract ConstructiveChainAuto
open LeanSVM.Verify.VerifiedHandler
open Percolator.Matchers.Audit.PropAmmInit

def rows : OpcodeRows := [(0, handleInitPropAmm), (1, handleUpdatePropAmm), (2, handlePropAmmQuote)]

theorem dispatch_eq : dispatch = dispatchRows rows PErr.invalidInstruction :=
  funext fun _ => DslEvent.verifiedBody_eq _ _

def ctxSpec : AccountSpec (Fin 2) :=
  { writable := true, signer := true, owner := .program, minSize := PropOff.size,
    exactSize := some PropOff.size }

theorem safe (now : UInt64) : (initHandler now).toUpdateN.Safe := by
  refine (initHandler now).toVerifiedHandlerN.safe
    (tSpecs := fun _ => ctxSpec)
    (fun i j ne => absurd (Subsingleton.elim (α := Fin 1) i j) ne) (fun _ => List.Mem.head _)
    (fun _ => rfl) (fun _ => rfl) (fun _ _ _ _ _ _ _ _ _ _ => ?_)
  simp only [initHandler, initFields, Writes.put, Writes.nil, HandlerContract.Contract.Fits,
    List.mem_cons, List.not_mem_nil, or_false]
  intro f hf
  repeat' (rcases hf with rfl | hf)
  all_goals (try subst hf)
  all_goals
    dsimp only [ctxSpec]
    decide

theorem bounded (now : UInt64) : (initHandler now).toUpdateN.Bounded := by
  refine (initHandler now).toVerifiedHandlerN.bounded (fun p hp => ?_) (fun x _ sat _ => ?_)
  · simp only [initHandler, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl
    all_goals exact ⟨trivial, by decide⟩
  have ctx := sat _ (List.Mem.head _)
  change initRead.bounded x
  unfold initRead marketQ
  svm_query_bounds [LeanSVM.Verify.DslIxSysvar.queryU16]
  all_goals first
    | exact ctx.fits (by decide) (by decide)
    | decide

theorem created : Created := by
  intro c c' ms sg ix pid calls bounds success op
  rw [dispatch_eq] at success
  obtain ⟨_, h, member, ran⟩ := RanCalling.row bounds success
  rw [op] at member
  have : h = handleInitPropAmm := by simpa [rows] using member
  subst this
  have compiled : handleInitPropAmm = Handler.entry initHandler getClockSlot PErr.aliasedAccounts :=
    funext fun _ => DslEvent.verifiedBody_eq _ _
  rw [compiled] at ran
  obtain ⟨count, v, done, b, before, after, saw, sat, inner, computed, _, slots, _, _, _, noCalls, _, _,
    _, _, _, wrote, stepped, accts, slot, called⟩ :=
    Handler.ran initHandler (safe _) (bounded _) bounds ran
  cases stepped
  have wrote' : Wrote c c' pid [(((trailingInputs c ms sg ix pid (prefixIndex 2 count) 2).key 0),
      (initFields v).words)] :=
    { wrote with
      written := fun p h a found => (accts _).trans (wrote.written p h a found)
      kept := fun k a found h => (accts _).trans (wrote.kept k a found h)
      others := fun k h => by
        have := wrote.others k h
        unfold Chain.acctOrEmpty at this ⊢
        rw [accts]
        exact this
      slot := slot }
  unfold initHandler at inner sat
  unfold initRead marketQ at inner
  svm_query_ok [LeanSVM.Verify.DslIxSysvar.queryU16] at inner
  obtain ⟨own, lam, hl, lamne, magic, p, hp, n, hn, long, nr, params, k, hk, m0, ⟨e0, r0⟩, m1, ⟨e1, r1⟩, m2, ⟨e2, r2⟩, m3, ⟨e3, r3⟩, m4, ⟨e4, r4⟩, m5, ⟨e5, r5⟩, m6, ⟨e6, r6⟩, m7, ⟨e7, r7⟩, hv⟩ := inner
  cases hl
  cases hp
  cases hn
  subst hv
  cases hk
  have c0 := sat _ (List.Mem.head _)
  have c1 := sat _ (List.Mem.tail _ (List.Mem.head _))
  have a0 := saw.acct 0
  have data := saw.data
  subst r0 r1 r2 r3 r4 r5 r6 r7
  simp only [data] at params long nr e0 e1 e2 e3 e4 e5 e6 e7 wrote'
  have keys : List.take 2 (List.map TxAccMeta.key ms) =
      [(trailingInputs c ms sg ix pid (prefixIndex 2 count) 2).key 0,
       (trailingInputs c ms sg ix pid (prefixIndex 2 count) 2).key 1] := by
    rw [← List.map_take, saw.keys]
    rfl
  have signs : ∀ i, (trailingInputs c ms sg ix pid (prefixIndex 2 count) 2).signer i = true →
      (trailingInputs c ms sg ix pid (prefixIndex 2 count) 2).key i ∈ sg := fun i h => by
    rw [saw.signer i] at h
    exact of_decide_eq_true h
  have size := c0.exactSize _ rfl
  have pidEq := saw.program
  have distinct : (trailingInputs c ms sg ix pid (prefixIndex 2 count) 2).key 0 ≠
      (trailingInputs c ms sg ix pid (prefixIndex 2 count) 2).key 1 := by
    rw [← (slots 0).2, ← (slots 1).2]
    exact b.key_ne (show prefixIndex 2 count 0 ≠ prefixIndex 2 count 1 by simp [prefixIndex, Fin.ext_iff])
      (slots 0).1 (slots 1).1
  have writable : metaIsWritable ms ((trailingInputs c ms sg ix pid (prefixIndex 2 count) 2).key 0) = true := by
    rw [← saw.writable 0]
    exact c0.writable rfl
  refine ⟨_, _, keys, signs 0 (c0.signer rfl), signs 1 (c1.signer rfl), distinct, writable, ?_⟩
  rw [← a0]
  have small : ((trailingInputs c ms sg ix pid (prefixIndex 2 count) 2).acct 0).data.size = 272 := by
    have h := congrArg UInt64.toNat size
    have listed : (trailingInputs c ms sg ix pid (prefixIndex 2 count) 2).key 0 ∈ (ms.take 2).map TxAccMeta.key := by
      rw [saw.keys]; exact (List.mem_ofFn ..).mpr ⟨0, rfl⟩
    obtain ⟨m, member, same⟩ := List.mem_map.mp listed
    have room := bounds.2.1 m (List.mem_of_mem_take member)
    rw [same, ← a0] at room
    rw [UInt64.toNat_ofNat_of_lt' (Nat.lt_of_le_of_lt (Nat.le_add_right _ _) room)] at h
    exact h
  have longNat : 92 ≤ ix.size := by
    have h := UInt64.le_iff_toNat_le.mp long
    rw [UInt64.toNat_ofNat'] at h
    exact Nat.le_trans h (Nat.mod_le _ _)
  simp only [Bool.and_eq_true, decide_eq_true_eq] at params nr
  obtain ⟨⟨⟨paused, spread⟩, impact⟩, fill⟩ := params
  have le8 : (byteArrayRead ix 2).toNat ≤ 8 := by
    have h := UInt64.le_iff_toNat_le.mp nr.2
    rw [UInt8.toNat_toUInt64] at h
    exact h
  have ge1 : 1 ≤ (byteArrayRead ix 2).toNat := by
    have h := UInt64.le_iff_toNat_le.mp nr.1
    rw [UInt8.toNat_toUInt64] at h
    exact h
  refine ⟨(of_decide_eq_true own).trans pidEq, small, by simpa using lamne, magic, longNat,
    paused, UInt8.le_iff_toNat_le.mpr ge1, UInt8.le_iff_toNat_le.mpr le8, spread, impact, fill, ?_,
    wrote', by rw [called, noCalls]⟩
  intro i hi
  have slotIff : ∀ (off : Nat) (i : Nat), i < 8 →
      decide ((UInt64.ofNat i) < (byteArrayRead ix 2).toUInt64) = (byteArrayReadU64 ix off != 0) →
      (i < (byteArrayRead ix 2).toNat ↔ byteArrayReadU64 ix off ≠ 0) := by
    intro off i hi e
    have lt : (UInt64.ofNat i < (byteArrayRead ix 2).toUInt64) ↔ i < (byteArrayRead ix 2).toNat := by
      rw [UInt64.lt_iff_toNat_lt, UInt8.toNat_toUInt64,
        UInt64.toNat_ofNat_of_lt' (show i < 2 ^ 64 by omega)]
    rw [← lt]
    simpa using congrArg (· = true) e
  match i, hi with
  | 0, h => exact slotIff _ 0 h e0
  | 1, h => exact slotIff _ 1 h e1
  | 2, h => exact slotIff _ 2 h e2
  | 3, h => exact slotIff _ 3 h e3
  | 4, h => exact slotIff _ 4 h e4
  | 5, h => exact slotIff _ 5 h e5
  | 6, h => exact slotIff _ 6 h e6
  | 7, h => exact slotIff _ 7 h e7

theorem initPromises : InitPromises := ⟨created⟩

end Percolator.Matchers.Proofs.PropAmmInit
#print axioms Percolator.Matchers.Proofs.PropAmmInit.initPromises
