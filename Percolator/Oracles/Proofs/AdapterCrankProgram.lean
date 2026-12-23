import Percolator.Oracles.Audit.AdapterCrankProgram
import LeanSVM.Verify.TransactionKept

/-! `Cranked` from `Handler.ran_call`. -/

set_option autoImplicit false

namespace Percolator.Oracles.Proofs.AdapterCrankProgram

open LeanSVM LeanSVM.Verify LeanSVM.Verify.Query LeanSVM.Verify.VerifiedHandler
open LeanSVM.Verify.DslBoundCpiExt LeanSVM.Verify.CallRecord Percolator Percolator.Oracle Percolator.OracleAdapter
open Percolator.Oracles.Audit.AdapterCrankProgram

/-- The call of `callAdapterUpdate`, as a declaration. -/
def updateCall : BoundCpiSpecExt (Fin 4) CrankState Update :=
  .signed (.field 0 AdpOff.percProg) 3 184 24
    (fun _ _ u => IxBytes.u8 IxOp.updateOracle
      (IxBytes.u64 u.mark (IxBytes.u8 u.fundSign (IxBytes.u64 u.fund IxBytes.nil))))
    (fun _ _ _ => BoundEntries.cons 1 true false (BoundEntries.cons 2 false true BoundEntries.nil))
    (fun s _ _ => { tag := TAG_ORAC_AUTH, seed1 := some (.account 0), bump := s.bump })

theorem after_eq (time _now : UInt64) (s : CrankState) (slot : UInt64) (u : Update) (p : Query.Cursor (Fin 4)) :
    (adapterCrankHandler time).after s slot u p = updateCall.toAfter s slot u p := rfl

theorem safe (time : UInt64) : (adapterCrankHandler time).toUpdateN.Safe := by
  refine (adapterCrankHandler time).toVerifiedHandlerN.safe (tSpecs := fun i => i.elim0)
    (fun i => i.elim0) (fun i => i.elim0) (fun i => i.elim0) (fun i => i.elim0)
    (fun _ _ _ _ _ _ _ _ _ i => i.elim0)

theorem bounded (time : UInt64) : (adapterCrankHandler time).toUpdateN.Bounded := by
  refine (adapterCrankHandler time).toVerifiedHandlerN.bounded (fun p hp => ?_) (fun x _ sat _ => ?_)
  · simp only [adapterCrankHandler, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl
    all_goals exact ⟨trivial, by decide⟩
  have adapter := sat _ (List.Mem.head _)
  have mkt := sat _ (List.Mem.tail _ (List.Mem.head _))
  change crankStateRead.bounded x
  unfold crankStateRead sideQ
  svm_query_bounds [Nat.add_zero]
  all_goals first
    | exact adapter.fits (by decide) (by decide)
    | exact mkt.fits (by decide) (by decide)

theorem sized : Handler.WellSized updateCall := by
  refine ⟨by decide, fun a slot b => ?_, by decide, fun a slot b => ?_, fun a slot b => ?_,
    fun _ h => by cases h⟩
  · change 18 ≤ 24
    decide
  · change 40 + 72 * 2 ≤ 184
    decide
  · change STACK_MEM_LO.toNat + 24 + 72 + 184 ≤ (STACK_MEM_HI - 40).toNat
    decide

theorem cranked : Cranked := by
  intro c c' ms sg ix pid calls bounds success
  have timed := Handler.untimed (fun now => adapterCrankHandler now.unixTime) bounds
    (show RanCalling (Handler.entryTimed (fun now => adapterCrankHandler now.unixTime)
      Handler.getClockNow PErr.aliasedAccounts) c ms sg ix pid c' calls from success)
  obtain ⟨count, s, u, saw, sat, inner, computed, _, called, wrote, _⟩ :=
    Handler.ran_call (fun _ => adapterCrankHandler c.unixTimestamp) (safe _) (bounded _) (spec := updateCall)
      (when_ := fun _ _ _ => true) sized (fun a slot new p => after_eq c.unixTimestamp slot a slot new p) bounds timed
  obtain ⟨made, one, is⟩ := called
  have adapter := sat _ (List.Mem.head _)
  have mkt := sat _ (List.Mem.tail _ (List.Mem.head _))
  refine ⟨_, s, u, made, saw, adapter.owner.trans saw.program, adapter.exactSize _ rfl, adapter.tag _ _ rfl, ?_⟩
  have keys : ((trailingInputs c ms sg ix pid (prefixIndex 4 count) 4).key 3 =
        (Key.field 0 AdpOff.percProg).get (trailingInputs c ms sg ix pid (prefixIndex 4 count) 4)) ∧
      ((trailingInputs c ms sg ix pid (prefixIndex 4 count) 4).key 1 =
        (Key.field 0 AdpOff.market).get (trailingInputs c ms sg ix pid (prefixIndex 4 count) 4)) := by
    have h : crankStateRead.eval (trailingInputs c ms sg ix pid (prefixIndex 4 count) 4) = .ok s := inner
    unfold crankStateRead at h
    svm_query_ok [Nat.add_zero] at h
    exact ⟨of_decide_eq_true h.1, of_decide_eq_true h.2.1⟩
  exact ⟨keys.1, keys.2, mkt.owner, mkt.writable rfl, mkt.exactSize _ rfl, mkt.tag _ _ rfl, inner, computed, one, is, wrote⟩

end Percolator.Oracles.Proofs.AdapterCrankProgram
