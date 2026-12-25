import Percolator.Core.Audit.TradeOp23
import Percolator.Core.Proofs.TradeWithMatcher
import Percolator.Core.Proofs.Program

/-!
# Op 23 succeeds if its checks and its calculation do

`works` says it of a deployed program; this says it of the call of a promise (`t.ok`).
-/
set_option autoImplicit false

namespace Percolator.Core.Proofs.TradeWithMatcherRuns
open LeanSVM LeanSVM.Verify LeanSVM.Verify.Query LeanSVM.Verify.OfferCall LeanSVM.Verify.VerifiedHandler
open LeanSVM.Verify.OfferCall.OfferCall Percolator Percolator.Core Percolator.Core.Audit.TradeOp23
open Percolator.Core.Impl.TradeWithMatcher (call)

theorem attempt_ok (t : Call) (count : 7 ≤ t.metas.length) (unique : ((t.metas.take 7).map TxAccMeta.key).Nodup)
    {b : OfferCall.Asked Impl.TradeRecords.Read Impl.TradeRecords.St}
    (before : call.before (trailingInputs t.c t.metas t.sg t.ix t.pid (prefixIndex 7 count) 7) t.c.slot = .ok b) :
    let x := trailingInputs t.c t.metas t.sg t.ix t.pid (prefixIndex 7 count) 7
    let data := (call.callData b t.c.slot).data.toList
    x.key 4 ≠ t.pid →
    (∀ a ∈ call.asks.accounts, a.2 = true → x.writable a.1 = true ∧ (x.acct a.1).executable = false) →
    Accepts t.cpi (x.key 4) data (call.callAccounts x) t.c →
    (∀ c₂, AfterCall t.cpi (x.key 4) data (call.callAccounts x) t.c c₂ →
      let y := trailingInputs c₂ t.metas t.sg t.ix t.pid (prefixIndex 7 count) 7
      (∀ p ∈ call.asks.answerSpecs, p.2.Sat y p.1) ∧ (call.asks.answer b.read).eval y = .ok () ∧
        ∃ out, call.after x y b () = .ok out) → t.ok := by
  intro x data other writable accepts good
  -- `works` promises a run from some start of this call; a program that always runs from `t.start` leaves only that one
  let d : Deployment :=
    { progId := t.pid, entrypoint := fun _ => fun _ => Impl.TradeWithMatcher.entry ACC_MEM_LO t.start,
      isOffCurve := fun _ => False, isProgPda := fun _ => False, userSigns := fun _ => True,
      pdaSigns := fun _ => False }
  obtain ⟨c', calls, step, -⟩ := Impl.TradeWithMatcher.works t.c t.metas t.sg t.ix d t.cpi t.linked t.returns
    t.policy t.unlinked rfl (fun _ _ => .inl ⟨trivial, not_false⟩) t.fits count unique t.opcode.1 b before other
    writable accepts fun c₂ after => by
      obtain ⟨sat, answer, out, is⟩ := good c₂ after
      exact ⟨sat, (), out, answer, is⟩
  cases step with
  | ours _ _ _ _ ok _ accepted => exact ⟨_, (t.at_start Percolator.Core.routes_tradeWithMatcher).trans ok, accepted⟩

end Percolator.Core.Proofs.TradeWithMatcherRuns

#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Core.Proofs.TradeWithMatcherRuns."
