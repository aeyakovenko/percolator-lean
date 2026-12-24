import LeanSVM.Verify.CalleeAnswersTransfer
import Percolator.Core.Proofs.ClaimReward
import Percolator.Core.Proofs.Program

/-!
# Core's op 21 would succeed, as a called program is asked to

`runs`: a claim that `Allowed` and `TokensReady` describe obeys everything `Runs` names, as the real program's
instruction. So a caller that assumes `AnswersIfRuns` of its callee gets the claim from the real Core.
-/
set_option autoImplicit false

namespace Percolator.Core.Audit.ClaimReward

open LeanSVM LeanSVM.Verify LeanSVM.Verify.ConstructiveChainAuto LeanSVM.Verify.VerifiedCpiHandler
open LeanSVM.Verify.CheckedDispatch
open Percolator Percolator.Core Percolator.Core.Audit.Payment Percolator.Core.Impl.PotPayout
  Percolator.Core.Impl.ClaimReward

/-- `caller`: any program but the token program. `accounts`: the call's accounts with their two flags. -/
theorem runs (d : Call) (allowed : d.Allowed) (ready : d.TokensReady)
    (setup : LocalTxSetup d.c d.metas d.sg d.ix d.pid) {caller : Pubkey} (other : caller ≠ splTokenProgId)
    {accounts : List (Pubkey × Bool × Bool)} (listed : d.metas = metasOf accounts)
    (signers : ∀ key, key ∈ d.sg ↔ ∃ w, (key, w, true) ∈ accounts) :
    Runs caller d.pid Percolator.Core.program d.ix.data.toList accounts d.c := by
  have facts := allowed
  obtain ⟨seven, distinct, long, -⟩ := facts
  have seven' : accounts.length = 7 := by
    have : d.metas.length = 7 := seven
    rw [listed, metasOf, List.length_map] at this
    exact this
  have unique : (accounts.map (·.1)).Nodup := by
    have : (d.metas.map TxAccMeta.key).Nodup := distinct
    rw [listed, metasOf, List.map_map] at this
    exact this
  have native : (d.c.acctOrEmpty (accounts[(claimPayment.src).val]'(seven'.symm ▸ claimPayment.src.isLt)).1).splIsNative
      = 0 := by
    have key : (accounts[(claimPayment.src).val]'(seven'.symm ▸ claimPayment.src.isLt)).1 = d.vault.key := by
      have long : 4 < d.metas.length := by
        rw [listed, metasOf, List.length_map, seven']
        decide
      have vault : d.vault.key = (d.metas[4]'long).key := rfl
      rw [vault, List.getElem_of_eq listed]
      simp only [metasOf, List.getElem_map]
      rfl
    rw [key]
    exact ready.1.srcNative
  have whole : Runs caller d.pid (Handler.entry claim getClockSlot PErr.aliasedAccounts) d.ix.data.toList accounts
      d.c :=
    runs_of_transfer claim (ix := d.ix) (sg := d.sg) (pid := d.pid) (safe _) (bounded _)
      (spl := claimPayment) (fun _ _ _ _ => rfl) rfl (by decide) (fun _ => by
        show Claim.mkt ≠ claimPayment.src ∧ Claim.mkt ≠ claimPayment.dst
        decide) seven' native other rfl signers unique (listed ▸ d.fits)
      (fun inner linkedTo returnsBy ruled pinned => by
        let d' : Call :=
          { d with
            cpi := inner
            linked := linkedTo
            returns := returnsBy
            policy := ruled
            unlinked := pinned }
        obtain ⟨post, done⟩ := works d' allowed ready setup
        refine ⟨post, ?_⟩
        rw [← listed]
        exact (exactly_ok d'.fits (show d'.start.mem = _ from rfl)
          ((routed d'.c d'.metas d'.sg d'.ix d'.pid d'.start d'.fits rfl d'.opcode.1 d'.opcode.2).symm.trans done)
          (show 7 < 2 ^ 64 by decide)).2)
  obtain ⟨sg, ix, data, signs, keys, bounds, ran⟩ := whole
  refine ⟨sg, ix, data, signs, keys, bounds, fun inner linked returns policy unlinked => ?_⟩
  obtain ⟨post, run, rest⟩ := ran inner linked returns policy unlinked
  refine ⟨post, ?_, rest⟩
  have same : ix = d.ix := by
    have := congrArg List.toArray data
    rw [Array.toArray_toList, Array.toArray_toList] at this
    exact ByteArray.ext this
  have nonempty : 0 < ix.size := same ▸ d.opcode.1
  have byte : byteArrayRead ix 0 = IxOp.claimReward := same ▸ d.opcode.2
  have count : (metasOf accounts).length = 7 := by
    rw [metasOf, List.length_map]
    exact seven'
  refine (routed d.c (metasOf accounts) sg ix d.pid
    { serializeTxWithCpi d.c (metasOf accounts) sg ix d.pid inner with
      linkedCalleeProgs := linked
      cpiReturnDataHandler := returns } bounds rfl nonempty byte).trans ?_
  refine (exactly_run (n := 7) (pid := d.pid) bounds (by rfl) (by decide)).trans ?_
  rw [ite_eq_right (by omega), ite_eq_right (by omega)]
  exact run

#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Core.Audit.ClaimReward.runs"

end Percolator.Core.Audit.ClaimReward
