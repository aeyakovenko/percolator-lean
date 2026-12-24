import Percolator.Oracles.Proofs.AdapterCrankProgram

/-!
`AdapterCrankGuardAndClamp` (old `Oracles/Audit/OracleAdapter`), the point that `OldAdapterCrank.lean` left open: the
old sentence gave the signer seeds of the call, `"orac"`, the adapter's key and the stored bump.

`SignsOnlyAsItself` says it now: account 2 of the call signed the transaction itself, or is this program's address for
those seeds. Weaker in the first case only: the old handler passed the seeds whatever account 2 was; Core accepts only
the market's oracle authority in either case.
-/
set_option autoImplicit false

namespace WmainOldAdapterSigner
open LeanSVM LeanSVM.Verify LeanSVM.Verify.Query LeanSVM.Verify.DslBoundCpiExt LeanSVM.Verify.DslPdaQuery Percolator
  Percolator.Oracle Percolator.OracleAdapter

theorem oracle_account_signs (c c' : Chain) (ms : List TxAccMeta) (sg : List Pubkey) (ix : ByteArray) (pid : Pubkey)
    (calls : List CpiCall) (bounds : AgaveTxBounds c ms sg ix)
    (ran : RanCalling crankAdapter c ms sg ix pid c' calls) :
    ∃ (x : Query.Inputs (Fin 4)) (made : CpiCall), Saw x c ms sg ix pid ∧ calls = [made] ∧
      (x.key 2 ∈ sg ∨ pdaMatchesBytes (keySeeds TAG_ORAC_AUTH (x.key 0)
        (byteArrayRead (x.acct 0).data Rec.Adapter.pdaBumpOff.toNat)) pid (x.key 2) = true) := by
  obtain ⟨x, u, made, saw, _, _, _, _, _, _, _, _, _, _, one, is, _⟩ :=
    Percolator.Oracles.Proofs.AdapterCrankProgram.cranked c c' ms sg ix pid calls bounds ran
  obtain ⟨y, sawY, signs⟩ :=
    Percolator.Oracles.Proofs.AdapterCrankProgram.signsOnlyAsItself c c' ms sg ix pid calls bounds ran
  have key (i : Fin 4) : y.key i = x.key i := by
    have same := sawY.keys.symm.trans saw.keys
    have each := congrArg (fun l => l[i.val]?) same
    simp only [List.getElem?_ofFn, i.isLt, dite_true] at each
    exact Option.some.inj each
  have acct : y.acct 0 = x.acct 0 := by rw [sawY.acct, saw.acct, key]
  have signer : made.hasAccount (x.key 2) false true := by
    unfold CpiCall.hasAccount
    rw [is.2.1]
    exact List.mem_cons_of_mem _ (List.mem_singleton.mpr rfl)
  have who := signs made (one ▸ List.mem_singleton_self _) (x.key 2) false signer
  rw [key, acct] at who
  exact ⟨x, made, saw, one, who⟩

end WmainOldAdapterSigner
