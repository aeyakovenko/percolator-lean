import LeanSVM.Verify.TransactionHandlerWorks

/-!
# Percolator.Reward.Proofs.Sends

A handler's declared transfer succeeds from the state `Handler.works` leaves, when `Handler.CanSend` holds. This is the
step inside `Handler.works_transfer`, kept separate because that theorem does not return the successful run.
-/
set_option autoImplicit false

namespace Percolator.Reward.Proofs

open LeanSVM LeanSVM.Verify ConstructiveChainAuto HandlerContract TxForward TxCommitFrame
open LeanSVM.Verify.Query LeanSVM.Verify.VerifiedHandler LeanSVM.Verify.VerifiedCpiHandler
open LeanSVM.Verify.CallRecord LeanSVM.Verify.DslMultiWrite LeanSVM.Verify.DslSplForward LeanSVM.Verify.Token2022Cpi
open LeanSVM.Verify.DslBoundCpiExt

theorem sends {k n : Nat} {α β : Type} {c : Chain} {ms : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray}
    {pid : Pubkey} (spl : SplTransferCall (Fin n) α β) (bounds : AgaveTxBounds c ms sg ix) (count : n ≤ ms.length)
    (unique : ((ms.take n).map TxAccMeta.key).Nodup) (targets : Fin k → Fin n) (writes : List (Pubkey × Contract.Words))
    {cpi : VerifyCpiHandler} {linked : List (List UInt8)} {returns : Handler.ReturnData}
    (policy : CpiPolicyNested pid cpi) (unlinked : PinnedUnlinked linked) {v : α} {new : β}
    (four : [spl.src, spl.mint, spl.dst, spl.authAcct].Nodup)
    (clean : ∀ i, targets i ≠ spl.src ∧ targets i ≠ spl.mint ∧ targets i ≠ spl.dst)
    (can : Handler.CanSend spl (trailingInputs c ms sg ix pid (prefixIndex n count) n) sg v new) (s : SvmState)
    (at_ : Handler.AtCall (canonical bounds pid) (slotsListN k fun i => prefixIndex n count (targets i)) writes cpi
      linked returns s) :
    ∃ done, spl.run v new (trailingCursor (canonical bounds pid) (prefixIndex n count) n) s = .ok () done := by
  have ok := can
  let b : TxSlotBundle c ms sg ix pid ms.length := canonical bounds pid
  let idx := prefixIndex n count
  have S : StrictInput.Prefix n c ms sg ix pid := ⟨bounds, unique⟩
  have full : ∀ j : Fin n, b.nonDup (idx j) = true := fun j => S.full _ j.isLt
  have inj : ∀ i j, idx i = idx j → i = j := fun i j same => Fin.ext (by
    have := congrArg Fin.val same
    exact this)
  have outside (i : Fin n) (free : ∀ j, targets j ≠ i) :
      idx i ∉ slotsListN k fun j => idx (targets j) := fun member => by
    obtain ⟨j, same⟩ := (DslLedgerExt.mem_slotsListN_iff ..).mp member
    exact free j (inj _ _ same)
  have minimum : spl.auth.minStack + 1 ≤ (STACK_MEM_HI - 40).toNat := by
    have : 450 ≤ (STACK_MEM_HI - 40).toNat := by decide
    have : spl.auth.minStack ≤ 449 := by
      unfold SplAuthKind.minStack
      split
      all_goals decide
    omega
  have low : (STACK_MEM_HI - 40).toNat ≤ STACK_MEM_HI.toNat := by decide
  have distinct : [idx spl.src, idx spl.mint, idx spl.dst, idx spl.authAcct].Nodup := by
    have mapped : ([spl.src, spl.mint, spl.dst, spl.authAcct].map idx).Nodup :=
      List.Pairwise.map idx (fun i j ne same => ne (inj i j same)) four
    exact mapped
  obtain ⟨done, -, ran, -⟩ := splCall_run_fwd_v1_of_facts spl b idx (mid := s) (v := v) (res := new)
    (fun mem inv known => by
      rw [at_.handler]
      exact policy.1 mem inv known) at_.memory at_.caller at_.privileges at_.lens
    (by
      rw [at_.allocated]
      decide)
    at_.baseline
    (by
      rw [at_.linked]
      exact unlinked.1)
    (at_.stack.symm ▸ minimum) (at_.stack.symm ▸ low) full distinct
    (outside _ fun j => (clean j).1) (outside _ fun j => (clean j).2.2) (outside _ fun j => (clean j).2.1)
    ok.sourceWritable ok.destinationWritable ok.token ok.facts ok.authoritySize
    (by
      have signs := ok.signs
      cases auth : spl.auth with
      | signer _ => trivial
      | pda _ _ _ _ =>
        rw [auth] at signs
        exact signs)
    (by
      have signs := ok.signs
      cases auth : spl.auth with
      | signer a =>
        rw [auth] at signs
        exact signs
      | pda _ _ _ _ => trivial)
  exact ⟨done, ran⟩

end Percolator.Reward.Proofs
