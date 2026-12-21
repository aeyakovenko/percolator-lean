import Percolator.Audit.ExitStepQueueInstances
import Percolator.Reward.Proofs.RewardHelpers
import Percolator.Audit.ExitStepRewardSettle
import Percolator.Verify.TypedCertifiedRewardModule

/-!
# Percolator.Audit.ExitStepRewardInstances

`percolator-lean#330` B1 results over the real dispatchers.

* `rwSettleZero_exitStepIff`: a full `ExitStepIff` (`eff := none`) for Reward Op 3 `SettleEpoch` on an epoch with
  no bids (`Pre`: `totalBids = 0`), where the handler makes no token CPI.
* Reward Ops 2 (`SubmitBid`), 3 and 4 (`ClaimQuote`): the alias-reject conjunct of `ExitStepIff` (distinct
  roles, classic CPI runtime). The `ok ↔ Enabled` conjunct of the token-moving arms (`SubmitBid`, `SettleEpoch`
  with bids, `ClaimQuote`) is **not** proved, so those are not `ExitStepIff` instances.
* `B1.queue-ledger`: an `ExitStepIff.ledgerVC` corollary of `insCancel_exitStep`.
-/

set_option autoImplicit false

namespace Percolator.Audit

open LeanSVM LeanSVM.Verify LeanSVM.Verify.Query LeanSVM.Verify.HandlerContract
open LeanSVM.Verify.ConstructiveChainAuto LeanSVM.Verify.TxForward LeanSVM.Verify.DslLedger
open LeanSVM.Verify.DslLiveness LeanSVM.Verify.VerifiedCpiHandler
open LeanSVM.Verify.CheckedDispatch (bind_ok OpcodeInput)

/-! ### 1. Reward alias rejection -/

section Reward
open Percolator.RewardModule
open Percolator.Verify.TypedCertifiedRewardModule (dispatch_eq_of_opcode)

/-- The compiled reward program with the classic CPI runtime. -/
def rwDispatch : ProgramDispatch := ⟨RewardModule.dispatch, defaultCpiHandler⟩

/-- A handler that succeeds only after `n` non-duplicate markers rejects an aliased prefix with rollback. -/
private theorem rw_alias {n : Nat} (op : UInt8) (nz : op ≠ 0) (handler : Ptr → SolanaM Unit)
    (route : ∀ s, OpcodeInput op ACC_MEM_LO s → RewardModule.dispatch ACC_MEM_LO s = handler ACC_MEM_LO s)
    (markers : ∀ c pid ms sg ix (_ : AgaveTxBounds c ms sg ix), n ≤ ms.length → ∀ u t,
      handler ACC_MEM_LO (serializeTx c ms sg ix pid) = .ok u t →
      ∀ k < n, (serializeTx c ms sg ix pid).mem (accPtr ACC_MEM_LO (txAccSpecs c ms sg) k) = ABI.nonDupMarker)
    (c : Chain) (pid : Pubkey) (ms : List TxAccMeta) (sg : List Pubkey) (ix : ByteArray)
    (hB : AgaveTxBounds c ms sg ix) (_ : 0 < ix.size) (hOp : byteArrayRead ix 0 = op)
    (hDup : DupViolates (fun _ : Fin n => .distinct) ms) :
    rwDispatch.ok c pid ms sg ix = false ∧ (rwDispatch.run c pid ms sg ix).accts = c.accts := by
  obtain ⟨hLen, hAl⟩ := dupViolates_iff_aliased_distinct.mp hDup
  have r := route _ (StrictInput.opcode hB hOp nz pid STACK_MEM_HI)
  change RewardModule.dispatch ACC_MEM_LO (serializeTx c ms sg ix pid) =
    handler ACC_MEM_LO (serializeTx c ms sg ix pid) at r
  have exec : rwDispatch.exec c pid ms sg ix = handler ACC_MEM_LO (serializeTx c ms sg ix pid) := by
    simp only [ProgramDispatch.exec, rwDispatch, serializeTxWithCpi_default, r]
  cases hr : handler ACC_MEM_LO (serializeTx c ms sg ix pid) with
  | ok u t => exact absurd hAl (not_aliased_of_markers hB hLen (markers c pid ms sg ix hB hLen u t hr))
  | err e t =>
    rw [hr] at exec
    simp [ProgramDispatch.ok, ProgramDispatch.run, exec, commitStep, Contract.succeeded]

private theorem take_rw_marker {α : Type} {p : AccountView} {f : Unit → SolanaM α} {s t : SvmState} {r : α}
    (h : (RewardModule.requireNonDup p >>= f) s = .ok r t) : s.mem p = ABI.nonDupMarker ∧ f () s = .ok r t :=
  take_marker h

private theorem bid_markers (c : Chain) (pid : Pubkey) (ms : List TxAccMeta) (sg : List Pubkey)
    (ix : ByteArray) (hB : AgaveTxBounds c ms sg ix) (hLen : 8 ≤ ms.length) (u : Unit) (t : SvmState)
    (h : handleSubmitBid ACC_MEM_LO (serializeTx c ms sg ix pid) = .ok u t) :
    ∀ k < 8, (serializeTx c ms sg ix pid).mem (accPtr ACC_MEM_LO (txAccSpecs c ms sg) k) = ABI.nonDupMarker := by
  let b := canonical hB pid
  change handleSubmitBid ACC_MEM_LO b.sPre = .ok u t at h
  unfold handleSubmitBid at h
  rw [bind_ok (TxBuilderAuto.parseIxOnly_ok b)] at h
  dsimp only at h
  obtain ⟨_, _, hReq, h⟩ := (bind_ok_iff ..).mp h
  simp only [SolanaM.require] at hReq
  split at hReq
  rotate_left
  · cases hReq
  obtain ⟨_, rfl⟩ := SvmStep.ok.inj hReq
  rw [bind_ok (b.nextCursor_at (by omega)), bind_ok (b.nextCursor_at (by omega)),
    bind_ok (b.nextCursor_at (by omega)), bind_ok (b.nextCursor_at (by omega)),
    bind_ok (b.nextCursor_at (by omega)), bind_ok (b.nextCursor_at (by omega)),
    bind_ok (b.nextCursor_at (by omega))] at h
  obtain ⟨m0, h⟩ := take_rw_marker h
  obtain ⟨m1, h⟩ := take_rw_marker h
  obtain ⟨m2, h⟩ := take_rw_marker h
  obtain ⟨m3, h⟩ := take_rw_marker h
  obtain ⟨m4, h⟩ := take_rw_marker h
  obtain ⟨m5, h⟩ := take_rw_marker h
  obtain ⟨m6, h⟩ := take_rw_marker h
  obtain ⟨m7, h⟩ := take_rw_marker h
  exact fun
    | 0, _ => m0 | 1, _ => m1 | 2, _ => m2 | 3, _ => m3 | 4, _ => m4 | 5, _ => m5 | 6, _ => m6 | 7, _ => m7
    | k + 8, hk => absurd hk (by omega)

private theorem settle_markers (c : Chain) (pid : Pubkey) (ms : List TxAccMeta) (sg : List Pubkey)
    (ix : ByteArray) (hB : AgaveTxBounds c ms sg ix) (hLen : 6 ≤ ms.length) (u : Unit) (t : SvmState)
    (h : handleSettleEpoch ACC_MEM_LO (serializeTx c ms sg ix pid) = .ok u t) :
    ∀ k < 6, (serializeTx c ms sg ix pid).mem (accPtr ACC_MEM_LO (txAccSpecs c ms sg) k) = ABI.nonDupMarker := by
  let b := canonical hB pid
  change handleSettleEpoch ACC_MEM_LO b.sPre = .ok u t at h
  unfold handleSettleEpoch at h
  rw [bind_ok (TxBuilderAuto.parseIxOnly_ok b)] at h
  dsimp only at h
  obtain ⟨_, _, hReq, h⟩ := (bind_ok_iff ..).mp h
  simp only [SolanaM.require] at hReq
  split at hReq
  rotate_left
  · cases hReq
  obtain ⟨_, rfl⟩ := SvmStep.ok.inj hReq
  rw [bind_ok (b.nextCursor_at (by omega)), bind_ok (b.nextCursor_at (by omega)),
    bind_ok (b.nextCursor_at (by omega)), bind_ok (b.nextCursor_at (by omega)),
    bind_ok (b.nextCursor_at (by omega))] at h
  obtain ⟨m0, h⟩ := take_rw_marker h
  obtain ⟨m1, h⟩ := take_rw_marker h
  obtain ⟨m2, h⟩ := take_rw_marker h
  obtain ⟨m3, h⟩ := take_rw_marker h
  obtain ⟨m4, h⟩ := take_rw_marker h
  obtain ⟨m5, h⟩ := take_rw_marker h
  exact fun
    | 0, _ => m0 | 1, _ => m1 | 2, _ => m2 | 3, _ => m3 | 4, _ => m4 | 5, _ => m5
    | k + 6, hk => absurd hk (by omega)

private theorem claim_markers (c : Chain) (pid : Pubkey) (ms : List TxAccMeta) (sg : List Pubkey)
    (ix : ByteArray) (hB : AgaveTxBounds c ms sg ix) (hLen : 9 ≤ ms.length) (u : Unit) (t : SvmState)
    (h : handleClaimQuote ACC_MEM_LO (serializeTx c ms sg ix pid) = .ok u t) :
    ∀ k < 9, (serializeTx c ms sg ix pid).mem (accPtr ACC_MEM_LO (txAccSpecs c ms sg) k) = ABI.nonDupMarker := by
  let b := canonical hB pid
  change handleClaimQuote ACC_MEM_LO b.sPre = .ok u t at h
  unfold handleClaimQuote at h
  rw [bind_ok (TxBuilderAuto.parseIxOnly_ok b)] at h
  dsimp only at h
  obtain ⟨_, _, hReq, h⟩ := (bind_ok_iff ..).mp h
  simp only [SolanaM.require] at hReq
  split at hReq
  rotate_left
  · cases hReq
  obtain ⟨_, rfl⟩ := SvmStep.ok.inj hReq
  rw [bind_ok (b.nextCursor_at (by omega)), bind_ok (b.nextCursor_at (by omega)),
    bind_ok (b.nextCursor_at (by omega)), bind_ok (b.nextCursor_at (by omega)),
    bind_ok (b.nextCursor_at (by omega)), bind_ok (b.nextCursor_at (by omega)),
    bind_ok (b.nextCursor_at (by omega)), bind_ok (b.nextCursor_at (by omega))] at h
  obtain ⟨m0, h⟩ := take_rw_marker h
  obtain ⟨m1, h⟩ := take_rw_marker h
  obtain ⟨m2, h⟩ := take_rw_marker h
  obtain ⟨m3, h⟩ := take_rw_marker h
  obtain ⟨m4, h⟩ := take_rw_marker h
  obtain ⟨m5, h⟩ := take_rw_marker h
  obtain ⟨m6, h⟩ := take_rw_marker h
  obtain ⟨m7, h⟩ := take_rw_marker h
  obtain ⟨m8, h⟩ := take_rw_marker h
  exact fun
    | 0, _ => m0 | 1, _ => m1 | 2, _ => m2 | 3, _ => m3 | 4, _ => m4 | 5, _ => m5 | 6, _ => m6 | 7, _ => m7
    | 8, _ => m8 | k + 9, hk => absurd hk (by omega)

/-- **Reward Op 2** `SubmitBid`: a repeated key among the eight accounts fails with no account change. -/
theorem rwBid_aliasReject (c : Chain) (pid : Pubkey) (ms : List TxAccMeta) (sg : List Pubkey) (ix : ByteArray)
    (hB : AgaveTxBounds c ms sg ix) (hPos : 0 < ix.size) (hOp : byteArrayRead ix 0 = 2)
    (hDup : DupViolates (fun _ : Fin 8 => .distinct) ms) :
    rwDispatch.ok c pid ms sg ix = false ∧ (rwDispatch.run c pid ms sg ix).accts = c.accts :=
  rw_alias 2 (by decide) handleSubmitBid (fun _ h => dispatch_eq_of_opcode h) bid_markers
    c pid ms sg ix hB hPos hOp hDup

/-- **Reward Op 3** `SettleEpoch`: a repeated key among the six fixed accounts fails with no account change. -/
theorem rwSettle_aliasReject (c : Chain) (pid : Pubkey) (ms : List TxAccMeta) (sg : List Pubkey)
    (ix : ByteArray) (hB : AgaveTxBounds c ms sg ix) (hPos : 0 < ix.size) (hOp : byteArrayRead ix 0 = 3)
    (hDup : DupViolates (fun _ : Fin 6 => .distinct) ms) :
    rwDispatch.ok c pid ms sg ix = false ∧ (rwDispatch.run c pid ms sg ix).accts = c.accts :=
  rw_alias 3 (by decide) handleSettleEpoch (fun _ h => dispatch_eq_of_opcode h) settle_markers
    c pid ms sg ix hB hPos hOp hDup

/-- **Reward Op 4** `ClaimQuote`: a repeated key among the nine accounts fails with no account change. -/
theorem rwClaim_aliasReject (c : Chain) (pid : Pubkey) (ms : List TxAccMeta) (sg : List Pubkey)
    (ix : ByteArray) (hB : AgaveTxBounds c ms sg ix) (hPos : 0 < ix.size) (hOp : byteArrayRead ix 0 = 4)
    (hDup : DupViolates (fun _ : Fin 9 => .distinct) ms) :
    rwDispatch.ok c pid ms sg ix = false ∧ (rwDispatch.run c pid ms sg ix).accts = c.accts :=
  rw_alias 4 (by decide) handleClaimQuote (fun _ h => dispatch_eq_of_opcode h) claim_markers
    c pid ms sg ix hB hPos hOp hDup

end Reward

/-! ### 2. `SettleEpoch` with no bids: full `ExitStepIff` -/

section SettleZero
open Percolator.RewardModule Percolator.Reward.Audit

/-- **Reward Op 3** `SettleEpoch` on an epoch with no bids, as a full `ExitStepIff` over the real dispatcher:
    success iff `RwSettleZeroEnabled`, the exact commit on success, rollback otherwise, and alias rejection.
    No token CPI runs on this arm (`eff := none`). The arm with bids is not covered. -/
theorem rwSettleZero_exitStepIff :
    ExitStepIff rwDispatch 3 (fun _ : Fin 6 => .distinct) (fun x _ => epTotalBids (x.acct 1).data = 0)
      RwSettleZeroEnabled none (fun x s c => (rwSettleZeroContract x).commit s c) := by
  refine exitStep_of_queue _ _ _ _ _ (fun c pid ms sg ix S hLen hPos hOp => ?_)
    (fun c pid ms sg ix hB hPos hOp hLen hAl => ?_)
  · exact rw_settle_zero_run S hLen hPos hOp
  · have out := (rwSettle_aliasReject c pid ms sg ix hB hPos hOp
      (dupViolates_iff_aliased_distinct.mpr ⟨hLen, hAl⟩)).1
    simpa only [ProgramDispatch.ok, ProgramDispatch.exec, rwDispatch, serializeTxWithCpi_default] using out

end SettleZero

/-! ### 3. Insurance queued-shares ledger (`B1.queue-ledger`) -/

section Ledger
open Percolator.InsuranceModule Percolator.Verify.PromiseInsBufDelayedExitFwd

/-- Queued withdraw shares, summed over the receipt keys `ks`. -/
def insPendingLedger (ks : List Pubkey) (hNd : ks.Nodup) : LedgerSpec where
  keys    := ks
  nodup   := hNd
  contrib := fun _ a => (byteArrayReadU64 ((a.map ChainAcct.data).getD ByteArray.empty)
    InsRecOff.pendingWithdrawShares.toNat).toNat

private theorem sum_le {κ α : Type} (f : κ → α → Nat) (db db' : κ → α) (h : ∀ k, f k (db' k) ≤ f k (db k)) :
    ∀ ks, sumKeys f ks db' ≤ sumKeys f ks db
  | [] => Nat.le_refl _
  | k :: ks => Nat.add_le_add (h k) (sum_le f db db' h ks)

private theorem data_acctOrEmpty (c : Chain) (k : Pubkey) :
    (c.accts k |>.map ChainAcct.data).getD ByteArray.empty = (c.acctOrEmpty k).data := by
  unfold Chain.acctOrEmpty
  cases c.accts k
  all_goals rfl

private theorem cancel_pending (c : Chain) (receipt owner : Pubkey)
    (size : (c.acctOrEmpty receipt).data.size = InsReceipt.size.toNat) :
    byteArrayReadU64 ((cancelContract c receipt owner).apply c.acctOrEmpty receipt).data
      InsRecOff.pendingWithdrawShares.toNat = 0 := by
  have sz : (c.acctOrEmpty receipt).data.size = 136 := size
  simp only [cancelContract, Record.model, cancelAction, Writes.put, Writes.nil, Contract.words,
    Contract.apply, ↓reduceIte]
  have fit : InsRecOff.pendingWithdrawShares.toNat + 8 ≤ 136 := by decide
  repeat rw [HandlerCpiWriteback.byteArrayReadU64_patch_disjoint
    (by simpa only [patch_size, sz] using fit) (by decide)]
  exact HandlerContract.Contract.byteArrayReadU64_patch_u64 (by simpa only [sz] using fit)

/-- Op 5 never raises any key's queued shares. -/
private theorem cancel_contrib (ks : List Pubkey) (hNd : ks.Nodup) (c : Chain) (receipt owner k : Pubkey)
    (s : Scope) (size : (c.acctOrEmpty receipt).data.size = InsReceipt.size.toNat) :
    (insPendingLedger ks hNd).contrib k ((cancelContract c receipt owner).commit s c k) ≤
      (insPendingLedger ks hNd).contrib k (c.accts k) := by
  dsimp only [insPendingLedger, Contract.commit]
  split
  rotate_left
  · exact Nat.le_refl _
  split
  · exact Nat.zero_le _
  rw [data_acctOrEmpty]
  simp only [Option.map_some, Option.getD_some]
  by_cases hk : k = receipt
  · subst hk
    rw [cancel_pending c k owner size]
    exact Nat.zero_le _
  · simp only [cancelContract, Record.model, Contract.apply]
    rw [HandlerCpiWriteback.words_apply_other _ _ _ _ hk]
    exact Nat.le_refl _

/-- **Queued shares under `CancelWithdraw`** (`ExitStepIff.ledgerVC`): no Op 5 transaction, accepted,
    rejected or aliased, raises the queued total over any receipt set. -/
theorem insCancel_pending_le (ks : List Pubkey) (hNd : ks.Nodup) (c : Chain) (pid : Pubkey)
    (ms : List TxAccMeta) (sg : List Pubkey) (ix : ByteArray) (hB : AgaveTxBounds c ms sg ix)
    (hLen : 2 ≤ ms.length) (hPos : 0 < ix.size) (hOp : byteArrayRead ix 0 = 5) :
    (insPendingLedger ks hNd).total (insDispatch.run c pid ms sg ix).accts ≤
      (insPendingLedger ks hNd).total c.accts := by
  refine insCancel_exitStep.ledgerVC (insPendingLedger ks hNd) ks (Nat.le_refl _) hB hPos hOp ?_
    (Nat.le_refl _)
  have hwf : DslTrailAndMatcher.DupRole.WellFormed (fun _ : Fin 2 => .distinct) := fun _ => trivial
  rcases rolesAccept_or_dupViolates hwf hLen with hAcc | hDup
  rotate_left
  · exact Or.inr hDup
  refine Or.inl ⟨⟨hB, hLen, hAcc⟩, trivial, fun hEn _ => ⟨fun k hk hNot => absurd hk hNot, ?_⟩⟩
  refine Nat.add_le_add_right (sum_le _ _ _ (fun k => ?_) _) _
  exact cancel_contrib ks hNd c _ _ k _ hEn.2.2.2.1

end Ledger


open Lean Elab Command in
#eval show CommandElabM Unit from
  liftTermElabM (LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Audit.")

end Percolator.Audit
