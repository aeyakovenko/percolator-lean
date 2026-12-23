import Percolator.Core.Audit.Withdraw
import Percolator.Verify.AbstractVaultSpecsCollateral
import Percolator.Verify.TypedChainComposition

/-! What the Core calls that move tokens leave alone, for one call with any accounts (they may repeat). -/
namespace Percolator.Core.Proofs.CashFrame
open LeanSVM LeanSVM.Verify LeanSVM.Verify.ConstructiveChainAuto
open Percolator Percolator.Core Percolator.Core.Audit
open Percolator.Verify.AbstractVaultSpecs Percolator.Verify.AbstractToken2022VaultCpi

variable {c : Chain} {ms : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray} {pid : Pubkey}

theorem run_of_ok (h : coreOk c pid ms sg ix = true) : ∃ t,
    Percolator.Core.dispatch ACC_MEM_LO (serializeTx c ms sg ix pid) = .ok () t ∧
    runCore c pid ms sg ix = commitTx c ms sg t := by
  cases hD : Percolator.Core.dispatch ACC_MEM_LO (serializeTx c ms sg ix pid) with
  | err _ _ =>
    unfold coreOk at h
    rw [hD] at h
    exact absurd h Bool.false_ne_true
  | ok u t =>
    refine ⟨t, rfl, ?_⟩
    unfold runCore executeChainTxn
    change (match Percolator.Core.dispatch ACC_MEM_LO (serializeTx c ms sg ix pid) with
      | .ok () sPost => commitTx c ms sg sPost
      | .err _ _ => c) = _
    rw [hD]

theorem refused_same (h : ¬ coreOk c pid ms sg ix = true) : (runCore c pid ms sg ix).accts = c.accts := by
  unfold runCore executeChainTxn
  change (match Percolator.Core.dispatch ACC_MEM_LO (serializeTx c ms sg ix pid) with
    | .ok () sPost => commitTx c ms sg sPost
    | .err _ _ => c).accts = _
  cases hD : Percolator.Core.dispatch ACC_MEM_LO (serializeTx c ms sg ix pid) with
  | err _ _ => rfl
  | ok u t =>
    unfold coreOk at h
    rw [hD] at h
    exact absurd rfl h

theorem lookup_eq {c : Chain} {k : Pubkey} {a : ChainAcct} (h : c.accts k = some a) : c.acctOrEmpty k = a := by
  unfold Chain.acctOrEmpty
  rw [h]

/-- The whole slot of an account outside the four written slots is untouched. -/
theorem slot_same (b : TxSlotBundle c ms sg ix pid 7) {src dst : Fin 7} {post : SvmState}
    (frame : FrameSlots b src dst b.sPre post) {j : Nat} (hj : j < ms.length)
    (nd : ((txAccSpecs c ms sg)[j]'(txAccSpecs_length c ms sg ▸ hj)).isDup = false)
    (h0 : (ms[j]'hj).key ≠ b.key 0) (h1 : (ms[j]'hj).key ≠ b.key 1) (hs : (ms[j]'hj).key ≠ b.key src)
    (ht : (ms[j]'hj).key ≠ b.key dst) : ∀ x, ACC_MEM_LO.toNat ≤ x.toNat →
    inSlotFull (accPtr ACC_MEM_LO (txAccSpecs c ms sg) j) (c.acctOrEmpty (ms[j]'hj).key).data.size x →
    post.mem x = b.sPre.mem x := by
  have far : ∀ i : Fin 7, i.val ∈ [0, 1, src.val, dst.val] → i.val ≠ j := by
    rintro i hi rfl
    have ne : ∀ i' : Fin 7, i.val = i'.val → b.key i = b.key i' := fun i' e => congrArg b.key (Fin.ext e)
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with hi | hi | hi | hi
    · exact h0 (ne 0 hi)
    · exact h1 (ne 1 hi)
    · exact hs (ne src hi)
    · exact ht (ne dst hi)
  intro x hlo hx
  have no : ¬ b.inDirtySlots [0, 1, src.val, dst.val] x := fun ⟨i, hi, ndi, hxi⟩ =>
    inSlotFull_disjoint_of_ne c ms sg ix pid b.hB (Nat.lt_of_lt_of_le i.isLt b.hLen) hj (far i hi)
      (b.hNonDup i ndi) nd hx hxi
  refine frame x hlo fun h => no (h.elim (fun h => ?_) (fun ⟨i, hi, hn, hm⟩ => ?_))
  · obtain ⟨i, hi, hn, hm⟩ := b.inDirtyDataSlots_sub_inDirtySlots h
    exact ⟨i, List.mem_append_left [src.val, dst.val] hi, hn, hm⟩
  · exact ⟨i, List.mem_append_right [0, 1] hi, hn, hm⟩

/-- An account outside the four written slots stays, or it was writable without lamports and is removed. -/
theorem others_same (b : TxSlotBundle c ms sg ix pid 7) {src dst : Fin 7} {post : SvmState}
    (frame : FrameSlots b src dst b.sPre post) {k : Pubkey} (h0 : k ≠ b.key 0) (h1 : k ≠ b.key 1)
    (hs : k ≠ b.key src) (ht : k ≠ b.key dst) :
    (commitTx c ms sg post).accts k = c.accts k ∨
      (metaIsWritable ms k = true ∧ (c.acctOrEmpty k).lamports = 0 ∧ (commitTx c ms sg post).accts k = none) := by
  have h40 : (40 : UInt64).toNat = 40 := rfl
  have h72 : ABI.accLamportsOffset.toNat = 72 := rfl
  by_cases zero : (c.acctOrEmpty k).lamports = 0
  · cases w : metaIsWritable ms k with
    | false => exact .inl (commitTx_readOnly_eq c ms sg post w)
    | true =>
      obtain ⟨j, hj, rfl, nd, eq⟩ := commitTx_writable_slot c ms sg post w
      obtain ⟨lo, hi, _, _, _, hl, _⟩ := serializeTx_slot_info c ms sg ix pid b.hB hj nd
      have e := u64_add_toNat_noWrap (a := accPtr ACC_MEM_LO (txAccSpecs c ms sg) j)
        (b := ABI.accLamportsOffset) (by omega)
      have lam : post.readU64 (accPtr ACC_MEM_LO (txAccSpecs c ms sg) j + ABI.accLamportsOffset) = 0 := by
        refine (readU64_eq_of_mem_agree (s2 := b.sPre) (by omega) fun x hx => ?_).trans (hl.trans zero)
        obtain ⟨x1, x2⟩ := hx
        exact slot_same b frame hj nd h0 h1 hs ht x (by omega) ⟨by omega, by omega⟩
      refine .inr ⟨rfl, zero, ?_⟩
      rw [eq]
      simp [readChainAcctFromSlot, lam]
  · cases old : c.accts k with
    | none =>
      unfold Chain.acctOrEmpty at zero
      rw [old] at zero
      exact absurd rfl zero
    | some a =>
      have ha := lookup_eq old
      refine .inl (commitTx_acct_unchanged_of_mem_agree c ms sg ix pid post _ a b.hB old (fun _ => ha ▸ zero) ?_)
      rintro j hj rfl nd p x hx
      obtain ⟨lo, hi, -⟩ := serializeTx_slot_info c ms sg ix pid b.hB hj nd
      have hp : (accPtr ACC_MEM_LO (txAccSpecs c ms sg) j).toNat = p.toNat := rfl
      have e := u64_add_toNat_noWrap (a := p) (b := 40) (by omega)
      obtain ⟨x1, x2⟩ := hx
      rw [ha] at hi
      refine slot_same b frame hj nd h0 h1 hs ht x (by omega) ⟨by omega, ?_⟩
      rw [ha]
      omega

/-- After the payment (classic SPL Token): which data bytes of the two token accounts can differ. -/
theorem token_bytes {b : TxSlotBundle c ms sg ix pid 7} (nd : ∀ i, b.nonDup i = true)
    {src dst mint auth i : Fin 7} {s t : SvmState} {amount : UInt64} {dirty : List (Fin 7)}
    (e : TokenEffectGen b src dst mint auth amount s t) (pre : MemStackOr b.sPre s (TxCommitFrame.dirtyData b dirty))
    (clean : i ∉ dirty) (is : i = src ∨ i = dst) (ne : src ≠ dst) {hi : Nat}
    (tight : i = dst ∧ hi = 72 ∨ hi = 129 ∨ (b.acct src).splDelegateOpt = 0 ∧ hi = 72)
    {j : Nat} (hj : j < 165) (out : j < 64 ∨ hi ≤ j) :
    t.mem (b.dataPtr i.val + UInt64.ofNat j) = byteArrayRead (b.acct i).data j := by
  have size : (b.acct i).data.size = 165 := is.elim (fun h => h ▸ e.srcSize) (fun h => h ▸ e.dstSize)
  have sep := TxCommitFrame.slotDisjoint ne (nd src) (nd dst)
  unfold TxCommitFrame.SlotDisjoint at sep
  rw [e.srcSize, e.dstSize] at sep
  have hR : ABI.maxPermittedDataIncrease.toNat = 10240 := rfl
  have h64 : (64 : UInt64).toNat = 64 ∧ (65 : UInt64).toNat = 65 ∧ (8 : UInt64).toNat = 8 ∧
    ABI.accLamportsOffset.toNat = 72 := ⟨rfl, rfl, rfl, rfl⟩
  have room (k : Fin 7) : ACC_MEM_LO.toNat ≤ (b.slotPtr k.val).toNat ∧
      (b.slotPtr k.val).toNat + 88 + (b.acct k).data.size + 10240 < 2 ^ 64 :=
    ⟨(b.slot_info (nd k)).1, (b.slot_info (nd k)).2.1⟩
  have hsI := room src
  have hdI := room dst
  have iI := room i
  rw [e.srcSize] at hsI
  rw [e.dstSize] at hdI
  rw [size] at iI
  have dI := dataPtr_toNat_of_lt (a := b.slotPtr i.val) (by omega)
  have dS := dataPtr_toNat_of_lt (a := b.slotPtr src.val) (by omega)
  have dD := dataPtr_toNat_of_lt (a := b.slotPtr dst.val) (by omega)
  have aS := u64_add_toNat_noWrap (a := AccountView.dataPtr (b.slotPtr src.val)) (b := 64) (by omega)
  have aD := u64_add_toNat_noWrap (a := AccountView.dataPtr (b.slotPtr dst.val)) (b := 64) (by omega)
  have lS := u64_add_toNat_noWrap (a := b.slotPtr src.val) (b := ABI.accLamportsOffset) (by omega)
  have lD := u64_add_toNat_noWrap (a := b.slotPtr dst.val) (b := ABI.accLamportsOffset) (by omega)
  have fits : (AccountView.dataPtr (b.slotPtr i.val)).toNat + j < 2 ^ 64 := by omega
  have hx : (b.dataPtr i.val + UInt64.ofNat j).toNat = (b.slotPtr i.val).toNat + 88 + j :=
    (u64_add_ofNat_toNat_noWrap fits).trans
      (congrArg (· + j) dI)
  have same : t.mem (b.dataPtr i.val + UInt64.ofNat j) = s.mem (b.dataPtr i.val + UInt64.ofNat j) := by
    by_cases no : (b.acct src).splDelegateOpt = 0 ∧ hi = 72
    · refine e.spl.tight ((congrArg VaultTokenFields.delegateOpt e.srcRead).trans no.1) _ (by omega) ?_
      unfold SplTokenSpecs.SplTransferFootprintTight inSpan
      rcases is with rfl | rfl
      all_goals omega
    · refine e.spl.frame _ (by omega) ?_
      unfold SplTokenSpecs.SplTransferFootprintGen inSpan
      rcases is with rfl | rfl
      · have h129 : hi = 129 := by
          rcases tight with h | h | h
          · exact absurd h.1 ne
          · exact h
          · exact absurd h no
        omega
      · have h72 : 72 ≤ hi := by omega
        omega
  have kept := AgaveAuto.cleanSlot_unchanged pre (slotPrefix (i := i) (w := 253)) (nd i) clean
  have h253 : (253 : UInt64).toNat = 253 := rfl
  exact same.trans ((kept _ ⟨by omega, by omega⟩).symm.trans
    (serializeTx_slot_readU8 c ms sg ix pid b.hB (Nat.lt_of_lt_of_le i.isLt b.hLen) (b.hNonDup i (nd i)) j
      (Nat.lt_of_lt_of_eq hj size.symm)))

/-- One token account after the payment: only its balance (or also its allowance) differs. -/
theorem token_after {b : TxSlotBundle c ms sg ix pid 7} (nd : ∀ i, b.nonDup i = true)
    {src dst mint auth i : Fin 7} {s t : SvmState} {amount : UInt64} {dirty : List (Fin 7)}
    (e : TokenEffectGen b src dst mint auth amount s t) (pre : MemStackOr b.sPre s (TxCommitFrame.dirtyData b dirty))
    (clean : i ∉ dirty) (is : i = src ∨ i = dst) (ne : src ≠ dst) {hi : Nat}
    (tight : i = dst ∧ hi = 72 ∨ hi = 129 ∨ (b.acct src).splDelegateOpt = 0 ∧ hi = 72)
    (live : t.readU64 (b.slotPtr i.val + ABI.accLamportsOffset) ≠ 0) :
    Audit.OnlyBytes 64 hi (b.acct i) ((commitTx c ms sg t).acctOrEmpty (b.key i)) ∧
    ((commitTx c ms sg t).acctOrEmpty (b.key i)).splAmount = splBalance t (b.slotPtr i.val) := by
  have facts : (b.acct i).data.size = 165 ∧ metaIsWritable ms (b.key i) = true ∧
      accOwner t (b.slotPtr i.val) = (b.acct i).owner ∧
      t.readU64 (b.slotPtr i.val + ABI.accDataLenOffset) = 165 := by
    rcases is with rfl | rfl
    · exact ⟨e.srcSize, e.srcWritable, e.spl.srcOwner.trans e.srcOwner.symm, e.spl.srcLen⟩
    · exact ⟨e.dstSize, e.dstWritable, e.spl.dstOwner.trans e.dstOwner.symm, e.spl.dstLen⟩
  obtain ⟨size, w, own, len⟩ := facts
  have rd := TxCommitFrame.readback_of_fields ⟨nd i, w⟩ live own ((congrArg UInt64.toNat len).trans size.symm)
  refine ⟨⟨rd.owner_eq, rd.data_size_eq, fun native => ?_, fun j out => ?_⟩, ?_⟩
  · rw [rd.lamports_eq_read]
    have flow := e.spl.lamports e.distinct
    have pair := (e.spl.distinct e.distinct).2
    have fs : s.readU32 (AccountView.dataPtr (b.slotPtr src.val) + 109) = (b.acct src).splIsNative :=
      congrArg VaultTokenFields.nativeOpt e.srcRead
    have fd : s.readU32 (AccountView.dataPtr (b.slotPtr dst.val) + 109) = (b.acct dst).splIsNative :=
      congrArg VaultTokenFields.nativeOpt e.dstRead
    have zero : s.readU32 (AccountView.dataPtr (b.slotPtr src.val) + 109) = 0 := by
      rcases is with rfl | rfl
      · exact fs.trans native
      · rw [fd, native] at pair
        simpa using pair
    unfold SplTokenSpecs.SplTransferLamports SplTokenSpecs.TransferLamports at flow
    rw [zero, e.srcLam, e.dstLam] at flow
    rcases is with rfl | rfl
    · exact UInt64.toNat_inj.mp flow.1
    · exact UInt64.toNat_inj.mp flow.2
  · by_cases hj : j < 165
    · rw [rd.data_eq, byteArrayRead_readByteArray _ _ _ _ (Nat.lt_of_lt_of_eq hj size.symm)]
      exact token_bytes nd e pre clean is ne tight hj out
    · have o1 : ¬ j < (b.acct i).data.size := size.symm ▸ hj
      have o2 : ¬ j < ((commitTx c ms sg t).acctOrEmpty (b.key i)).data.size := rd.data_size_eq.symm ▸ o1
      unfold byteArrayRead
      rw [dite_eq_right o1, dite_eq_right o2]
  · unfold ChainAcct.splAmount splBalance
    have := rd.span_valid.2
    rw [rd.data_eq, byteArrayReadU64_readByteArray _ _ _ _ (by omega) (by omega)]
    rfl

end Percolator.Core.Proofs.CashFrame
