import Percolator.Verify.TypedGovUnlockLayout
import LeanSVM.Verify.SplTransferAuto
import LeanSVM.Verify.InputCpiSpecs

/-!
# Escrow Tail Geometry and Foreign-CPI Preservation

Establishes slot-cursor geometry for arbitrary `serializeTx` inputs (`AgaveTxBounds`) and proves
universal slot disjointness, `readChainAcctFromSlot` readback, and `sysInvokeSignedC` helper lemmas
used to prove preservation of `EscrowTail slotJ` across all 11 opcodes of `GovernanceModule.dispatch`.
-/

namespace Percolator.Verify.TypedGovEscrowCpiFrame

open LeanSVM LeanSVM.CPI LeanSVM.Verify LeanSVM.Verify.MathSpecs LeanSVM.Verify.SplTokenSpecs
open LeanSVM.Verify.SplTransferAuto LeanSVM.Verify.FrameAuto
open Percolator Percolator.GovernanceModule
open Percolator.Verify.TypedGovUnlockLayout

/-- The `dataLen` (8 bytes at `+80`) and 88-byte `VoteEscrow` payload (`+88..176`) of a slot. -/
def EscrowTail (slot : Ptr) (x : Ptr) : Prop :=
  slot.toNat + 80 ≤ x.toNat ∧ x.toNat < slot.toNat + 176

theorem escrowTail_ge_accLo {slot x : Ptr} (hLo : ACC_MEM_LO.toNat ≤ slot.toNat)
    (hx : EscrowTail slot x) : ACC_MEM_LO.toNat ≤ x.toNat := by
  unfold EscrowTail at hx
  omega

theorem escrowTail_ge_stackHi {slot x : Ptr} (hLo : ACC_MEM_LO.toNat ≤ slot.toNat)
    (hx : EscrowTail slot x) : STACK_MEM_HI.toNat ≤ x.toNat := by
  have hSt : STACK_MEM_HI.toNat ≤ ACC_MEM_LO.toNat := by decide
  have := escrowTail_ge_accLo hLo hx
  omega

theorem escrowTail_sub_inSlotFull {slot x : Ptr} (hx : EscrowTail slot x) :
    inSlotFull slot 88 x := by
  unfold inSlotFull inSpanNat EscrowTail at *
  omega

theorem parseIxOnly_slot0 {c : Chain} {metas : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray}
    {pid : Pubkey} (hB : AgaveTxBounds c metas sg ix)
    {n : UInt64} {a0 : AccountView} {ixS : LeanSVM.ByteSlice} {pidPtr : Ptr}
    (h : Input.parseIxOnly ACC_MEM_LO (serializeTx c metas sg ix pid) = .ok (n, a0, ixS, pidPtr)
      (serializeTx c metas sg ix pid)) :
    n = UInt64.ofNat metas.length ∧
    a0 = accPtr ACC_MEM_LO (txAccSpecs c metas sg) 0 ∧
    ixS.len = UInt64.ofNat ix.size ∧
    readPubkey (serializeTx c metas sg ix pid) pidPtr = pid := by
  have hv := serializeTx_valid_input_of_bounds c metas sg ix pid hB
  have hp := hv.parseIxOnly_valid
  rw [hp] at h
  cases h
  have hLen : (txAccSpecs c metas sg).length = metas.length := txAccSpecs_length c metas sg
  refine ⟨by rw [hLen], rfl, rfl, ?_⟩
  exact serializeTx_progId_eq c metas sg ix pid hB

theorem nextCursor_eq_slot {c : Chain} {metas : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray}
    {pid : Pubkey} (hB : AgaveTxBounds c metas sg ix)
    {k : Nat} (hk : k < metas.length) {aNext : AccountView}
    (h : AccountView.nextCursor (accPtr ACC_MEM_LO (txAccSpecs c metas sg) k)
      (serializeTx c metas sg ix pid) = .ok aNext (serializeTx c metas sg ix pid)) :
    aNext = accPtr ACC_MEM_LO (txAccSpecs c metas sg) (k + 1) := by
  have hv := serializeTx_valid_input_of_bounds c metas sg ix pid hB
  have hAt := hv.nextCursor_at (k := k) ((txAccSpecs_length c metas sg).symm ▸ hk)
  rw [hAt] at h
  exact (SvmStep.ok.inj h).1.symm

theorem nonDup_of_mem_marker {c : Chain} {metas : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray}
    {pid : Pubkey} (hB : AgaveTxBounds c metas sg ix)
    {k : Nat} (hk : k < metas.length)
    (hMk : (serializeTx c metas sg ix pid).mem (accPtr ACC_MEM_LO (txAccSpecs c metas sg) k) =
      ABI.nonDupMarker) :
    ((txAccSpecs c metas sg)[k]'((txAccSpecs_length c metas sg).symm ▸ hk)).isDup = false := by
  have hv := serializeTx_valid_input_of_bounds c metas sg ix pid hB
  have hk' : k < (txAccSpecs c metas sg).length := (txAccSpecs_length c metas sg).symm ▸ hk
  have hSlot := hv.slotsValid k hk'
  cases hDup : ((txAccSpecs c metas sg)[k]'hk').isDup with
  | false => rfl
  | true =>
    unfold ValidAccSlot at hSlot
    simp only [hDup, ↓reduceIte] at hSlot
    exact absurd (hSlot.1.symm.trans hMk) hSlot.2

theorem nonDup_slot_disj_escrowTail {c : Chain} {metas : List TxAccMeta} {sg : List Pubkey}
    {ix : ByteArray} {pid : Pubkey} (hB : AgaveTxBounds c metas sg ix)
    {i j : Nat} (hi : i < metas.length) (hj : j < metas.length) (hne : i ≠ j)
    (hndi : ((txAccSpecs c metas sg)[i]'((txAccSpecs_length c metas sg).symm ▸ hi)).isDup = false)
    (hndj : ((txAccSpecs c metas sg)[j]'((txAccSpecs_length c metas sg).symm ▸ hj)).isDup = false)
    (hSzJ : (c.acctOrEmpty (metas[j]'hj).key).data.size = 88)
    {x : Ptr} (hx : EscrowTail (accPtr ACC_MEM_LO (txAccSpecs c metas sg) j) x) :
    ¬ inSlotFull (accPtr ACC_MEM_LO (txAccSpecs c metas sg) i)
        (c.acctOrEmpty (metas[i]'hi).key).data.size x := by
  have hFullJ : inSlotFull (accPtr ACC_MEM_LO (txAccSpecs c metas sg) j)
      (c.acctOrEmpty (metas[j]'hj).key).data.size x := by
    rw [hSzJ]
    exact escrowTail_sub_inSlotFull hx
  exact inSlotFull_disjoint_of_ne c metas sg ix pid hB hi hj hne hndi hndj hFullJ

theorem nonDup_span_disj_escrowTail {c : Chain} {metas : List TxAccMeta} {sg : List Pubkey}
    {ix : ByteArray} {pid : Pubkey} (hB : AgaveTxBounds c metas sg ix)
    {i j : Nat} (hi : i < metas.length) (hj : j < metas.length) (hne : i ≠ j)
    (hndi : ((txAccSpecs c metas sg)[i]'((txAccSpecs_length c metas sg).symm ▸ hi)).isDup = false)
    (hndj : ((txAccSpecs c metas sg)[j]'((txAccSpecs_length c metas sg).symm ▸ hj)).isDup = false)
    (hSzJ : (c.acctOrEmpty (metas[j]'hj).key).data.size = 88)
    {w : UInt64} (hw : w.toNat ≤ 88 + (c.acctOrEmpty (metas[i]'hi).key).data.size)
    {x : Ptr} (hx : EscrowTail (accPtr ACC_MEM_LO (txAccSpecs c metas sg) j) x) :
    ¬ inSpan (accPtr ACC_MEM_LO (txAccSpecs c metas sg) i) w x := by
  intro hIn
  have hNotFull := nonDup_slot_disj_escrowTail (pid := pid) hB hi hj hne hndi hndj hSzJ hx
  unfold inSpan at hIn
  unfold inSlotFull inSpanNat at hNotFull
  exact hNotFull ⟨hIn.1, by omega⟩

theorem nonDup_data_disj_escrowTail {c : Chain} {metas : List TxAccMeta} {sg : List Pubkey}
    {ix : ByteArray} {pid : Pubkey} (hB : AgaveTxBounds c metas sg ix)
    {i j : Nat} (hi : i < metas.length) (hj : j < metas.length) (hne : i ≠ j)
    (hndi : ((txAccSpecs c metas sg)[i]'((txAccSpecs_length c metas sg).symm ▸ hi)).isDup = false)
    (hndj : ((txAccSpecs c metas sg)[j]'((txAccSpecs_length c metas sg).symm ▸ hj)).isDup = false)
    (hSzJ : (c.acctOrEmpty (metas[j]'hj).key).data.size = 88)
    {sz : UInt64} (hSzI : sz.toNat ≤ (c.acctOrEmpty (metas[i]'hi).key).data.size)
    {x : Ptr} (hx : EscrowTail (accPtr ACC_MEM_LO (txAccSpecs c metas sg) j) x) :
    ¬ inSpan (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas sg) i)) sz x := by
  intro hIn
  have hInfoI := serializeTx_slot_info c metas sg ix pid hB hi hndi
  have hHi := hInfoI.2.1
  have hPD := dataPtr_toNat_of_lt (a := accPtr ACC_MEM_LO (txAccSpecs c metas sg) i) (by omega)
  have hNotFull := nonDup_slot_disj_escrowTail (pid := pid) hB hi hj hne hndi hndj hSzJ hx
  unfold inSpan at hIn
  unfold inSlotFull inSpanNat at hNotFull
  rw [hPD] at hIn
  exact hNotFull ⟨by omega, by omega⟩

theorem nonDup_header_range_disj_escrowTail {c : Chain} {metas : List TxAccMeta} {sg : List Pubkey}
    {ix : ByteArray} {pid : Pubkey} (hB : AgaveTxBounds c metas sg ix)
    {i j : Nat} (hi : i < metas.length) (hj : j < metas.length)
    (hndi : ((txAccSpecs c metas sg)[i]'((txAccSpecs_length c metas sg).symm ▸ hi)).isDup = false)
    (hndj : ((txAccSpecs c metas sg)[j]'((txAccSpecs_length c metas sg).symm ▸ hj)).isDup = false)
    (hSzJ : (c.acctOrEmpty (metas[j]'hj).key).data.size = 88)
    {off w : UInt64} (hFit : off.toNat + w.toNat ≤ 80)
    {x : Ptr} (hx : EscrowTail (accPtr ACC_MEM_LO (txAccSpecs c metas sg) j) x) :
    ¬ inSpan (accPtr ACC_MEM_LO (txAccSpecs c metas sg) i + off) w x := by
  intro hIn
  have hInfoI := serializeTx_slot_info c metas sg ix pid hB hi hndi
  have hHi := hInfoI.2.1
  have hAdd : (accPtr ACC_MEM_LO (txAccSpecs c metas sg) i + off).toNat =
      (accPtr ACC_MEM_LO (txAccSpecs c metas sg) i).toNat + off.toNat :=
    u64_add_toNat_noWrap (by omega)
  unfold inSpan at hIn
  rw [hAdd] at hIn
  by_cases hEq : i = j
  · subst hEq
    unfold EscrowTail at hx
    omega
  · have hNotFull := nonDup_slot_disj_escrowTail (pid := pid) hB hi hj hEq hndi hndj hSzJ hx
    unfold inSlotFull inSpanNat at hNotFull
    exact hNotFull ⟨by omega, by omega⟩

theorem escrowTail_preserves_data {c : Chain} {metas : List TxAccMeta} {sg : List Pubkey}
    {ix : ByteArray} {pid : Pubkey} (hB : AgaveTxBounds c metas sg ix)
    {j : Nat} (hj : j < metas.length)
    (hndj : ((txAccSpecs c metas sg)[j]'((txAccSpecs_length c metas sg).symm ▸ hj)).isDup = false)
    {k : Pubkey} (hkj : (metas[j]'hj).key = k)
    (hSz : (c.acctOrEmpty k).data.size = 88)
    {sPost : SvmState} (exec : Bool)
    (hTail : ∀ x, EscrowTail (accPtr ACC_MEM_LO (txAccSpecs c metas sg) j) x →
      sPost.mem x = (serializeTx c metas sg ix pid).mem x) :
    (readChainAcctFromSlot sPost k (accPtr ACC_MEM_LO (txAccSpecs c metas sg) j) exec).data =
      (c.acctOrEmpty k).data := by
  have hInfo := serializeTx_slot_info c metas sg ix pid hB hj hndj
  have hSz' : (c.acctOrEmpty (metas[j]'hj).key).data.size = 88 := hkj.symm ▸ hSz
  have hHi : (accPtr ACC_MEM_LO (txAccSpecs c metas sg) j).toNat + 88 +
      (c.acctOrEmpty (metas[j]'hj).key).data.size + ABI.maxPermittedDataIncrease.toNat < 2 ^ 64 :=
    hInfo.2.1
  have hLenNW : (accPtr ACC_MEM_LO (txAccSpecs c metas sg) j + ABI.accDataLenOffset).toNat =
      (accPtr ACC_MEM_LO (txAccSpecs c metas sg) j).toNat + 80 := by
    have h80 : ABI.accDataLenOffset.toNat = 80 := rfl
    rw [u64_add_toNat_noWrap (by omega), h80]
  have hLenEq : sPost.readU64 (accPtr ACC_MEM_LO (txAccSpecs c metas sg) j + ABI.accDataLenOffset) = 88 := by
    have h8 : (8 : UInt64).toNat = 8 := rfl
    have hSame := readU64_eq_of_memEqRange (s1 := sPost) (s2 := serializeTx c metas sg ix pid)
      (a := accPtr ACC_MEM_LO (txAccSpecs c metas sg) j + ABI.accDataLenOffset)
      (by omega) (fun x hx => by
        rcases hx with ⟨hx1, hx2⟩
        exact hTail x ⟨by omega, by omega⟩)
    have hPre := hInfo.2.2.2.2.2.2.1
    rw [hSz'] at hPre
    exact hSame.trans hPre
  have hNewSz : (readChainAcctFromSlot sPost k (accPtr ACC_MEM_LO (txAccSpecs c metas sg) j) exec).data.size =
      (c.acctOrEmpty k).data.size := by
    rw [readChainAcctFromSlot_size, hLenEq, hSz]
    rfl
  apply ByteArray.ext
  apply Array.ext
  · exact hNewSz
  · intro idx h1 h2
    have hSzD : (c.acctOrEmpty k).data.data.size = 88 := hSz
    have hLt88 : idx < 88 := by omega
    have hB1 : byteArrayRead (readChainAcctFromSlot sPost k
        (accPtr ACC_MEM_LO (txAccSpecs c metas sg) j) exec).data idx =
        sPost.mem (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas sg) j) + UInt64.ofNat idx) :=
      readChainAcctFromSlot_byte sPost k (accPtr ACC_MEM_LO (txAccSpecs c metas sg) j) exec idx
        (by
          rw [hLenEq]
          exact hLt88)
    have hPD := dataPtr_toNat_of_lt (a := accPtr ACC_MEM_LO (txAccSpecs c metas sg) j) (by omega)
    have hAdd : (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas sg) j) + UInt64.ofNat idx).toNat =
        (accPtr ACC_MEM_LO (txAccSpecs c metas sg) j).toNat + 88 + idx := by
      rw [u64_add_ofNat_toNat_noWrap (by omega), hPD]
    have hMemEq := hTail (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas sg) j) + UInt64.ofNat idx)
      ⟨by omega, by omega⟩
    have hPreB := hInfo.2.2.2.2.2.2.2.2.2 idx (by omega)
    have hB2 : byteArrayRead (c.acctOrEmpty k).data idx =
        (serializeTx c metas sg ix pid).mem
          (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas sg) j) + UInt64.ofNat idx) := by
      have := hPreB.symm
      simpa [hkj] using this
    have hEq := hB1.trans (hMemEq.trans hB2.symm)
    unfold byteArrayRead at hEq
    have h1' : idx < (readChainAcctFromSlot sPost k (accPtr ACC_MEM_LO (txAccSpecs c metas sg) j) exec).data.size := h1
    have h2' : idx < (c.acctOrEmpty k).data.size := h2
    simp only [h1', h2', ↓reduceDIte] at hEq
    exact hEq

theorem escrowTail_read_from_slot {c : Chain} {metas : List TxAccMeta} {sg : List Pubkey}
    {ix : ByteArray} {pid : Pubkey} (hB : AgaveTxBounds c metas sg ix)
    {j : Nat} (hj : j < metas.length)
    (hndj : ((txAccSpecs c metas sg)[j]'((txAccSpecs_length c metas sg).symm ▸ hj)).isDup = false)
    {k : Pubkey} {sPost : SvmState} (exec : Bool)
    (hLen : sPost.readU64 (accPtr ACC_MEM_LO (txAccSpecs c metas sg) j + ABI.accDataLenOffset) = 88) :
    VoteEscrow.readBytes
        (readChainAcctFromSlot sPost k (accPtr ACC_MEM_LO (txAccSpecs c metas sg) j) exec).data =
      VoteEscrow.read sPost (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas sg) j)) := by
  have hInfo := serializeTx_slot_info c metas sg ix pid hB hj hndj
  have hLo : ACC_MEM_LO.toNat ≤ (accPtr ACC_MEM_LO (txAccSpecs c metas sg) j).toNat := hInfo.1
  have hHi : (accPtr ACC_MEM_LO (txAccSpecs c metas sg) j).toNat + 88 +
      (c.acctOrEmpty (metas[j]'hj).key).data.size + ABI.maxPermittedDataIncrease.toNat < 2 ^ 64 :=
    hInfo.2.1
  have hPad : ABI.maxPermittedDataIncrease.toNat = 10240 := rfl
  have hPD := dataPtr_toNat_of_lt (a := accPtr ACC_MEM_LO (txAccSpecs c metas sg) j) (by omega)
  have hSt : STACK_MEM_HI.toNat ≤ ACC_MEM_LO.toNat := by decide
  have hSp : SpanValid (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas sg) j)) VoteEscrow.size := by
    have h88 : VoteEscrow.size.toNat = 88 := rfl
    exact ⟨by omega, by omega⟩
  let codec : TypedStructCodec VoteEscrow := svm_codec VoteEscrow
  have hCsz : codec.size.toNat = 88 := rfl
  exact codec.readBytes_eq hSp fun idx hidx =>
    readChainAcctFromSlot_byte sPost k (accPtr ACC_MEM_LO (txAccSpecs c metas sg) j) exec idx (by
      rw [hLen]
      have h88u : (88 : UInt64).toNat = 88 := rfl
      omega)

theorem sysInvokeSignedC_ok_elim {ixPtr infosPtr infosLen seedsPtr seedsLen : UInt64}
    {s s' : SvmState} {rc : UInt64}
    (hStep : sysInvokeSignedC ixPtr infosPtr infosLen seedsPtr seedsLen s = .ok rc s') :
    let inv := decodeCpiInvocation s.mem ixPtr infosPtr infosLen seedsPtr seedsLen
      s.callerProgramId s.txDataAllocated s.callerSlotPrivileges
      s.slot s.epochStartTimestamp s.epoch s.leaderScheduleEpoch
      s.unixTimestamp s.rent s.callerSlotOrigDataLens
    (s.cpiHandler s.mem inv).1 = 0 ∧
    (∀ x, (s.cpiHandler s.mem inv).2 x = s.mem x → s'.mem x = s.mem x) := by
  unfold sysInvokeSignedC at hStep
  split at hStep
  · cases hStep
  · dsimp only at hStep
    split at hStep
    · cases hStep
    · split at hStep
      · cases hStep
      · split at hStep
        · cases hStep
        · rename_i hRc0
          split at hStep
          · cases hStep
          · split at hStep
            · cases hStep
            · split at hStep
              · cases hStep
              · cases hStep
                refine ⟨beq_iff_eq.mp (by simpa using hRc0), fun x hx => ?_⟩
                dsimp only at hx ⊢
                split
                · exact hx
                · rfl

end Percolator.Verify.TypedGovEscrowCpiFrame

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedGovEscrowCpiFrame."
