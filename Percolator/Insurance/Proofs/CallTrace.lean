import LeanSVM.Verify.DslBoundCpiExt
import LeanSVM.Verify.LinkedCpiAuto

/-!
# Percolator.Insurance.Proofs.CallTrace

What a call left behind can still be read after the callee finished: the callee cannot overwrite the account list,
the instruction bytes or any account key. Generic, for every bound call without a signer seed.
-/
set_option autoImplicit false

namespace Percolator.Insurance.Proofs.CallTrace

open LeanSVM LeanSVM.Verify LeanSVM.Verify.CpiInvokeAuto LeanSVM.Verify.DslBoundCpiExt
open LeanSVM.Verify.DslCpiBind LeanSVM.Verify.DslCpiEffect LeanSVM.Verify.MathSpecs
open LeanSVM.Verify.LinkedCpiAuto

theorem span_of_sub_lt {x p k : UInt64} (hNW : p.toNat + k.toNat ≤ 2 ^ 64) (h : x - p < k) :
    p.toNat ≤ x.toNat ∧ x.toNat < p.toNat + k.toNat := by
  have hLt := UInt64.lt_iff_toNat_lt.mp h
  rw [UInt64.toNat_sub] at hLt
  have := x.toNat_lt
  have := p.toNat_lt
  omega

theorem info_of_mem {s : SvmState} {info : CpiAccountInfo} (p : Ptr) (views : List AccountView)
    (bound : p.toNat + 56 * views.length ≤ STACK_MEM_HI.toNat) (member : info ∈ expectedCpiInfosList s p views) :
    ∃ a ∈ views, info = expectedCpiInfo s info.infoPtr a ∧ p.toNat ≤ info.infoPtr.toNat ∧
      info.infoPtr.toNat + 56 ≤ p.toNat + 56 * views.length := by
  induction views generalizing p with
  | nil => contradiction
  | cons a rest ih =>
    simp only [List.length_cons, Nat.mul_succ] at bound ⊢
    have limit : STACK_MEM_HI.toNat < 2 ^ 64 := by decide
    have h56 : (56 : UInt64).toNat = 56 := rfl
    rcases List.mem_cons.mp member with rfl | tail
    · refine ⟨a, List.mem_cons_self, rfl, ?_⟩
      dsimp only [expectedCpiInfo]
      omega
    · have addr : (p + 56).toNat = p.toNat + 56 := u64_add_toNat_noWrap (by omega)
      obtain ⟨b, hb, fields, lo, hi⟩ := ih (p + 56) (by omega) tail
      exact ⟨b, List.mem_cons_of_mem _ hb, fields, by omega, by omega⟩

/-- A callee writes only into the info array and behind the key of each passed account. -/
theorem unwritten {s u t : SvmState} {call : CpiCallArgs} {program : AccountView} {ix : LeanSVM.ByteSlice}
    {entries : List MetaEntry} {views : List AccountView} (wire : CpiInvokeSpec s u call program ix entries views)
    (signed : SignedCpiCallSpec call u t)
    (span : ∀ a ∈ views, a.toNat + 88 + (s.readU64 (a + ABI.accDataLenOffset)).toNat +
      MAX_PERMITTED_DATA_INCREASE.toNat < 2 ^ 64)
    {x : Ptr} (offInfos : x.toNat < call.infosPtr.toNat ∨ call.infosPtr.toNat + 56 * views.length ≤ x.toNat)
    (offViews : ∀ a ∈ views, x.toNat < a.toNat + 40 ∨ a.toNat + 88 +
      (s.readU64 (a + ABI.accDataLenOffset)).toNat + MAX_PERMITTED_DATA_INCREASE.toNat ≤ x.toNat) :
    t.mem x = u.mem x := by
  refine (signed.writeback x).trans (ite_eq_right fun hw => ?_)
  obtain ⟨info, hMem, hAllowed⟩ := List.any_eq_true.mp hw
  have hMem' := cpiActiveInfos_mem hMem
  rw [wire.infos] at hMem'
  obtain ⟨a, ha, hInfo, hLo, hHi⟩ := info_of_mem _ views wire.infosEnd hMem'
  have hSpan := span a ha
  have hOff := offViews a ha
  have hEnd := wire.infosEnd
  have hStack : STACK_MEM_HI.toNat < 2 ^ 64 := by decide
  have field {k : UInt64} (hk : k.toNat ≤ 88) : (a + k).toNat = a.toNat + k.toNat := u64_add_toNat_noWrap (by omega)
  have hLam : info.lamportsPtr = a + 72 := congrArg CpiAccountInfo.lamportsPtr hInfo
  have hOwn : info.ownerPtr = a + 40 := congrArg CpiAccountInfo.ownerPtr hInfo
  have hDat : info.dataPtr = a + 88 := congrArg CpiAccountInfo.dataPtr hInfo
  have hLen : info.dataLen = s.readU64 (a + ABI.accDataLenOffset) := congrArg CpiAccountInfo.dataLen hInfo
  have h40 := field (k := 40) (by decide)
  have h72 := field (k := 72) (by decide)
  have h80 := field (k := 80) (by decide)
  have h88 := field (k := 88) (by decide)
  have h16 : (info.infoPtr + 16).toNat = info.infoPtr.toNat + 16 :=
    u64_add_toNat_noWrap (by
      have : (16 : UInt64).toNat = 16 := rfl
      omega)
  have hLen80 : info.lamportsPtr + 8 = a + 80 := by
    rw [hLam, u64_add_assoc]
    rfl
  have hMax (n : UInt64) : (cpiWritebackDataLen info.dataLen n).toNat ≤
      (s.readU64 (a + ABI.accDataLenOffset)).toNat + MAX_PERMITTED_DATA_INCREASE.toNat := by
    have hSum : (info.dataLen + MAX_PERMITTED_DATA_INCREASE).toNat =
        info.dataLen.toNat + MAX_PERMITTED_DATA_INCREASE.toNat := u64_add_toNat_noWrap (by
      rw [hLen]
      omega)
    have := UInt64.le_iff_toNat_le.mp (cpiWritebackDataLen_le (newLen := n)
      (UInt64.le_iff_toNat_le.mpr (by omega : info.dataLen.toNat ≤ (info.dataLen + MAX_PERMITTED_DATA_INCREASE).toNat)))
    rw [hSum, hLen] at this
    rw [hLen]
    exact this
  unfold cpiAccountWritable cpiWriteWindowOf at hAllowed
  split at hAllowed
  · cases hAllowed
  · next w hEq =>
    split at hEq
    · cases hEq
    · cases hEq
      simp only [CpiWriteWindow.contains, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hAllowed
      have n8 : (8 : UInt64).toNat = 8 := rfl
      have n16 : (16 : UInt64).toNat = 16 := rfl
      have n32 : (32 : UInt64).toNat = 32 := rfl
      have n40 : (40 : UInt64).toNat = 40 := rfl
      have n72 : (72 : UInt64).toNat = 72 := rfl
      have n80 : (80 : UInt64).toNat = 80 := rfl
      have n88 : (88 : UInt64).toNat = 88 := rfl
      rcases hAllowed with ⟨_, h⟩ | ⟨_, ((h | h) | h) | h⟩
      · rw [hLam] at h
        have := span_of_sub_lt (by omega) h
        omega
      · rw [hOwn] at h
        have := span_of_sub_lt (by omega) h
        omega
      · have := span_of_sub_lt (by omega) h
        omega
      · rw [hLen80] at h
        have := span_of_sub_lt (by omega) h
        omega
      · rw [hDat] at h
        have hCap {p : Prop} [Decidable p] {n : UInt64} : (if p then cpiWritebackDataLen info.dataLen n else 0).toNat ≤
            (s.readU64 (a + ABI.accDataLenOffset)).toNat + MAX_PERMITTED_DATA_INCREASE.toNat := by
          split
          · exact hMax _
          · exact Nat.zero_le _
        have hIn := span_of_sub_lt (Nat.le_trans (Nat.add_le_add_left hCap _) (by omega)) h
        have := Nat.lt_of_lt_of_le hIn.2 (Nat.add_le_add_left hCap _)
        omega

/-- The account list lies right behind the 40-byte instruction header. -/
theorem metas_at {s u : SvmState} {call : CpiCallArgs} {program : AccountView} {ix : LeanSVM.ByteSlice}
    {entries : List MetaEntry} {views : List AccountView} (bound : call.ixPtr.toNat + 40 ≤ STACK_MEM_HI.toNat)
    (run : marshal call program ix entries views s = .ok () u) :
    (call.inv u).metasPtr = call.ixPtr + 40 ∧ (call.inv u).metasLen = UInt64.ofNat entries.length := by
  unfold marshal at run
  obtain ⟨_, _, _, run⟩ := (bind_ok_iff ..).mp run
  obtain ⟨_, _, _, run⟩ := (bind_ok_iff ..).mp run
  obtain ⟨_, _, hPtr, hLen, _⟩ := IxHdrReady.of_write bound run
  exact ⟨(memReadU64_eq_readU64 ..).trans hPtr, (memReadU64_eq_readU64 ..).trans hLen⟩

theorem bind_ok_eq {α β : Type} {m : SolanaM α} {k : α → SolanaM β} {s s' : SvmState} {v : α} (h : m s = .ok v s') :
    (m >>= k) s = k v s' := by
  simp only [Bind.bind, SolanaM.bind, h]

theorem emit_seq (ix : IxBytes) (buf off : UInt64) (done : SolanaM Unit) (s : SvmState) :
    ix.emit buf off done s = (ix.emit buf off (pure ()) >>= fun _ => done) s := by
  rw [ix.valid, ix.valid]
  induction ix.atoms generalizing off s with
  | nil => rfl
  | cons x xs ih =>
    simp only [writeIxAtoms, Bind.bind, SolanaM.bind]
    split
    · exact ih ..
    · rfl

theorem emit_free (ix : IxBytes) (buf off : UInt64) : SwapCpiFree (ix.emit buf off (pure ())) := by
  rw [ix.valid]
  induction ix.atoms generalizing off with
  | nil => exact SwapCpiFree.pure ()
  | cons x xs ih =>
    refine SwapCpiFree.bind ?_ fun _ => ih _
    cases x with
    | u8 v => exact SwapCpiFree.storeU8 _ _ _
    | u16 v => exact SwapCpiFree.storeU16 _ _ _
    | u32 v => exact SwapCpiFree.storeU32 _ _ _
    | u64 v => exact SwapCpiFree.storeU64 _ _ _

theorem marshal_free (call : CpiCallArgs) (program : AccountView) (ix : LeanSVM.ByteSlice) (entries : List MetaEntry)
    (views : List AccountView) : SwapCpiFree (marshal call program ix entries views) :=
  SwapCpiFree.bind (SwapCpiFree.writeInfosList _ _) fun _ => SwapCpiFree.bind (SwapCpiFree.writeMetasList _ _) fun _ =>
    SwapCpiFree.writeInstruction _ _ _ _ _ _

variable {ι : Type} {target : TargetKey ι} {reserve ixReserve : UInt64} {s t : SvmState} {program : AccountView}
  {ix : IxBytes} {entries : BoundEntries ι} {p : Query.Cursor ι} {err : UInt64}

/-- The three stages of an unsigned bound call: after the instruction bytes (`m`), before the syscall (`u`), after. -/
structure Stages (target : TargetKey ι) (reserve ixReserve : UInt64) (program : AccountView) (ix : IxBytes)
    (entries : BoundEntries ι) (p : Query.Cursor ι) (s m u t : SvmState) (call : CpiCallArgs) : Prop where
  pinned : accKey s program = target.read s p
  sp : m.stackSp = s.stackSp - ixReserve
  bytes : memReadBytes m.mem (s.stackSp - ixReserve) ix.byteLen = ix.toBytes
  above : ∀ x : Ptr, s.stackSp.toNat ≤ x.toNat → m.mem x = s.mem x
  trace : m.cpiTrace = s.cpiTrace
  wire : CpiInvokeSpec m u call program ⟨s.stackSp - ixReserve, UInt64.ofNat ix.byteLen⟩
    (toMetaEntries p entries.list) (toAccountViews p entries.list)
  signed : SignedCpiCallSpec call u t
  frame : AccountFrameAuto.StepFrame (writableByte call u) reserve.toNat m t
  infosAt : call.infosPtr = s.stackSp - ixReserve - reserve + UInt64.ofNat (40 + 16 * entries.list.length)
  infosLen : call.infosLen = UInt64.ofNat entries.list.length
  metasAt : (call.inv u).metasPtr = s.stackSp - ixReserve - reserve + 40
  metasLen : (call.inv u).metasLen = UInt64.ofNat entries.list.length
  linkedBefore : m.linkedCalleeProgs = s.linkedCalleeProgs
  linked : u.linkedCalleeProgs = s.linkedCalleeProgs
  handler : u.cpiHandler = s.cpiHandler
  privileges : u.callerSlotPrivileges = s.callerSlotPrivileges
  resume : ∀ cpi linked err t', CpiStep call 0 (swapCpi cpi linked u) t' →
    invokeBoundExt target reserve ixReserve program ix entries none p err (swapCpi cpi linked s) = .ok () t'

theorem invoke_resumed {u : SvmState} {ixS : LeanSVM.ByteSlice} {es : List MetaEntry} {vs : List AccountView}
    (hResAl : ((reserve + 7) &&& 0xfffffffffffffff8) = reserve)
    (hMar : marshal (callArgs (s.stackSp - reserve) es vs 0 0) program ixS es vs
      { s with stackSp := s.stackSp - reserve } = .ok () u)
    (hStep : CpiStep (callArgs (s.stackSp - reserve) es vs 0 0) 0 u t) :
    invokeSigned reserve program ixS es vs 0 0 s = .ok () t := by
  unfold invokeSigned
  rw [bind_ok_eq (stackAlloc_ok_ext s reserve hResAl), bind_ok_eq hMar]
  unfold CpiStep at hStep
  exact (bind_ok_eq (k := fun rc => SolanaM.require (rc == 0) rc) hStep).trans rfl

/-- The same call from its parts: the pinned program, the bytes written (`m`), the tables written (`u`), the syscall. -/
theorem call_resumed {m u : SvmState} (hIxAl : ((ixReserve + 7) &&& 0xfffffffffffffff8) = ixReserve)
    (hResAl : ((reserve + 7) &&& 0xfffffffffffffff8) = reserve) (hKey : accKey s program = target.read s p)
    (hEmit : ix.emit (s.stackSp - ixReserve) 0 (pure ()) { s with stackSp := s.stackSp - ixReserve } = .ok () m)
    (hMar : marshal (callArgs (m.stackSp - reserve) (toMetaEntries p entries.list) (toAccountViews p entries.list) 0 0)
      program ⟨s.stackSp - ixReserve, ix.len⟩ (toMetaEntries p entries.list) (toAccountViews p entries.list)
      { m with stackSp := m.stackSp - reserve } = .ok () u)
    (hStep : CpiStep (callArgs (m.stackSp - reserve) (toMetaEntries p entries.list) (toAccountViews p entries.list)
      0 0) 0 u t) : invokeBoundExt target reserve ixReserve program ix entries none p err s = .ok () t := by
  unfold invokeBoundExt
  rw [bind_ok_eq ((requireProgTarget_ok_iff ..).mpr ⟨rfl, hKey⟩), bind_ok_eq (stackAlloc_ok_ext s ixReserve hIxAl)]
  refine ((emit_seq ..).trans (bind_ok_eq hEmit)).trans ?_
  exact (congrFun (invokeBody_eq_invokeSigned reserve program (s.stackSp - ixReserve) ix.len entries 0 0 p) m).trans
    (invoke_resumed hResAl hMar hStep)

theorem stages (hIxAl : ((ixReserve + 7) &&& 0xfffffffffffffff8) = ixReserve)
    (hIxFit : ix.byteLen ≤ ixReserve.toNat) (hResAl : ((reserve + 7) &&& 0xfffffffffffffff8) = reserve)
    (hResFit : 40 + 72 * entries.list.length ≤ reserve.toNat)
    (hRoom : STACK_MEM_LO.toNat + ixReserve.toNat + reserve.toNat ≤ s.stackSp.toNat ∧
      s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (hHeaders : ∀ e ∈ entries.list, ACC_MEM_LO.toNat ≤ (p.slot e.1).toNat ∧ (p.slot e.1).toNat + 88 ≤ 2 ^ 64)
    (hRun : invokeBoundExt target reserve ixReserve program ix entries none p err s = .ok () t) :
    ∃ m u call, Stages target reserve ixReserve program ix entries p s m u t call := by
  have hHiLt : STACK_MEM_HI.toNat < 2 ^ 64 := by decide
  have hIxSp : (s.stackSp - ixReserve).toNat = s.stackSp.toNat - ixReserve.toNat :=
    UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by omega))
  unfold invokeBoundExt at hRun
  obtain ⟨⟨⟩, s0, hPin, hRest⟩ := (bind_ok_iff ..).mp hRun
  obtain ⟨rfl, hKey⟩ := (requireProgTarget_ok_iff ..).mp hPin
  simp only [Bind.bind, SolanaM.bind, stackAlloc_ok_ext s0 ixReserve hIxAl] at hRest
  obtain ⟨s1, hW, hBytes, hFrame, hSp, hHan, _, hTr, hPriv, _, hLnk, _⟩ := IxBytes.write_spec (s0.stackSp - ixReserve)
    0 ix (pure ())
    { s0 with stackSp := s0.stackSp - ixReserve } (by
      rw [u64_add_0, hIxSp]
      omega) (by
      change 0 + ix.byteLen < 2 ^ 64
      omega)
  have hW : ix.emit (s0.stackSp - ixReserve) 0 (pure ()) { s0 with stackSp := s0.stackSp - ixReserve } =
    .ok () s1 := hW
  have hBody := ((emit_seq ..).trans (bind_ok_eq hW)).symm.trans hRest
  have hInv : invokeSigned reserve program ⟨s0.stackSp - ixReserve, UInt64.ofNat ix.byteLen⟩
      (toMetaEntries p entries.list) (toAccountViews p entries.list) 0 0 s1 = .ok () t := by
    dsimp only [IxBytes.byteLen]
    rw [← ix.lenEq]
    exact (congrFun (invokeBody_eq_invokeSigned reserve program (s0.stackSp - ixReserve) ix.len entries 0 0 p)
      s1).symm.trans hBody
  have hSp' : s1.stackSp = s0.stackSp - ixReserve := hSp
  have hBuf : (s0.stackSp - ixReserve - reserve).toNat = s0.stackSp.toNat - ixReserve.toNat - reserve.toNat := by
    rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by omega)), hIxSp]
  obtain ⟨u, hMar, wire, signed, frame⟩ := invokeSigned_spec hResAl (by
      simp only [toMetaEntries, toAccountViews, List.length_map]
      omega) (by
      unfold StackRoom
      rw [hSp']
      exact ⟨by omega, by omega⟩) (by
      intro a ha
      obtain ⟨e, he, rfl⟩ := List.mem_map.mp ha
      exact hHeaders e he) hInv
  obtain ⟨hPtr, hLen⟩ := metas_at (by
    dsimp only [callArgs]
    rw [hSp']
    omega) hMar
  refine ⟨s1, u, callArgs (s1.stackSp - reserve) (toMetaEntries p entries.list) (toAccountViews p entries.list) 0 0, ?_⟩
  exact {
    pinned := hKey
    sp := hSp'
    bytes := by simpa only [u64_add_0] using hBytes
    above := fun x hx => hFrame x (Or.inr (by
      rw [u64_add_0, hIxSp]
      omega))
    trace := hTr
    wire := wire
    signed := signed
    frame := frame
    infosAt := by
      dsimp only [callArgs]
      rw [hSp']
      simp only [toMetaEntries, List.length_map]
    infosLen := by
      dsimp only [callArgs]
      rw [toAccountViews, List.length_map]
    metasAt := by
      rw [hPtr]
      dsimp only [callArgs]
      rw [hSp']
    metasLen := by
      rw [hLen]
      simp only [toMetaEntries, List.length_map]
    linkedBefore := hLnk
    linked := (((marshal_free _ _ _ _ _).preserves_cfg hMar).2).trans hLnk
    handler := (((marshal_free _ _ _ _ _).preserves_cfg hMar).1).trans hHan
    privileges := wire.privileges.trans hPriv
    resume := fun cpi linked err t' hStep =>
      call_resumed hIxAl hResAl (by
        cases target with
        | const _ => exact hKey
        | key _ => exact hKey) ((emit_free _ _ _).ok cpi linked hW) (by
        have h := (marshal_free _ _ _ _ _).ok cpi linked hMar
        dsimp only [IxBytes.byteLen] at h
        rw [← ix.lenEq] at h
        exact h) hStep
  }

/-- Address `x` is no field the callee may write: it lies in front of, or behind, every passed account's fields. -/
def OffAccounts (s : SvmState) (p : Query.Cursor ι) (entries : BoundEntries ι) (x : Ptr) : Prop :=
  ∀ e ∈ entries.list, x.toNat < (p.slot e.1).toNat + 40 ∨ (p.slot e.1).toNat + 88 +
    (s.readU64 (p.slot e.1 + ABI.accDataLenOffset)).toNat + MAX_PERMITTED_DATA_INCREASE.toNat ≤ x.toNat

/-- What an unsigned bound call leaves in the final state: one more recorded call, whose program, bytes and account
    list read back exactly as sent, and unchanged memory outside the passed accounts. -/
theorem call_recorded (hIxAl : ((ixReserve + 7) &&& 0xfffffffffffffff8) = ixReserve)
    (hIxFit : ix.byteLen ≤ ixReserve.toNat) (hResAl : ((reserve + 7) &&& 0xfffffffffffffff8) = reserve)
    (hResFit : 40 + 72 * entries.list.length ≤ reserve.toNat)
    (hRoom : STACK_MEM_LO.toNat + ixReserve.toNat + reserve.toNat ≤ s.stackSp.toNat ∧
      s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (hHeaders : ∀ e ∈ entries.list, ACC_MEM_LO.toNat ≤ (p.slot e.1).toNat ∧ (p.slot e.1).toNat + 88 +
      (s.readU64 (p.slot e.1 + ABI.accDataLenOffset)).toNat + MAX_PERMITTED_DATA_INCREASE.toNat < 2 ^ 64)
    (hProg : ACC_MEM_LO.toNat ≤ program.keyPtr.toNat) (hProgNW : program.keyPtr.toNat + 32 ≤ 2 ^ 64)
    (hProgOff : ∀ x : Ptr, inSpanNat program.keyPtr 32 x → OffAccounts s p entries x)
    (hRun : invokeBoundExt target reserve ixReserve program ix entries none p err s = .ok () t) :
    ∃ inv, t.cpiTrace = s.cpiTrace ++ [inv] ∧ readPubkey t inv.progKeyPtr = target.read s p ∧
      inv.progKeyPtr = program.keyPtr ∧
      memReadBytes t.mem inv.dataPtr inv.dataLen.toNat = ix.toBytes ∧
      decodeCpiMetas t.mem inv.metasPtr inv.metasLen.toNat = expectedCpiMetasList (toMetaEntries p entries.list) ∧
      ∀ x : Ptr, STACK_MEM_HI.toNat ≤ x.toNat → OffAccounts s p entries x → t.mem x = s.mem x := by
  have hHiLt : STACK_MEM_HI.toNat < 2 ^ 64 := by decide
  have hLoHi : STACK_MEM_HI.toNat ≤ ACC_MEM_LO.toNat := by decide
  have hHead (e) (he : e ∈ entries.list) : ACC_MEM_LO.toNat ≤ (p.slot e.1).toNat ∧ (p.slot e.1).toNat + 88 ≤ 2 ^ 64 :=
    ⟨(hHeaders e he).1, by
      have := (hHeaders e he).2
      omega⟩
  have n40 : (40 : UInt64).toNat = 40 := rfl
  have hIxSp : (s.stackSp - ixReserve).toNat = s.stackSp.toNat - ixReserve.toNat :=
    UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by omega))
  have hBuf : (s.stackSp - ixReserve - reserve).toNat = s.stackSp.toNat - ixReserve.toNat - reserve.toNat := by
    rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by omega)), hIxSp]
  obtain ⟨m, u, call, S⟩ := stages hIxAl hIxFit hResAl hResFit hRoom hHead hRun
  have hInfos : call.infosPtr.toNat = s.stackSp.toNat - ixReserve.toNat - reserve.toNat +
      (40 + 16 * entries.list.length) := by
    rw [S.infosAt, add_ofNat_toNat_ext (by omega), hBuf]
  have hViews : (toAccountViews p entries.list).length = entries.list.length := List.length_map _
  have hLenEq (e) (he : e ∈ entries.list) : m.readU64 (p.slot e.1 + ABI.accDataLenOffset) =
      s.readU64 (p.slot e.1 + ABI.accDataLenOffset) := by
    have h80 : (p.slot e.1 + ABI.accDataLenOffset).toNat = (p.slot e.1).toNat + 80 :=
      u64_add_ofNat_toNat_noWrap (k := 80) (by
        have := (hHead e he).2
        omega)
    have := hHead e he
    exact readU64_eq_of_memEqRange (by omega) fun x hx => S.above x (by
      have := hx.1
      omega)
  have keep {x : Ptr} (hIn : x.toNat < call.infosPtr.toNat ∨ call.infosPtr.toNat + 56 * entries.list.length ≤ x.toNat)
      (hOff : OffAccounts s p entries x) : t.mem x = u.mem x := by
    refine unwritten S.wire S.signed ?_ (hViews ▸ hIn) ?_
    · intro a ha
      obtain ⟨e, he, rfl⟩ := List.mem_map.mp ha
      rw [hLenEq e he]
      exact (hHeaders e he).2
    · intro a ha
      obtain ⟨e, he, rfl⟩ := List.mem_map.mp ha
      rw [hLenEq e he]
      exact hOff e he
  have stackOff {x : Ptr} (hx : x.toNat < STACK_MEM_HI.toNat) : OffAccounts s p entries x := fun e he =>
    Or.inl (by
      have := (hHead e he).1
      omega)
  have fromStart {x : Ptr} (hx : STACK_MEM_HI.toNat ≤ x.toNat) (hOff : OffAccounts s p entries x) :
      t.mem x = s.mem x := by
    refine (keep (Or.inr (by omega)) hOff).trans ((S.wire.above x ?_).trans (S.above x (by omega)))
    rw [S.sp, hIxSp]
    omega
  refine ⟨call.inv u, ?_, ?_, S.wire.programPtr, ?_, ?_, fun x => fromStart⟩
  · rw [S.signed.trace, S.wire.trace, S.trace]
  · rw [S.wire.programPtr, ← S.pinned]
    exact readPubkey_eq_of_memEqRange hProgNW fun x hx => fromStart (by
      have := hx.1
      omega) (hProgOff x hx)
  · have hLen : (UInt64.ofNat ix.byteLen).toNat = ix.byteLen := by
      rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
    rw [S.wire.dataPtr, S.wire.dataLen]
    dsimp only
    rw [hLen, ← S.bytes]
    refine memReadBytes_congr_ext (by omega) fun k hk => ?_
    have hAt : (s.stackSp - ixReserve + UInt64.ofNat k).toNat = (s.stackSp - ixReserve).toNat + k :=
      add_ofNat_toNat_ext (by omega)
    refine (keep (Or.inr (by omega)) (stackOff (by omega))).trans (S.wire.above _ ?_)
    rw [S.sp]
    omega
  · have hLen : (UInt64.ofNat entries.list.length).toNat = entries.list.length := by
      rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
    have hAt : (s.stackSp - ixReserve - reserve + 40).toNat =
        s.stackSp.toNat - ixReserve.toNat - reserve.toNat + 40 := by
      rw [u64_add_toNat_noWrap (by omega), hBuf, n40]
    rw [← S.wire.metas, S.metasAt, S.metasLen, hLen]
    refine decodeCpiMetas_congr _ _ (by omega) fun x hx => ?_
    have hLo := hx.1
    have hHi := hx.2
    exact keep (Or.inl (by omega)) (stackOff (by omega))

end Percolator.Insurance.Proofs.CallTrace
