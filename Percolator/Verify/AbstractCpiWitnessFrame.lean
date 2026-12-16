import Percolator.Verify.AbstractCpiWitnessMarshal
import LeanSVM.Verify.ConstructiveCpiFwd
import LeanSVM.Verify.Hygiene
/-! # Shared Symbolic CPI-Witness Runner, leaf 2: linked dispatch, writeback and commit (Issue #171)

`CpiStepBundle` packages one linked `sysInvokeSignedC` step: the caller-side `cpiMarshalChecks`, the callee run
on the piece-backed `calleeFast` state, its direct-diff validity and the Agave `cpiWritebackChecks`.
`CpiStepBundle.invoke` turns it into the successful syscall with its exact post-memory `cpiPostMem`.  All
premises except the handler identity are closed `Bool`s, and memory overlays keep them cheap for the kernel. -/
set_option autoImplicit false
namespace Percolator.Verify.AbstractCpiWitnessKit
open LeanSVM LeanSVM.Verify LeanSVM.Verify.WitnessAuto LeanSVM.Verify.ConstructiveCpiFwd LeanSVM.Verify.MathSpecs

/-! ### Memory overlays: kernel-cheap, provably identical views of a deep closure memory

Reading one byte of a post-state memory walks every write the program made.  An overlay answers reads inside
its regions from a flat reader and falls through otherwise, so a kernel check that stays inside the regions
never forces the underlying closure.  `regionsOk` is the one-off agreement check, and a snapshot region needs
no check at all: it packs the bytes into one `Nat`, which the kernel evaluates once and shares. -/

/-- A flat view of `len` bytes at `base`. -/
structure MemRegion where
  base : Ptr
  len : Nat
  read : Nat → UInt8

/-- `m` with every region answered from its flat reader. -/
def overlay (m : Ptr → UInt8) : List MemRegion → Ptr → UInt8
  | [] => m
  | r :: rs => fun a =>
    if r.base.toNat ≤ a.toNat ∧ a.toNat - r.base.toNat < r.len then r.read (a.toNat - r.base.toNat)
    else overlay m rs a

/-- Every region reader agrees with `m`. -/
def regionsOk (m : Ptr → UInt8) (rs : List MemRegion) : Bool :=
  rs.all fun r => (List.range r.len).all fun k => m (r.base + UInt64.ofNat k) == r.read k

theorem overlay_eq {m : Ptr → UInt8} : ∀ {rs : List MemRegion}, regionsOk m rs = true → overlay m rs = m
  | [], _ => rfl
  | r :: rs, h => by
    rw [regionsOk, List.all_cons, Bool.and_eq_true] at h
    funext a
    rw [overlay, overlay_eq (rs := rs) h.2]
    dsimp only
    split
    · rename_i hIn
      have hA : r.base + UInt64.ofNat (a.toNat - r.base.toNat) = a := UInt64.toNat_inj.mp (by
        rw [UInt64.toNat_add, UInt64.toNat_ofNat', Nat.add_mod_mod, Nat.add_sub_of_le hIn.1]
        exact Nat.mod_eq_of_lt a.toNat_lt)
      exact (eq_of_beq (List.all_eq_true.mp h.1 _ (List.mem_range.mpr hIn.2))).symm.trans (congrArg m hA)
    · rfl

theorem regionsOk_append {m : Ptr → UInt8} {rs ts : List MemRegion} (h1 : regionsOk m rs = true)
    (h2 : regionsOk m ts = true) : regionsOk m (rs ++ ts) = true := by
  rw [regionsOk, List.all_append, Bool.and_eq_true]
  exact ⟨h1, h2⟩

/-- Little-endian packing of `n` bytes of `m` at `base` into one number. -/
def snapNat (m : Ptr → UInt8) (base : Ptr) : Nat → Nat
  | 0 => 0
  | n + 1 => (m base).toNat + 256 * snapNat m (base + 1) n

/-- Byte `k` of a packed snapshot. -/
def snapByte (blob k : Nat) : UInt8 := UInt8.ofNat (blob / 256 ^ k % 256)

theorem snapByte_snapNat (m : Ptr → UInt8) : ∀ (n : Nat) (base : Ptr) (k : Nat), k < n →
    snapByte (snapNat m base n) k = m (base + UInt64.ofNat k)
  | 0, _, _, h => absurd h (Nat.not_lt_zero _)
  | n + 1, base, 0, _ => by
    rw [snapByte, snapNat, Nat.pow_zero, Nat.div_one, Nat.add_mul_mod_self_left,
      Nat.mod_eq_of_lt (m base).toNat_lt, UInt8.ofNat_toNat]
    exact congrArg m (u64_add_0 base).symm
  | n + 1, base, k + 1, h => by
    rw [snapByte, snapNat, Nat.pow_succ, Nat.mul_comm (256 ^ k) 256, ← Nat.div_div_eq_div_mul,
      Nat.add_mul_div_left _ _ (by decide : 0 < 256), Nat.div_eq_of_lt (m base).toNat_lt, Nat.zero_add]
    refine (snapByte_snapNat m n (base + 1) k (Nat.lt_of_succ_lt_succ h)).trans (congrArg m ?_)
    rw [u64_add_assoc, show (1 : UInt64) + UInt64.ofNat k = UInt64.ofNat (k + 1) from
      (UInt64.ofNat_add 1 k).symm.trans (congrArg UInt64.ofNat (Nat.add_comm 1 k))]

/-- Self-certifying region: the bytes of `m` at `[base, base + n)`, packed once. -/
def snapRegion (m : Ptr → UInt8) (base : Ptr) (n : Nat) : MemRegion := ⟨base, n, snapByte (snapNat m base n)⟩

theorem regionsOk_snap (m : Ptr → UInt8) (base : Ptr) (n : Nat) : regionsOk m [snapRegion m base n] = true := by
  simp only [regionsOk, snapRegion, List.all_cons, List.all_nil, Bool.and_true, List.all_eq_true, List.mem_range,
    beq_iff_eq]
  exact fun k hk => (snapByte_snapNat m n base k hk).symm

/-- One region per non-duplicate serialized account slot: header and data, read from its pieces. -/
def slotRegions (specs : List SerializedAccSpec) (dpairs : List (List BufPiece × Nat × SerializedAccSpec)) :
    List MemRegion :=
  dpairs.zipIdx.filterMap fun (d, k) =>
    if d.2.2.isDup then none else some ⟨accPtr ACC_MEM_LO specs k, 88 + d.2.1, fastSlotByte d.2.2 d.1 d.2.1⟩

/-- `s` viewed through an overlay. -/
def over (s : SvmState) (rs : List MemRegion) : SvmState := { s with mem := overlay s.mem rs }

theorem over_eq {s : SvmState} {rs : List MemRegion} (h : regionsOk s.mem rs = true) : over s rs = s := by
  rw [over, overlay_eq h]

theorem of_over {P : SvmState → Prop} {s : SvmState} {rs : List MemRegion} (h : regionsOk s.mem rs = true)
    (hp : P (over s rs)) : P s := over_eq h ▸ hp

/-! ### Caller entry state with a linked callee -/

/-- Caller entry state for `callerId` with `calleeProg` linked for committed CPI writeback. -/
def serializeLinkedTx (c : Chain) (metas : List TxAccMeta) (sg : List Pubkey) (ix : ByteArray)
    (callerId calleeId : Pubkey) (calleeProg : SvmProgram) (fallback : VerifyCpiHandler) : SvmState :=
  { serializeTxWithCpi c metas sg ix callerId (calleeLinkedProgramCpiHandler calleeId calleeProg fallback) with
    linkedCalleeProgs := [pubkeyToBytes calleeId] }

/-- Piece-backed form of `serializeLinkedTx`. -/
def fastSerializeLinkedTx (c : Chain) (specs : List SerializedAccSpec)
    (dpairs : List (List BufPiece × Nat × SerializedAccSpec)) (specsLen totalAccs : Nat) (ix : ByteArray)
    (callerId calleeId : Pubkey) (calleeProg : SvmProgram) (fallback : VerifyCpiHandler) : SvmState :=
  { fastSerializeTxWithCpi c specs dpairs specsLen totalAccs ix callerId
      (calleeLinkedProgramCpiHandler calleeId calleeProg fallback) with
    linkedCalleeProgs := [pubkeyToBytes calleeId] }

theorem serializeLinkedTx_eq_fast (c : Chain) (metas : List TxAccMeta) (sg : List Pubkey) (ix : ByteArray)
    (callerId calleeId : Pubkey) (calleeProg : SvmProgram) (fallback : VerifyCpiHandler)
    (specs : List SerializedAccSpec) (dpairs : List (List BufPiece × Nat × SerializedAccSpec))
    (specsLen totalAccs : Nat) (hSp : txAccSpecs c metas sg = specs)
    (hPLen : (metas.zip specs).length = dpairs.length)
    (hAll : ∀ j (h1 : j < (metas.zip specs).length) (h2 : j < dpairs.length),
      (c.acctOrEmpty ((metas.zip specs)[j]'h1).1.key).data = baOfPieces (dpairs[j]'h2).1 ∧
      piecesLen (dpairs[j]'h2).1 = (dpairs[j]'h2).2.1 ∧ ((metas.zip specs)[j]'h1).2 = (dpairs[j]'h2).2.2)
    (hLen : specs.length = specsLen) (hTot : totalAccsBytes specs = totalAccs) :
    serializeLinkedTx c metas sg ix callerId calleeId calleeProg fallback =
      fastSerializeLinkedTx c specs dpairs specsLen totalAccs ix callerId calleeId calleeProg fallback := by
  unfold serializeLinkedTx fastSerializeLinkedTx
  rw [fastSerializeMem_eq_serializeTxWithCpi c metas sg ix callerId _ specs dpairs specsLen totalAccs hSp hPLen
    hAll hLen hTot]

/-! ### Linked dispatch and writeback -/

/-- The invocation `sysInvokeSignedC` decodes from caller state `s`. -/
def cpiInv (s : SvmState) (ix infos n sp sn : UInt64) : CpiInvocation :=
  decodeCpiInvocation s.mem ix infos n sp sn s.callerProgramId s.txDataAllocated s.callerSlotPrivileges
    s.slot s.epochStartTimestamp s.epoch s.leaderScheduleEpoch s.unixTimestamp s.rent s.callerSlotOrigDataLens

/-- Committed writeback in loop form over the positional infos and the expected callee specs. -/
def cpiProp (mem : Ptr → UInt8) (inv : CpiInvocation) (specs : List SerializedAccSpec) (u : SvmState) :
    Ptr → UInt8 :=
  commitCpiCalleeWritableGo mem inv specs u 0 inv.infos specs mem

/-- Exact caller memory after a linked CPI whose callee finished in `u`. -/
def cpiPostMem (s u : SvmState) (inv : CpiInvocation) (specs : List SerializedAccSpec) : Ptr → UInt8 := fun a =>
  if (inv.infos.filterMap (cpiWriteWindowOf s.mem (cpiProp s.mem inv specs u) inv · (cpiModeOf s inv))).any
      (·.contains a) then cpiProp s.mem inv specs u a
  else s.mem a

/-- Caller-side guards of `sysInvokeSignedC` plus the marshal bundle, as one `Bool`. -/
def cpiMarshalChecks (calleeId : Pubkey) (s : SvmState) (ix infos n sp sn : UInt64)
    (specs : List SerializedAccSpec) (dpairs : List (List BufPiece × Nat × SerializedAccSpec))
    (ixData : ByteArray) : Bool :=
  decide (ix ≠ 0) && decide (n = 0 ∨ infos ≠ 0) && decide (n ≤ 255) && s.cpiBaselineMem.isNone &&
  isProgInvBool calleeId s.mem (cpiInv s ix infos n sp sn) &&
  cpiPrivilegesValid s.mem (cpiInv s ix infos n sp sn) && cpiAccountInfosValid s.mem (cpiInv s ix infos n sp sn) &&
  marshalCheck s.mem (cpiInv s ix infos n sp sn) specs dpairs ixData

/-- Agave's committed-writeback guards for the loop-form proposal, as one `Bool`. -/
def cpiWritebackChecks (s u : SvmState) (inv : CpiInvocation) (specs : List SerializedAccSpec) : Bool :=
  (decide (cpiModeOf s inv ≠ .committed) || cpiCommittedWritebackOk s.mem (cpiProp s.mem inv specs u) inv) &&
  cpiDataLensValid s.mem (cpiProp s.mem inv specs u) inv inv.infos &&
  decide (s.txDataAllocated ≤ s.txDataAllocated +
    cpiTotalDataIncrease s.mem (cpiProp s.mem inv specs u) inv inv.infos) &&
  decide (s.txDataAllocated +
    cpiTotalDataIncrease s.mem (cpiProp s.mem inv specs u) inv inv.infos ≤ MAX_TX_DATA_ALLOC)

/-- One linked CPI step from caller state `s` into `calleeProg`, finishing the callee in `u`. -/
structure CpiStepBundle (calleeId : Pubkey) (calleeProg : SvmProgram) (fallback : VerifyCpiHandler)
    (s u : SvmState) (ix infos n sp sn : UInt64) (specs : List SerializedAccSpec)
    (dpairs : List (List BufPiece × Nat × SerializedAccSpec)) (ixData : ByteArray) : Prop where
  handler : s.cpiHandler = calleeLinkedProgramCpiHandler calleeId calleeProg fallback
  marshal : cpiMarshalChecks calleeId s ix infos n sp sn specs dpairs ixData = true
  run : calleeProg ACC_MEM_LO (calleeFast calleeId specs dpairs ixData defaultCpiHandler s.txDataAllocated) =
    .ok () u
  diff : cpiDirectDiffValid (u.cpiBaselineMem.getD
      (calleeFast calleeId specs dpairs ixData defaultCpiHandler s.txDataAllocated).mem) u.mem
    (pubkeyToBytes calleeId) (cpiBaselineSlotsOf specs) = true
  writeback : cpiWritebackChecks s u (cpiInv s ix infos n sp sn) specs = true

/-- **Linked dispatch & writeback**: a `CpiStepBundle` yields the successful syscall and its exact memory. -/
theorem CpiStepBundle.invoke {calleeId : Pubkey} {calleeProg : SvmProgram} {fallback : VerifyCpiHandler}
    {s u : SvmState} {ix infos n sp sn : UInt64} {specs : List SerializedAccSpec}
    {dpairs : List (List BufPiece × Nat × SerializedAccSpec)} {ixData : ByteArray}
    (b : CpiStepBundle calleeId calleeProg fallback s u ix infos n sp sn specs dpairs ixData) :
    ∃ sCpi, sysInvokeSignedC ix infos n sp sn s = .ok 0 sCpi ∧
      sCpi.mem = cpiPostMem s u (cpiInv s ix infos n sp sn) specs ∧
      (∀ a, sCpi.mem a = if cpiAddrWritable s.mem (commitCpiCalleeWritable s.mem (cpiInv s ix infos n sp sn) u)
          (cpiInv s ix infos n sp sn) a (cpiModeOf s (cpiInv s ix infos n sp sn)) then
        commitCpiCalleeWritable s.mem (cpiInv s ix infos n sp sn) u a else s.mem a) := by
  have hM := b.marshal
  have hW := b.writeback
  simp only [cpiMarshalChecks, Bool.and_eq_true, decide_eq_true_eq, Option.isNone_iff_eq_none] at hM
  obtain ⟨⟨⟨⟨⟨⟨⟨hIx, hInf⟩, hLen⟩, hBl⟩, hProg⟩, hPriv⟩, hAccs⟩, hMar⟩ := hM
  obtain ⟨hMs, -, -, hGo⟩ := marshal_eq_calleeFast (calleeId := calleeId) defaultCpiHandler hMar
  have hP : cpiProp s.mem (cpiInv s ix infos n sp sn) specs u =
      commitCpiCalleeWritable s.mem (cpiInv s ix infos n sp sn) u := (hGo u).symm
  simp only [cpiWritebackChecks, hP, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at hW
  obtain ⟨⟨⟨hWb, hLens⟩, hNoWrap⟩, hBudget⟩ := hW
  have hCall : s.cpiHandler s.mem (cpiInv s ix infos n sp sn) =
      (0, commitCpiCalleeWritable s.mem (cpiInv s ix infos n sp sn) u) := b.handler ▸
    calleeLinkedCpiHandler_callee_succeeds calleeId (calleeEntryOfProgram calleeProg) fallback s.mem _ _ u
      ((isProgInvBool_eq_true_iff ..).mp hProg) hPriv hMs ((calleeEntryOfProgram_ok0_iff ..).mpr b.run) b.diff
  refine ⟨_, sysInvokeSignedC_succeeds ix infos n sp sn s _ _ hIx hInf hLen rfl hPriv hAccs
    (fun h => by simp [hBl] at h) hCall (fun h => hWb.resolve_left fun hn => hn h) hLens hNoWrap hBudget, ?_, ?_⟩
  · unfold cpiPostMem
    rw [hP]
    rfl
  · intro a
    exact congrArg (if · = true then _ else _) (filterMap_any_contains_eq_cpiAddrWritable _ _ _ _ a _)

end Percolator.Verify.AbstractCpiWitnessKit
open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractCpiWitnessKit."
