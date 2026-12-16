import Percolator.Verify.AbstractWinnerFrontedHarness
import LeanSVM.Verify.Hygiene

/-!
O(1) closed-literal CPI marshaling check (`fastFrontCheck`), memory-agreement helpers, and exact
`marshalCpiCalleeState` equivalence for compiled `OracleAmmMatcher` (`oracleAmmCpiHandler`).
-/

set_option autoImplicit false

namespace Percolator.Verify.AbstractWinnerFastCpiBase

open LeanSVM LeanSVM.Input LeanSVM.Verify LeanSVM.Verify.MathSpecs LeanSVM.Verify.DoStep
open LeanSVM.Verify.HandlerAuto LeanSVM.Verify.TxCommitFrame LeanSVM.Verify.WitnessAuto
open Percolator Percolator.OracleAmmMatcher Percolator.Core.TradeAndLiqOps
open Percolator.Verify.TypedReduceOnlyMultiLegDispatch Percolator.Verify.TypedVaultLpOracleAmmFront
open Percolator.Verify.AbstractWinnerFrontedSetup Percolator.Verify.AbstractWinnerFrontedFixture

def fSpec3Ro : SerializedAccSpec := { fSpec3 with isWritable := 0 }
def ammCpiSpecs3 : List SerializedAccSpec := [fSpec5, fSpec7, fSpec3Ro]

def mkAmmCalleeCs (calMem : Ptr → UInt8) (txAlloc : UInt64) : SvmState :=
  { mem := calMem, stackSp := STACK_MEM_HI, callerProgramId := pubkeyToBytes fMatcherProgKey,
    txDataAllocated := txAlloc, cpiHandler := defaultCpiHandler, cpiBaselineMem := some calMem,
    cpiBaselineSlots := cpiBaselineSlotsOf ammCpiSpecs3,
    callerSlotPrivileges := pinCpiCallerSlots fun p =>
      let idxs := List.range ammCpiSpecs3.length
      (idxs.find? fun i => p == accPtr ACC_MEM_LO ammCpiSpecs3 i + ABI.accLamportsOffset).bind
        fun i => match ammCpiSpecs3[i]? with
          | some spec => if spec.isDup then none else some (spec.isSigner != 0, spec.isWritable != 0)
          | none => none }

def ammFastState (dpairs : List (List BufPiece × Nat × SerializedAccSpec)) (cpiIx : ByteArray) : SvmState :=
  { mkAmmCalleeCs (fastSerializeMem dpairs 3 (totalAccsBytes ammCpiSpecs3) cpiIx fMatcherProgKey) 0 with
    slot := 100 }

private theorem cpiSlotByte_eq_fast (mem : Ptr → UInt8) (spec : SerializedAccSpec)
    (info : CpiAccountInfo) (ps : List BufPiece) (sz : Nat) (hLen : info.dataLen.toNat = sz)
    (hDat : ∀ k : Fin sz, mem (info.dataPtr + UInt64.ofNat k.val) = readPieces ps k.val)
    (off : Nat) : cpiSlotByte mem spec info off = fastSlotByte spec ps sz off := by
  unfold cpiSlotByte fastSlotByte
  rw [hLen]
  by_cases hd : spec.isDup
  · simp [hd]
  · simp only [hd, Bool.false_eq_true, ↓reduceIte]
    repeat (first | split | rfl)
    · rename_i hLt
      exact hDat ⟨off - 88, by omega⟩
    · rfl

theorem readCpiAccs_eq_fast (mem : Ptr → UInt8) :
    ∀ (pairs : List (CpiAccountInfo × SerializedAccSpec))
      (dpairs : List (List BufPiece × Nat × SerializedAccSpec)),
      pairs.length = dpairs.length →
      (∀ j (h1 : j < pairs.length) (h2 : j < dpairs.length),
        (pairs[j]'h1).2 = (dpairs[j]'h2).2.2 ∧
        (pairs[j]'h1).1.dataLen.toNat = (dpairs[j]'h2).2.1 ∧
        ∀ k : Fin (dpairs[j]'h2).2.1,
          mem ((pairs[j]'h1).1.dataPtr + UInt64.ofNat k.val) = readPieces (dpairs[j]'h2).1 k.val) →
      ∀ rel, readCpiAccsMem mem rel pairs = fastReadAccsMem rel dpairs
  | [], [], _, _, _ => rfl
  | (info, spec) :: rest, (ps, sz, spec') :: drest, hLen, hAll, rel => by
    have h0 := hAll 0 (by simp) (by simp)
    dsimp only [List.getElem_cons_zero] at h0
    rcases h0 with ⟨hSp, hDl, hDat⟩
    subst hSp
    unfold readCpiAccsMem fastReadAccsMem
    split
    · exact cpiSlotByte_eq_fast mem spec info ps sz hDl hDat rel
    · exact readCpiAccs_eq_fast mem rest drest (by simpa using hLen)
        (fun j h1 h2 => hAll (j + 1) (Nat.succ_lt_succ h1) (Nat.succ_lt_succ h2))
        (rel - spec.stride.toNat)

def fastInfoOk (info : CpiAccountInfo) (iPtr lPtr oPtr dPtr len : UInt64) : Bool :=
  (info.infoPtr == iPtr) && (info.lamportsPtr == lPtr) && (info.ownerPtr == oPtr) &&
  (info.dataPtr == dPtr) && (info.dataLen == len)

def fastFrontInfosCheck (sM : SvmState) (inv : CpiInvocation) : Bool :=
  match inv.infos, resolveCpiInfos sM.mem inv with
  | [i0, i1, i2], some [r0, r1, r2] =>
    fastInfoOk i0 12884901144 (ACC_MEM_LO + 53848) (ACC_MEM_LO + 53816) (ACC_MEM_LO + 53864) 1856 &&
    fastInfoOk i1 12884901200 (ACC_MEM_LO + 76840) (ACC_MEM_LO + 76808) (ACC_MEM_LO + 76856) 32 &&
    fastInfoOk i2 12884901256 (ACC_MEM_LO + 32200) (ACC_MEM_LO + 32168) (ACC_MEM_LO + 32216) 976 &&
    fastInfoOk r0 12884901144 (ACC_MEM_LO + 53848) (ACC_MEM_LO + 53816) (ACC_MEM_LO + 53864) 1856 &&
    (r1.dataPtr == ACC_MEM_LO + 76856) && (r1.dataLen == 32) &&
    fastInfoOk r2 12884901256 (ACC_MEM_LO + 32200) (ACC_MEM_LO + 32168) (ACC_MEM_LO + 32216) 976 &&
    cpiMetaAllowsWrite sM.mem inv i0 && memEq32 sM.mem i0.ownerPtr inv.progKeyPtr &&
    !(cpiMetaAllowsWrite sM.mem inv i1) && !(cpiMetaAllowsWrite sM.mem inv i2) &&
    cpiMetaAllowsWrite sM.mem inv r0 && memEq32 sM.mem r0.ownerPtr inv.progKeyPtr &&
    !(cpiMetaAllowsWrite sM.mem inv r1) && !(cpiMetaAllowsWrite sM.mem inv r2) &&
    (sM.readU64 (i0.infoPtr + 16) == 1856) && (sM.readU64 (i0.lamportsPtr + 8) == 1856)
  | _, _ => false

def fastFrontBodyCheck (f : MatcherFront) (sM : SvmState) (cpiIx : ByteArray)
    (mode side : UInt8) (fq nAccs progPtr : UInt64) : Bool :=
  let inv := decodeCpiInvocation sM.mem f.wire.1 f.wire.2.1 f.wire.2.2 0 0
    sM.callerProgramId sM.txDataAllocated sM.callerSlotPrivileges
    sM.slot sM.epochStartTimestamp sM.epoch sM.leaderScheduleEpoch
    sM.unixTimestamp sM.rent sM.callerSlotOrigDataLens
  !(f.wire.1 == 0 || (f.wire.2.2 != 0 && f.wire.2.1 == 0) || f.wire.2.2 > 255) &&
  (sM.slot == 100) && (sM.stackSp == 12884901056) && (f.ctxBuf == 12884901312) &&
  (f.dData == ACC_MEM_LO + 96) && (f.takerData == ACC_MEM_LO + 10568) &&
  (f.lpData == ACC_MEM_LO + 32216) && (f.mcData == ACC_MEM_LO + 53864) && (f.k == 1) &&
  (f.n == nAccs) && (f.afterMkts == ACC_MEM_LO + 76768) && (f.progId == progPtr) &&
  (f.reqSeq == 1) && (f.mktArr == 12884901784) && (sM.readU64 f.mktArr == ACC_MEM_LO + 65968) &&
  decide ((ACC_MEM_LO + 55720).toNat ≤ f.ixPtr.toNat) && decide (f.ixPtr.toNat + 20 < 2 ^ 64) &&
  (sM.readU8 (f.ixPtr + 2) == mode) && (sM.readU8 (f.ixPtr + 3) == side) &&
  (sM.readU64 (f.ixPtr + 4) == fq) && (sM.readU64 (f.ixPtr + 12) == 0) &&
  (sM.txDataAllocated == 0) && sM.cpiBaselineMem.isNone &&
  (cpiModeOf sM inv == .direct) && cpiPrivilegesValid sM.mem inv && cpiAccountInfosValid sM.mem inv &&
  isProgInvBool fMatcherProgKey sM.mem inv && cpiCalleeMarshalBoundsBool sM.mem inv &&
  (cpiCalleeAccSpecs sM.mem inv == ammCpiSpecs3) && (inv.txDataAllocated == 0) &&
  (inv.dataLen == 80) && (cpiIx.size == 80) &&
  ((List.range 80).all fun k => sM.mem (inv.dataPtr + UInt64.ofNat k) == byteArrayRead cpiIx k) &&
  cpiDataLensValid sM.mem sM.mem inv inv.infos &&
  (cpiTotalDataIncrease sM.mem sM.mem inv inv.infos == 0) &&
  fastFrontInfosCheck sM inv

def fastFrontCheck (s0 : SvmState) (cpiIx : ByteArray) (mode side : UInt8)
    (fq nAccs progPtr : UInt64) : Bool :=
  match matcherFront ACC_MEM_LO s0 with
  | .err _ _ => false
  | .ok f sM => fastFrontBodyCheck f sM cpiIx mode side fq nAccs progPtr

theorem fastInfoOk_elim {info : CpiAccountInfo} {iPtr lPtr oPtr dPtr len : UInt64}
    (h : fastInfoOk info iPtr lPtr oPtr dPtr len = true) :
    info.infoPtr = iPtr ∧ info.lamportsPtr = lPtr ∧ info.ownerPtr = oPtr ∧
    info.dataPtr = dPtr ∧ info.dataLen = len := by
  unfold fastInfoOk at h
  simp only [Bool.and_eq_true, beq_iff_eq] at h
  exact ⟨h.1.1.1.1, h.1.1.1.2, h.1.1.2, h.1.2, h.2⟩
theorem not_b {b : Bool} (h : (!b) = true) : b = false := by
  cases b with | true => cases h | false => rfl

theorem fastFrontInfosCheck_elim {sM : SvmState} {inv : CpiInvocation}
    (h : fastFrontInfosCheck sM inv = true) :
    ∃ i0 i1 i2 r0 r1 r2,
      inv.infos = [i0, i1, i2] ∧ resolveCpiInfos sM.mem inv = some [r0, r1, r2] ∧
      fastInfoOk i0 12884901144 (ACC_MEM_LO + 53848) (ACC_MEM_LO + 53816) (ACC_MEM_LO + 53864) 1856 = true ∧
      fastInfoOk i1 12884901200 (ACC_MEM_LO + 76840) (ACC_MEM_LO + 76808) (ACC_MEM_LO + 76856) 32 = true ∧
      fastInfoOk i2 12884901256 (ACC_MEM_LO + 32200) (ACC_MEM_LO + 32168) (ACC_MEM_LO + 32216) 976 = true ∧
      fastInfoOk r0 12884901144 (ACC_MEM_LO + 53848) (ACC_MEM_LO + 53816) (ACC_MEM_LO + 53864) 1856 = true ∧
      r1.dataPtr = ACC_MEM_LO + 76856 ∧ r1.dataLen = 32 ∧
      fastInfoOk r2 12884901256 (ACC_MEM_LO + 32200) (ACC_MEM_LO + 32168) (ACC_MEM_LO + 32216) 976 = true ∧
      cpiMetaAllowsWrite sM.mem inv i0 = true ∧ memEq32 sM.mem i0.ownerPtr inv.progKeyPtr = true ∧
      cpiMetaAllowsWrite sM.mem inv i1 = false ∧ cpiMetaAllowsWrite sM.mem inv i2 = false ∧
      cpiMetaAllowsWrite sM.mem inv r0 = true ∧ memEq32 sM.mem r0.ownerPtr inv.progKeyPtr = true ∧
      cpiMetaAllowsWrite sM.mem inv r1 = false ∧ cpiMetaAllowsWrite sM.mem inv r2 = false ∧
      sM.readU64 (i0.infoPtr + 16) = 1856 := by
  unfold fastFrontInfosCheck at h
  rcases hInf : inv.infos with _ | ⟨i0, _ | ⟨i1, _ | ⟨i2, _ | _⟩⟩⟩
  case cons.cons.cons.nil =>
    rcases hRes : resolveCpiInfos sM.mem inv with _ | ⟨_ | ⟨r0, _ | ⟨r1, _ | ⟨r2, _ | _⟩⟩⟩⟩
    case some.cons.cons.cons.nil =>
      simp only [hInf, hRes, Bool.and_eq_true, beq_iff_eq] at h
      obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩, h10⟩, h11⟩, h12⟩, h13⟩,
        h14⟩, h15⟩, h16⟩, _⟩ := h
      exact ⟨i0, i1, i2, r0, r1, r2, rfl, rfl, h1, h2, h3, h4, h5, h6, h7, h8, h9, not_b h10,
        not_b h11, h12, h13, not_b h14, not_b h15, h16⟩
    all_goals simp [hInf, hRes] at h
  all_goals simp [hInf] at h

theorem prop_agree_below {mem : Ptr → UInt8} {inv : CpiInvocation} {propRaw : Ptr → UInt8}
    {i0 i1 i2 : CpiAccountInfo} (hI : inv.infos = [i0, i1, i2])
    (hD0 : i0.dataPtr = ACC_MEM_LO + 53864) (hL0 : i0.dataLen = 1856)
    (hW0 : cpiMetaAllowsWrite mem inv i0 = true) (hO0 : memEq32 mem i0.ownerPtr inv.progKeyPtr = true)
    (hW1 : cpiMetaAllowsWrite mem inv i1 = false) (hW2 : cpiMetaAllowsWrite mem inv i2 = false)
    {x : Ptr} (hx : x.toNat < (ACC_MEM_LO + 53864).toNat) :
    (if TypedVaultLpOracleAmmHandler.oracleAmmWriteAllowed mem inv x then propRaw x else mem x) = mem x := by
  have hAl : TypedVaultLpOracleAmmHandler.oracleAmmWriteAllowed mem inv x =
      decide (inSpanNat (ACC_MEM_LO + 53864) (1856 + MAX_PERMITTED_DATA_INCREASE.toNat) x) := by
    unfold TypedVaultLpOracleAmmHandler.oracleAmmWriteAllowed
    rw [hI]
    simp only [List.any_cons, List.any_nil, hW0, hO0, hW1, hW2, Bool.true_and, Bool.false_and,
      Bool.or_false, hD0, hL0]
    rfl
  rw [hAl]
  have hF : ¬ inSpanNat (ACC_MEM_LO + 53864) (1856 + MAX_PERMITTED_DATA_INCREASE.toNat) x := by
    unfold inSpanNat
    omega
  simp [hF]

theorem u64_sub_lt_toNat {a b bd : Ptr} (hb : b.toNat + bd.toNat < 2 ^ 64)
    (h : a - b < bd) : b.toNat ≤ a.toNat ∧ a.toNat < b.toNat + bd.toNat := by
  have hLt := UInt64.lt_iff_toNat_lt.mp h
  by_cases hab : b.toNat ≤ a.toNat
  · rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr hab)] at hLt
    omega
  · rw [UInt64.toNat_sub, Nat.mod_eq_of_lt (by omega)] at hLt
    omega

theorem prop_u64_below {mem : Ptr → UInt8} {inv : CpiInvocation} {propRaw : Ptr → UInt8}
    {i0 i1 i2 : CpiAccountInfo} (hI : inv.infos = [i0, i1, i2])
    (hD0 : i0.dataPtr = ACC_MEM_LO + 53864) (hL0 : i0.dataLen = 1856)
    (hW0 : cpiMetaAllowsWrite mem inv i0 = true) (hO0 : memEq32 mem i0.ownerPtr inv.progKeyPtr = true)
    (hW1 : cpiMetaAllowsWrite mem inv i1 = false) (hW2 : cpiMetaAllowsWrite mem inv i2 = false)
    {a : Ptr} (ha : a.toNat + 8 ≤ (ACC_MEM_LO + 53864).toNat) :
    memReadU64 (fun x =>
      if TypedVaultLpOracleAmmHandler.oracleAmmWriteAllowed mem inv x then propRaw x else mem x) a =
      memReadU64 mem a := by
  let prop := fun x =>
    if TypedVaultLpOracleAmmHandler.oracleAmmWriteAllowed mem inv x then propRaw x else mem x
  have h53 : (ACC_MEM_LO + 53864).toNat < 2 ^ 64 := by decide
  have hb (k : Nat) (hk : k < 8) : prop (a + UInt64.ofNat k) = mem (a + UInt64.ofNat k) := by
    have hAd : (a + UInt64.ofNat k).toNat = a.toNat + k := u64_add_ofNat_toNat_noWrap (by omega)
    exact prop_agree_below hI hD0 hL0 hW0 hO0 hW1 hW2 (by omega)
  have st (o j : Nat) (ho : o + 4 ≤ 8) (hj : j < 4) :
      prop (a + UInt64.ofNat o + UInt64.ofNat j) = mem (a + UInt64.ofNat o + UInt64.ofNat j) := by
    rw [u64_add_assoc, ← UInt64.ofNat_add]
    exact hb (o + j) (by omega)
  have r32 (o : Nat) (ho : o + 4 ≤ 8) :
      memReadU32 prop (a + UInt64.ofNat o) = memReadU32 mem (a + UInt64.ofNat o) := by
    have s0' := st o 0 ho (by decide)
    rw [show UInt64.ofNat 0 = 0 from rfl, u64_add_0] at s0'
    unfold memReadU32
    rw [s0', show (1 : UInt64) = UInt64.ofNat 1 from rfl, st o 1 ho (by decide),
      show (2 : UInt64) = UInt64.ofNat 2 from rfl, st o 2 ho (by decide),
      show (3 : UInt64) = UInt64.ofNat 3 from rfl, st o 3 ho (by decide)]
  have x0 := r32 0 (by decide)
  rw [show UInt64.ofNat 0 = 0 from rfl, u64_add_0] at x0
  unfold memReadU64
  rw [x0, show (4 : UInt64) = UInt64.ofNat 4 from rfl, r32 4 (by decide)]

theorem marshal_eq_fast {sM : SvmState} {s0Mem : Ptr → UInt8}
    {ammDpairs : List (List BufPiece × Nat × SerializedAccSpec)} {cpiIx : ByteArray}
    {inv : CpiInvocation} {r0 r1 r2 : CpiAccountInfo}
    (hMemAbv : ∀ x : Ptr, STACK_MEM_HI.toNat ≤ x.toNat → sM.mem x = s0Mem x)
    (hRes : resolveCpiInfos sM.mem inv = some [r0, r1, r2])
    (hSpecs : cpiCalleeAccSpecs sM.mem inv = ammCpiSpecs3)
    (hBnd : cpiCalleeMarshalBoundsBool sM.mem inv = true) (hInvTx : inv.txDataAllocated = 0)
    (hDl : inv.dataLen = 80) (hIx80 : cpiIx.size = 80)
    (hIxBytes : (List.range 80).all (fun k => sM.mem (inv.dataPtr + UInt64.ofNat k) == byteArrayRead cpiIx k) = true)
    (hR0D : r0.dataPtr = ACC_MEM_LO + 53864) (hR0L : r0.dataLen = 1856)
    (hR1D : r1.dataPtr = ACC_MEM_LO + 76856) (hR1L : r1.dataLen = 32)
    (hR2D : r2.dataPtr = ACC_MEM_LO + 32216) (hR2L : r2.dataLen = 976)
    (hDpLen : ammDpairs.length = 3)
    (hDpSpecs : (ammDpairs[0]'(by omega)).2.2 = fSpec5 ∧ (ammDpairs[1]'(by omega)).2.2 = fSpec7 ∧
      (ammDpairs[2]'(by omega)).2.2 = fSpec3Ro ∧ (ammDpairs[0]'(by omega)).2.1 = 1856 ∧
      (ammDpairs[1]'(by omega)).2.1 = 32 ∧ (ammDpairs[2]'(by omega)).2.1 = 976)
    (hDataEq :
      (∀ k : Fin 1856, s0Mem (ACC_MEM_LO + 53864 + UInt64.ofNat k.val) =
        readPieces (ammDpairs[0]'(by omega)).1 k.val) ∧
      (∀ k : Fin 32, s0Mem (ACC_MEM_LO + 76856 + UInt64.ofNat k.val) =
        readPieces (ammDpairs[1]'(by omega)).1 k.val) ∧
      (∀ k : Fin 976, s0Mem (ACC_MEM_LO + 32216 + UInt64.ofNat k.val) =
        readPieces (ammDpairs[2]'(by omega)).1 k.val)) :
    marshalCpiCalleeState fMatcherProgKey sM.mem inv =
      some (mkAmmCalleeCs (fastSerializeMem ammDpairs 3 (totalAccsBytes ammCpiSpecs3) cpiIx fMatcherProgKey) 0) := by
  have h53 : STACK_MEM_HI.toNat ≤ (ACC_MEM_LO + 53864).toNat ∧ (ACC_MEM_LO + 53864).toNat + 1856 < 2 ^ 64 := by decide
  have h76 : STACK_MEM_HI.toNat ≤ (ACC_MEM_LO + 76856).toNat ∧ (ACC_MEM_LO + 76856).toNat + 32 < 2 ^ 64 := by decide
  have h32 : STACK_MEM_HI.toNat ≤ (ACC_MEM_LO + 32216).toNat ∧ (ACC_MEM_LO + 32216).toNat + 976 < 2 ^ 64 := by decide
  have hAt (base : Ptr) (sz : Nat) (hb : STACK_MEM_HI.toNat ≤ base.toNat ∧ base.toNat + sz < 2 ^ 64)
      (ps : List BufPiece) (hEq : ∀ k : Fin sz, s0Mem (base + UInt64.ofNat k.val) = readPieces ps k.val)
      (k : Fin sz) : sM.mem (base + UInt64.ofNat k.val) = readPieces ps k.val :=
    (hMemAbv _ (by
      rw [u64_add_ofNat_toNat_noWrap (Nat.lt_trans (Nat.add_lt_add_left k.isLt _) hb.2)]
      exact Nat.le_trans hb.1 (Nat.le_add_right _ _))).trans (hEq k)
  have hCsMem : marshalCpiCalleeMem fMatcherProgKey sM.mem inv =
      fastSerializeMem ammDpairs 3 (totalAccsBytes ammCpiSpecs3) cpiIx fMatcherProgKey := by
    funext a
    unfold marshalCpiCalleeMem fastSerializeMem
    have hDlNat : inv.dataLen.toNat = 80 := congrArg UInt64.toNat hDl
    have hTot : totalAccsBytes ammCpiSpecs3 = 33872 := by decide
    rw [hRes, hSpecs, show ammCpiSpecs3.length = 3 from rfl, hIx80, hDlNat, hDl, hTot]
    dsimp only [Option.getD_some]
    split
    · rfl
    · split
      · rfl
      · split
        · refine readCpiAccs_eq_fast sM.mem ([r0, r1, r2].zip ammCpiSpecs3) ammDpairs
            (by simp [hDpLen, ammCpiSpecs3]) (fun j hj1 hj2 => ?_) _
          match j with
          | 0 => exact ⟨hDpSpecs.1.symm, hR0L.symm ▸ hDpSpecs.2.2.2.1.symm, fun k => by
              simpa only [List.getElem_zip, List.getElem_cons_zero, hR0D] using
                hAt _ 1856 h53 _ hDataEq.1 ⟨k.val, hDpSpecs.2.2.2.1 ▸ k.isLt⟩⟩
          | 1 => exact ⟨hDpSpecs.2.1.symm, hR1L.symm ▸ hDpSpecs.2.2.2.2.1.symm, fun k => by
              simpa only [List.getElem_zip, List.getElem_cons_succ, List.getElem_cons_zero, hR1D] using
                hAt _ 32 h76 _ hDataEq.2.1 ⟨k.val, hDpSpecs.2.2.2.2.1 ▸ k.isLt⟩⟩
          | 2 => exact ⟨hDpSpecs.2.2.1.symm, hR2L.symm ▸ hDpSpecs.2.2.2.2.2.symm, fun k => by
              simpa only [List.getElem_zip, List.getElem_cons_succ, List.getElem_cons_zero, hR2D] using
                hAt _ 976 h32 _ hDataEq.2.2 ⟨k.val, hDpSpecs.2.2.2.2.2 ▸ k.isLt⟩⟩
          | j + 3 => omega
        · split
          · rfl
          · split
            · rename_i _ _ _ _ hLt
              exact eq_of_beq (List.all_eq_true.mp hIxBytes
                (a.toNat - ACC_MEM_LO.toNat - (8 + 33872 + 8)) (List.mem_range.mpr (by omega)))
            · rfl
  unfold marshalCpiCalleeState marshalCpiCalleeStateWith mkAmmCalleeCs
  rw [hBnd, hCsMem, hSpecs, hInvTx]
  rfl
#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractWinnerFastCpiBase."
end Percolator.Verify.AbstractWinnerFastCpiBase
