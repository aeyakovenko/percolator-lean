import Percolator.Verify.AbstractWinnerFastCpiBase
import LeanSVM.Verify.Hygiene

/-!
O(1) CPI writeback theorem (`fastFront_marshal_sysInvoke`) for both `mode = 1` (`#172`) and
`mode = 4` (`#173`) Op 23 witnesses without kernel evaluation of `marshalCpiCalleeMem`.
-/

set_option autoImplicit false

namespace Percolator.Verify.AbstractWinnerFastCpi

open LeanSVM LeanSVM.Input LeanSVM.Verify LeanSVM.Verify.MathSpecs LeanSVM.Verify.DoStep
open LeanSVM.Verify.HandlerAuto LeanSVM.Verify.TxCommitFrame LeanSVM.Verify.WitnessAuto
open Percolator Percolator.OracleAmmMatcher Percolator.Core.TradeAndLiqOps
open Percolator.Verify.TypedReduceOnlyMultiLegDispatch Percolator.Verify.TypedVaultLpOracleAmmFront
open Percolator.Verify.AbstractWinnerFrontedSetup Percolator.Verify.AbstractWinnerFrontedFixture
open Percolator.Verify.AbstractWinnerFastCpiBase

theorem fastFront_marshal_sysInvoke {c0 : Chain} {metas : List TxAccMeta} {ix cpiIx : ByteArray}
    {s0 tAmm : SvmState} {ammDpairs : List (List BufPiece × Nat × SerializedAccSpec)}
    {mode side : UInt8} {fq nAccs progPtr : UInt64}
    (hB : AgaveTxBounds c0 metas [fOwnerWKey] ix) (hLen : 6 ≤ metas.length)
    (hSer : serializeTxWithCpi c0 metas [fOwnerWKey] ix fProgId fRealOracleAmmCpi = s0)
    (hFrontChk : fastFrontCheck s0 cpiIx mode side fq nAccs progPtr = true)
    (hDpLen : ammDpairs.length = 3)
    (hDpSpecs : (ammDpairs[0]'(by omega)).2.2 = fSpec5 ∧ (ammDpairs[1]'(by omega)).2.2 = fSpec7 ∧
      (ammDpairs[2]'(by omega)).2.2 = fSpec3Ro ∧ (ammDpairs[0]'(by omega)).2.1 = 1856 ∧
      (ammDpairs[1]'(by omega)).2.1 = 32 ∧ (ammDpairs[2]'(by omega)).2.1 = 976)
    (hDataEq :
      (∀ k : Fin 1856, s0.mem (ACC_MEM_LO + 53864 + UInt64.ofNat k.val) =
        readPieces (ammDpairs[0]'(by omega)).1 k.val) ∧
      (∀ k : Fin 32, s0.mem (ACC_MEM_LO + 76856 + UInt64.ofNat k.val) =
        readPieces (ammDpairs[1]'(by omega)).1 k.val) ∧
      (∀ k : Fin 976, s0.mem (ACC_MEM_LO + 32216 + UInt64.ofNat k.val) =
        readPieces (ammDpairs[2]'(by omega)).1 k.val))
    (hAmm : OracleAmmMatcher.dispatch ACC_MEM_LO (ammFastState ammDpairs cpiIx) = .ok () tAmm) :
    ∃ f sM sC,
      matcherFront ACC_MEM_LO s0 = .ok f sM ∧
      sM.slot = 100 ∧ sM.stackSp = 12884901056 ∧ f.ctxBuf = 12884901312 ∧
      f.dData = ACC_MEM_LO + 96 ∧ f.takerData = ACC_MEM_LO + 10568 ∧
      f.lpData = ACC_MEM_LO + 32216 ∧ f.mcData = ACC_MEM_LO + 53864 ∧ f.k = 1 ∧
      f.n = nAccs ∧ f.afterMkts = ACC_MEM_LO + 76768 ∧ f.progId = progPtr ∧ f.reqSeq = 1 ∧
      f.mktArr = 12884901784 ∧ sM.readU64 f.mktArr = ACC_MEM_LO + 65968 ∧
      (ACC_MEM_LO + 55720).toNat ≤ f.ixPtr.toNat ∧ f.ixPtr.toNat + 20 < 2 ^ 64 ∧
      sM.readU8 (f.ixPtr + 2) = mode ∧ sM.readU8 (f.ixPtr + 3) = side ∧
      sM.readU64 (f.ixPtr + 4) = fq ∧ sM.readU64 (f.ixPtr + 12) = 0 ∧
      (let inv := decodeCpiInvocation sM.mem f.wire.1 f.wire.2.1 f.wire.2.2 0 0
        sM.callerProgramId sM.txDataAllocated sM.callerSlotPrivileges
        sM.slot sM.epochStartTimestamp sM.epoch sM.leaderScheduleEpoch
        sM.unixTimestamp sM.rent sM.callerSlotOrigDataLens
       isProgInv fMatcherProgKey sM.mem inv ∧
       marshalCpiCalleeState fMatcherProgKey sM.mem inv =
         some (mkAmmCalleeCs (fastSerializeMem ammDpairs 3 (totalAccsBytes ammCpiSpecs3)
           cpiIx fMatcherProgKey) 0) ∧
       OracleAmmMatcher.entrypoint ACC_MEM_LO (ammFastState ammDpairs cpiIx) = (0, tAmm)) ∧
      sysInvokeSignedC f.wire.1 f.wire.2.1 f.wire.2.2 0 0 sM = .ok 0 sC ∧
      sC.stackSp = 12884901056 ∧ sC.slot = 100 ∧
      (∀ x, ¬ inSpanNat (ACC_MEM_LO + 53864) 1856 x → sC.mem x = sM.mem x) ∧
      (∀ k : Nat, k < 1856 →
        sC.mem (ACC_MEM_LO + 53864 + UInt64.ofNat k) = tAmm.mem (ACC_MEM_LO + 96 + UInt64.ofNat k)) := by
  unfold fastFrontCheck at hFrontChk
  cases hFr : matcherFront ACC_MEM_LO s0 with
  | err _ _ =>
    rw [hFr] at hFrontChk
    cases hFrontChk
  | ok f sM =>
  rw [hFr] at hFrontChk
  have hW := matcherFront_wire hB hLen (hSer.symm ▸ hFr)
  have hCpi := hW.1
  have hMemAbv : ∀ x : Ptr, STACK_MEM_HI.toNat ≤ x.toNat → sM.mem x = s0.mem x :=
    hSer ▸ hW.2.2.2.2.2.2.2.2.2.2.2.1
  have hBody := hFrontChk
  unfold fastFrontBodyCheck at hBody
  dsimp only at hBody
  generalize hInvEq : decodeCpiInvocation sM.mem f.wire.1 f.wire.2.1 f.wire.2.2 0 0
    sM.callerProgramId sM.txDataAllocated sM.callerSlotPrivileges
    sM.slot sM.epochStartTimestamp sM.epoch sM.leaderScheduleEpoch
    sM.unixTimestamp sM.rent sM.callerSlotOrigDataLens = inv at hBody
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hBody
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hWire, hSlot⟩, hSp⟩, hCtx⟩, hD⟩, hTk⟩, hLp⟩, hMc⟩, hK⟩,
    hN⟩, hAfter⟩, hProgP⟩, hReq⟩, hMkt⟩, hMkt0⟩, hIxLo⟩, hIxHi⟩, hIxM⟩, hIxS⟩, hIxQ⟩, hIxLm⟩, hTxA⟩,
    hBl⟩, hMode⟩, hPriv⟩, hInfosOk⟩, hTgt⟩, hBnd⟩, hSpecs⟩, hInvTx⟩, hDl⟩, hIx80⟩, hIxBytes⟩,
    hLens⟩, hInc⟩, hRest⟩ := hBody
  obtain ⟨i0, i1, i2, r0, r1, r2, hInf, hRes, hI0, hI1, hI2, hR0, hR1D, hR1L, hR2,
    hW0, hO0, hW1, hW2, hWr0M, hOr0M, hWr1M, hWr2M, hS0I⟩ := fastFrontInfosCheck_elim hRest
  have ⟨hi0I, hi0Lm, hi0O, hi0D, hi0L⟩ := fastInfoOk_elim hI0
  have ⟨_, _, _, _, _⟩ := fastInfoOk_elim hI1
  have ⟨_, _, _, _, _⟩ := fastInfoOk_elim hI2
  have ⟨hr0I, hr0Lm, hr0O, hr0D, hr0L⟩ := fastInfoOk_elim hR0
  have ⟨_, _, _, hr2D, hr2L⟩ := fastInfoOk_elim hR2
  have hMar := marshal_eq_fast hMemAbv hRes hSpecs hBnd hInvTx hDl hIx80 hIxBytes
    hr0D hr0L hR1D hR1L hr2D hr2L hDpLen hDpSpecs hDataEq
  have hCall : sM.cpiHandler sM.mem inv = (0, fun x =>
      if TypedVaultLpOracleAmmHandler.oracleAmmWriteAllowed sM.mem inv x then
        commitCpiCalleeWritable sM.mem inv tAmm x
      else sM.mem x) := by
    rw [hCpi]
    unfold fRealOracleAmmCpi oracleAmmCpiHandler
    rw [hTgt]
    simp only [↓reduceIte, hMar]
    rw [show { mkAmmCalleeCs (fastSerializeMem ammDpairs 3 (totalAccsBytes ammCpiSpecs3)
      cpiIx fMatcherProgKey) 0 with slot := 100 } = ammFastState ammDpairs cpiIx from rfl, hAmm]
  let propMem := fun x =>
    if TypedVaultLpOracleAmmHandler.oracleAmmWriteAllowed sM.mem inv x then
      commitCpiCalleeWritable sM.mem inv tAmm x
    else sM.mem x
  have p0 : memReadU64 propMem (i0.infoPtr + 16) = memReadU64 sM.mem (i0.infoPtr + 16) :=
    prop_u64_below hInf hi0D hi0L hW0 hO0 hW1 hW2 (by
      rw [hi0I]
      decide)
  have hIncEq : cpiTotalDataIncrease sM.mem propMem inv inv.infos = 0 := by
    rw [← hInc, hInf]
    simp only [cpiTotalDataIncrease, hW0, hO0, hW1, hW2, p0, Bool.not_true,
      Bool.false_or, Bool.false_eq_true, ↓reduceIte, Bool.not_false, Bool.true_or]
  have hLensEq : cpiDataLensValid sM.mem propMem inv inv.infos = true := by
    rw [← hLens, hInf]
    have l0 : memReadU64 propMem (i0.lamportsPtr + 8) = memReadU64 sM.mem (i0.lamportsPtr + 8) :=
      prop_u64_below hInf hi0D hi0L hW0 hO0 hW1 hW2 (by
        rw [hi0Lm]
        decide)
    simp only [cpiDataLensValid, List.all_cons, List.all_nil, hW0, hO0, hW1, hW2, p0, l0,
      Bool.not_true, Bool.false_or, Bool.false_eq_true, ↓reduceIte, Bool.not_false,
      Bool.true_or, Bool.and_true]
  have hW0Win : cpiWriteWindowOf sM.mem propMem inv i0 .direct =
      some ⟨i0.lamportsPtr, true, i0.ownerPtr, i0.infoPtr, i0.dataPtr, 1856, true⟩ := by
    unfold cpiWriteWindowOf
    have hI16 : memReadU64 sM.mem (i0.infoPtr + 16) = 1856 := by
      simpa [SvmState.readU64, memReadU64_eq_readU64] using hS0I
    simp only [hW0, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hO0, Bool.true_or,
      show (CpiWritebackMode.direct == .committed) = false from rfl, Bool.false_or, p0, hI16, hi0L]
    rfl
  let win0 : CpiWriteWindow := ⟨i0.lamportsPtr, true, i0.ownerPtr, i0.infoPtr, i0.dataPtr, 1856, true⟩
  have hModeEq : cpiModeOf sM inv = .direct := by
    cases hm : cpiModeOf sM inv with
    | direct => rfl
    | committed =>
      rw [hm] at hMode
      cases hMode
  have hWins : inv.infos.filterMap (cpiWriteWindowOf sM.mem propMem inv · (cpiModeOf sM inv)) = [win0] := by
    rw [hModeEq, hInf]
    simp only [List.filterMap_cons, hW0Win, show cpiWriteWindowOf sM.mem propMem inv i1 .direct = none by
      unfold cpiWriteWindowOf
      simp [hW1], show cpiWriteWindowOf sM.mem propMem inv i2 .direct = none by
      unfold cpiWriteWindowOf
      simp [hW2], List.filterMap_nil]
    rfl
  have hSys : sysInvokeSignedC f.wire.1 f.wire.2.1 f.wire.2.2 0 0 sM = .ok 0
      { sM with
        mem := fun a => if [win0].any (·.contains a) then propMem a else sM.mem a,
        txDataAllocated := sM.txDataAllocated + 0,
        returnData := (match sM.cpiReturnDataHandler sM.mem inv with
          | none => (([] : List UInt8), ([] : List UInt8))
          | some (pid, rdata) => if rdata.isEmpty then ([], []) else (rdata, pid)).1,
        returnDataProgramId := (match sM.cpiReturnDataHandler sM.mem inv with
          | none => (([] : List UInt8), ([] : List UInt8))
          | some (pid, rdata) => if rdata.isEmpty then ([], []) else (rdata, pid)).2,
        cpiBaselineMem := if sM.cpiBaselineMem.isSome then
          some (fun a => if [win0].any (·.contains a) then propMem a else sM.mem a)
          else sM.cpiBaselineMem,
        cpiTrace := sM.cpiTrace ++ [inv] } := by
    unfold sysInvokeSignedC
    simp only [not_b hWire, Bool.false_eq_true, ite_false]
    rw [hInvEq]
    have hBlF : sM.cpiBaselineMem.isSome = false := by simp [hBl]
    have hNe0 : ((0 : UInt64) != 0) = false := rfl
    have hMc : (cpiModeOf sM inv == CpiWritebackMode.committed) = false := by
      rw [hModeEq]
      rfl
    have hInc' := hIncEq
    have hLens' := hLensEq
    have hWins' := hWins
    dsimp only [propMem] at hInc' hLens' hWins'
    simp only [hPriv, hInfosOk, Bool.not_true, Bool.or_self, Bool.false_eq_true, ↓reduceIte,
      hBlF, Bool.false_and, hCall, hNe0, hMc, hLens', hInc', hTxA,
      show (0 : UInt64) + 0 = 0 from rfl,
      show ((0 : UInt64) < 0 || (0 : UInt64) > MAX_TX_DATA_ALLOC) = false from by decide, hWins']
    rfl
  refine ⟨f, sM, _, rfl, hSlot, hSp, hCtx, hD, hTk, hLp, hMc, hK, hN, hAfter, hProgP, hReq, hMkt,
    hMkt0, hIxLo, hIxHi, hIxM, hIxS, hIxQ, hIxLm, ?_, hSys, hSp, hSlot, ?_, ?_⟩
  · rw [hInvEq]
    refine ⟨(isProgInvBool_eq_true_iff _ _ _).mp hTgt, hMar, ?_⟩
    unfold OracleAmmMatcher.entrypoint SolanaM.runEntry
    rw [hAmm]
  · intro x hx
    dsimp only
    by_cases hAny : [win0].any (·.contains x) = true
    · simp only [hAny, ↓reduceIte]
      have hLt53 : x.toNat < (ACC_MEM_LO + 53864).toNat := by
        simp only [List.any_cons, List.any_nil, Bool.or_false] at hAny
        unfold CpiWriteWindow.contains win0 at hAny
        dsimp only at hAny
        rw [hi0Lm, hi0O, hi0I, hi0D] at hAny
        simp only [Bool.true_and, Bool.or_eq_true, decide_eq_true_eq] at hAny
        rcases hAny with h1 | (((h2 | h3) | h4) | h5)
        · exact Nat.lt_trans (u64_sub_lt_toNat (by decide) h1).2 (by decide)
        · exact Nat.lt_trans (u64_sub_lt_toNat (by decide) h2).2 (by decide)
        · exact Nat.lt_trans (u64_sub_lt_toNat (by decide) h3).2 (by decide)
        · exact Nat.lt_of_lt_of_le (u64_sub_lt_toNat (by decide) h4).2 (by decide)
        · have hIn := u64_sub_lt_toNat (by decide) h5
          rw [show (1856 : UInt64).toNat = 1856 from rfl] at hIn
          exact absurd ⟨hIn.1, by omega⟩ hx
      exact prop_agree_below hInf hi0D hi0L hW0 hO0 hW1 hW2 hLt53
    · simp [Bool.eq_false_iff.mpr hAny]
  · intro k hk
    dsimp only
    have hk64 : k < UInt64.size := Nat.lt_trans hk (by decide)
    have hkNat : (UInt64.ofNat k).toNat = k := UInt64.toNat_ofNat_of_lt hk64
    have h53 : (ACC_MEM_LO + 53864).toNat + 1856 < 2 ^ 64 := by decide
    have h1 : (ACC_MEM_LO + 53864 + UInt64.ofNat k).toNat = (ACC_MEM_LO + 53864).toNat + k :=
      u64_add_ofNat_toNat_noWrap (by omega)
    have hAny : [win0].any (·.contains (ACC_MEM_LO + 53864 + UInt64.ofNat k)) = true := by
      simp only [List.any_cons, List.any_nil, Bool.or_false]
      unfold CpiWriteWindow.contains win0
      dsimp only
      rw [hi0D]
      simp only [Bool.true_and, Bool.or_eq_true, decide_eq_true_eq]
      refine Or.inr (Or.inr ?_)
      have hSub : ACC_MEM_LO + 53864 + UInt64.ofNat k - (ACC_MEM_LO + 53864) = UInt64.ofNat k := by
        apply UInt64.toNat_inj.mp
        rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by omega)), h1,
          Nat.add_sub_cancel_left, hkNat]
      rw [hSub]
      exact UInt64.lt_iff_toNat_lt.mpr (by
        rw [hkNat]
        exact hk)
    have hAl : TypedVaultLpOracleAmmHandler.oracleAmmWriteAllowed sM.mem inv
        (ACC_MEM_LO + 53864 + UInt64.ofNat k) = true := by
      unfold TypedVaultLpOracleAmmHandler.oracleAmmWriteAllowed
      rw [hInf]
      refine List.any_eq_true.mpr ⟨i0, List.mem_cons_self, ?_⟩
      simp only [hW0, hO0, Bool.true_and, decide_eq_true_eq, hi0D, hi0L]
      unfold inSpanNat
      rw [h1]
      have h2 : (1856 : UInt64).toNat = 1856 := rfl
      omega
    simp only [hAny, ↓reduceIte]
    dsimp only [propMem]
    rw [hAl]
    simp only [↓reduceIte]
    have hWr0 := commitCpiCalleeWritable_data_byte sM.mem inv tAmm hRes (i := 0) (by simp) k
      (by
        simp [hSpecs]
        rfl) hWr0M hOr0M
      (by
        simp only [List.getElem_cons_zero, hr0D, hr0L]
        decide)
      (by simpa [hr0L] using hk)
      (by
        simp only [List.getElem_cons_zero, hr0D, hr0Lm]
        intro hIn
        unfold inSpan at hIn
        have hL : (ACC_MEM_LO + 53848).toNat + (8 : UInt64).toNat < (ACC_MEM_LO + 53864).toNat := by decide
        rw [h1] at hIn
        omega)
      (by
        intro j hj hlt _ hWj
        have hjCases : j = 1 ∨ j = 2 := by
          simp only [List.length_cons, List.length_nil] at hj
          omega
        rcases hjCases with rfl | rfl
        · exact absurd hWj (by simpa using hWr1M)
        · exact absurd hWj (by simpa using hWr2M))
    simp only [List.getElem_cons_zero, hr0D, hSpecs] at hWr0
    exact hWr0

#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractWinnerFastCpi."

end Percolator.Verify.AbstractWinnerFastCpi
