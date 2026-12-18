import Percolator.Verify.TypedCertifiedElfBridge
import Percolator.Verify.TypedEwmaAndOcoSpecs

/- Checked EwmaOracle handlers. Commit lifting is shared in PromiseCertifiedForward. -/
set_option autoImplicit false
namespace Percolator.Verify.TypedCertifiedEwmaOracle
open LeanSVM LeanSVM.Input LeanSVM.Verify LeanSVM.AccountView LeanSVM.Math
open LeanSVM.Compiler LeanSVM.Compiler.LowerObservation LeanSVM.Compiler.ProgramMachine
open LeanSVM.Compiler.CertifiedAdmissibility LeanSVM.Compiler.CertificateSHA256
open Percolator Percolator.EwmaOracle
open Percolator.Verify.TypedCertifiedElfBridge Percolator.Verify.TypedEwmaAndOcoSpecs
def expectedElfSize : Nat := 27008
def expectedSha256Hex : String := "11bcb45e44836b54aeb7c9ddb47ee4d000dfdfd3f1e0450f1dfadce233a64f5e"
theorem entry_ok_iff {input : Ptr} {s post : SvmState} :
    EwmaOracle.entrypoint input s = (0, post) ↔ EwmaOracle.dispatch input s = .ok () post :=
  runEntry_ok_iff
def rows : OpcodeRows :=
  [(0, handleInitEwmaOracle), (1, handleCrank),
    (2, handleTriggerSettle)]
theorem dispatch_eq_of_opcode {op : UInt8} {input : Ptr} {s : SvmState} (hOp : OpcodeInput op input s) :
    EwmaOracle.dispatch input s = selectOp rows PErr.invalidInstruction op input s :=
  dispatchRows_eq rows PErr.invalidInstruction hOp
variable (art : CheckedArtifact expectedElfSize expectedSha256Hex) {lowerPriv : Input → Ptr → Prop}
  {op : UInt8} {x : Input} {s post : SvmState}

/-- Headline certified-ELF initialization theorem for `EwmaOracle.entrypoint` (Op 0). -/
theorem certified_ewmaOracle_init_pins_authorities
    (obs : CheckedCursorRuntimeObligations art EwmaOracle.dispatch lowerPriv x s)
    (hOp : OpcodeInput 0 x.ptr s) (hEntry : EwmaOracle.entrypoint x.ptr s = (0, post)) :
    ∃ (a : LoadedArtifact) (z : Output),
      CheckedElfWitness art x 0 post a z ∧
      (∀ y, ACC_MEM_LO.toNat ≤ y.toNat → (machineSvmState z).mem y = post.mem y) ∧
      type_of% (ewmaOracle_init_pins_authorities x.ptr s post
        (handler_ok_of_entry (dispatch_eq_of_opcode hOp) hEntry)) :=
  (checked_cursor_refines_dispatch_ok art obs (entry_ok_iff.mp hEntry)).elim fun a ⟨z, hW⟩ =>
    ⟨a, z, hW, hW.2.2.2.2.2.2.2.1,
      ewmaOracle_init_pins_authorities x.ptr s post (handler_ok_of_entry (dispatch_eq_of_opcode hOp) hEntry)⟩
/-- Price-step clamp bound matching `TypedEwmaAndOcoSpecs.ewmaOracle_crank_price_clamp_and_horizon`. -/
def EwmaPriceStep (cur next step : UInt64) (empty : Bool) : Prop :=
  (∃ target, next = computeSettleStepU64 cur target step empty ∧ (empty = true → next = target) ∧
      (empty = false → target ≥ cur →
        next = cur + (if target - cur < step then target - cur else step)) ∧
      (empty = false → ¬ target ≥ cur →
        next = cur - (if cur - target < step then cur - target else step))) ∨ next = cur ∨
    (∃ nudge, nudge.toNat ≤ step.toNat ∧
      ((next = (if cur + nudge ≤ MAX_PRICE then cur + nudge else MAX_PRICE) ∨
        next = (if cur > nudge + BPS_DEN then cur - nudge else BPS_DEN)) ∨
       (∃ (lastLive bandDelta : UInt64) (ahBandBps : UInt16) (premUp : Bool),
        let cand := if premUp then (if cur + nudge ≤ MAX_PRICE then cur + nudge else MAX_PRICE)
          else (if cur > nudge + BPS_DEN then cur - nudge else BPS_DEN)
        next = clampAfterHoursBandU64 cur cand lastLive bandDelta ahBandBps premUp)))

/-- Transparent crank post-state readback shared by `post` and `machineSvmState z`. -/
abbrev EwmaCrankPost (sC t : SvmState) (d : Ptr) (nextMark curSlot : UInt64) : Prop :=
  t.readU64 (d + EwoOff.ewmaPrice) = nextMark ∧ t.readU64 (d + EwoOff.lastCrankSlot) = curSlot ∧
  t.readU64 (d + EwoOff.settledPrice) = sC.readU64 (d + EwoOff.settledPrice) ∧
  readPubkey t (d + EwoOff.percProg) = readPubkey sC (d + EwoOff.percProg) ∧
  readPubkey t (d + EwoOff.market) = readPubkey sC (d + EwoOff.market) ∧
  (t.readU8 (d + EwoOff.state) = sC.readU8 (d + EwoOff.state) ∨
    t.readU8 (d + EwoOff.state) = STATE_TERMINATED)

/-- Headline certified-ELF crank security theorem for `EwmaOracle.entrypoint` (Op 1):
lifts `ewmaOracle_crank_price_clamp_and_horizon` and explicit `machineSvmState z` readback. -/
theorem certified_ewmaOracle_crank_sound
    (obs : CheckedCursorRuntimeObligations art EwmaOracle.dispatch lowerPriv x s)
    (hOp : OpcodeInput 1 x.ptr s) (hEntry : EwmaOracle.entrypoint x.ptr s = (0, post)) :
    ∃ (a : LoadedArtifact) (z : Output),
      CheckedElfWitness art x 0 post a z ∧
      ∃ (n : UInt64) (cfg : AccountView) (ix : LeanSVM.ByteSlice) (progId : Ptr)
        (mkt live ewo perc : AccountView) (st : UInt8),
        parseIxOnly x.ptr s = .ok (n, cfg, ix, progId) s ∧
        nextCursor cfg s = .ok mkt s ∧ nextCursor mkt s = .ok live s ∧
        nextCursor live s = .ok ewo s ∧ nextCursor ewo s = .ok perc s ∧
        let d := dataPtr cfg
        let m := dataPtr mkt
        s.readU8 (cfg + ABI.accIsWritableOffset) ≠ 0 ∧
        readPubkey s (ownerPtr cfg) = readPubkey s progId ∧
        s.readU64 (cfg + ABI.accDataLenOffset) = EwoOff.size ∧
        s.readU32 (d + EwoOff.magic) = MAGIC_EWMA_ORACLE ∧
        (st == STATE_LIVE || st == STATE_SETTLING) = true ∧ st = s.readU8 (d + EwoOff.state) ∧
        readPubkey s (keyPtr perc) = readPubkey s (d + EwoOff.percProg) ∧
        readPubkey s (keyPtr mkt) = readPubkey s (d + EwoOff.market) ∧
        readPubkey s (ownerPtr mkt) = readPubkey s (keyPtr perc) ∧
        s.readU64 (mkt + ABI.accDataLenOffset) = MktOff.size ∧
        s.readU32 (dataPtr mkt + MktOff.magic) = MAGIC_MARKET ∧
        (d.toNat + 376 ≤ 2 ^ 64 →
          ∃ (curSlot curTs maxAllowed nextMark : UInt64) (sClk sMd sB sC : SvmState),
            OracleAdapter.getClockSlotAndTs s = .ok (curSlot, curTs) sClk ∧
            let curMark := sClk.readU64 (m + MktOff.markPrice)
            let lastSlot := sClk.readU64 (m + MktOff.lastOracleSlot)
            let rawMax := sClk.readU64 (m + MktOff.maxMoveBps)
            let isEmpty := sClk.readU64 (m + MktOff.oiLong) == 0 &&
              sClk.readU64 (m + MktOff.oiShort) == 0 &&
              sClk.readU64 (m + MktOff.rawBasisLong) == 0 &&
              sClk.readU64 (m + MktOff.rawBasisShort) == 0
            let eff := if (curSlot == lastSlot + 1 && decide (rawMax > 1)) = true
              then rawMax >>> 1 else rawMax
            mulDiv64 curMark eff BPS_DEN sClk = .ok maxAllowed sMd ∧
            (8 ≤ sClk.stackSp.toNat → maxAllowed.toNat = curMark.toNat * eff.toNat / BPS_DEN.toNat) ∧
            EwmaPriceStep curMark nextMark maxAllowed isEmpty ∧
            cpiUpdateOracle cfg mkt ewo perc nextMark (sMd.readU8 (d + EwoOff.pdaBump)) sB =
              .ok () sC ∧
            EwmaCrankPost sC post d nextMark curSlot ∧
            (ACC_MEM_LO.toNat ≤ d.toNat →
              EwmaCrankPost sC (machineSvmState z) d nextMark curSlot)) := by
  have hDisp := entry_ok_iff.mp hEntry
  have hRun : handleCrank x.ptr s = .ok () post := by
    simpa [dispatch_eq_of_opcode hOp, selectOp, rows] using hDisp
  obtain ⟨a, z, hW⟩ := checked_cursor_refines_dispatch_ok art obs hDisp
  have hMem := hW.2.2.2.2.2.2.2.1
  obtain ⟨n, cfg, ix, progId, mkt, live, ewo, perc, st, hP, h1, h2, h3, h4,
    hWrt, hOwn, hLen, hMag, hStOk, hStEq, hPerc, hMkt, hMktOwn, hMktLen, hMktMag, hTail⟩ :=
    ewmaOracle_crank_price_clamp_and_horizon x.ptr s post hRun
  refine ⟨a, z, hW, n, cfg, ix, progId, mkt, live, ewo, perc, st, hP, h1, h2, h3, h4,
    hWrt, hOwn, hLen, hMag, hStOk, hStEq, hPerc, hMkt, hMktOwn, hMktLen, hMktMag, fun hD => ?_⟩
  obtain ⟨sC, curSlot, curTs, maxAllowed, nextMark, sClk, sMd, sB,
    hClk, hMd, hQuot, hStep, hCpi, ⟨hEwma, hSlot, hSet, hPerc', hMkt', hSt'⟩, _⟩ := hTail hD
  exact ⟨curSlot, curTs, maxAllowed, nextMark, sClk, sMd, sB, sC,
    hClk, hMd, hQuot, hStep, hCpi, ⟨hEwma, hSlot, hSet, hPerc', hMkt', hSt'⟩, fun hAcc =>
    ⟨(accMemEq_readU64_off hMem (dataPtr cfg) EwoOff.ewmaPrice hAcc
        (show (dataPtr cfg).toNat + 336 + 8 ≤ 2 ^ 64 from by omega)).trans hEwma,
     (accMemEq_readU64_off hMem (dataPtr cfg) EwoOff.lastCrankSlot hAcc
        (show (dataPtr cfg).toNat + 352 + 8 ≤ 2 ^ 64 from by omega)).trans hSlot,
     (accMemEq_readU64_off hMem (dataPtr cfg) EwoOff.settledPrice hAcc
        (show (dataPtr cfg).toNat + 344 + 8 ≤ 2 ^ 64 from by omega)).trans hSet,
     (accMemEq_readPubkey_off hMem (dataPtr cfg) EwoOff.percProg hAcc
        (show (dataPtr cfg).toNat + 16 + 32 ≤ 2 ^ 64 from by omega)).trans hPerc',
     (accMemEq_readPubkey_off hMem (dataPtr cfg) EwoOff.market hAcc
        (show (dataPtr cfg).toNat + 48 + 32 ≤ 2 ^ 64 from by omega)).trans hMkt',
     (accMemEq_readU8_off hMem (dataPtr cfg) EwoOff.state hAcc
        (show (dataPtr cfg).toNat + 4 < 2 ^ 64 from by omega)).symm ▸ hSt'⟩⟩
theorem certified_ewmaOracle_unknown_opcode_rejects
    (obs : CheckedCursorRuntimeObligations art EwmaOracle.dispatch lowerPriv x s)
    (hOp : OpcodeInput op x.ptr s) (hGe : 3 ≤ op.toNat) :
    CheckedCursorMachineOutcome art x PErr.invalidInstruction s ∧ PErr.invalidInstruction ≠ 0 :=
  checked_cursor_refines_err_nonzero art obs
    ((dispatch_eq_of_opcode hOp).trans (selectOp_past hGe (by decide))) (by decide)

theorem certified_ewmaOracle_full_cursor_replay_chain_commit (cert : FullCursorReplayCertificate) :
    CursorReplayChainCommit cert EwmaOracle.dispatch expectedElfSize expectedSha256Hex :=
  fullCursorReplay_chain_commit cert _

end Percolator.Verify.TypedCertifiedEwmaOracle
#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedCertifiedEwmaOracle."
