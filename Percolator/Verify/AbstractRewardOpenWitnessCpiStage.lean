import Percolator.Verify.AbstractRewardOpenWitnessCpiMarshal
import LeanSVM.Verify.CpiStaging

/-!
Forward staging, PDA-signer discharge, and privilege/account-info validation for `claimBody`.
-/

namespace Percolator.Verify.AbstractRewardOpenWitnessCpiStage

open LeanSVM LeanSVM.Verify LeanSVM.Verify.WireAuto LeanSVM.Verify.WireAuto.CpiBufAuto
open LeanSVM.Verify.MathSpecs LeanSVM.Verify.CpiInvokeAuto LeanSVM.Verify.CpiStaging
open Percolator Percolator.Core Percolator.RewardModule
open Percolator.Verify.TypedRewardFullTrace
open Percolator.Verify.AbstractRewardOpenWitnessCpiMarshal

theorem pda3_buf_signedBySeeds {s z : SvmState} {sbuf keySeedPtr keyPtr : Ptr}
    {tagU32 : UInt32} {bump : UInt8}
    (hSbufPos : 0 < sbuf.toNat) (hSbufNW : sbuf.toNat + 72 < 2 ^ 64)
    (hSeedLo : STACK_MEM_HI.toNat ≤ keySeedPtr.toNat) (hSeedNW : keySeedPtr.toNat + 32 < 2 ^ 64)
    (hKeyLo : STACK_MEM_HI.toNat ≤ keyPtr.toNat) (hKeyNW : keyPtr.toNat + 32 < 2 ^ 64)
    (hCallerL : z.callerProgramId.length = 32)
    (hAbv : ∀ x : UInt64, STACK_MEM_HI.toNat ≤ x.toNat → z.mem x = s.mem x)
    (hBuf : SplTokenSpecs.Pda3BufAt z sbuf tagU32 keySeedPtr bump)
    (hPda : pdaDerive (pda3SeedsBytes tagU32 (readPubkey s keySeedPtr) bump) z.callerProgramId =
      pubkeyToBytes (readPubkey s keyPtr))
    (hOff : ConcreteIsOffCurvePda (readPubkey s keyPtr)) :
    cpiSignedBySeeds z.mem z.callerProgramId keyPtr (sbuf + 56) 1 = true := by
  rcases hBuf with ⟨hTag, hBump, hA0, hL0, hA1, hL1, hA2, hL2, hS0, hSL⟩
  have hNe : ∀ c : UInt64, c.toNat ≤ 64 → sbuf + c ≠ 0 := fun c hc h => by
    have := congrArg UInt64.toNat h
    rw [u64_add_toNat_noWrap (by omega)] at this
    change _ = 0 at this
    omega
  have hSbufNe : sbuf ≠ 0 := fun h => by
    have := congrArg UInt64.toNat h
    change sbuf.toNat = 0 at this
    omega
  have hSeedNe : keySeedPtr ≠ 0 := fun h => by
    have := congrArg UInt64.toNat h
    change keySeedPtr.toNat = 0 at this
    have : 0 < STACK_MEM_HI.toNat := by decide
    omega
  have hA0' : memReadU64 z.mem (sbuf + 8) = sbuf := hA0
  have hL0' : memReadU64 z.mem (sbuf + 8 + 8) = 4 := by
    rw [u64_add_assoc, show (8 : UInt64) + 8 = 16 from rfl]
    exact hL0
  have hA1' : memReadU64 z.mem (sbuf + 8 + 16) = keySeedPtr := by
    rw [u64_add_assoc, show (8 : UInt64) + 16 = 24 from rfl]
    exact hA1
  have hL1' : memReadU64 z.mem (sbuf + 8 + 16 + 8) = 32 := by
    rw [u64_add_assoc, u64_add_assoc, show (8 : UInt64) + (16 + 8) = 32 from rfl]
    exact hL1
  have hA2' : memReadU64 z.mem (sbuf + 8 + 16 + 16) = sbuf + 4 := by
    rw [u64_add_assoc, u64_add_assoc, show (8 : UInt64) + (16 + 16) = 40 from rfl]
    exact hA2
  have hL2' : memReadU64 z.mem (sbuf + 8 + 16 + 16 + 8) = 1 := by
    rw [u64_add_assoc, u64_add_assoc, u64_add_assoc, show (8 : UInt64) + (16 + (16 + 8)) = 48 from rfl]
    exact hL2
  have hSL' : memReadU64 z.mem (sbuf + 56 + 8) = 3 := by
    rw [u64_add_assoc, show (56 : UInt64) + 8 = 64 from rfl]
    exact hSL
  have hPkEq : ∀ p : Ptr, STACK_MEM_HI.toNat ≤ p.toNat → p.toNat + 32 < 2 ^ 64 →
      readPubkey z p = readPubkey s p := fun p hp hnw =>
    readPubkey_eq_of_mem_agree (by omega) fun x hx => hAbv x (by
      unfold inSpanNat at hx
      omega)
  have hDec : decodeSignerSeedGroup z.mem (sbuf + 8) (3 : UInt64).toNat =
      some (pda3SeedsBytes tagU32 (readPubkey s keySeedPtr) bump) := by
    change decodeSignerSeedGroup z.mem (sbuf + 8) 3 = _
    simp only [decodeSignerSeedGroup, hA0', hL0', hA1', hL1', hA2', hL2',
      show decide ((4 : UInt64) > MAX_PDA_SEED_LEN) = false by decide,
      show decide ((32 : UInt64) > MAX_PDA_SEED_LEN) = false by decide,
      show decide ((1 : UInt64) > MAX_PDA_SEED_LEN) = false by decide,
      show ((4 : UInt64) != 0) = true by decide, show ((32 : UInt64) != 0) = true by decide,
      show ((1 : UInt64) != 0) = true by decide,
      beq_false_of_ne hSbufNe, beq_false_of_ne hSeedNe, beq_false_of_ne (hNe 4 (by decide)),
      Bool.true_and, Bool.false_or, Bool.false_eq_true, ↓reduceIte,
      show (4 : UInt64).toNat = 4 from rfl, show (32 : UInt64).toNat = 32 from rfl,
      show (1 : UInt64).toNat = 1 from rfl, List.append_nil]
    rw [memReadBytes_4_eq_u32ToLeBytes, memReadBytes_32_eq_pubkeyToBytes,
      show memReadU32 z.mem sbuf = z.readU32 sbuf from rfl, hTag, hPkEq keySeedPtr hSeedLo hSeedNW]
    simp only [memReadBytes, hBump]
    unfold pda3SeedsBytes
    rw [List.append_assoc]
  have hDig : pdaDerive (pda3SeedsBytes tagU32 (readPubkey s keySeedPtr) bump) z.callerProgramId =
      memReadBytes z.mem keyPtr 32 := by
    rw [memReadBytes_32_eq_pubkeyToBytes, hPkEq keyPtr hKeyLo hKeyNW]
    exact hPda
  have hOffBytes : Ed25519.isOffCurveBytes
      (pdaDerive (pda3SeedsBytes tagU32 (readPubkey s keySeedPtr) bump) z.callerProgramId) = true :=
    hPda ▸ (concreteIsOffCurvePda_iff_isOffCurveBytes (readPubkey s keyPtr)).mp hOff
  exact cpiSignedBySeeds_of_decoded (numSeeds := 3) (hNe 56 (by decide)) (by decide)
    (fun _ => hNe 8 (by decide)) hCallerL hS0 hSL' hDec hDig hOffBytes

/-- Stage `claimBody` prefix (`stackAlloc 632`, `claimMarshal`, `writeRewPdaSeeds`) and discharge
`CpiInvokeSpec`, payload bytes, `cpiPrivilegesValid`, and `cpiAccountInfosValid`. -/
theorem claim_stage_all {s : SvmState}
    {prog dex mkt auth mint vault dest tok : AccountView} {amount : UInt64} {cfg : Ptr} {bump : UInt8}
    (room : StackRoom s 633) (hSpLo : STACK_MEM_LO.toNat + 632 ≤ s.stackSp.toNat)
    (mems : ∀ a ∈ [dex, mkt, auth, mint, vault, dest, tok], inAccMem a 88)
    (nodup : ([dex, mkt, auth, mint, vault, dest, tok].map (accKey s)).Nodup)
    (hCfgLo : STACK_MEM_HI.toNat ≤ cfg.toNat) (hCfgNW : cfg.toNat + 32 < 2 ^ 64)
    (hCallerL : s.callerProgramId.length = 32)
    (hW0 : SplTokenSpecs.accCallerWritable s dex = true)
    (hW1 : SplTokenSpecs.accCallerWritable s mkt = true)
    (hW4 : SplTokenSpecs.accCallerWritable s vault = true)
    (hW5 : SplTokenSpecs.accCallerWritable s dest = true)
    (hSlots : ∀ a ∈ [dex, mkt, auth, mint, vault, dest, tok], CallerAccount s a)
    (hPda : pdaDerive (pda3SeedsBytes TAG_REW_AUTH (readPubkey s cfg) bump) s.callerProgramId =
      pubkeyToBytes (accKey s auth))
    (hOff : ConcreteIsOffCurvePda (accKey s auth)) :
    let buf := s.stackSp - 632
    let vs := [dex, mkt, auth, mint, vault, dest, tok]
    let L := metasFirstLayout buf (claimEntries dex mkt auth mint vault dest tok) vs (buf + 560 + 56) 1
    ∃ u z,
      stackAlloc 632 s = .ok buf { s with stackSp := buf } ∧
      claimMarshal buf prog dex mkt auth mint vault dest tok amount { s with stackSp := buf } = .ok () u ∧
      writeRewPdaSeeds (buf + 560) cfg bump u = .ok (buf + 560 + 56) z ∧
      CpiInvokeSpec s z L.call prog ⟨buf + 544, 9⟩ L.entries L.views ∧
      memReadBytes z.mem (L.call.inv z).dataPtr 9 = [IxOp.claimReward] ++ u64ToLeBytes amount ∧
      cpiPrivilegesValid z.mem (L.call.inv z) = true ∧
      cpiAccountInfosValid z.mem (L.call.inv z) = true ∧
      z.stackSp = buf ∧ z.slot = s.slot ∧ z.txDataAllocated = s.txDataAllocated ∧
      z.cpiHandler = s.cpiHandler ∧ z.callerProgramId = s.callerProgramId ∧
      CfgKept s z ∧
      (∀ x : UInt64, STACK_MEM_HI.toNat ≤ x.toNat → z.mem x = s.mem x) := by
  intro buf vs L
  have hStackLo : STACK_MEM_LO.toNat = 0x200000000 := by decide
  have hStackHi : STACK_MEM_HI.toNat = 0x300000000 := by decide
  have h632 : (632 : UInt64).toNat = 632 := rfl
  have hR1 : 633 ≤ s.stackSp.toNat := room.1
  have hR2 : s.stackSp.toNat ≤ STACK_MEM_HI.toNat := room.2
  have hBufNat : buf.toNat = s.stackSp.toNat - 632 :=
    u64_sub_toNat_noWrap (UInt64.le_iff_toNat_le.mpr (Nat.le_trans (by decide : (632 : UInt64).toNat ≤ 633) hR1))
  have hBufLo : STACK_MEM_LO.toNat ≤ buf.toNat := hBufNat ▸ Nat.le_sub_of_add_le hSpLo
  have hBufHi : buf.toNat + 632 ≤ STACK_MEM_HI.toNat := by
    rw [hBufNat, Nat.sub_add_cancel (Nat.le_trans (by decide : 632 ≤ 633) hR1)]
    exact hR2
  have hS560 : (buf + 560).toNat = buf.toNat + 560 := u64_add_toNat_noWrap (by
    change buf.toNat + 560 < 2 ^ 64
    have : STACK_MEM_HI.toNat < 2 ^ 64 := by decide
    exact Nat.lt_of_le_of_lt (Nat.le_trans (Nat.add_le_add_left (by decide : 560 ≤ 632) _) hBufHi) this)
  have hAlloc : stackAlloc 632 s = .ok buf { s with stackSp := buf } := by
    unfold stackAlloc rawStackAlloc
    rw [show (((632 : UInt64) + 7) &&& 0xfffffffffffffff8) = 632 from by decide]
  have bg : CpiScratchBudget s 632 buf := ⟨room.mono (by decide), UInt64.lt_iff_toNat_lt.mpr room.1, rfl⟩
  have h7 : (7 : Nat) ≤ 255 := by decide
  have fits : L.Fits buf s.stackSp := bg.fits_metasFirst (by decide : 40 + 16 * 7 + 56 * 7 ≤ 632) h7 h7
  obtain ⟨s2, sM, sI, u, hOp, hM, hI, hX, _, scU, cfgU, metas, infos, hdr, bytes, _⟩ :=
    CpiStaging.stageWord (L := L) (km := 40) (ki := 152) (kd := 544) prog IxOp.claimReward
      amount bg fits mems rfl rfl rfl (by decide)
      (by
        change 40 + 16 * 7 ≤ 544
        decide)
      (by
        change 152 + 56 * 7 ≤ 544
        decide)
      (by decide)
  have hMarshal : claimMarshal buf prog dex mkt auth mint vault dest tok amount
      { s with stackSp := buf } = .ok () u := by
    obtain ⟨_, v, h1, h2⟩ := (bind_ok_iff ..).mp hOp
    exact (bind_ok_iff ..).mpr ⟨(), v, h1, (bind_ok_iff ..).mpr ⟨(), s2, h2,
      (bind_ok_iff ..).mpr ⟨(), sM, hM, (bind_ok_iff ..).mpr ⟨(), sI, hI, hX⟩⟩⟩⟩
  obtain ⟨z, hSeeds⟩ : ∃ z, writeRewPdaSeeds (buf + 560) cfg bump u = .ok (buf + 560 + 56) z := ⟨_, rfl⟩
  obtain ⟨_, spZ, hdZ, cpZ, txZ, slZ, pdaBuf, outZ, cfgZ⟩ :=
    writePdaSigner3_ok_spec (buf + 560) TAG_REW_AUTH cfg bump u z (buf + 560 + 56) (by omega) hSeeds
  have hPrivZ : z.callerSlotPrivileges = u.callerSlotPrivileges :=
    SplTokenSpecs.mirrorWritePdaSigner3_callerSlotPrivileges hSeeds
  have hTrZ : z.cpiTrace = u.cpiTrace := by
    unfold writeRewPdaSeeds storeU32 rawStoreU32 storeU8 rawStoreU8 storeU64 rawStoreU64 at hSeeds
    simp only [Bind.bind, SolanaM.bind, Pure.pure, SolanaM.pure] at hSeeds
    cases hSeeds
    rfl
  have scZ : CpiScratchFrame buf s.stackSp s z :=
    ⟨spZ.trans scU.sp, hdZ.trans scU.handler, cpZ.trans scU.caller, txZ.trans scU.txAlloc,
      slZ.trans scU.slot, hTrZ.trans scU.trace, hPrivZ.trans scU.privileges,
      fun x hx => (outZ x (by
        unfold inSpanNat
        have := room.2
        omega)).trans (scU.outside x hx)⟩
  have hOutDisj : ∀ k w : Nat, k + w ≤ 560 →
      ∀ x, inSpanNat (buf + UInt64.ofNat k) w x → ¬ inSpanNat (buf + 560) 72 x := fun k w hkw x hx hIn => by
    have hK : (buf + UInt64.ofNat k).toNat = buf.toNat + k := u64_add_ofNat_toNat_noWrap (by omega)
    unfold inSpanNat at hx hIn
    omega
  have hMetasZ := metas.preserve outZ fun x hx => hOutDisj 40 (16 * 7) (by decide) x hx
  have hInfosZ := infos.preserve outZ fun x hx => hOutDisj 152 (56 * 7) (by decide) x hx
  have hHdrZ := hdr.preserve outZ fun x hx =>
    hOutDisj 0 40 (by decide) x ((u64_add_0 buf).symm ▸ hx)
  have hBytesZ := bytes.preserve outZ fun x hx => hOutDisj 544 9 (by decide) x hx
  have wireZ : CpiInvokeSpec s z L.call prog ⟨buf + 544, 9⟩ L.entries L.views :=
    CpiInvokeSpec.of_slices scZ hMetasZ hInfosZ hHdrZ
  have hBytes9 : memReadBytes z.mem (L.call.inv z).dataPtr 9 = [IxOp.claimReward] ++ u64ToLeBytes amount :=
    wireZ.bytes_of_ready hBytesZ
  have hAccZ : ∀ x : UInt64, STACK_MEM_HI.toNat ≤ x.toNat → z.mem x = s.mem x := fun x hx =>
    wireZ.above x (Nat.le_trans room.2 hx)
  have hSigned : cpiSignedBySeeds z.mem z.callerProgramId auth.keyPtr (buf + 560 + 56) 1 = true := by
    have hmA := mems auth (by simp)
    have hA1 : STACK_MEM_HI.toNat ≤ auth.toNat := hmA.1
    have hA2 : auth.toNat + 88 < 2 ^ 64 := hmA.2
    have hAK : auth.keyPtr.toNat = auth.toNat + 8 := u64_add_ofNat_toNat_noWrap (k := 8) (by omega)
    have hS560Pos : 0 < (buf + 560).toNat :=
      hS560 ▸ Nat.lt_of_lt_of_le (by decide : 0 < 560) (Nat.le_add_left _ _)
    have hS560NW : (buf + 560).toNat + 72 < 2 ^ 64 := by
      rw [hS560]
      have : STACK_MEM_HI.toNat < 2 ^ 64 := by decide
      exact Nat.lt_of_le_of_lt (Nat.le_trans (Nat.add_assoc _ _ _ ▸ Nat.le_refl _) hBufHi) this
    exact pda3_buf_signedBySeeds hS560Pos hS560NW hCfgLo hCfgNW
      (Nat.le_trans hA1 (hAK ▸ Nat.le_add_right _ _))
      (hAK ▸ Nat.lt_of_le_of_lt (Nat.add_assoc _ _ _ ▸ Nat.add_le_add_left (by decide : 8 + 32 ≤ 88) _) hA2)
      (scZ.caller ▸ hCallerL) hAccZ pdaBuf (scZ.caller ▸ hPda) hOff
  have hWins : ∀ a ∈ vs, AccWindow a := fun a ha => AccWindow.of_inAccMem88 (mems a ha)
  have hMpNz : (L.call.inv z).metasPtr ≠ 0 := by
    change z.readU64 (buf + 8) ≠ 0
    rw [hHdrZ.2.2.1]
    intro h
    have := congrArg UInt64.toNat h
    change (buf + 40).toNat = 0 at this
    rw [u64_add_toNat_noWrap (by
      change buf.toNat + 40 < 2 ^ 64
      omega)] at this
    change buf.toNat + 40 = 0 at this
    omega
  have hSpNz : buf + 560 + 56 ≠ 0 := fun h => by
    have := congrArg UInt64.toNat h
    rw [u64_add_toNat_noWrap (by
      change (buf + 560).toNat + 56 < 2 ^ 64
      omega)] at this
    change (buf + 560).toNat + 56 = 0 at this
    omega
  have hPriv : cpiPrivilegesValid z.mem (L.call.inv z) = true := by
    refine wireZ.privileges_of_nodup room.2
      (fun e he => by
        simp only [L, metasFirstLayout, claimEntries, List.mem_cons, List.not_mem_nil, or_false] at he
        rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl
        all_goals exact hWins _ (by simp [vs]))
      hWins nodup (show (1 : UInt64) ≤ MAX_CPI_SIGNERS by decide) (fun _ => hSpNz)
      (show 7 ≤ 255 by decide) (fun _ => hMpNz) ?_
    intro e he
    simp only [L, metasFirstLayout, claimEntries, List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨dex, by simp [L, metasFirstLayout, vs], rfl, fun _ => hW0, fun h => absurd rfl h⟩
    · exact ⟨mkt, by simp [L, metasFirstLayout, vs], rfl, fun _ => hW1, fun h => absurd rfl h⟩
    · exact ⟨auth, by simp [L, metasFirstLayout, vs], rfl, fun h => absurd rfl h, fun _ => Or.inr hSigned⟩
    · exact ⟨mint, by simp [L, metasFirstLayout, vs], rfl, fun h => absurd rfl h, fun h => absurd rfl h⟩
    · exact ⟨vault, by simp [L, metasFirstLayout, vs], rfl, fun _ => hW4, fun h => absurd rfl h⟩
    · exact ⟨dest, by simp [L, metasFirstLayout, vs], rfl, fun _ => hW5, fun h => absurd rfl h⟩
    · exact ⟨tok, by simp [L, metasFirstLayout, vs], rfl, fun h => absurd rfl h, fun h => absurd rfl h⟩
  have hAccs : cpiAccountInfosValid z.mem (L.call.inv z) = true :=
    expectedCpiInfosList_valid s (L.call.inv z) (buf + 152) vs wireZ.infos wireZ.privileges hSlots
  exact ⟨u, z, hAlloc, hMarshal, hSeeds, wireZ, hBytes9, hPriv, hAccs, scZ.sp, scZ.slot,
    scZ.txAlloc, scZ.handler, scZ.caller, cfgZ.trans cfgU, hAccZ⟩

end Percolator.Verify.AbstractRewardOpenWitnessCpiStage

#print axioms Percolator.Verify.AbstractRewardOpenWitnessCpiStage.claim_stage_all
#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractRewardOpenWitnessCpiStage."
