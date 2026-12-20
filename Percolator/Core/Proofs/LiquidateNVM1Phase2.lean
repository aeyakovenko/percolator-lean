import Percolator.Core.Proofs.LiquidateNVM1Phase1

/-!
# Percolator.Core.Proofs.LiquidateNV

Mode-1 takeover Phase 2 (`m1_tail_prefix_ok`, `m1_phase2_taker`, `m1_dispatch_ok`,
`m1_commit_facts`), remaining `*NV_proved` concrete non-vacuity witnesses, and the master Op 12
bundle `Percolator.Core.Proofs.liquidate_complete`.
-/
namespace Percolator.Core.Proofs

open LeanSVM hiding getClockSlot
open LeanSVM.Verify LeanSVM.Verify.MathSpecs LeanSVM.Verify.SymExec LeanSVM.Verify.TxForward
open LeanSVM.Verify.ConstructiveChainAuto LeanSVM.Verify.TxCommitFrame
open LeanSVM.Verify.HandlerContract LeanSVM.Verify.SplTransferAuto
open Percolator Percolator.Core Percolator.Core.Impl Percolator.Core.Audit
open Percolator.Core.Kernels Percolator.Core.Kernels.Specs Percolator.Core.TradeAndLiqOps
open Percolator.Verify.TypedChainComposition Percolator.Verify.PromiseCoreWaveHandlers
open Percolator.Verify.PromiseCoreKernelFwd

/-! ### 4. Mode-1 Solvent Takeover Phase 2 Helpers -/

private theorem not_rec_of_stack {b x : Ptr} {n : Nat}
    (hLo : STACK_MEM_HI.toNat ≤ b.toNat) (hNW : b.toNat + n < 2 ^ 64)
    (hX : x.toNat < STACK_MEM_HI.toNat) : ¬ TxCpiFrameAuto.Rec b n x := by
  intro hR
  rw [TxCpiFrameAuto.Rec.iff_sub] at hR
  have hSub := UInt64.toNat_sub x b
  rw [hSub] at hR
  omega

private theorem not_solventW_of_stack {m x : Ptr}
    (hLo : STACK_MEM_HI.toNat ≤ m.toNat) (hNW : m.toNat + Market.size.toNat < 2 ^ 64)
    (hX : x.toNat < STACK_MEM_HI.toNat) :
    ¬ Percolator.Verify.PromiseCoreKernelFootprints.SolventW m x := by
  intro hS
  unfold Percolator.Verify.PromiseCoreKernelFootprints.SolventW at hS
  have hLt := hS.2.1
  have hSub := UInt64.toNat_sub x m
  have hMsz : Market.size.toNat = 464 := by decide
  rw [hSub] at hLt
  omega

private theorem not_coreW_solvent_of_stack {d m p x : Ptr}
    (hD : SpanValid d Dex.size) (hM : SpanValid m Market.size) (hP : SpanValid p PflOff.size)
    (hX : x.toNat < STACK_MEM_HI.toNat) :
    ¬ Percolator.Verify.PromiseCoreKernelFootprints.CoreW
        Percolator.Verify.PromiseCoreKernelFootprints.SolventW d m p x := by
  intro hC
  unfold Percolator.Verify.PromiseCoreKernelFootprints.CoreW at hC
  have hDsz : Dex.size.toNat = 136 := by decide
  have hPsz : PflOff.size.toNat = 976 := by decide
  rcases hC with h1 | h2 | h3
  · have hD2 := hD.2
    exact not_rec_of_stack hD.1 (by omega) hX h1
  · exact not_solventW_of_stack hM.1 hM.2 hX h2
  · have hP2 := hP.2
    exact not_rec_of_stack hP.1 (by omega) hX h3

private theorem m1_clean_agree (sA sB : SvmState) (dirty : List Nat)
    (hD : MemStackOr sA sB ((m1_localSetup [lLiqOwnK]).slots.inDirtyDataSlots dirty))
    (k : Fin 9) (hk : k.val ∉ dirty) {sz : UInt64}
    (hFit : sz.toNat ≤ ((m1_localSetup [lLiqOwnK]).slots.acct k).data.size) :
    ∀ x, inSpan ((m1_localSetup [lLiqOwnK]).slots.dataPtr k.val) sz x → sA.mem x = sB.mem x := by
  let S := m1_localSetup [lLiqOwnK]
  have hFr : MemStackOr sA sB (S.slots.inDirtySlots dirty) :=
    hD.weaken fun _ h => S.slots.inDirtyDataSlots_sub_inDirtySlots h
  have hUnch := S.slots.slot_unchanged_of_memStackOr hFr (S.nonDup k) hk
  intro x hx
  have hInfo := S.slots.slot_info (S.nonDup k)
  have hDNat := dataPtr_toNat_of_lt (a := S.slots.slotPtr k.val) (by omega)
  have h88 : (UInt64.ofNat (88 + (S.slots.acct k).data.size)).toNat =
      88 + (S.slots.acct k).data.size := by
    rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
  have hDpt : S.slots.dataPtr k.val = AccountView.dataPtr (S.slots.slotPtr k.val) := rfl
  rw [hDpt] at hx
  have hx1 := hx.1
  have hx2 := hx.2
  exact hUnch.1 x ⟨by omega, by omega⟩

private theorem m1_mem_sub (l1 l2 : List Nat) (h : ∀ a ∈ l1, a ∈ l2) :
    ∀ x, (m1_localSetup [lLiqOwnK]).slots.inDirtyDataSlots l1 x →
      (m1_localSetup [lLiqOwnK]).slots.inDirtyDataSlots l2 x :=
  fun _ ⟨j, hj, hIn⟩ => ⟨j, h j.val hj, hIn⟩

private theorem m1_pframe7 :
    let S := m1_localSetup [lLiqOwnK]
    PFrame (S.slots.dataPtr 0) (S.slots.dataPtr 1) (S.slots.dataPtr 7) := by
  let S := m1_localSetup [lLiqOwnK]
  have hFitD : Dex.size.toNat ≤ (S.slots.acct ⟨0, by decide⟩).data.size := by
    change Dex.size.toNat ≤ (Core.Abi.mkLiqDexAcct 1_000_000 800_000 200_000).data.size
    rw [m1_data_props.1.1]
    exact Nat.le_refl _
  have hFitM : Market.size.toNat ≤ (S.slots.acct ⟨1, by decide⟩).data.size := by
    change Market.size.toNat ≤ (Core.Abi.mkLiqMktAcct 1_000_000 200_000).data.size
    rw [m1_data_props.2.1.1]
    exact Nat.le_refl _
  have hFit7 : PflOff.size.toNat ≤ (S.slots.acct ⟨7, by decide⟩).data.size := by
    change PflOff.size.toNat ≤ (Core.Abi.mkLiqTakerPflAcct 600_000).data.size
    rw [m1_data_props.2.2.2.1.1]
    exact Nat.le_refl _
  have dj (i j : Fin m1Metas.length) (hne : i ≠ j) {s1 s2 : UInt64}
      (hi : s1.toNat ≤ (S.slots.acct i).data.size) (hj : s2.toNat ≤ (S.slots.acct j).data.size) :=
    S.slots.lift_disj_data hne (S.nonDup i) (S.nonDup j) hi hj
  exact ⟨(S.facts 0 (by decide)).spanValid hFitD, (S.facts 1 (by decide)).spanValid hFitM,
    (S.facts 7 (by decide)).spanValid hFit7,
    dj ⟨0, by decide⟩ ⟨1, by decide⟩ (by decide) hFitD hFitM,
    dj ⟨0, by decide⟩ ⟨7, by decide⟩ (by decide) hFitD hFit7,
    dj ⟨1, by decide⟩ ⟨7, by decide⟩ (by decide) hFitM hFit7⟩

private theorem m1_wall7_in_dirty :
    ∀ x, Wall ((m1_localSetup [lLiqOwnK]).slots.dataPtr 0)
      ((m1_localSetup [lLiqOwnK]).slots.dataPtr 1)
      ((m1_localSetup [lLiqOwnK]).slots.dataPtr 7)
      (legPtrAt ((m1_localSetup [lLiqOwnK]).slots.dataPtr 7) 0) x →
      (m1_localSetup [lLiqOwnK]).slots.inDirtyDataSlots [0, 1, 7] x := by
  let S := m1_localSetup [lLiqOwnK]
  have hFitD : Dex.size.toNat ≤ (S.slots.acct ⟨0, by decide⟩).data.size := by
    change Dex.size.toNat ≤ (Core.Abi.mkLiqDexAcct 1_000_000 800_000 200_000).data.size
    rw [m1_data_props.1.1]
    exact Nat.le_refl _
  have hFitM : Market.size.toNat ≤ (S.slots.acct ⟨1, by decide⟩).data.size := by
    change Market.size.toNat ≤ (Core.Abi.mkLiqMktAcct 1_000_000 200_000).data.size
    rw [m1_data_props.2.1.1]
    exact Nat.le_refl _
  have hFit7 : PflOff.size.toNat ≤ (S.slots.acct ⟨7, by decide⟩).data.size := by
    change PflOff.size.toNat ≤ (Core.Abi.mkLiqTakerPflAcct 600_000).data.size
    rw [m1_data_props.2.2.2.1.1]
    exact Nat.le_refl _
  have pf7 := m1_pframe7
  have f7 := pf7.leg (i := 0) (by decide)
  intro x hx
  have sdOf (j : Fin 9) (hj : j.val ∈ [0, 1, 7]) {sz : UInt64}
      (hFit : sz.toNat ≤ (S.slots.acct j).data.size) (h : inSpan (S.slots.dataPtr j.val) sz x) :=
    Percolator.Verify.AbstractSimpleSpecs.slotDirty S.slots (S.nonDup j) hj hFit h
  rcases hx with h | h | h | h
  · exact sdOf ⟨0, by decide⟩ (by decide) hFitD (inFieldSpans_inSpan pf7.vd (by decide) h)
  · exact sdOf ⟨1, by decide⟩ (by decide) hFitM (inFieldSpans_inSpan pf7.vm (by decide) h)
  · exact sdOf ⟨7, by decide⟩ (by decide) (Nat.le_trans (by decide) hFit7)
      (inFieldSpans_inSpan f7.vp (by decide) h)
  · exact sdOf ⟨7, by decide⟩ (by decide) hFit7
      (Specs.legLayout.elemSpan_sub_totalSpan pf7.vp (by decide)
        ((legLayout_ptr _ 0).symm ▸ inFieldSpans_inSpan f7.vl (by decide) h))

private theorem m1_wall2_in_dirty :
    ∀ x, Wall ((m1_localSetup [lLiqOwnK]).slots.dataPtr 0)
      ((m1_localSetup [lLiqOwnK]).slots.dataPtr 1)
      ((m1_localSetup [lLiqOwnK]).slots.dataPtr 2)
      (legPtrAt ((m1_localSetup [lLiqOwnK]).slots.dataPtr 2) 0) x →
      (m1_localSetup [lLiqOwnK]).slots.inDirtyDataSlots [0, 1, 2] x := by
  let S := m1_localSetup [lLiqOwnK]
  have hFitD : Dex.size.toNat ≤ (S.slots.acct ⟨0, by decide⟩).data.size := by
    change Dex.size.toNat ≤ (Core.Abi.mkLiqDexAcct 1_000_000 800_000 200_000).data.size
    rw [m1_data_props.1.1]
    exact Nat.le_refl _
  have hFitM : Market.size.toNat ≤ (S.slots.acct ⟨1, by decide⟩).data.size := by
    change Market.size.toNat ≤ (Core.Abi.mkLiqMktAcct 1_000_000 200_000).data.size
    rw [m1_data_props.2.1.1]
    exact Nat.le_refl _
  have hFitP : PflOff.size.toNat ≤ (S.slots.acct ⟨2, by decide⟩).data.size := by
    change PflOff.size.toNat ≤ (Core.Abi.mkLiqVictimPflAcct 0 200_000 1_000_000).data.size
    rw [m1_data_props.2.2.1.1]
    exact Nat.le_refl _
  have pf := mk_pframe S (by decide) hFitD hFitM hFitP
  have f0 := pf.leg (i := 0) (by decide)
  intro x hx
  have sdOf (j : Fin 9) (hj : j.val ∈ [0, 1, 2]) {sz : UInt64}
      (hFit : sz.toNat ≤ (S.slots.acct j).data.size) (h : inSpan (S.slots.dataPtr j.val) sz x) :=
    Percolator.Verify.AbstractSimpleSpecs.slotDirty S.slots (S.nonDup j) hj hFit h
  rcases hx with h | h | h | h
  · exact sdOf ⟨0, by decide⟩ (by decide) hFitD (inFieldSpans_inSpan pf.vd (by decide) h)
  · exact sdOf ⟨1, by decide⟩ (by decide) hFitM (inFieldSpans_inSpan pf.vm (by decide) h)
  · exact sdOf ⟨2, by decide⟩ (by decide) (Nat.le_trans (by decide) hFitP)
      (inFieldSpans_inSpan f0.vp (by decide) h)
  · exact sdOf ⟨2, by decide⟩ (by decide) hFitP
      (Specs.legLayout.elemSpan_sub_totalSpan pf.vp (by decide)
        ((legLayout_ptr _ 0).symm ▸ inFieldSpans_inSpan f0.vl (by decide) h))

/-- Prefix header/ownership/signer checks of `m1TailProg` at `sCpi` leave `sCpi` unchanged and
    advance directly to `findOrAllocLegSlot` on taker slot 7. -/
private theorem m1_tail_prefix_ok (fc : Ptr) (sCpi : SvmState)
    (hCpiDirty : MemStackOr (m1_localSetup [lLiqOwnK]).slots.sPre sCpi
      ((m1_localSetup [lLiqOwnK]).slots.inDirtyDataSlots [0, 1, 2, 3, 5]))
    (hRdM_Cpi : Market.read sCpi ((m1_localSetup [lLiqOwnK]).slots.dataPtr 1) =
      Market.read (m1_localSetup [lLiqOwnK]).slots.sPre ((m1_localSetup [lLiqOwnK]).slots.dataPtr 1))
    (hRdH7_Cpi : PortfolioHeader.read sCpi ((m1_localSetup [lLiqOwnK]).slots.dataPtr 7) =
      PortfolioHeader.read (m1_localSetup [lLiqOwnK]).slots.sPre
        ((m1_localSetup [lLiqOwnK]).slots.dataPtr 7)) :
    let S := m1_localSetup [lLiqOwnK]
    m1TailProg S fc sCpi =
      (do
        let liqSlot ← findOrAllocLegSlot (AccountView.dataPtr (S.slots.slotPtr 7))
          (AccountView.keyPtr (S.slots.slotPtr 1)) 0
        let liqLp := legPtrAt (AccountView.dataPtr (S.slots.slotPtr 7)) liqSlot
        let liqSide ← Leg.get_side liqLp
        SolanaM.require (liqSide == SIDE_FLAT || liqSide == SIDE_LONG) PErr.invalidSide
        let _ ← settleAndRefreshLeg (AccountView.dataPtr (S.slots.slotPtr 0))
          (AccountView.dataPtr (S.slots.slotPtr 1))
          (AccountView.dataPtr (S.slots.slotPtr 7)) liqSlot 1 false
        creditLegRaw (AccountView.dataPtr (S.slots.slotPtr 1))
          (AccountView.dataPtr (S.slots.slotPtr 7)) liqSlot SIDE_LONG 1_000_000 1
        requirePortfolioIm (AccountView.dataPtr (S.slots.slotPtr 7)) fc 1
        debitLegRaw (AccountView.dataPtr (S.slots.slotPtr 1))
          (AccountView.dataPtr (S.slots.slotPtr 2)) 0 1_000_000 1
        freeLegIfEmpty (AccountView.dataPtr (S.slots.slotPtr 2)) 0) sCpi := by
  let S := m1_localSetup [lLiqOwnK]
  have hA1 : S.slots.acct ⟨1, by decide⟩ = Core.Abi.mkLiqMktAcct 1_000_000 200_000 := rfl
  have hA7 : S.slots.acct ⟨7, by decide⟩ = Core.Abi.mkLiqTakerPflAcct 600_000 := rfl
  have hFitM : Market.size.toNat ≤ (S.slots.acct ⟨1, by decide⟩).data.size := by
    rw [hA1, m1_data_props.2.1.1]
    exact Nat.le_refl _
  have hFit7 : PflOff.size.toNat ≤ (S.slots.acct ⟨7, by decide⟩).data.size := by
    rw [hA7, m1_data_props.2.2.2.1.1]
    exact Nat.le_refl _
  have hRdM0 := (Market.readBytes_eq_read_pre S.slots (S.nonDup ⟨1, by decide⟩) hFitM).symm
  have hRdH7 := (PortfolioHeader.readBytes_eq_read_pre S.slots (S.nonDup ⟨7, by decide⟩)
    (Nat.le_trans (by decide) hFit7)).symm
  rw [hA1] at hRdM0
  rw [hA7] at hRdH7
  have hNcCpi (j : Fin 9) (hj : j.val < 8) :
      AccountView.nextCursor (S.slots.slotPtr j.val) sCpi =
        .ok (S.slots.slotPtr (j.val + 1)) sCpi := by
    have hLen9 : m1Metas.length = 9 := rfl
    have hHdr := S.slots.hdr_unchanged_of_inDirtyDataSlots hCpiDirty (S.nonDup j)
    have hSpV := AccountHeaderTactic.bundle_hdr_spanValid S.slots (S.nonDup j)
    have hDup : sCpi.mem (S.slots.slotPtr j.val) = S.slots.sPre.mem (S.slots.slotPtr j.val) := by
      have h1 := (hHdr.readU8 hSpV (off := 0) (by decide)).symm
      simpa only [SvmState.readU8, UInt64.add_zero] using h1
    have hLenEq : sCpi.readU64 (S.slots.slotPtr j.val + ABI.accDataLenOffset) =
        S.slots.sPre.readU64 (S.slots.slotPtr j.val + ABI.accDataLenOffset) :=
      (hHdr.readU64 hSpV (off := ABI.accDataLenOffset) (by decide)).symm
    exact LinkedCpiAuto.nextCursor_of_hdr_agree hDup (fun _ => hLenEq)
      (S.slots.nextCursor_at (i := j.val) (by omega))
  have hHdr0C := S.slots.hdr_unchanged_of_inDirtyDataSlots hCpiDirty (S.nonDup ⟨0, by decide⟩)
  have hHdr2C := S.slots.hdr_unchanged_of_inDirtyDataSlots hCpiDirty (S.nonDup ⟨2, by decide⟩)
  have hHdr7C := S.slots.hdr_unchanged_of_inDirtyDataSlots hCpiDirty (S.nonDup ⟨7, by decide⟩)
  have hHdr8C := S.slots.hdr_unchanged_of_inDirtyDataSlots hCpiDirty (S.nonDup ⟨8, by decide⟩)
  have hNd7 : requireNonDup (S.slots.slotPtr 7) PErr.aliasedAccounts sCpi = .ok () sCpi := by
    have h1 := (hHdr7C.readU8 (AccountHeaderTactic.bundle_hdr_spanValid S.slots
      (S.nonDup ⟨7, by decide⟩)) (off := 0) (by decide)).symm
    have h2 : sCpi.mem (S.slots.slotPtr 7) = S.slots.sPre.mem (S.slots.slotPtr 7) := by
      simpa only [SvmState.readU8, UInt64.add_zero] using h1
    exact (AccountView.requireNonDup_ok_iff ..).mpr ⟨h2.trans (S.facts 7 (by decide)).marker, rfl⟩
  have hNd8 : requireNonDup (S.slots.slotPtr 8) PErr.aliasedAccounts sCpi = .ok () sCpi := by
    have h1 := (hHdr8C.readU8 (AccountHeaderTactic.bundle_hdr_spanValid S.slots
      (S.nonDup ⟨8, by decide⟩)) (off := 0) (by decide)).symm
    have h2 : sCpi.mem (S.slots.slotPtr 8) = S.slots.sPre.mem (S.slots.slotPtr 8) := by
      simpa only [SvmState.readU8, UInt64.add_zero] using h1
    exact (AccountView.requireNonDup_ok_iff ..).mpr ⟨h2.trans (S.facts 8 (by decide)).marker, rfl⟩
  have hSig8 : (requireSigner (S.slots.slotPtr 8)) sCpi = .ok () sCpi := by
    have h1 := (hHdr8C.readU8 (AccountHeaderTactic.bundle_hdr_spanValid S.slots
      (S.nonDup ⟨8, by decide⟩)) (off := ABI.accIsSignerOffset) (by decide)).symm
    have hNe : S.slots.sPre.readU8 (S.slots.slotPtr 8 + ABI.accIsSignerOffset) ≠ 0 :=
      (S.facts 8 (by decide)).signer_ne (List.mem_singleton_self _)
    refine (requireSigner_ok_iff ..).mpr ⟨?_, rfl⟩
    rw [h1]
    exact hNe
  have hWr7 : (requireWritable (S.slots.slotPtr 7)) sCpi = .ok () sCpi := by
    have h1 := (hHdr7C.readU8 (AccountHeaderTactic.bundle_hdr_spanValid S.slots
      (S.nonDup ⟨7, by decide⟩)) (off := ABI.accIsWritableOffset) (by decide)).symm
    have hNe : S.slots.sPre.readU8 (S.slots.slotPtr 7 + ABI.accIsWritableOffset) ≠ 0 :=
      (S.facts 7 (by decide)).writable_ne (S.metaWritable ⟨7, by decide⟩ rfl)
    refine (requireWritable_ok_iff ..).mpr ⟨?_, rfl⟩
    rw [h1]
    exact hNe
  have hNe27 : requireKeyNe (AccountView.keyPtr (S.slots.slotPtr 2))
      (AccountView.keyPtr (S.slots.slotPtr 7)) PErr.aliasedAccounts sCpi = .ok () sCpi := by
    have hK2 : readPubkey sCpi (AccountView.keyPtr (S.slots.slotPtr 2)) = lPflK :=
      (hHdr2C.readPubkey (AccountHeaderTactic.bundle_hdr_spanValid S.slots (S.nonDup ⟨2, by decide⟩))
        (off := ABI.accKeyOffset) (by decide)).symm.trans (S.facts 2 (by decide)).key
    have hK7 : readPubkey sCpi (AccountView.keyPtr (S.slots.slotPtr 7)) = lLiqPflK :=
      (hHdr7C.readPubkey (AccountHeaderTactic.bundle_hdr_spanValid S.slots (S.nonDup ⟨7, by decide⟩))
        (off := ABI.accKeyOffset) (by decide)).symm.trans (S.facts 7 (by decide)).key
    refine (requireKeyNe_ok_iff ..).mpr ⟨?_, rfl⟩
    rw [hK2, hK7]
    decide
  have hChk7 : checkOwnedMagic (S.slots.slotPtr 7) S.slots.progIdPtr PflOff.size MAGIC_PORTFOLIO
      PErr.invalidMagic sCpi = .ok () sCpi := by
    have hOwn7 : (S.slots.acct ⟨7, by decide⟩).owner = lPid := by
      rw [hA7]
      rfl
    refine checkOwnedMagic_ok_nv ?_ ?_ ?_
    · exact ((hHdr7C.readPubkey (AccountHeaderTactic.bundle_hdr_spanValid S.slots
        (S.nonDup ⟨7, by decide⟩)) (off := ABI.accOwnerOffset) (by decide)).symm.trans
        ((S.facts 7 (by decide)).owned hOwn7)).trans
        (liq_progId_eq_of_dirty S hCpiDirty).symm
    · have h1 := (hHdr7C.readU64 (AccountHeaderTactic.bundle_hdr_spanValid S.slots
        (S.nonDup ⟨7, by decide⟩)) (off := ABI.accDataLenOffset) (by decide)).symm.trans
        (S.facts 7 (by decide)).dataLen
      rw [hA7, m1_data_props.2.2.2.1.1, UInt64.ofNat_toNat] at h1
      exact h1
    · have hM := congrArg PortfolioHeader.magic (hRdH7_Cpi.trans hRdH7)
      have hM' : sCpi.readU32 (S.slots.dataPtr 7 + 0) = MAGIC_PORTFOLIO :=
        hM.trans m1_data_props.2.2.2.1.2.1
      rw [UInt64.add_zero] at hM'
      exact hM'
  have hReqDex7 : PortfolioHeader.require_dex (AccountView.dataPtr (S.slots.slotPtr 7))
      (AccountView.keyPtr (S.slots.slotPtr 0)) PErr.dexMismatch sCpi = .ok () sCpi := by
    unfold PortfolioHeader.require_dex
    have hK0 : readPubkey sCpi (AccountView.keyPtr (S.slots.slotPtr 0)) = lDexK :=
      (hHdr0C.readPubkey (AccountHeaderTactic.bundle_hdr_spanValid S.slots (S.nonDup ⟨0, by decide⟩))
        (off := ABI.accKeyOffset) (by decide)).symm.trans (S.facts 0 (by decide)).key
    exact (requireKeyEq_ok_iff ..).mpr ⟨by
      change (PortfolioHeader.read sCpi (S.slots.dataPtr 7)).dex = _
      rw [hRdH7_Cpi, hRdH7, hK0]
      exact m1_data_props.2.2.2.1.2.2.1, rfl⟩
  have hReqOwn7 : PortfolioHeader.require_owner (AccountView.dataPtr (S.slots.slotPtr 7))
      (AccountView.keyPtr (S.slots.slotPtr 8)) PErr.ownerMismatch sCpi = .ok () sCpi := by
    unfold PortfolioHeader.require_owner
    have hK8 : readPubkey sCpi (AccountView.keyPtr (S.slots.slotPtr 8)) = lLiqOwnK :=
      (hHdr8C.readPubkey (AccountHeaderTactic.bundle_hdr_spanValid S.slots (S.nonDup ⟨8, by decide⟩))
        (off := ABI.accKeyOffset) (by decide)).symm.trans (S.facts 8 (by decide)).key
    exact (requireKeyEq_ok_iff ..).mpr ⟨by
      change (PortfolioHeader.read sCpi (S.slots.dataPtr 7)).owner = _
      rw [hRdH7_Cpi, hRdH7, hK8]
      exact m1_data_props.2.2.2.1.2.2.2.1, rfl⟩
  have hOiCpi : Market.get_oiLong (AccountView.dataPtr (S.slots.slotPtr 1)) sCpi =
      .ok 2_000_000 sCpi := by
    change SvmStep.ok (Market.read sCpi (S.slots.dataPtr 1)).oiLong sCpi = _
    rw [hRdM_Cpi, hRdM0, m1_data_props.2.1.2.2.2.2.2.2.2.2.2.2.1]
  unfold m1TailProg
  dsimp only
  rw [bind_ok_nv (require_succeeds _ _ _ (by decide)),
    bind_ok_nv (require_succeeds _ _ _ (by decide)),
    bind_ok_nv (hNcCpi ⟨6, by decide⟩ (by decide)),
    bind_ok_nv (hNcCpi ⟨7, by decide⟩ (by decide)),
    bind_ok_nv hNd7, bind_ok_nv hNd8, bind_ok_nv hSig8, bind_ok_nv hWr7,
    bind_ok_nv hNe27, bind_ok_nv hChk7, bind_ok_nv hReqDex7, bind_ok_nv hReqOwn7,
    ite_eq_left (by decide), bind_ok_nv hOiCpi,
    bind_ok_nv (require_succeeds _ _ _ (by decide))]

/-- Taker takeover leg allocation, settlement, credit, and IM freshness check (`sCpi → sIm`). -/
private theorem m1_phase2_taker :
    let S := m1_localSetup [lLiqOwnK]
    let D_fee : Dex := { Dex.read S.slots.sPre (S.slots.dataPtr 0) with
      totalCapital := 750_000, vaultBalance := 950_000 }
    let M3 : Market := { Market.read S.slots.sPre (S.slots.dataPtr 1) with activeLegs := 3 }
    let H2_fee : PortfolioHeader := { PortfolioHeader.read S.slots.sPre (S.slots.dataPtr 2) with
      totalLockedMm := 150_000 }
    let L2_fee : Leg := { Leg.read S.slots.sPre (legPtrAt (S.slots.dataPtr 2) 0) with
      lockedMm := 150_000 }
    ∃ sIm,
      Percolator.Core.dispatch ACC_MEM_LO
        (serializeTx m1Chain m1Metas [lLiqOwnK] (liquidateIx 1 0) lPid) =
        (do
          debitLegRaw (S.slots.dataPtr 1) (S.slots.dataPtr 2) 0 1_000_000 1
          freeLegIfEmpty (S.slots.dataPtr 2) 0) sIm ∧
      MemStackOr S.slots.sPre sIm (S.slots.inDirtyDataSlots [0, 1, 2, 3, 5, 7]) ∧
      StackRoom sIm 120 ∧
      Dex.read sIm (S.slots.dataPtr 0) = D_fee ∧
      Market.read sIm (S.slots.dataPtr 1) = M3 ∧
      PortfolioHeader.read sIm (S.slots.dataPtr 2) = H2_fee ∧
      Leg.read sIm (legPtrAt (S.slots.dataPtr 2) 0) = L2_fee ∧
      (Leg.read sIm (legPtrAt (S.slots.dataPtr 7) 0)).rawBasis = 1_000_000 := by
  let S := m1_localSetup [lLiqOwnK]
  obtain ⟨sCpi, fc, mktArr, hTailEq, hCpiDirty, hRoomCpi, hCpiSpLeFc, hFcHi, hMktArrNat, hFcNe0,
    hFcPidCpi, hFcArrCpi, hFcNArrCpi, hArr0Cpi, hRdD_Cpi, hRdM_Cpi, hRdH2_Cpi, hRdL2_Cpi⟩ :=
    m1_phase1_cpi
  have hA1 : S.slots.acct ⟨1, by decide⟩ = Core.Abi.mkLiqMktAcct 1_000_000 200_000 := rfl
  have hA2 : S.slots.acct ⟨2, by decide⟩ = Core.Abi.mkLiqVictimPflAcct 0 200_000 1_000_000 := rfl
  have hA7 : S.slots.acct ⟨7, by decide⟩ = Core.Abi.mkLiqTakerPflAcct 600_000 := rfl
  obtain ⟨_,
          ⟨hSz1, hMMag, _, _, hMMark, hMLast, _, hMIm, hMMm, _,
           hMOiL, _, hMRawL, _, _, _, hMKL, _, hMActL, hMMin, _, _⟩,
          ⟨hSz2, _⟩,
          ⟨hSz7, _, _, _, hT7Cap, hT7Lk, hT7Mm, hT7Im, hIdle7⟩, _⟩ := m1_data_props
  have hFitM : Market.size.toNat ≤ (S.slots.acct ⟨1, by decide⟩).data.size := by
    rw [hA1, hSz1]
    exact Nat.le_refl _
  have hFitP : PflOff.size.toNat ≤ (S.slots.acct ⟨2, by decide⟩).data.size := by
    rw [hA2, hSz2]
    exact Nat.le_refl _
  have hFit7 : PflOff.size.toNat ≤ (S.slots.acct ⟨7, by decide⟩).data.size := by
    rw [hA7, hSz7]
    exact Nat.le_refl _
  have hRdM0 := (Market.readBytes_eq_read_pre S.slots (S.nonDup ⟨1, by decide⟩) hFitM).symm
  have hRdH7 := (PortfolioHeader.readBytes_eq_read_pre S.slots (S.nonDup ⟨7, by decide⟩)
    (Nat.le_trans (by decide) hFit7)).symm
  rw [hA1] at hRdM0
  rw [hA7] at hRdH7
  let D0 := Dex.read S.slots.sPre (S.slots.dataPtr 0)
  let M0 := Market.read S.slots.sPre (S.slots.dataPtr 1)
  let H7 := PortfolioHeader.read S.slots.sPre (S.slots.dataPtr 7)
  let L7 := Leg.read S.slots.sPre (legPtrAt (S.slots.dataPtr 7) 0)
  let D_fee : Dex := { D0 with totalCapital := 750_000, vaultBalance := 950_000 }
  rw [← hRdM0] at hMMag hMMark hMLast hMIm hMMm hMOiL hMRawL hMKL hMActL hMMin
  rw [← hRdH7] at hT7Cap hT7Lk hT7Mm hT7Im
  have pf7 := m1_pframe7
  have f7 := pf7.leg (i := 0) (by decide)
  have hFitD : Dex.size.toNat ≤ (S.slots.acct ⟨0, by decide⟩).data.size := by
    change Dex.size.toNat ≤ (Core.Abi.mkLiqDexAcct 1_000_000 800_000 200_000).data.size
    rw [m1_data_props.1.1]
    exact Nat.le_refl _
  have pf := mk_pframe S (by decide) hFitD hFitM hFitP
  have f0 := pf.leg (i := 0) (by decide)
  have hHdr1C := S.slots.hdr_unchanged_of_inDirtyDataSlots hCpiDirty (S.nonDup ⟨1, by decide⟩)
  have hRdH7_Cpi : PortfolioHeader.read sCpi (S.slots.dataPtr 7) = H7 :=
    PortfolioHeader.read_eq_of_mem_agree f7.vp fun x hx =>
      m1_clean_agree S.slots.sPre sCpi [0, 1, 2, 3, 5] hCpiDirty ⟨7, by decide⟩ (by decide)
        (Nat.le_trans (by decide) hFit7) x hx
  have hRdL7_Cpi : Leg.read sCpi (legPtrAt (S.slots.dataPtr 7) 0) = L7 :=
    Leg.read_eq_of_mem_agree f7.vl fun x hx =>
      m1_clean_agree S.slots.sPre sCpi [0, 1, 2, 3, 5] hCpiDirty ⟨7, by decide⟩ (by decide) hFit7 x
        (Specs.legLayout.elemSpan_sub_totalSpan pf7.vp (by decide) ((legLayout_ptr _ 0).symm ▸ hx))
  have hIdle7Cpi : ∀ j : Nat, j < 8 →
      (Leg.read sCpi (legPtrAt (S.slots.dataPtr 7) (UInt64.ofNat j))).active = 0 := by
    intro j hj
    have hLPre := ((portfolioLayout.readBytes_pre S.slots (i := ⟨7, by decide⟩)
      (S.nonDup ⟨7, by decide⟩) hFit7).2.1 j hj).symm
    have hJlt : (UInt64.ofNat j).toNat < 8 := by
      rw [u64_ofNat_small_nv j (by omega)]
      exact hj
    have hEq := Leg.read_eq_of_mem_agree (pf7.leg hJlt).vl fun x hx =>
      m1_clean_agree S.slots.sPre sCpi [0, 1, 2, 3, 5] hCpiDirty ⟨7, by decide⟩ (by decide) hFit7 x
        (Specs.legLayout.elemSpan_sub_totalSpan pf7.vp hJlt ((legLayout_ptr _ _).symm ▸ hx))
    have hAct : (Leg.read sCpi (legPtrAt (S.slots.dataPtr 7) (UInt64.ofNat j))).active =
        (legAt (S.slots.acct ⟨7, by decide⟩).data j).active :=
      (congrArg Leg.active hEq).trans (congrArg Leg.active hLPre)
    rw [hAct, hA7]
    exact hIdle7 ⟨j, hj⟩
  have c7Cpi : Ctx sCpi sCpi (S.slots.dataPtr 0) (S.slots.dataPtr 1) (S.slots.dataPtr 7)
      (legPtrAt (S.slots.dataPtr 7) 0) D_fee M0 H7 L7 :=
    { w := MemStackOr.refl sCpi _, rd := hRdD_Cpi, rm := hRdM_Cpi, rh := hRdH7_Cpi, rl := hRdL7_Cpi }
  have hMktKeyCpi : readPubkey sCpi (AccountView.keyPtr (S.slots.slotPtr 1)) = lMktK :=
    ((hHdr1C.readPubkey (AccountHeaderTactic.bundle_hdr_spanValid S.slots (S.nonDup ⟨1, by decide⟩))
      (off := ABI.accKeyOffset) (by decide)).symm.trans (S.facts 1 (by decide)).key)
  have hKey1Disj7 : spansDisjoint (AccountView.keyPtr (S.slots.slotPtr 1)) 32
      (legPtrAt (S.slots.dataPtr 7) 0) Leg.size := by
    have hDisj := serializeTx_nonDup_disj_slots m1Chain m1Metas [lLiqOwnK] (liquidateIx 1 0) lPid
      S.slots.hB (by decide : 1 < m1Metas.length) (by decide : 7 < m1Metas.length) (by decide)
      (S.slots.hNonDup ⟨1, by decide⟩ (S.nonDup ⟨1, by decide⟩))
      (S.slots.hNonDup ⟨7, by decide⟩ (S.nonDup ⟨7, by decide⟩))
    have hI1 := (S.slots.slot_info (S.nonDup ⟨1, by decide⟩)).2.1
    change (S.slots.slotPtr 1).toNat + 88 + _ + _ < 2 ^ 64 at hI1
    have hI7 := (S.slots.slot_info (S.nonDup ⟨7, by decide⟩)).2.1
    change (S.slots.slotPtr 7).toNat + 88 + _ + _ < 2 ^ 64 at hI7
    have hKOff : (AccountView.keyPtr (S.slots.slotPtr 1)).toNat = (S.slots.slotPtr 1).toNat + 8 :=
      keyPtr_toNat_of_lt (by omega)
    have hD7Off : (S.slots.dataPtr 7).toNat = (S.slots.slotPtr 7).toNat + 88 :=
      dataPtr_toNat_of_lt (a := S.slots.slotPtr 7) (by omega)
    have hPtr : legPtrAt (S.slots.dataPtr 7) 0 = S.slots.dataPtr 7 + PortfolioHeader.size := by
      unfold legPtrAt slotAddr
      simp only [UInt64.zero_mul, UInt64.add_zero]
    have hHsz : PortfolioHeader.size.toNat = 144 := by decide
    have hLsz : Leg.size.toNat = 104 := by decide
    have hPsz : PflOff.size.toNat = 976 := by decide
    have hP : (S.slots.dataPtr 7 + PortfolioHeader.size).toNat =
        (S.slots.dataPtr 7).toNat + PortfolioHeader.size.toNat := by
      have hV7 := pf7.vp.2
      exact u64_add_toNat_noWrap (by omega)
    have h32 : (32 : UInt64).toNat = 32 := rfl
    change (S.slots.slotPtr 1).toNat + 88 + _ + _ ≤ (S.slots.slotPtr 7).toNat ∨
      (S.slots.slotPtr 7).toNat + 88 + (S.slots.acct ⟨7, by decide⟩).data.size + _ ≤
        (S.slots.slotPtr 1).toNat at hDisj
    rw [hPtr]
    rcases hDisj with hL | hR
    · left
      omega
    · right
      omega
  have hKey1NW : (AccountView.keyPtr (S.slots.slotPtr 1)).toNat + 32 ≤ 2 ^ 64 := by
    have hKS := (S.facts 1 (by decide)).keySpan.2
    have h32 : (32 : UInt64).toNat = 32 := rfl
    omega
  obtain ⟨sAl, hAllocLegOk, hSpAl, cAl⟩ := m1_alloc_taker_leg_fwd pf7 c7Cpi hIdle7Cpi hMktKeyCpi
    hKey1Disj7 (S.facts 1 (by decide)).keySpan.1 hKey1NW
  have hRoomAl : StackRoom sAl 280 := by
    rw [StackRoom, hSpAl]
    exact hRoomCpi
  obtain ⟨sCr, hCredOk, hStCr, cCr⟩ := m1_credit_taker_fwd pf7 cAl
    ⟨Nat.le_trans (by decide) hRoomAl.1, hRoomAl.2⟩
    ⟨hMMark, hMLast, hMIm, hMMm, hMOiL, hMRawL, hMKL, hMActL, hMMin⟩
    ⟨hT7Cap, hT7Lk, hT7Mm, hT7Im⟩
    ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  let M3 : Market := { M0 with activeLegs := 3 }
  let H7' : PortfolioHeader := { H7 with
    capital := 320_000, totalLockedMm := 280_000, totalMm := 280_000, totalIm := 500_000 }
  let L7' : Leg := { L7 with
    active := 1, side := SIDE_LONG, marketId := 0, market := lMktK,
    rawBasis := 1_000_000, entryK := 1_000_000, posPnl := 0,
    cachedMm := 280_000, cachedIm := 500_000, lastRefreshSlot := 1,
    lockedMm := 280_000, bankruptMark := 0, postOracle := 1 }
  have hL7'Eq : ∀ l : Leg,
      { ({ l with
          active := 1, side := SIDE_FLAT, marketId := 0, market := lMktK,
          rawBasis := 0, entryK := K_ZERO, posPnl := 0, cachedMm := 0,
          cachedIm := 0, lastRefreshSlot := 0, lockedMm := 0 }) with
        side := SIDE_LONG, entryK := 1_000_000, rawBasis := 1_000_000,
        lockedMm := 280_000, cachedMm := 280_000, cachedIm := 500_000,
        lastRefreshSlot := 1, bankruptMark := 0, postOracle := 1 } =
      { l with
        active := 1, side := SIDE_LONG, marketId := 0, market := lMktK,
        rawBasis := 1_000_000, entryK := 1_000_000, posPnl := 0,
        cachedMm := 280_000, cachedIm := 500_000, lastRefreshSlot := 1,
        lockedMm := 280_000, bankruptMark := 0, postOracle := 1 } := fun l => by
    cases l
    rfl
  have cCr' : Ctx sCpi sCr (S.slots.dataPtr 0) (S.slots.dataPtr 1) (S.slots.dataPtr 7)
      (legPtrAt (S.slots.dataPtr 7) 0) D_fee M3 H7' L7' :=
    { w := cCr.w, rd := cCr.rd, rm := cCr.rm, rh := cCr.rh, rl := cCr.rl.trans (hL7'Eq L7) }
  have hCrDirty : MemStackOr S.slots.sPre sCr (S.slots.inDirtyDataSlots [0, 1, 2, 3, 5, 7]) :=
    (hCpiDirty.weaken (m1_mem_sub [0, 1, 2, 3, 5] [0, 1, 2, 3, 5, 7] (by decide))).trans_same
      ((cCr'.w.weaken m1_wall7_in_dirty).weaken
        (m1_mem_sub [0, 1, 7] [0, 1, 2, 3, 5, 7] (by decide)))
  obtain ⟨wSet, sAlSet, hAlSetOk, hAlCredOk⟩ := (bind_ok_iff ..).mp hCredOk
  have hFcMemCr : ∀ x : Ptr, fc.toNat ≤ x.toNat → x.toNat < STACK_MEM_HI.toNat →
      sCr.mem x = sCpi.mem x := by
    intro x hLo hHi
    have hAlF := (Percolator.Verify.PromiseCoreKernelFootprints.findOrAllocLegSlot_foot
      hAllocLegOk).2.1
    have hRAl := hRoomAl.1
    have hAlSetFoot := Percolator.Verify.PromiseCoreKernelFootprints.settleAndRefreshLeg_foot
      (by decide) (by omega) hAlSetOk
    have hAlSetF := hAlSetFoot.1
    have hSAl := hAlSetFoot.2.1
    have hAlCredF := (Percolator.Verify.PromiseCoreKernelFootprints.creditLegRaw_foot
      (by decide) (by omega) hAlCredOk).1
    have hAlSpLeFc : sAl.stackSp.toNat ≤ fc.toNat := by
      rw [hSpAl]
      exact hCpiSpLeFc
    have hPsz : PflOff.size.toNat = 976 := by decide
    have hP7NW : (S.slots.dataPtr 7).toNat + 976 < 2 ^ 64 := hPsz ▸ pf7.vp.2
    have h4 : sAl.mem x = sCpi.mem x := hAlF.mem x (not_or.mpr
      ⟨Nat.not_lt.mpr (Nat.le_trans hCpiSpLeFc hLo),
       not_rec_of_stack pf7.vp.1 hP7NW hHi⟩)
    have h5a : sAlSet.mem x = sAl.mem x := hAlSetF.mem x (not_or.mpr
      ⟨Nat.not_lt.mpr (Nat.le_trans hAlSpLeFc hLo),
       not_coreW_solvent_of_stack pf7.vd pf7.vm pf7.vp hHi⟩)
    have h5b : sCr.mem x = sAlSet.mem x := hAlCredF.mem x (not_or.mpr
      ⟨Nat.not_lt.mpr (Nat.le_trans (Nat.le_trans hAlSetF.spLe hAlSpLeFc) hLo),
       fun hW => by
         rcases hW with hM | hP
         · exact not_solventW_of_stack pf7.vm.1 pf7.vm.2 hHi hM
         · exact not_rec_of_stack pf7.vp.1 hP7NW hHi hP⟩)
    rw [h5b, h5a, h4]
  have hFcRdCr (off : UInt64) (hoff : off.toNat + 8 ≤ 48) :
      sCr.readU64 (fc + off) = sCpi.readU64 (fc + off) := by
    have h8 : (8 : UInt64).toNat = 8 := rfl
    have hHiLt := STACK_MEM_HI.toNat_lt
    have hAdd : (fc + off).toNat = fc.toNat + off.toNat := u64_add_toNat_noWrap (by omega)
    exact readU64_eq_of_memEqRange (by omega) fun x hx => by
      have h1 := hx.1
      have h2 := hx.2
      exact hFcMemCr x (by omega) (by omega)
  have hMktArrCr : sCr.readU64 (mktArr + 0) = sCpi.readU64 (mktArr + 0) := by
    have h8 : (8 : UInt64).toNat = 8 := rfl
    have hHiLt := STACK_MEM_HI.toNat_lt
    have h0 : (mktArr + 0).toNat = mktArr.toNat := by rw [UInt64.add_zero]
    exact readU64_eq_of_memEqRange (by omega) fun x hx => by
      have h1 := hx.1
      have h2 := hx.2
      exact hFcMemCr x (by omega) (by omega)
  have hIdle7Cr : ∀ j : Nat, 1 ≤ j → j < 8 →
      (Leg.read sCr (legPtrAt (S.slots.dataPtr 7) (UInt64.ofNat j))).active = 0 := by
    intro j hGe hLt
    have hJlt : (UInt64.ofNat j).toNat < 8 := by
      rw [u64_ofNat_small_nv j (by omega)]
      exact hLt
    have hNe : UInt64.ofNat j ≠ 0 := by
      intro h0
      have h0N : (0 : UInt64).toNat = 0 := rfl
      have hJ := congrArg UInt64.toNat h0
      rw [u64_ofNat_small_nv j (by omega), h0N] at hJ
      omega
    have hEq := cCr'.other_leg pf7 (by decide) hJlt hNe.symm
    exact (congrArg Leg.active hEq).trans (hIdle7Cpi j hLt)
  have hHdr1Cr := S.slots.hdr_unchanged_of_inDirtyDataSlots hCrDirty (S.nonDup ⟨1, by decide⟩)
  have hMktKeyCr : readPubkey sCr (AccountView.keyPtr (S.slots.slotPtr 1)) = L7'.market :=
    ((hHdr1Cr.readPubkey (AccountHeaderTactic.bundle_hdr_spanValid S.slots (S.nonDup ⟨1, by decide⟩))
      (off := ABI.accKeyOffset) (by decide)).symm.trans (S.facts 1 (by decide)).key)
  have hOwn1 : (S.slots.acct ⟨1, by decide⟩).owner = lPid := by
    rw [hA1]
    rfl
  have hMktOwnCr : readPubkey sCr (AccountView.ownerPtr (S.slots.slotPtr 1)) =
      readPubkey sCr S.slots.progIdPtr :=
    ((hHdr1Cr.readPubkey (AccountHeaderTactic.bundle_hdr_spanValid S.slots (S.nonDup ⟨1, by decide⟩))
      (off := ABI.accOwnerOffset) (by decide)).symm.trans
      ((S.facts 1 (by decide)).owned hOwn1)).trans
      (liq_progId_eq_of_dirty S hCrDirty).symm
  have hMktLenCr : sCr.readU64 (S.slots.slotPtr 1 + ABI.accDataLenOffset) = Market.size := by
    have h1 := (hHdr1Cr.readU64 (AccountHeaderTactic.bundle_hdr_spanValid S.slots
      (S.nonDup ⟨1, by decide⟩)) (off := ABI.accDataLenOffset) (by decide)).symm.trans
      (S.facts 1 (by decide)).dataLen
    rw [hA1, hSz1, UInt64.ofNat_toNat] at h1
    exact h1
  have hRoomCr : StackRoom sCr 180 := by
    have hR1 := hRoomAl.1
    have hS1 := hStCr.1
    exact ⟨by omega, Nat.le_trans hStCr.2 hRoomAl.2⟩
  obtain ⟨sIm, hImFreshOk, hStIm, hMemIm⟩ := liq_fresh_one_fwd S (by decide) (pSlot := ⟨7, by decide⟩)
    hFit7 cCr'.rm cCr'.rl hIdle7Cr
    ((hFcRdCr FreshCtx.progIdOff (by decide)).trans hFcPidCpi)
    ((hFcRdCr FreshCtx.mktArrOff (by decide)).trans hFcArrCpi)
    ((hFcRdCr FreshCtx.nArrOff (by decide)).trans hFcNArrCpi)
    hFcNe0 (hMktArrCr.trans hArr0Cpi)
    hMktKeyCr hMktOwnCr hMktLenCr ⟨Nat.le_trans (by decide) hRoomCr.1, hRoomCr.2⟩
    ⟨rfl, rfl, rfl, rfl, rfl, rfl, hMKL.symm, rfl, rfl,
     hMMag, hMLast, hMOiL, hMRawL, hMMark, hMMm, hMIm, hMMin⟩
    (rl := true) (fun _ => by decide)
  have cIm7 := cCr'.stackOnly f7 hMemIm
  have hReqImOk : requirePortfolioIm (AccountView.dataPtr (S.slots.slotPtr 7)) fc 1 sCr =
      .ok () sIm := by
    unfold requirePortfolioIm
    have hCap7 : PortfolioHeader.get_capital (AccountView.dataPtr (S.slots.slotPtr 7)) sIm =
        .ok 320_000 sIm := by
      change SvmStep.ok (PortfolioHeader.read sIm (S.slots.dataPtr 7)).capital sIm = _
      rw [cIm7.rh]
    have hLk7 : PortfolioHeader.get_totalLockedMm (AccountView.dataPtr (S.slots.slotPtr 7)) sIm =
        .ok 280_000 sIm := by
      change SvmStep.ok (PortfolioHeader.read sIm (S.slots.dataPtr 7)).totalLockedMm sIm = _
      rw [cIm7.rh]
    have hIm7 : PortfolioHeader.get_totalIm (AccountView.dataPtr (S.slots.slotPtr 7)) sIm =
        .ok 500_000 sIm := by
      change SvmStep.ok (PortfolioHeader.read sIm (S.slots.dataPtr 7)).totalIm sIm = _
      rw [cIm7.rh]
    have hImFr' : checkAllLegsFreshLoop (AccountView.dataPtr (S.slots.slotPtr 7)) fc 1 0 true sCr =
        .ok () sIm := hImFreshOk
    rw [bind_ok_nv hImFr', bind_ok_nv hCap7, bind_ok_nv hLk7,
      bind_ok_nv (checkedAdd64_succeeds 320_000 280_000 sIm (by decide)),
      bind_ok_nv hIm7]
    exact require_succeeds _ _ _ (by decide)
  have hImDirty : MemStackOr S.slots.sPre sIm (S.slots.inDirtyDataSlots [0, 1, 2, 3, 5, 7]) :=
    hCrDirty.trans_same (hMemIm.weaken fun _ h => False.elim h)
  have hCpiToIm : MemStackOr sCpi sIm (S.slots.inDirtyDataSlots [0, 1, 7]) :=
    cIm7.w.weaken m1_wall7_in_dirty
  have hRdH2_Im : PortfolioHeader.read sIm (S.slots.dataPtr 2) =
      { PortfolioHeader.read S.slots.sPre (S.slots.dataPtr 2) with totalLockedMm := 150_000 } :=
    (PortfolioHeader.read_eq_of_mem_agree f0.vp fun x hx =>
      m1_clean_agree sCpi sIm [0, 1, 7] hCpiToIm ⟨2, by decide⟩ (by decide)
        (Nat.le_trans (by decide) hFitP) x hx).trans hRdH2_Cpi
  have hRdL2_Im : Leg.read sIm (legPtrAt (S.slots.dataPtr 2) 0) =
      { Leg.read S.slots.sPre (legPtrAt (S.slots.dataPtr 2) 0) with lockedMm := 150_000 } :=
    (Leg.read_eq_of_mem_agree f0.vl fun x hx =>
      m1_clean_agree sCpi sIm [0, 1, 7] hCpiToIm ⟨2, by decide⟩ (by decide) hFitP x
        (Specs.legLayout.elemSpan_sub_totalSpan pf.vp (by decide)
          ((legLayout_ptr _ 0).symm ▸ hx))).trans hRdL2_Cpi
  have hRoomIm : StackRoom sIm 120 := by
    have hR2 := hRoomCr.1
    have hS2 := hStIm.1
    exact ⟨by omega, Nat.le_trans hStIm.2 hRoomCr.2⟩
  have hSideAl : Leg.get_side (legPtrAt (AccountView.dataPtr (S.slots.slotPtr 7)) 0) sAl =
      .ok SIDE_FLAT sAl := by
    change SvmStep.ok (Leg.read sAl (legPtrAt (S.slots.dataPtr 7) 0)).side sAl = _
    rw [cAl.rl]
  have hAllocLegOk' : findOrAllocLegSlot (AccountView.dataPtr (S.slots.slotPtr 7))
      (AccountView.keyPtr (S.slots.slotPtr 1)) 0 sCpi = .ok 0 sAl := hAllocLegOk
  have hAlSetOk' : settleAndRefreshLeg (AccountView.dataPtr (S.slots.slotPtr 0))
      (AccountView.dataPtr (S.slots.slotPtr 1)) (AccountView.dataPtr (S.slots.slotPtr 7))
      0 1 false sAl = .ok wSet sAlSet := hAlSetOk
  have hAlCredOk' : creditLegRaw (AccountView.dataPtr (S.slots.slotPtr 1))
      (AccountView.dataPtr (S.slots.slotPtr 7)) 0 SIDE_LONG 1_000_000 1 sAlSet =
      .ok () sCr := hAlCredOk
  have hTailStep : Percolator.Core.dispatch ACC_MEM_LO
      (serializeTx m1Chain m1Metas [lLiqOwnK] (liquidateIx 1 0) lPid) =
      (do
        debitLegRaw (S.slots.dataPtr 1) (S.slots.dataPtr 2) 0 1_000_000 1
        freeLegIfEmpty (S.slots.dataPtr 2) 0) sIm := by
    rw [hTailEq, m1_tail_prefix_ok fc sCpi hCpiDirty hRdM_Cpi hRdH7_Cpi]
    dsimp only
    rw [bind_ok_nv hAllocLegOk', bind_ok_nv hSideAl,
      bind_ok_nv (require_succeeds _ _ _ (by decide)),
      bind_ok_nv hAlSetOk', bind_ok_nv hAlCredOk', bind_ok_nv hReqImOk]
    rfl
  exact ⟨sIm, hTailStep, hImDirty, hRoomIm, cIm7.rd, cIm7.rm, hRdH2_Im, hRdL2_Im,
    congrArg Leg.rawBasis cIm7.rl⟩

/-! ### 5. Mode-1 Final Victim Debit/Free & Commit Facts -/

theorem m1_dispatch_ok :
    let S := m1_localSetup [lLiqOwnK]
    ∃ sPost,
      Percolator.Core.dispatch ACC_MEM_LO
        (serializeTx m1Chain m1Metas [lLiqOwnK] (liquidateIx 1 0) lPid) = .ok () sPost ∧
      MemStackOr S.slots.sPre sPost (S.slots.inDirtyDataSlots [0, 1, 2, 3, 5, 7]) ∧
      (Dex.read sPost (S.slots.dataPtr 0)).vaultBalance = 950_000 ∧
      (Leg.read sPost (legPtrAt (S.slots.dataPtr 2) 0)).active = 0 ∧
      (Leg.read sPost (legPtrAt (S.slots.dataPtr 7) 0)).rawBasis = 1_000_000 := by
  let S := m1_localSetup [lLiqOwnK]
  obtain ⟨sIm, hTailStep, hImDirty, hRoomIm, hRdD_Im, hRdM_Im, hRdH2_Im, hRdL2_Im, hRaw7_Im⟩ :=
    m1_phase2_taker
  have hA0 : S.slots.acct ⟨0, by decide⟩ = Core.Abi.mkLiqDexAcct 1_000_000 800_000 200_000 := rfl
  have hA1 : S.slots.acct ⟨1, by decide⟩ = Core.Abi.mkLiqMktAcct 1_000_000 200_000 := rfl
  have hA2 : S.slots.acct ⟨2, by decide⟩ = Core.Abi.mkLiqVictimPflAcct 0 200_000 1_000_000 := rfl
  have hA7 : S.slots.acct ⟨7, by decide⟩ = Core.Abi.mkLiqTakerPflAcct 600_000 := rfl
  obtain ⟨⟨hSz0, _⟩,
          ⟨hSz1, _, _, _, hMMark, _⟩,
          ⟨hSz2, _, _, _, hHCap, _, hHMm, hHIm,
           hLAct, _, _, _, _, _, hLRaw, _, hLPnl, hLCmm, hLCim, _, _, _⟩,
          ⟨hSz7, _⟩, _⟩ := m1_data_props
  have hFitD : Dex.size.toNat ≤ (S.slots.acct ⟨0, by decide⟩).data.size := by
    rw [hA0, hSz0]
    exact Nat.le_refl _
  have hFitM : Market.size.toNat ≤ (S.slots.acct ⟨1, by decide⟩).data.size := by
    rw [hA1, hSz1]
    exact Nat.le_refl _
  have hFitP : PflOff.size.toNat ≤ (S.slots.acct ⟨2, by decide⟩).data.size := by
    rw [hA2, hSz2]
    exact Nat.le_refl _
  have hFit7 : PflOff.size.toNat ≤ (S.slots.acct ⟨7, by decide⟩).data.size := by
    rw [hA7, hSz7]
    exact Nat.le_refl _
  have hRdM0 := (Market.readBytes_eq_read_pre S.slots (S.nonDup ⟨1, by decide⟩) hFitM).symm
  have hRdH0 := (PortfolioHeader.readBytes_eq_read_pre S.slots (S.nonDup ⟨2, by decide⟩)
    (Nat.le_trans (by decide) hFitP)).symm
  have hRdL0 : Leg.read S.slots.sPre (legPtrAt (S.slots.dataPtr 2) 0) =
      legAt (S.slots.acct ⟨2, by decide⟩).data 0 :=
    ((portfolioLayout.readBytes_pre S.slots (i := ⟨2, by decide⟩)
      (S.nonDup ⟨2, by decide⟩) hFitP).2.1 0 (by decide)).symm
  rw [hA1] at hRdM0
  rw [hA2] at hRdH0 hRdL0
  let D_fee : Dex := { Dex.read S.slots.sPre (S.slots.dataPtr 0) with
    totalCapital := 750_000, vaultBalance := 950_000 }
  let M3 : Market := { Market.read S.slots.sPre (S.slots.dataPtr 1) with activeLegs := 3 }
  let H2_fee : PortfolioHeader := { PortfolioHeader.read S.slots.sPre (S.slots.dataPtr 2) with
    totalLockedMm := 150_000 }
  let L2_fee : Leg := { Leg.read S.slots.sPre (legPtrAt (S.slots.dataPtr 2) 0) with
    lockedMm := 150_000 }
  rw [← hRdM0] at hMMark
  rw [← hRdH0] at hHCap hHMm hHIm
  rw [← hRdL0] at hLAct hLRaw hLPnl hLCmm hLCim
  have pf := mk_pframe S (by decide) hFitD hFitM hFitP
  have f0 := pf.leg (i := 0) (by decide)
  have pf7 := m1_pframe7
  have f7 := pf7.leg (i := 0) (by decide)
  have cVicIm : Ctx sIm sIm (S.slots.dataPtr 0) (S.slots.dataPtr 1) (S.slots.dataPtr 2)
      (legPtrAt (S.slots.dataPtr 2) 0) D_fee M3 H2_fee L2_fee :=
    { w := MemStackOr.refl sIm _, rd := hRdD_Im, rm := hRdM_Im, rh := hRdH2_Im, rl := hRdL2_Im }
  have hDebLeg2 : debitLeg L2_fee 1_000_000 = { L2_fee with side := SIDE_FLAT, rawBasis := 0 } := by
    unfold debitLeg
    dsimp only [L2_fee]
    rw [hLRaw]
    simp only [↓reduceIte, UInt64.sub_self]
  have hDebSync2 : SyncFits (debitLeg L2_fee 1_000_000) M3 H2_fee := by
    have hSideFlat : (debitLeg L2_fee 1_000_000).side = SIDE_FLAT := by rw [hDebLeg2]
    have hEffZ : effNat (debitLeg L2_fee 1_000_000) M3 = 0 := (flat_margin hSideFlat M3 M3.mmBps).1
    have hMmZ : newMarginNat (debitLeg L2_fee 1_000_000) M3 M3.mmBps = 0 :=
      (flat_margin hSideFlat M3 M3.mmBps).2
    have hImZ : newMarginNat (debitLeg L2_fee 1_000_000) M3 M3.imBps = 0 :=
      (flat_margin hSideFlat M3 M3.imBps).2
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [hEffZ]
      dsimp only [M3]
      rw [hMMark]
      decide
    · intro b _
      rw [hEffZ]
      unfold marginReqNat adlDustNat
      simp only [Nat.zero_add, or_true, ↓reduceIte]
      decide
    · rw [hMmZ, hDebLeg2]
      dsimp only [H2_fee, L2_fee]
      rw [hHMm, hLCmm]
      decide
    · rw [hImZ, hDebLeg2]
      dsimp only [H2_fee, L2_fee]
      rw [hHIm, hLCim]
      decide
    · rw [hDebLeg2]
      dsimp only [H2_fee, L2_fee]
      decide
    · dsimp only [H2_fee]
      rw [hHCap]
      decide
  obtain ⟨sDeb, hDebOk, _, cDeb⟩ := debitLegRaw_fwd pf (by decide) 1 1_000_000 cVicIm
    ⟨Nat.le_trans (by decide) hRoomIm.1, hRoomIm.2⟩ (fun _ => by decide) hDebSync2
  obtain ⟨sPost, hFreeOk, hRel⟩ := freeLegIfEmpty_fwd pf 0 (by decide) sDeb
  have hFreeIn2 : MemStackOr sDeb sPost (S.slots.inDirtyDataSlots [0, 1, 2]) := by
    intro x hx
    refine hRel.memory x fun hIn => hx (Or.inr ?_)
    exact Percolator.Verify.AbstractSimpleSpecs.slotDirty S.slots (S.nonDup ⟨2, by decide⟩)
      (by decide) hFitP (Specs.legLayout.elemSpan_sub_totalSpan pf.vp (by decide)
        ((legLayout_ptr _ 0).symm ▸ hIn))
  have hImToPost : MemStackOr sIm sPost (S.slots.inDirtyDataSlots [0, 1, 2]) :=
    (cDeb.w.weaken m1_wall2_in_dirty).trans_same hFreeIn2
  have hDirtyPost : MemStackOr S.slots.sPre sPost (S.slots.inDirtyDataSlots [0, 1, 2, 3, 5, 7]) :=
    hImDirty.trans_same (hImToPost.weaken (m1_mem_sub [0, 1, 2] [0, 1, 2, 3, 5, 7] (by decide)))
  have hVBalPost : (Dex.read sPost (S.slots.dataPtr 0)).vaultBalance = 950_000 := by
    have hEq := Dex.read_eq_of_mem_agree f0.vd fun x hx =>
      (hRel.memory x fun hIn => by
        have hx1 := hx.1
        have hx2 := hx.2
        have hi1 := hIn.1
        have hi2 := hIn.2
        rcases f0.dl with h | h
        · omega
        · omega).symm
    rw [hEq, cDeb.rd]
  have hLeg2Act0 : (Leg.read sPost (legPtrAt (S.slots.dataPtr 2) 0)).active = 0 := by
    have hSideFlat : (debitLeg L2_fee 1_000_000).side = SIDE_FLAT := by rw [hDebLeg2]
    have hMmZ : newMarginNat (debitLeg L2_fee 1_000_000) M3 M3.mmBps = 0 :=
      (flat_margin hSideFlat M3 M3.mmBps).2
    have hRelPre : releasable (refLeg H2_fee (debitLeg L2_fee 1_000_000) M3 1) := by
      refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · unfold refLeg syncLeg
        rw [hDebLeg2]
        dsimp only [L2_fee]
        rw [hLAct]
        decide
      · unfold refLeg syncLeg
        rw [hDebLeg2]
      · unfold refLeg syncLeg
        rw [hDebLeg2]
      · unfold refLeg syncLeg
        rw [hDebLeg2]
        dsimp only [L2_fee]
        exact hLPnl
      · unfold refLeg syncLeg lockRebal marginOf
        rw [hMmZ, hDebLeg2]
        dsimp only [H2_fee, L2_fee]
        rw [hHCap]
        decide
    have hRelDeb : releasable (Leg.read sDeb (legPtrAt (S.slots.dataPtr 2) 0)) := by
      rw [cDeb.rl]
      exact hRelPre
    exact congrArg Leg.active (hRel.clear hRelDeb)
  have hLeg7RawPost : (Leg.read sPost (legPtrAt (S.slots.dataPtr 7) 0)).rawBasis = 1_000_000 := by
    have hEq := Leg.read_eq_of_mem_agree f7.vl fun x hx =>
      m1_clean_agree sIm sPost [0, 1, 2] hImToPost ⟨7, by decide⟩ (by decide) hFit7 x
        (Specs.legLayout.elemSpan_sub_totalSpan pf7.vp (by decide) ((legLayout_ptr _ 0).symm ▸ hx))
    rw [hEq]
    exact hRaw7_Im
  refine ⟨sPost, ?_, hDirtyPost, hVBalPost, hLeg2Act0, hLeg7RawPost⟩
  rw [hTailStep]
  rw [bind_ok_nv hDebOk]
  exact hFreeOk

theorem m1_accts_vault :
    m1Chain.accts lVaultK = some (Core.Abi.mkTokAcct lVaultK lVaultK 1_000_000) := by
  have h1 : (lDexK == lVaultK) = false := by decide +kernel
  have h2 : (lMktK == lVaultK) = false := by decide +kernel
  have h3 : (lPflK == lVaultK) = false := by decide +kernel
  have h4 : (lDestK == lVaultK) = false := by decide +kernel
  have h5 : (lMintK == lVaultK) = false := by decide +kernel
  have h6 : (lVaultK == lVaultK) = true := beq_self_eq_true _
  have hk1 : (Core.Abi.mkLiqDexAcct 1_000_000 800_000 200_000).key = lDexK := rfl
  have hk2 : (Core.Abi.mkLiqMktAcct 1_000_000 200_000).key = lMktK := rfl
  have hk3 : (Core.Abi.mkLiqVictimPflAcct 0 200_000 1_000_000).key = lPflK := rfl
  have hk4 : (Core.Abi.mkTokAcct lDestK lLiqOwnK 0).key = lDestK := rfl
  have hk5 : Core.Abi.abiMintAcct.key = lMintK := rfl
  have hk6 : (Core.Abi.mkTokAcct lVaultK lVaultK 1_000_000).key = lVaultK := rfl
  unfold m1Chain WitnessAuto.mkChain Core.Abi.liqMode1Accts
  dsimp only [List.find?]
  rw [hk1, h1, hk2, h2, hk3, h3, hk4, h4, hk5, h5, hk6, h6]

theorem m1_accts_liqPfl :
    m1Chain.accts lLiqPflK = some (Core.Abi.mkLiqTakerPflAcct 600_000) := by
  have h1 : (lDexK == lLiqPflK) = false := by decide +kernel
  have h2 : (lMktK == lLiqPflK) = false := by decide +kernel
  have h3 : (lPflK == lLiqPflK) = false := by decide +kernel
  have h4 : (lDestK == lLiqPflK) = false := by decide +kernel
  have h5 : (lMintK == lLiqPflK) = false := by decide +kernel
  have h6 : (lVaultK == lLiqPflK) = false := by decide +kernel
  have h7 : (lLiqPflK == lLiqPflK) = true := beq_self_eq_true _
  have hk1 : (Core.Abi.mkLiqDexAcct 1_000_000 800_000 200_000).key = lDexK := rfl
  have hk2 : (Core.Abi.mkLiqMktAcct 1_000_000 200_000).key = lMktK := rfl
  have hk3 : (Core.Abi.mkLiqVictimPflAcct 0 200_000 1_000_000).key = lPflK := rfl
  have hk4 : (Core.Abi.mkTokAcct lDestK lLiqOwnK 0).key = lDestK := rfl
  have hk5 : Core.Abi.abiMintAcct.key = lMintK := rfl
  have hk6 : (Core.Abi.mkTokAcct lVaultK lVaultK 1_000_000).key = lVaultK := rfl
  have hk7 : (Core.Abi.mkLiqTakerPflAcct 600_000).key = lLiqPflK := rfl
  unfold m1Chain WitnessAuto.mkChain Core.Abi.liqMode1Accts
  dsimp only [List.find?]
  rw [hk1, h1, hk2, h2, hk3, h3, hk4, h4, hk5, h5, hk6, h6, hk7, h7]

theorem u64_sub_eq_50k {f : UInt64} (h : (950_000 : UInt64) = 1_000_000 - f) :
    f = 50_000 := by
  have hN := congrArg UInt64.toNat h
  rw [UInt64.toNat_sub] at hN
  have h1 : (950_000 : UInt64).toNat = 950_000 := rfl
  have h2 : (1_000_000 : UInt64).toNat = 1_000_000 := rfl
  have h3 : (50_000 : UInt64).toNat = 50_000 := rfl
  have hLt := f.toNat_lt
  rw [h1, h2] at hN
  exact UInt64.toNat_inj.mp (by omega)

end Percolator.Core.Proofs
