/- Identity, memory frames, and guarded locked-margin sums for liquidation kernels. -/
import Percolator.Verify.TypedTradeWire1
import Percolator.Verify.TypedLiqPhases
import Percolator.Verify.TypedLiqMode1

namespace Percolator.Verify.TypedLiqId

open LeanSVM LeanSVM.Verify LeanSVM.Math LeanSVM.Verify.MathSpecs Percolator Percolator.Core.Kernels
open Percolator.Core.Kernels.Specs Percolator.Verify.TypedLiqMode1 Percolator.Verify.TypedTradeWire1
open Percolator.Verify.TypedKernelInvPfl Percolator.Verify.TypedLiqPhases
open Percolator.Verify.TypedChainComposition (MktGlobalInv mktFrozenFields DexBucketsConserved)

theorem debitFree_id_frame_gsum {d m p : Ptr} (pf : PFrame d m p) {slotIdx : UInt64} (hi : slotIdx.toNat < 8)
    (rawClose curSlot : UInt64) {s s' : SvmState} (hSp : StackRoom s 40)
    (h : debitFreeK m p slotIdx rawClose curSlot s = .ok () s') :
    DMId s s' d m p ∧ Dex.read s' d = Dex.read s d ∧ MemStackOr s s' (PflFoot d m p) ∧ StackStep s s' 40 ∧
      (MktGlobalInv (Market.read s m) → MktGlobalInv (Market.read s' m)) ∧
      mktFrozenFields (Market.read s' m) = mktFrozenFields (Market.read s m) ∧
      ((Leg.read s (legPtrAt p slotIdx)).active ≠ 0 → GSum s p → GSum s' p) := by
  obtain ⟨_, s1, hk1, h2⟩ := (bind_ok_iff _ _ _ _ _).mp h
  have k1 := debitLegRaw_preserves_inv pf hi s s1 hSp hk1
  obtain ⟨hD, hM, _, _, _, _, stackEq, _⟩ := TypedTradeWire3.freeLegIfEmpty_pres pf hi h2
  have free := o13_free_cert pf hi h2
  obtain ⟨step, id, _⟩ := IdK.run (hr := fun _ => hSp) (hok := hk1) (Q := Q1 d m p (legPtrAt p slotIdx)) (k := 40)
    (IdK.mono (by
      have f := pf.leg hi
      have c := cl1 f
      unfold debitLegRaw
      ikunf
      repeat' first | ik1s | omega) (by omega))
  exact ⟨id.trans free.2.1, hD.trans k1.2.1, k1.2.2.2.trans_same free.1, StackStep.of_sp step stackEq,
    hM ▸ k1.mkt.1, hM ▸ k1.mkt.2, fun hA =>
      free.2.2.2 ∘ (TypedTradeWire3.debitLegRaw_pres pf hi _ _ hA hSp hk1).2.2.1.2.2⟩

theorem pfl_read_frame {d m p : Ptr} (pf : PFrame d m p) {s s' : SvmState} {W : Ptr → Prop}
    (hW : MemStackOr s s' W) (hD : ∀ x, inSpan p PflOff.size x → ¬ W x) :
    PortfolioHeader.read s' p = PortfolioHeader.read s p ∧
      ∀ j : UInt64, j.toNat < 8 → Leg.read s' (legPtrAt p j) = Leg.read s (legPtrAt p j) :=
  ⟨PortfolioHeader.read_eq_of_memStackOr (pf.vp.mono (by decide)) hW fun x hx =>
    hD x ⟨hx.1, Nat.lt_of_lt_of_le hx.2 (Nat.add_le_add_left (by decide) _)⟩, fun j hj => Leg.read_eq_of_memStackOr
    (pf.leg hj).vl hW fun _ hx => hD _ (TypedTradeWire3.legPtrAt_inSpan_pfl pf hj hx)⟩

theorem gsum_frame {d m p : Ptr} (pf : PFrame d m p) {s s' : SvmState} {W : Ptr → Prop}
    (hW : MemStackOr s s' W) (hD : ∀ x, inSpan p PflOff.size x → ¬ W x) : GSum s p → GSum s' p :=
  gsum_congr ((pfl_read_frame pf hW hD).1 ▸ rfl) fun j hj => (pfl_read_frame pf hW hD).2 j hj ▸ ⟨rfl, rfl⟩

theorem mode0_id_frame_gsum {d m p : Ptr} (pf : PFrame d m p) {slotIdx : UInt64} (hi : slotIdx.toNat < 8)
    (side : UInt8) (rawClose curSlot : UInt64) {s sP : SvmState} (hSp : StackRoom s (64 + 40))
    (h : mode0Phase m p slotIdx side rawClose curSlot s = .ok () sP) :
    DMId s sP d m p ∧ Dex.read sP d = Dex.read s d ∧ MemStackOr s sP (PflFoot d m p) ∧
      StackStep s sP (64 + 40) ∧ ((Leg.read s (legPtrAt p slotIdx)).active ≠ 0 → GSum s p → GSum sP p) := by
  unfold mode0Phase at h
  replace h := bind_loadU8_ok h
  rw [← ite_bind_solana, ← ite_bind_solana] at h
  obtain ⟨_, s1, hk, h⟩ := (bind_ok_iff _ _ _ _ _).mp h
  obtain ⟨st1, q2⟩ : StackStep s s1 64 ∧ Q2 d m p s s1 := IdK.run (hr := fun _ => hSp.mono (by omega)) (hok := hk) (by
    have c := cl2 pf
    apply IdK.mono
    unfold adlActive proportionalOiForRawU64 deriveAdlU64
    ikunf
    repeat' first | exact close_idk_long pf _ _ | exact close_idk_short pf _ _ | ik2s | omega)
  have q3 : StackStep s s1 64 ∧ Q3 false d m s s1 := IdK.run (hr := fun _ => hSp.mono (by omega)) (hok := hk) (by
    have c := cl3 false d m
    apply IdK.mono
    unfold adlActive proportionalOiForRawU64 deriveAdlU64
    ikunf
    repeat' first | exact close_idk3_long pf _ _ | exact close_idk3_short pf _ _ | ik3s | omega)
  have hW1 := q3.2.weaken fun _ hx => hx.elim (fun h => absurd h.1 (by decide)) id
  obtain ⟨d2, hD2, hW2, st2, -, -, g2⟩ :=
    debitFree_id_frame_gsum pf hi rawClose curSlot (st1.room_after (need := 40) hSp) h
  refine ⟨(DMId.of_pflBytes pf q2).trans d2, hD2.trans (Dex.read_eq_of_memStackOr pf.vd hW1 fun x hx hF =>
      not_inSpan_of_spansDisjoint pf.dm (inFieldSpans_inSpan pf.vm (by decide) hF) hx),
    (hW1.weaken fun _ hx => Or.inr (Or.inl hx)).trans_same hW2, (st1.trans st2).mono (by omega), fun hA hg =>
      g2 (by rwa [legs_eq_of_pflBytes pf (fun x hx => q2 x (Or.inl hx)) slotIdx hi])
        (gsum_frame pf hW1 (fun x hx hF =>
          not_inSpan_of_spansDisjoint pf.mp hx (inFieldSpans_inSpan pf.vm (by decide) hF)) hg)⟩

structure TakerFrameU (d m p q mktKeyPtr : Ptr) : Prop where
  pf : PFrame d m q
  disj : spansDisjoint p PflOff.size q PflOff.size
  keyDisj : spansDisjoint mktKeyPtr 32 q PflOff.size
  keyNW : mktKeyPtr.toNat + 32 ≤ 2 ^ 64

theorem dmid_of_reads {d m p : Ptr} {s s' : SvmState} (hD : Dex.read s' d = Dex.read s d)
    (hM : Market.read s' m = Market.read s m) (hH : PortfolioHeader.read s' p = PortfolioHeader.read s p) :
    DMId s s' d m p := ⟨by rw [hD], by rw [hM], by rw [hM], by rw [hH], by rw [hH]⟩

def U2 (d m p q : Ptr) (s s' : SvmState) : Prop :=
  DMId s s' d m p ∧ DMId s s' d m q ∧ (Dex.read s' d).vaultBalance = (Dex.read s d).vaultBalance ∧
  MemStackOr s s' (fun x => PflFoot d m p x ∨ PflFoot d m q x)

def K2 (d m : Ptr) (s s' : SvmState) : Prop :=
  MktGlobalInv (Market.read s m) → DexBucketsConserved (Dex.read s d) →
    MktGlobalInv (Market.read s' m) ∧ DexBucketsConserved (Dex.read s' d) ∧
    mktFrozenFields (Market.read s' m) = mktFrozenFields (Market.read s m) ∧
    (Dex.read s' d).quoteMint = (Dex.read s d).quoteMint ∧ (Dex.read s' d).vaultPda = (Dex.read s d).vaultPda

def Mode1Out (d m p q : Ptr) (slotIdx : UInt64) (sA sPost : SvmState) : Prop :=
  U2 d m p q sA sPost ∧ K2 d m sA sPost ∧ StackStep sA sPost (56 + 40 + 320 + 40) ∧
  ((Leg.read sA (legPtrAt p slotIdx)).active ≠ 0 → GSum sA p → GSum sPost p) ∧
  (MktGlobalInv (Market.read sA m) → DexBucketsConserved (Dex.read sA d) → GSum sA q → GSum sPost q)

theorem mode1_rest {dex mkt pfl lq : AccountView}
    (pf : PFrame dex.dataPtr mkt.dataPtr pfl.dataPtr) {slotIdx : UInt64} (hi : slotIdx.toNat < 8)
    (tf : TakerFrameU dex.dataPtr mkt.dataPtr pfl.dataPtr lq.dataPtr mkt.keyPtr)
    {sFee sPost : SvmState} (hSp : StackRoom sFee (56 + 40 + 320 + 40))
    {side : UInt8} {rawClose curSlot mid freshCtx oi : UInt64}
    (h : mode1Rest dex mkt pfl lq side rawClose curSlot mid freshCtx slotIdx oi sFee = .ok () sPost) :
    Mode1Out dex.dataPtr mkt.dataPtr pfl.dataPtr lq.dataPtr slotIdx sFee sPost := by
  unfold mode1Rest at h
  obtain ⟨_, s4, hfind, h⟩ := (bind_ok_iff _ _ _ _ _).mp (bind_require_ok h).2
  obtain ⟨hs8, _, hDx, hMk, hW4⟩ := findOrAllocLegSlot_preserves_lockedMm tf.pf tf.keyDisj tf.keyNW sFee s4 hfind
  obtain ⟨_, hA4, hHq, _, ⟨_, _, hG4⟩, _, hsp4, _⟩ := TypedTradeWire3.findOrAllocLegSlot_pres tf.pf _ _ hfind
  have hR4 := hSp.of_sp_eq hsp4
  obtain ⟨_, s6, hset, h⟩ := (bind_ok_iff _ _ _ _ _).mp (bind_require_ok (bind_loadU8_ok h)).2
  obtain ⟨D6, M6, P6, a6, -, -, st6, -⟩ :=
    TypedTradeWire3.settleAndRefreshLeg_pres tf.pf hs8 curSlot hA4 (hR4.mono (by omega)) hset
  have settle := (o13_settle_cert tf.pf hs8 (hR4.mono (by omega)) hA4 hset).1
  have hR6 := st6.room_after (need := 40 + 320 + 40) hR4
  obtain ⟨_, s7, hcr, h⟩ := (bind_ok_iff _ _ _ _ _).mp h
  obtain ⟨D7, M7, P7, -, -, -, st7, -⟩ :=
    TypedTradeWire3.creditLegRaw_pres tf.pf hs8 side rawClose curSlot (a6 ▸ hA4) (hR6.mono (by omega)) hcr
  have hR7 := st7.room_after (need := 320 + 40) hR6
  obtain ⟨_, s8, hIm, h⟩ := (bind_ok_iff _ _ _ _ _).mp h
  obtain ⟨hm8, st8⟩ := requirePortfolioIm_stack _ _ _ (hR7.mono (by omega)) hIm
  have reads := Ctx.stackOnly Ctx.init (tf.pf.leg hs8) hm8
  have hq48 : MemStackOr sFee s8 (PflFoot dex.dataPtr mkt.dataPtr lq.dataPtr) :=
    ((hW4.trans_same settle.1).trans_same
      (creditLegRaw_preserves_inv tf.pf hs8 s6 s7 (hR6.mono (by omega)) hcr).2.2.2).trans_same
      (hm8.weaken fun _ hx => hx.elim)
  have hDP : TypedTradeWire3.DexPres (Dex.read sFee dex.dataPtr) (Dex.read s8 dex.dataPtr) := reads.rd ▸ D7 ▸ hDx ▸ D6
  have hMP : TypedTradeWire3.MktPres (Market.read sFee mkt.dataPtr) (Market.read s8 mkt.dataPtr) :=
    reads.rm ▸ hMk ▸ M6.trans M7
  have dq8 : DMId sFee s8 dex.dataPtr mkt.dataPtr lq.dataPtr :=
    ⟨hDP.1, hMP.1, hMP.2.1, by rw [reads.rh, P7.1, P6.1, hHq], by rw [reads.rh, P7.2.1, P6.2.1, hHq]⟩
  have hpq := pflFoot_disj pf tf.disj
  obtain ⟨d9, hD9, hW9, st9, hI9, hK9, g9⟩ :=
    debitFree_id_frame_gsum pf hi rawClose curSlot (st8.room_after (need := 40) hR7) h
  have other {p q : Ptr} (pf' : PFrame dex.dataPtr mkt.dataPtr p) (disj : spansDisjoint p PflOff.size q PflOff.size)
      {a b : SvmState} (hd : DMId a b dex.dataPtr mkt.dataPtr q)
      (hw : MemStackOr a b (PflFoot dex.dataPtr mkt.dataPtr q)) : DMId a b dex.dataPtr mkt.dataPtr p :=
    let hdr := (pfl_read_frame pf' hw (pflFoot_disj pf' disj)).1
    ⟨hd.1, hd.2.1, hd.2.2.1, hdr ▸ rfl, hdr ▸ rfl⟩
  refine ⟨⟨(other pf tf.disj dq8 hq48).trans d9, dq8.trans (other tf.pf (spansDisjoint_symm tf.disj) d9 hW9),
      (congrArg Dex.vaultBalance hD9).trans hDP.2.2.2.1,
      (hq48.weaken fun _ hx => .inr hx).trans_same (hW9.weaken fun _ => .inl)⟩,
    fun a b => ⟨hI9 (hMP.2.2.2.2.2.2.2 a), hD9 ▸ hDP.2.2.2.2 b, hK9.trans hMP.2.2.2.2.2.2.1,
      (congrArg Dex.quoteMint hD9).trans hDP.2.1, (congrArg Dex.vaultPda hD9).trans hDP.2.2.1⟩,
    ((((StackStep.of_sp_eq 0 hsp4).trans st6).trans st7).trans st8 |>.trans st9).mono (by omega),
    fun hAv hg => g9 (by rwa [(pfl_read_frame pf hq48 hpq).2 slotIdx hi]) (gsum_frame pf hq48 hpq hg),
    fun _ _ hg => gsum_frame tf.pf hW9 (pflFoot_disj tf.pf (spansDisjoint_symm tf.disj))
      (gsum_frame tf.pf hm8 (fun _ _ h => h) (P7.2.2 (P6.2.2 (hG4 hg))))⟩

end Percolator.Verify.TypedLiqId