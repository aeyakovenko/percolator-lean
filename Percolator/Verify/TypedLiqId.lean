/- Identity, memory frames, and guarded locked-margin sums for liquidation kernels. -/
import Percolator.Verify.TypedTradeWire1
import Percolator.Verify.TypedLiqPhases
import Percolator.Verify.TypedLiqMode1

namespace Percolator.Verify.TypedLiqId

open LeanSVM LeanSVM.Verify LeanSVM.Math LeanSVM.Verify.MathSpecs Percolator Percolator.Core.Kernels
open Percolator.Core.Kernels.Specs Percolator.Verify.TypedLiqMode1
open Percolator.Verify.TypedTradeWire1 Percolator.Verify.TypedKernelInvPfl Percolator.Verify.TypedLiqPhases
open Percolator.Verify.TypedChainComposition (MktGlobalInv mktFrozenFields DexBucketsConserved)

/-- A slot returned by `findLegLoop` (below `MAX_LEGS`) is active. -/
theorem findLegLoop_active (p mid : UInt64) : ∀ (n : Nat) (idx r : UInt64) (s s' : SvmState),
    (MAX_LEGS - idx).toNat = n → findLegLoop p mid idx s = .ok r s' →
    r.toNat < 8 → (Leg.read s (legPtrAt p r)).active ≠ 0 := by
  intro _ idx r s s' _ h hi
  exact (findLegLoop_spec p mid idx r s s' h).2.elim (·.2.2.1.1) fun h => absurd (h.1 ▸ hi) (by decide)

/-- Combined spec of `findOrAllocLegSlot`, with no `InactiveLegsClean`: the slot is `< 8` and active, the three
    typed records are *unchanged* (`Dex`, `Market`, portfolio header), writes stay in the portfolio footprint, and the
    guarded locked-MM sum is preserved. -/
theorem findOrAllocLegSlot_spec' {d m p : Ptr} (pf : PFrame d m p) {mktKey : Ptr}
    (hK : spansDisjoint mktKey 32 p PflOff.size) (hKnw : mktKey.toNat + 32 ≤ 2 ^ 64)
    {mid slot : UInt64} (s s' : SvmState) (h : findOrAllocLegSlot p mktKey mid s = .ok slot s') :
    slot.toNat < 8 ∧ (Leg.read s' (legPtrAt p slot)).active ≠ 0 ∧
    Dex.read s' d = Dex.read s d ∧ Market.read s' m = Market.read s m ∧
    PortfolioHeader.read s' p = PortfolioHeader.read s p ∧
    MemStackOr s s' (PflFoot d m p) ∧ (GSum s p → GSum s' p) := by
  obtain ⟨h8, -, hD, hM, hW⟩ := findOrAllocLegSlot_preserves_lockedMm pf hK hKnw s s' h
  obtain ⟨-, hA, hH, -, ⟨-, -, hP⟩, -⟩ := TypedTradeWire3.findOrAllocLegSlot_pres pf mktKey mid h
  exact ⟨h8, hA, hD, hM, hH, hW, hP⟩

/-- **Fee block (pre-CPI stores), unconditional.** Either `liqFee = 0` (state unchanged) or the stores move `s` to `sD`
    such that the `Dex` record is exactly `feeDex` (`quoteMint`, `vaultPda`, `magic`, … untouched; `totalCapital` and
    `vaultBalance` both drop by `liqFee`), the `Market` record is untouched, `DMId` holds (market / victim `magic` and
    `dex`), the victim leg's `active` flag is kept, the guarded locked-MM sum is kept (`totalLockedMm` and the leg's
    `lockedMm` both drop by `feeLock`), all writes stay in the `{dex, mkt, victim}` footprint, and the remaining action
    is the vault-signed SPL transfer. No `LiqInv`, no `InactiveLegsClean`. -/
theorem liqFeeBlock_id_frame_gsum {d m p : Ptr} (pf : PFrame d m p) {slotIdx : UInt64} (hi : slotIdx.toNat < 8)
    (freeCap legLock liqFee : UInt64) (t1 t2 t3 t4 t5 : Ptr) {s sF : SvmState}
    (hH : (PortfolioHeader.read s p).capital = freeCap) (hL : (Leg.read s (legPtrAt p slotIdx)).lockedMm = legLock)
    (hLe : liqFee.toNat ≤ freeCap.toNat + legLock.toNat)
    (h : liqFeeBlock d p (legPtrAt p slotIdx) freeCap legLock liqFee t1 t2 t3 t4 t5 s = .ok () sF) :
    (liqFee = 0 ∧ sF = s) ∨
    (0 < liqFee.toNat ∧ ∃ sD : SvmState,
      DMId s sD d m p ∧ Dex.read sD d = feeDex (Dex.read s d) liqFee ∧ Market.read sD m = Market.read s m ∧
      (Leg.read sD (legPtrAt p slotIdx)).active = (Leg.read s (legPtrAt p slotIdx)).active ∧
      MemStackOr s sD (PflFoot d m p) ∧ sD.stackSp = s.stackSp ∧
      (Dex.read sD d).totalCapital.toNat + liqFee.toNat = (Dex.read s d).totalCapital.toNat ∧
      (Dex.read sD d).vaultBalance.toNat + liqFee.toNat = (Dex.read s d).vaultBalance.toNat ∧
      ((Leg.read s (legPtrAt p slotIdx)).active ≠ 0 → GSum s p → GSum sD p) ∧
      (PortfolioHeader.read sD p).totalLockedMm.toNat + (liqFee - feeFreeOf liqFee freeCap).toNat =
        (PortfolioHeader.read s p).totalLockedMm.toNat ∧
      (Leg.read sD (legPtrAt p slotIdx)).lockedMm.toNat + (liqFee - feeFreeOf liqFee freeCap).toNat =
        legLock.toNat ∧
      LeanSVM.CPI.tokenTransferCheckedSigned t1 t2 t3 t4 t2 liqFee (Dex.read s d).decimals TAG_DEX_VAULT t5
        (Dex.read s d).vaultBump sD = .ok () sF) := by
  refine (liqFeeBlock_readback pf hi freeCap legLock liqFee t1 t2 t3 t4 t5 hH hL hLe h).imp_right fun
    ⟨hpos, sD, H', L', c, hmg, hdx, hact, hcap, htl, hlk, hC, hV, hsp, hT⟩ => ?_
  have := congrArg UInt64.toNat hL
  exact ⟨hpos, sD, ⟨c.rd ▸ rfl, c.rm ▸ rfl, c.rm ▸ rfl, c.rh ▸ hmg, c.rh ▸ hdx⟩, c.rd, c.rm, c.rl ▸ hact,
    MemStackOr.weaken (fun x hx => wall_pflFoot pf hi hx) c.w, hsp,
    c.rd ▸ UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.2 hC) ▸ Nat.sub_add_cancel hC,
    c.rd ▸ UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.2 hV) ▸ Nat.sub_add_cancel hV,
    fun hA => gsum_of_delta pf hi c rfl rfl hA hact fun _ => by omega, c.rh ▸ htl, c.rl ▸ hlk, hT⟩

/-- The victim `debitLegRaw` + `freeLegIfEmpty` join point: identity, `Dex` untouched, portfolio footprint,
    bounded stack, guarded-sum transport. -/
theorem debitFree_id_frame_gsum {d m p : Ptr} (pf : PFrame d m p) {slotIdx : UInt64} (hi : slotIdx.toNat < 8)
    (rawClose curSlot : UInt64) {s s' : SvmState} (hSp : StackRoom s 40)
    (h : debitFreeK m p slotIdx rawClose curSlot s = .ok () s') :
    DMId s s' d m p ∧ Dex.read s' d = Dex.read s d ∧ MemStackOr s s' (PflFoot d m p) ∧ StackStep s s' 40 ∧
      (MktGlobalInv (Market.read s m) → MktGlobalInv (Market.read s' m)) ∧
      mktFrozenFields (Market.read s' m) = mktFrozenFields (Market.read s m) ∧
      ((Leg.read s (legPtrAt p slotIdx)).active ≠ 0 → GSum s p → GSum s' p) := by
  obtain ⟨u, s1, hk1, h2⟩ := (bind_ok_iff _ _ _ _ _).mp h
  have k1 := debitLegRaw_preserves_inv pf hi s s1 hSp hk1
  obtain ⟨-, -, hD, hM, -, -, hW⟩ := freeLegIfEmpty_preserves_lockedMm pf hi s1 s' h2
  have f := pf.leg hi
  have c := cl1 f
  have hid : IdK (Q1 d m p (legPtrAt p slotIdx)) 40 (debitLegRaw m p slotIdx rawClose curSlot) := by
    apply IdK.mono
    unfold debitLegRaw
    ikunf
    repeat' first | ik1s | omega
  exact ⟨(hid.run (fun _ => hSp) hk1).2.1.trans (freeLegIfEmpty_id pf hi h2),
    hD.trans k1.2.1, k1.2.2.2.trans_same (hW.weaken fun _ hx => .inr (.inr
      (TypedTradeWire3.legPtrAt_inSpan_pfl pf hi hx))), StackStep.of_sp (debitLegRaw_stack pf hi s s1 hSp hk1)
      (freeLegIfEmpty_sp _ _ _ _ _ h2), hM ▸ k1.mkt.1, hM ▸ k1.mkt.2,
    fun hA hg => freeLegIfEmpty_gsum pf hi h2 ((TypedTradeWire3.debitLegRaw_pres pf hi _ _ hA hSp hk1).2.2.1.2.2 hg)⟩

/-- Writes outside the portfolio span leave the header record and every leg record untouched. -/
theorem pfl_read_frame {d m p : Ptr} (pf : PFrame d m p) {s s' : SvmState} {W : Ptr → Prop}
    (hW : MemStackOr s s' W) (hD : ∀ x, inSpan p PflOff.size x → ¬ W x) :
    PortfolioHeader.read s' p = PortfolioHeader.read s p ∧
      ∀ j : UInt64, j.toNat < 8 → Leg.read s' (legPtrAt p j) = Leg.read s (legPtrAt p j) := by
  have hle : PortfolioHeader.size.toNat ≤ PflOff.size.toNat := by decide
  exact ⟨PortfolioHeader.read_eq_of_memStackOr (pf.vp.mono hle) hW fun x hx =>
    hD x ⟨hx.1, Nat.lt_of_lt_of_le hx.2 (Nat.add_le_add_left hle _)⟩, fun j hj => Leg.read_eq_of_memStackOr
    (pf.leg hj).vl hW fun _ hx => hD _ (TypedTradeWire3.legPtrAt_inSpan_pfl pf hj hx)⟩

theorem gsum_frame {d m p : Ptr} (pf : PFrame d m p) {s s' : SvmState} {W : Ptr → Prop}
    (hW : MemStackOr s s' W) (hD : ∀ x, inSpan p PflOff.size x → ¬ W x) : GSum s p → GSum s' p := by
  obtain ⟨hH, hL⟩ := pfl_read_frame pf hW hD
  exact gsum_congr (hH ▸ rfl) fun j hj => hL j hj ▸ ⟨rfl, rfl⟩

/-- **Mode-0 ADL/OI block (unconditional).** `mode0Phase` (`WINDDOWN` close or active ADL, then victim
    `debitLegRaw` / `freeLegIfEmpty`) keeps the identity fields, leaves `Dex` byte-for-byte unchanged (so
    `vaultBalance` too), writes only inside `{dex, mkt, victim}` data (never any other account, in particular no SPL
    slot), uses at most `64 + 40` bytes of stack, and transports the guarded locked-MM sum of the victim. -/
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
    debitFree_id_frame_gsum pf hi rawClose curSlot (StackStep.room_after (need := 40) (k := 64) hSp st1) h
  refine ⟨(DMId.of_pflBytes pf q2).trans d2, hD2.trans (Dex.read_eq_of_memStackOr pf.vd hW1 fun x hx hF =>
      not_inSpan_of_spansDisjoint pf.dm (inFieldSpans_inSpan pf.vm (by decide) hF) hx),
    (hW1.weaken fun _ hx => Or.inr (Or.inl hx)).trans_same hW2, (st1.trans st2).mono (by omega), fun hA hg =>
      g2 (by rwa [legs_eq_of_pflBytes pf (fun x hx => q2 x (Or.inl hx)) slotIdx hi]) (gsum_frame pf hW1 ?_ hg)⟩
  exact fun x hx hF => not_inSpan_of_spansDisjoint pf.mp hx (inFieldSpans_inSpan pf.vm (by decide) hF)

/-- Frame facts about the takeover portfolio `q` (data pointer of the cursor-derived `liqPfl`), *without* the
    `PflMmExactRead` / `InactiveLegsClean` payload of `TypedLiqMode1.TakerFrame`. -/
structure TakerFrameU (d m p q mktKeyPtr : Ptr) : Prop where
  pf : PFrame d m q
  disj : spansDisjoint p PflOff.size q PflOff.size
  keyDisj : spansDisjoint mktKeyPtr 32 q PflOff.size
  keyNW : mktKeyPtr.toNat + 32 ≤ 2 ^ 64

private theorem dmid_other {d m p q : Ptr} (pf : PFrame d m p) (hpq : spansDisjoint p PflOff.size q PflOff.size)
    {s s' : SvmState} (hd : DMId s s' d m q) (hW : MemStackOr s s' (PflFoot d m q)) : DMId s s' d m p := by
  have hH := (pfl_read_frame pf hW (pflFoot_disj pf hpq)).1
  exact ⟨hd.1, hd.2.1, hd.2.2.1, hH ▸ rfl, hH ▸ rfl⟩

theorem dmid_of_reads {d m p : Ptr} {s s' : SvmState} (hD : Dex.read s' d = Dex.read s d)
    (hM : Market.read s' m = Market.read s m) (hH : PortfolioHeader.read s' p = PortfolioHeader.read s p) :
    DMId s s' d m p := ⟨by rw [hD], by rw [hM], by rw [hM], by rw [hH], by rw [hH]⟩

/-- Unconditional part of a mode-1 run: identity of `p` and `q`, `vaultBalance`, two-portfolio footprint. -/
def U2 (d m p q : Ptr) (s s' : SvmState) : Prop :=
  DMId s s' d m p ∧ DMId s s' d m q ∧ (Dex.read s' d).vaultBalance = (Dex.read s d).vaultBalance ∧
  MemStackOr s s' (fun x => PflFoot d m p x ∨ PflFoot d m q x)

/-- Conditional part: market/dex invariants and keys. -/
def K2 (d m : Ptr) (s s' : SvmState) : Prop :=
  MktGlobalInv (Market.read s m) → DexBucketsConserved (Dex.read s d) →
    MktGlobalInv (Market.read s' m) ∧ DexBucketsConserved (Dex.read s' d) ∧
    mktFrozenFields (Market.read s' m) = mktFrozenFields (Market.read s m) ∧
    (Dex.read s' d).quoteMint = (Dex.read s d).quoteMint ∧ (Dex.read s' d).vaultPda = (Dex.read s d).vaultPda

/-- Conclusion of the mode-1 arm (after the `oiSide` read), from the fee-state `sA` to `sPost`. -/
def Mode1Out (d m p q : Ptr) (slotIdx : UInt64) (sA sPost : SvmState) : Prop :=
  U2 d m p q sA sPost ∧ K2 d m sA sPost ∧ StackStep sA sPost (56 + 40 + 320 + 40) ∧
  ((Leg.read sA (legPtrAt p slotIdx)).active ≠ 0 → GSum sA p → GSum sPost p) ∧
  (MktGlobalInv (Market.read sA m) → DexBucketsConserved (Dex.read sA d) → GSum sA q → GSum sPost q)

/-- **Mode-1 taker tail of `liqTail`, unconditional on `LiqInv` / `InactiveLegsClean`.** The cursor-derived taker
    portfolio `lq` is framed by `TakerFrameU` (the caller derives it from `TakerGuards`, exactly as for
    `liq_mode1_phase_preserves`); the victim leg slot is active at entry. -/
theorem mode1_id_frame_gsum {d m p : Ptr} (pf : PFrame d m p) {slotIdx : UInt64} (hi : slotIdx.toNat < 8)
    (dex mkt pfl tokProg : AccountView) (progId : Ptr) (n shortfall : UInt64) (side : UInt8)
    (rawClose curSlot mid freshCtx : UInt64) {sFee sPost : SvmState}
    (hd : AccountView.dataPtr dex = d) (hm : AccountView.dataPtr mkt = m) (hp : AccountView.dataPtr pfl = p)
    (hSp : StackRoom sFee (56 + 40 + 320 + 40))
    (hTk : ∀ lq lo : AccountView, AccountView.nextCursor tokProg sFee = .ok lq sFee →
      AccountView.nextCursor lq sFee = .ok lo sFee → TakerGuards dex pfl lq lo progId sFee →
      TakerFrameU d m p (AccountView.dataPtr lq) (AccountView.keyPtr mkt))
    (h : liqTail dex mkt pfl tokProg progId n shortfall 1 side rawClose curSlot mid freshCtx slotIdx sFee =
      .ok () sPost) :
    ∃ lq : AccountView, AccountView.nextCursor tokProg sFee = .ok lq sFee ∧
      Mode1Out d m p (AccountView.dataPtr lq) slotIdx sFee sPost := by
  obtain ⟨-, lq, lo, hlq, hlo, hg, oi, h⟩ := liqTail_mode1_split _ _ _ _ _ _ _ _ _ _ _ _ _ h
  have tf := hTk lq lo hlq hlo hg
  refine ⟨lq, hlq, ?_⟩
  simp only [mode1Rest, hd, hm, hp] at h
  obtain ⟨slot, s4, hfind, h⟩ := (bind_ok_iff _ _ _ _ _).mp (bind_require_ok h).2
  obtain ⟨hs8, hA4, hDx, hMk, hHq, hW4, hG4⟩ := findOrAllocLegSlot_spec' tf.pf tf.keyDisj tf.keyNW sFee s4 hfind
  have hsp4 := findOrAllocLegSlot_sp _ _ _ _ _ _ hfind
  have hR4 := hSp.of_sp_eq hsp4
  obtain ⟨sh, s6, hset, h⟩ := (bind_ok_iff _ _ _ _ _).mp (bind_require_ok (bind_loadU8_ok h)).2
  obtain ⟨D6, M6, P6, a6, -, -, st6, -⟩ :=
    TypedTradeWire3.settleAndRefreshLeg_pres tf.pf hs8 curSlot hA4 (hR4.mono (by omega)) hset
  obtain ⟨hSF, hRW⟩ := TypedCommitAndSplBridge.settleAndRefreshLeg_hSF_hRW_discharge _ _ _ slot false
  obtain ⟨⟨_, _, _, _, _, _, _, _, _, c6, -⟩, -⟩ :=
    settleAndRefreshLeg_spec tf.pf hs8 curSlot false s4 s6 sh rfl rfl rfl rfl (hR4.mono (by omega)) hSF hRW hset
  have hR6 : StackRoom s6 (40 + 320 + 40) := StackStep.room_after (need := 40 + 320 + 40) (k := 56) hR4 st6
  obtain ⟨u7, s7, hcr, h⟩ := (bind_ok_iff _ _ _ _ _).mp h
  obtain ⟨D7, M7, P7, -, -, -, st7, -⟩ :=
    TypedTradeWire3.creditLegRaw_pres tf.pf hs8 side rawClose curSlot (a6 ▸ hA4) (hR6.mono (by omega)) hcr
  have hR7 : StackRoom s7 (320 + 40) := StackStep.room_after (need := 320 + 40) (k := 40) hR6 st7
  obtain ⟨u8, s8, hIm, h⟩ := (bind_ok_iff _ _ _ _ _).mp h
  obtain ⟨hm8, st8⟩ := requirePortfolioIm_stack _ _ _ (hR7.mono (by omega)) hIm
  have hD8 : Dex.read s8 d = Dex.read s7 d := Dex.read_eq_of_memStackOr pf.vd hm8 (fun _ _ h => h)
  have hM8 : Market.read s8 m = Market.read s7 m := Market.read_eq_of_memStackOr pf.vm hm8 (fun _ _ h => h)
  have hH8 := (pfl_read_frame tf.pf hm8 fun _ _ h => h).1
  have hq48 : MemStackOr sFee s8 (PflFoot d m (AccountView.dataPtr lq)) :=
    ((hW4.trans_same (c6.w.weaken fun x hx => wall_pflFoot tf.pf hs8 hx)).trans_same
      (creditLegRaw_preserves_inv tf.pf hs8 s6 s7 (hR6.mono (by omega)) hcr).2.2.2).trans_same
      (hm8.weaken fun _ hx => hx.elim)
  have hDP : TypedTradeWire3.DexPres (Dex.read sFee d) (Dex.read s8 d) := hD8 ▸ D7 ▸ hDx ▸ D6
  have hMP : TypedTradeWire3.MktPres (Market.read sFee m) (Market.read s8 m) := hM8 ▸ hMk ▸ M6.trans M7
  have dq8 : DMId sFee s8 d m (AccountView.dataPtr lq) :=
    ⟨hDP.1, hMP.1, hMP.2.1, by rw [hH8, P7.1, P6.1, hHq], by rw [hH8, P7.2.1, P6.2.1, hHq]⟩
  have hpq := pflFoot_disj pf tf.disj
  obtain ⟨d9, hD9, hW9, st9, hI9, hK9, g9⟩ :=
    debitFree_id_frame_gsum pf hi rawClose curSlot (StackStep.room_after (need := 40) (k := 320) hR7 st8) h
  refine ⟨⟨(dmid_other pf tf.disj dq8 hq48).trans d9, dq8.trans (dmid_other tf.pf (spansDisjoint_symm tf.disj) d9
      hW9), (congrArg Dex.vaultBalance hD9).trans hDP.2.2.2.1,
      (hq48.weaken fun _ hx => .inr hx).trans_same (hW9.weaken fun _ => .inl)⟩,
    fun a b => ⟨hI9 (hMP.2.2.2.2.2.2.2 a), hD9 ▸ hDP.2.2.2.2 b, hK9.trans hMP.2.2.2.2.2.2.1,
      (congrArg Dex.quoteMint hD9).trans hDP.2.1, (congrArg Dex.vaultPda hD9).trans hDP.2.2.1⟩,
    ((((StackStep.of_sp_eq 0 hsp4).trans st6).trans st7).trans st8 |>.trans st9).mono (by omega),
    fun hAv hg => g9 (by rwa [(pfl_read_frame pf hq48 hpq).2 slotIdx hi]) (gsum_frame pf hq48 hpq hg),
    fun _ _ hg => gsum_frame tf.pf hW9 (pflFoot_disj tf.pf (spansDisjoint_symm tf.disj))
      (gsum_frame tf.pf hm8 (fun _ _ h => h) (P7.2.2 (P6.2.2 (hG4 hg))))⟩

/-- **Item 6.** The mode-1 phase of `handleLiquidate` without `InactiveLegsClean` (and without the
    `PflMmExactRead` payload): under the market/dex invariants at `sFee`, `MktGlobalInv`, `DexBucketsConserved`, the
    market authority keys and the *guarded* locked-MM sums of both the victim and the taker survive, writes stay in the
    two portfolios' footprints and the stack drops by at most `56 + 40 + 320 + 40`. -/
theorem liqMode1_keeps_noClean {d m p : Ptr} (pf : PFrame d m p) {slotIdx : UInt64} (hi : slotIdx.toNat < 8)
    (dex mkt pfl tokProg : AccountView) (progId : Ptr) (n shortfall : UInt64) (side : UInt8)
    (rawClose curSlot mid freshCtx : UInt64) {sFee sPost : SvmState}
    (hd : AccountView.dataPtr dex = d) (hm : AccountView.dataPtr mkt = m) (hp : AccountView.dataPtr pfl = p)
    (hSp : StackRoom sFee (56 + 40 + 320 + 40))
    (hAv : (Leg.read sFee (legPtrAt p slotIdx)).active ≠ 0)
    (hTk : ∀ lq lo : AccountView, AccountView.nextCursor tokProg sFee = .ok lq sFee →
      AccountView.nextCursor lq sFee = .ok lo sFee → TakerGuards dex pfl lq lo progId sFee →
      TakerFrameU d m p (AccountView.dataPtr lq) (AccountView.keyPtr mkt))
    (h : liqTail dex mkt pfl tokProg progId n shortfall 1 side rawClose curSlot mid freshCtx slotIdx sFee =
      .ok () sPost) :
    ∃ lq : AccountView, AccountView.nextCursor tokProg sFee = .ok lq sFee ∧
      (MktGlobalInv (Market.read sFee m) → DexBucketsConserved (Dex.read sFee d) →
        GSum sFee p → GSum sFee (AccountView.dataPtr lq) →
        MktGlobalInv (Market.read sPost m) ∧ DexBucketsConserved (Dex.read sPost d) ∧
        mktFrozenFields (Market.read sPost m) = mktFrozenFields (Market.read sFee m) ∧
        (Dex.read sPost d).quoteMint = (Dex.read sFee d).quoteMint ∧
        (Dex.read sPost d).vaultPda = (Dex.read sFee d).vaultPda ∧
        (Dex.read sPost d).vaultBalance = (Dex.read sFee d).vaultBalance ∧
        GSum sPost p ∧ GSum sPost (AccountView.dataPtr lq)) ∧
      MemStackOr sFee sPost (fun x => PflFoot d m p x ∨ PflFoot d m (AccountView.dataPtr lq) x) ∧
      StackStep sFee sPost (56 + 40 + 320 + 40) := by
  obtain ⟨lq, hlq, hu, hk, hst, hgp, hgq⟩ := mode1_id_frame_gsum pf hi _ _ _ _ _ _ _ _ _ _ _ _ hd hm hp hSp hTk h
  exact ⟨lq, hlq, fun hI hC gp gq => have k := hk hI hC
    ⟨k.1, k.2.1, k.2.2.1, k.2.2.2.1, k.2.2.2.2, hu.2.2.1, hgp hAv gp, hgq hI hC gq⟩, hu.2.2.2, hst⟩

/-- **`liqTail` (either mode), unconditional.** `DMId` and `vaultBalance` of the victim triple are kept, the victim's
    guarded sum is transported, and: for `mode = 1` the full two-portfolio `Mode1Out` (taker `DMId`, footprint in the
    victim ∪ taker data), for `mode ≠ 1` the `Dex` record is untouched and writes stay in `{dex, mkt, victim}`. -/
theorem liqTail_id_frame_gsum {d m p : Ptr} (pf : PFrame d m p) {slotIdx : UInt64} (hi : slotIdx.toNat < 8)
    (dex mkt pfl tokProg : AccountView) (progId : Ptr) (n shortfall : UInt64) (mode side : UInt8)
    (rawClose curSlot mid freshCtx : UInt64) {sFee sPost : SvmState}
    (hd : AccountView.dataPtr dex = d) (hm : AccountView.dataPtr mkt = m) (hp : AccountView.dataPtr pfl = p)
    (hSp : StackRoom sFee (56 + 40 + 320 + 40))
    (hTk : ∀ lq lo : AccountView, AccountView.nextCursor tokProg sFee = .ok lq sFee →
      AccountView.nextCursor lq sFee = .ok lo sFee → TakerGuards dex pfl lq lo progId sFee →
      TakerFrameU d m p (AccountView.dataPtr lq) (AccountView.keyPtr mkt))
    (h : liqTail dex mkt pfl tokProg progId n shortfall mode side rawClose curSlot mid freshCtx slotIdx sFee =
      .ok () sPost) :
    DMId sFee sPost d m p ∧ (Dex.read sPost d).vaultBalance = (Dex.read sFee d).vaultBalance ∧
      ((Leg.read sFee (legPtrAt p slotIdx)).active ≠ 0 → GSum sFee p → GSum sPost p) ∧
      StackStep sFee sPost (56 + 40 + 320 + 40) ∧
      (mode = 1 → ∃ lq : AccountView, AccountView.nextCursor tokProg sFee = .ok lq sFee ∧
        Mode1Out d m p (AccountView.dataPtr lq) slotIdx sFee sPost) ∧
      (mode ≠ 1 → Dex.read sPost d = Dex.read sFee d ∧ MemStackOr sFee sPost (PflFoot d m p)) := by
  rcases Decidable.em (mode = 1) with rfl | hmode
  · obtain ⟨lq, hlq, hO⟩ := mode1_id_frame_gsum pf hi _ _ _ _ _ _ _ _ _ _ _ _ hd hm hp hSp hTk h
    exact ⟨hO.1.1, hO.1.2.2.1, hO.2.2.2.1, hO.2.2.1, fun _ => ⟨lq, hlq, hO⟩, fun hne => absurd rfl hne⟩
  rw [liqTail_mode0 _ _ _ _ _ _ _ _ _ _ _ _ _ _ hmode, hm, hp] at h
  obtain ⟨d0, hD0, hW0, st0, g0⟩ := mode0_id_frame_gsum pf hi side rawClose curSlot (hSp.mono (by omega)) h
  exact ⟨d0, by rw [hD0], g0, StackStep.mono' st0 (by omega), fun h1 => absurd h1 hmode, fun _ => ⟨hD0, hW0⟩⟩

end Percolator.Verify.TypedLiqId
