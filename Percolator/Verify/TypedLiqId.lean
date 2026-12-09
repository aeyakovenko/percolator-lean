/- Identity, memory frames, and guarded locked-margin sums for liquidation kernels. -/
import Percolator.Verify.TypedTradeWire1
import Percolator.Verify.TypedLiqPhases
import Percolator.Verify.TypedLiqMode1

namespace Percolator.Verify.TypedLiqId

open LeanSVM LeanSVM.Verify LeanSVM.Math LeanSVM.Verify.MathSpecs Percolator Percolator.Core.Kernels
open Percolator.Core.Kernels.Specs
open Percolator.Verify.TypedTradeWire1 Percolator.Verify.TypedKernelInvPfl Percolator.Verify.TypedLiqPhases
open Percolator.Verify.TypedChainComposition (MktGlobalInv mktFrozenFields DexBucketsConserved)
open Percolator.Verify.TypedLiqMode1
open Percolator.Core.Kernels.Specs.InvMkt

theorem credit_idk {d m p : Ptr} (pf : PFrame d m p) {i : UInt64} (hi : i.toNat < 8) (side : UInt8)
    (rawAdd cur : UInt64) :
    IdK (Q1 d m p (legPtrAt p i)) 40 (creditLegRaw m p i side rawAdd cur) := by
  have f := pf.leg hi
  have c := cl1 f
  apply IdK.mono
  unfold creditLegRaw
  ikunf
  repeat' first | ik1s | omega

theorem debit_idk {d m p : Ptr} (pf : PFrame d m p) {i : UInt64} (hi : i.toNat < 8)
    (rawSub cur : UInt64) :
    IdK (Q1 d m p (legPtrAt p i)) 40 (debitLegRaw m p i rawSub cur) := by
  have f := pf.leg hi
  have c := cl1 f
  apply IdK.mono
  unfold debitLegRaw
  ikunf
  repeat' first | ik1s | omega

/-! ### Guarded-sum transfer helpers -/

theorem gsum_of_ctx_same {d m p : Ptr} (pf : PFrame d m p) {i : UInt64} (hi : i.toNat < 8)
    {s s' : SvmState} {D' : Dex} {M' : Market} {H' : PortfolioHeader} {L' : Leg}
    (c : Ctx s s' d m p (legPtrAt p i) D' M' H' L')
    (hA : (Leg.read s (legPtrAt p i)).active ≠ 0)
    (hH : H'.totalLockedMm = (PortfolioHeader.read s p).totalLockedMm)
    (hA' : L'.active = (Leg.read s (legPtrAt p i)).active)
    (hL : L'.lockedMm = (Leg.read s (legPtrAt p i)).lockedMm) : GSum s p → GSum s' p :=
  gsum_of_delta pf hi c rfl rfl hA hA' (fun _ => by rw [hH, hL])

theorem addRawSync_gsum {d m p : Ptr} (pf : PFrame d m p) {slot : UInt64} (hi : slot.toNat < 8)
    (rawAdd cur : UInt64) (s s' : SvmState) (hSp : StackRoom s 40)
    (hA : (Leg.read s (legPtrAt p slot)).active ≠ 0)
    (h : (do let _ ← Leg.add_rawBasis (legPtrAt p slot) rawAdd
             syncLegMargins m p slot cur) s = .ok () s') :
    GSum s p → GSum s' p := by
  have f := pf.leg hi
  have c := Ctx.init (s := s) (d := d) (m := m) (p := p) (lp := legPtrAt p slot)
  adL Leg.read_after_add_rawBasis
  exact (syncLegMargins_gsum pf hi cur (hSp.of_sp_eq (addU64AtErr_sp hk)) (c.rl ▸ hA) h).2.1 ∘
    gsum_of_ctx_same pf hi c hA rfl rfl rfl

theorem creditLegRaw_gsum {d m p : Ptr} (pf : PFrame d m p) {slot : UInt64}
    (hi : slot.toNat < 8) {targetSide : UInt8} {rawAdd cur : UInt64} (s s' : SvmState)
    (hSp : StackRoom s 40) (hA : (Leg.read s (legPtrAt p slot)).active ≠ 0)
    (h : creditLegRaw m p slot targetSide rawAdd cur s = .ok () s') :
    GSum s p → GSum s' p :=
  (TypedTradeWire3.creditLegRaw_pres pf hi _ _ _ hA hSp h).2.2.1.2.2

theorem debitLegRaw_gsum {d m p : Ptr} (pf : PFrame d m p) {slot : UInt64}
    (hi : slot.toNat < 8) {rawSub cur : UInt64} (s s' : SvmState)
    (hSp : StackRoom s 40) (hA : (Leg.read s (legPtrAt p slot)).active ≠ 0)
    (h : debitLegRaw m p slot rawSub cur s = .ok () s') :
    GSum s p → GSum s' p :=
  (TypedTradeWire3.debitLegRaw_pres pf hi _ _ hA hSp h).2.2.1.2.2

/-! ### `findOrAllocLegSlot` -/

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

/-! ### Fee block -/

theorem liqFeeBlock_spec' {d m p : Ptr} (pf : PFrame d m p) {slotIdx : UInt64} (hi : slotIdx.toNat < 8)
    (freeCap legLock liqFee : UInt64) (t1 t2 t3 t4 t5 : Ptr) {s sF : SvmState}
    (hH : (PortfolioHeader.read s p).capital = freeCap) (hL : (Leg.read s (legPtrAt p slotIdx)).lockedMm = legLock)
    (hLe : liqFee.toNat ≤ freeCap.toNat + legLock.toNat)
    (h : liqFeeBlock d p (legPtrAt p slotIdx) freeCap legLock liqFee t1 t2 t3 t4 t5 s = .ok () sF) :
    (liqFee = 0 ∧ sF = s) ∨
    (0 < liqFee.toNat ∧ ∃ (sD : SvmState) (H' : PortfolioHeader) (L' : Leg),
      Ctx s sD d m p (legPtrAt p slotIdx) (feeDex (Dex.read s d) liqFee) (Market.read s m) H' L' ∧
      H'.magic = (PortfolioHeader.read s p).magic ∧ H'.dex = (PortfolioHeader.read s p).dex ∧
      L'.active = (Leg.read s (legPtrAt p slotIdx)).active ∧
      H'.capital.toNat + (feeFreeOf liqFee freeCap).toNat = freeCap.toNat ∧
      H'.totalLockedMm.toNat + (liqFee - feeFreeOf liqFee freeCap).toNat =
        (PortfolioHeader.read s p).totalLockedMm.toNat ∧
      L'.lockedMm.toNat + (liqFee - feeFreeOf liqFee freeCap).toNat = legLock.toNat ∧
      liqFee.toNat ≤ (Dex.read s d).totalCapital.toNat ∧ liqFee.toNat ≤ (Dex.read s d).vaultBalance.toNat ∧
      sD.stackSp = s.stackSp ∧
      LeanSVM.CPI.tokenTransferCheckedSigned t1 t2 t3 t4 t2 liqFee (Dex.read s d).decimals TAG_DEX_VAULT t5
        (Dex.read s d).vaultBump sD = .ok () sF) :=
  liqFeeBlock_readback pf hi freeCap legLock liqFee t1 t2 t3 t4 t5 hH hL hLe h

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
  rcases liqFeeBlock_spec' pf hi freeCap legLock liqFee t1 t2 t3 t4 t5 hH hL hLe h with
    h0 | ⟨hpos, sD, H', L', c, hmg, hdx, hact, hcap, htl, hlk, hC, hV, hsp, hT⟩
  · exact Or.inl h0
  have := congrArg UInt64.toNat hL
  exact Or.inr ⟨hpos, sD, ⟨c.rd ▸ rfl, c.rm ▸ rfl, c.rm ▸ rfl, c.rh ▸ hmg, c.rh ▸ hdx⟩, c.rd, c.rm, c.rl ▸ hact,
    MemStackOr.weaken (fun x hx => wall_pflFoot pf hi hx) c.w, hsp,
    c.rd ▸ UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.2 hC) ▸ Nat.sub_add_cancel hC,
    c.rd ▸ UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.2 hV) ▸ Nat.sub_add_cancel hV,
    fun hA => gsum_of_delta pf hi c rfl rfl hA hact fun _ => by omega, c.rh ▸ htl, c.rl ▸ hlk, hT⟩

/-! ### Mode 0 -/

theorem adl_idk2 {d m p : Ptr} (pf : PFrame d m p) (side : UInt8) (rawClose : UInt64) :
    IdK (Q2 d m p) 64 (adlActive m side rawClose) := by
  have c := cl2 pf
  apply IdK.mono
  unfold adlActive proportionalOiForRawU64 deriveAdlU64
  ikunf
  repeat' first | exact close_idk_long pf _ _ | exact close_idk_short pf _ _ | ik2s | omega

theorem adl_idk3 {d m p : Ptr} (pf : PFrame d m p) (side : UInt8) (rawClose : UInt64) :
    IdK (Q3 false d m) 64 (adlActive m side rawClose) := by
  have c := cl3 false d m
  apply IdK.mono
  unfold adlActive proportionalOiForRawU64 deriveAdlU64
  ikunf
  repeat' first | exact close_idk3_long pf _ _ | exact close_idk3_short pf _ _ | ik3s | omega

theorem dex_frame_mkt {d m p : Ptr} (pf : PFrame d m p) {s s' : SvmState}
    (hW : MemStackOr s s' (fun x => inFieldSpans m Market.fieldSpans x)) : Dex.read s' d = Dex.read s d :=
  Dex.read_eq_of_memStackOr pf.vd hW (fun x hx hF =>
    not_inSpan_of_spansDisjoint pf.dm (inFieldSpans_inSpan pf.vm (by decide) hF) hx)

/-- Relation of the first mode-0 stage (market size / ADL block): identity, `Dex` untouched, leg records untouched,
    market-field footprint, bounded stack. -/
def S1 (d m p : Ptr) (s s' : SvmState) : Prop :=
  DMId s s' d m p ∧ (∀ j : UInt64, j.toNat < 8 → Leg.read s' (legPtrAt p j) = Leg.read s (legPtrAt p j)) ∧
  Dex.read s' d = Dex.read s d ∧ MemStackOr s s' (fun x => inFieldSpans m Market.fieldSpans x) ∧
  StackStep s s' 64

theorem S1.of_q {d m p : Ptr} (pf : PFrame d m p) {s s' : SvmState} {k : Nat} (hk : k ≤ 64)
    (q2 : Q2 d m p s s') (q3 : Q3 false d m s s') (st : StackStep s s' k) : S1 d m p s s' := by
  have hW := q3.weaken fun _ hx => hx.elim (fun h => absurd h.1 (by decide)) id
  exact ⟨DMId.of_pflBytes pf q2, legs_eq_of_pflBytes pf fun x hx => q2 x (Or.inl hx), dex_frame_mkt pf hW, hW,
    StackStep.mono' st hk⟩

theorem stage1_close {d m p : Ptr} (pf : PFrame d m p) (long : Bool) (rawB : UInt64) {s s' : SvmState}
    (hSp : StackRoom s 64)
    (h : (if long then closeSingleLegSide m Market.oiLongOff Market.rawBasisLongOff Market.adlLongOff rawB true
          else closeSingleLegSide m Market.oiShortOff Market.rawBasisShortOff Market.adlShortOff rawB true) s
        = .ok () s') : S1 d m p s s' := by
  cases long
  · have q2 := (close_idk_short pf rawB true).run (fun _ => hSp.mono (by omega)) h
    exact S1.of_q pf (by omega) q2.2 ((close_idk3_short pf rawB true).run (fun _ => hSp.mono (by omega)) h).2 q2.1
  · have q2 := (close_idk_long pf rawB true).run (fun _ => hSp.mono (by omega)) h
    exact S1.of_q pf (by omega) q2.2 ((close_idk3_long pf rawB true).run (fun _ => hSp.mono (by omega)) h).2 q2.1

theorem stage1_adl {d m p : Ptr} (pf : PFrame d m p) (side : UInt8) (rawClose : UInt64) {s s' : SvmState}
    (hSp : StackRoom s 64) (h : adlActive m side rawClose s = .ok () s') : S1 d m p s s' := by
  have q2 := (adl_idk2 pf side rawClose).run (fun _ => hSp) h
  exact S1.of_q pf (Nat.le_refl _) q2.2 ((adl_idk3 pf side rawClose).run (fun _ => hSp) h).2 q2.1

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
  exact ⟨((debit_idk pf hi rawClose curSlot).run (fun _ => hSp) hk1).2.1.trans (freeLegIfEmpty_id pf hi h2),
    hD.trans k1.2.1, k1.2.2.2.trans_same (hW.weaken fun _ hx => .inr (.inr
      (TypedTradeWire3.legPtrAt_inSpan_pfl pf hi hx))), StackStep.of_sp (debitLegRaw_stack pf hi s s1 hSp hk1)
      (freeLegIfEmpty_sp _ _ _ _ _ h2), hM ▸ k1.mkt.1, hM ▸ k1.mkt.2,
    fun hA hg => freeLegIfEmpty_gsum pf hi h2 (debitLegRaw_gsum pf hi s s1 hSp hA hk1 hg)⟩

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

theorem mkt_fields_disj {d m p : Ptr} (pf : PFrame d m p) :
    ∀ x, inSpan p PflOff.size x → ¬ inFieldSpans m Market.fieldSpans x :=
  fun x hx hF => not_inSpan_of_spansDisjoint pf.mp hx (inFieldSpans_inSpan pf.vm (by decide) hF)

/-- Glue: a stage-1 step (`S1`) followed by the victim debit/free join point. -/
theorem mode0_glue {d m p : Ptr} (pf : PFrame d m p) {slotIdx : UInt64} (hi : slotIdx.toNat < 8)
    (rawClose curSlot : UInt64) {s s1 sP : SvmState} (hSp : StackRoom s (64 + 40))
    (h1 : S1 d m p s s1)
    (h2 : debitFreeK m p slotIdx rawClose curSlot s1 = .ok () sP) :
    DMId s sP d m p ∧ Dex.read sP d = Dex.read s d ∧ MemStackOr s sP (PflFoot d m p) ∧
      StackStep s sP (64 + 40) ∧ ((Leg.read s (legPtrAt p slotIdx)).active ≠ 0 → GSum s p → GSum sP p) := by
  obtain ⟨d1, hlegs, hD1, hW1, st1⟩ := h1
  have hR : StackRoom s1 40 := StackStep.room_after (need := 40) (k := 64) hSp st1
  obtain ⟨d2, hD2, hW2, st2, -, -, g2⟩ := debitFree_id_frame_gsum pf hi rawClose curSlot hR h2
  refine ⟨d1.trans d2, hD2.trans hD1, (hW1.weaken fun _ hx => Or.inr (Or.inl hx)).trans_same hW2,
    StackStep.mono' (st1.trans st2) (by omega), fun hA hg =>
      g2 (by rwa [hlegs slotIdx hi]) (gsum_frame pf hW1 (mkt_fields_disj pf) hg)⟩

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
  have hS64 : StackRoom s 64 := hSp.mono (by omega)
  rw [← ite_bind_solana, ← ite_bind_solana] at h
  obtain ⟨_, _, hk, h⟩ := (bind_ok_iff _ _ _ _ _).mp h
  refine mode0_glue pf hi rawClose curSlot hSp ?_ h
  split at hk <;> first | exact stage1_close pf _ rawClose hS64 hk | exact stage1_adl pf side rawClose hS64 hk

/-! ### Mode 1: stage lemmas -/

/-- Frame facts about the takeover portfolio `q` (data pointer of the cursor-derived `liqPfl`), *without* the
    `PflMmExactRead` / `InactiveLegsClean` payload of `TypedLiqMode1.TakerFrame`. -/
structure TakerFrameU (d m p q mktKeyPtr : Ptr) : Prop where
  pf : PFrame d m q
  disj : spansDisjoint p PflOff.size q PflOff.size
  keyDisj : spansDisjoint mktKeyPtr 32 q PflOff.size
  keyNW : mktKeyPtr.toNat + 32 ≤ 2 ^ 64

theorem dmid_other {d m p q : Ptr} (pf : PFrame d m p) (hpq : spansDisjoint p PflOff.size q PflOff.size)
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

theorem U2.refl (d m p q : Ptr) (s : SvmState) : U2 d m p q s s :=
  ⟨dmid_of_reads rfl rfl rfl, dmid_of_reads rfl rfl rfl, rfl, MemStackOr.refl _ _⟩

theorem U2.trans {d m p q : Ptr} {s1 s2 s3 : SvmState} (h1 : U2 d m p q s1 s2) (h2 : U2 d m p q s2 s3) :
    U2 d m p q s1 s3 :=
  ⟨h1.1.trans h2.1, h1.2.1.trans h2.2.1, h2.2.2.1.trans h1.2.2.1, MemStackOr.trans_same h1.2.2.2 h2.2.2.2⟩

/-- Conditional part: market/dex invariants and keys. -/
def K2 (d m : Ptr) (s s' : SvmState) : Prop :=
  MktGlobalInv (Market.read s m) → DexBucketsConserved (Dex.read s d) →
    MktGlobalInv (Market.read s' m) ∧ DexBucketsConserved (Dex.read s' d) ∧
    mktFrozenFields (Market.read s' m) = mktFrozenFields (Market.read s m) ∧
    (Dex.read s' d).quoteMint = (Dex.read s d).quoteMint ∧ (Dex.read s' d).vaultPda = (Dex.read s d).vaultPda

theorem K2.refl (d m : Ptr) (s : SvmState) : K2 d m s s := fun a b => ⟨a, b, rfl, rfl, rfl⟩

theorem K2.trans {d m : Ptr} {s1 s2 s3 : SvmState} (h1 : K2 d m s1 s2) (h2 : K2 d m s2 s3) : K2 d m s1 s3 :=
  fun a b => have h3 := h2 (h1 a b).1 (h1 a b).2.1
  ⟨h3.1, h3.2.1, h3.2.2.1.trans (h1 a b).2.2.1, h3.2.2.2.1.trans (h1 a b).2.2.2.1, h3.2.2.2.2.trans (h1 a b).2.2.2.2⟩

theorem K2.of_eq {d m : Ptr} {s s' : SvmState} (hD : Dex.read s' d = Dex.read s d)
    (hM : Market.read s' m = Market.read s m) : K2 d m s s' :=
  fun a b => ⟨hM ▸ a, hD ▸ b, hM ▸ rfl, hD ▸ rfl, hD ▸ rfl⟩

theorem K2.of_pfl {d m p : Ptr} {s s' : SvmState} (k : PflKernelInv d m p s s') : K2 d m s s' :=
  fun a b => ⟨k.mkt.1 a, k.2.1 ▸ b, k.mkt.2, k.2.1 ▸ rfl, k.2.1 ▸ rfl⟩

/-- **Taker settle, unconditional part.** -/
theorem settle_id_frame {d m q : Ptr} (tf : PFrame d m q) {slot : UInt64} (hi : slot.toNat < 8) (curSlot : UInt64)
    {s s' : SvmState} {sh : UInt64} (hSp : StackRoom s 56)
    (h : settleAndRefreshLeg d m q slot curSlot false s = .ok sh s') :
    DMId s s' d m q ∧ (Leg.read s' (legPtrAt q slot)).active = (Leg.read s (legPtrAt q slot)).active ∧
      (Dex.read s' d).vaultBalance = (Dex.read s d).vaultBalance ∧ MemStackOr s s' (PflFoot d m q) ∧
      StackStep s s' 56 := by
  obtain ⟨hSF, hRW⟩ := TypedCommitAndSplBridge.settleAndRefreshLeg_hSF_hRW_discharge d m q slot false
  obtain ⟨⟨D', M', H', L', _, _, _, _, _, c, -, -, hV, -⟩, -, -⟩ :=
    settleAndRefreshLeg_spec tf hi curSlot false s s' sh rfl rfl rfl rfl hSp hSF hRW h
  obtain ⟨d1, a1⟩ := settleAndRefreshLeg_id tf hi hSp h
  exact ⟨d1, a1, by rwa [c.rd], MemStackOr.weaken (fun x hx => wall_pflFoot tf hi hx) c.w,
    StackStep.mono' (settleAndRefreshLeg_stack tf hi curSlot false hSp hSF hRW h) (by omega)⟩

/-- **Taker settle, conditional part** (market / dex invariants at entry): `KeepsInv` and the guarded-sum transport
    for an active leg. -/
theorem settle_inv_gsum {d m q : Ptr} (tf : PFrame d m q) {slot : UInt64} (hi : slot.toNat < 8) (curSlot : UInt64)
    {s s' : SvmState} {sh : UInt64} (hSp : StackRoom s 56)
    (hA : (Leg.read s (legPtrAt q slot)).active ≠ 0)
    (h : settleAndRefreshLeg d m q slot curSlot false s = .ok sh s') :
    K2 d m s s' ∧ (MktGlobalInv (Market.read s m) → DexBucketsConserved (Dex.read s d) → GSum s q → GSum s' q) := by
  obtain ⟨D, M, P, -⟩ := TypedTradeWire3.settleAndRefreshLeg_pres tf hi curSlot hA hSp h
  exact ⟨fun hI hC => ⟨M.2.2.2.2.2.2.2 hI, D.2.2.2.2 hC, M.2.2.2.2.2.2.1, D.2.1, D.2.2.1⟩, fun _ _ => P.2.2⟩

local macro "peel " h:ident " with " v:ident st:ident run:ident : tactic =>
  `(tactic| obtain ⟨$v, $st, $run, $h⟩ := (bind_ok_iff _ _ _ _ _).mp $h)

local macro "passCheck " h:ident " with " hc:ident : tactic =>
  `(tactic| obtain ⟨$hc, $h⟩ := LeanSVM.Verify.bind_require_ok $h)

/-- Conclusion of the mode-1 arm (after the `oiSide` read), from the fee-state `sA` to `sPost`. -/
def Mode1Out (d m p q : Ptr) (slotIdx : UInt64) (sA sPost : SvmState) : Prop :=
  U2 d m p q sA sPost ∧ K2 d m sA sPost ∧ StackStep sA sPost (56 + 40 + 192 + 40) ∧
  ((Leg.read sA (legPtrAt p slotIdx)).active ≠ 0 → GSum sA p → GSum sPost p) ∧
  (MktGlobalInv (Market.read sA m) → DexBucketsConserved (Dex.read sA d) → GSum sA q → GSum sPost q)

theorem mode1Rest_id {d m p q : Ptr} (pf : PFrame d m p) {slotIdx : UInt64} (hi : slotIdx.toNat < 8)
    (dex mkt pfl lq : AccountView) (side : UInt8) (rawClose curSlot mid freshCtx oiSide : UInt64)
    {sA sPost : SvmState} (hd : AccountView.dataPtr dex = d) (hm : AccountView.dataPtr mkt = m)
    (hp : AccountView.dataPtr pfl = p) (hq : AccountView.dataPtr lq = q)
    (hSp : StackRoom sA (56 + 40 + 192 + 40))
    (tf : TakerFrameU d m p q (AccountView.keyPtr mkt))
    (h : mode1Rest dex mkt pfl lq side rawClose curSlot mid freshCtx slotIdx oiSide sA = .ok () sPost) :
    Mode1Out d m p q slotIdx sA sPost := by
  unfold mode1Rest at h
  simp only [hd, hm, hp, hq] at h
  passCheck h with hOi
  peel h with liqSlot s4 hfind
  obtain ⟨hs8, hAq4, hDx, hMk, hHq, hW4, hG4⟩ := findOrAllocLegSlot_spec' tf.pf tf.keyDisj tf.keyNW sA s4 hfind
  have hsp4 : s4.stackSp = sA.stackSp := findOrAllocLegSlot_sp _ _ _ _ _ _ hfind
  have hR4 := hSp.of_sp_eq hsp4
  replace h := bind_loadU8_ok h
  passCheck h with hSide
  peel h with sh s6 hset
  obtain ⟨d6, a6, v6, w6, st6⟩ := settle_id_frame tf.pf hs8 curSlot (hR4.mono (by omega)) hset
  obtain ⟨k6, g6⟩ := settle_inv_gsum tf.pf hs8 curSlot (hR4.mono (by omega)) hAq4 hset
  have hR6 : StackRoom s6 (40 + 192 + 40) := StackStep.room_after (need := 40 + 192 + 40) (k := 56) hR4 st6
  have hR6' : StackRoom s6 40 := hR6.mono (by omega)
  peel h with u7 s7 hcr
  have hc7 := creditLegRaw_preserves_inv tf.pf hs8 s6 s7 hR6' hcr
  have st7 := creditLegRaw_stack tf.pf hs8 s6 s7 hR6' hcr
  have hR7 : StackRoom s7 (192 + 40) := StackStep.room_after (need := 192 + 40) (k := 40) hR6 st7
  peel h with u8 s8 hIm
  obtain ⟨hm8, st8⟩ := requirePortfolioIm_stack _ _ _ (hR7.mono (by omega)) hIm
  have hD8 : Dex.read s8 d = Dex.read s7 d := Dex.read_eq_of_memStackOr pf.vd hm8 (fun _ _ h => h)
  have hM8 : Market.read s8 m = Market.read s7 m := Market.read_eq_of_memStackOr pf.vm hm8 (fun _ _ h => h)
  have hq48 : MemStackOr sA s8 (PflFoot d m q) :=
    ((hW4.trans_same w6).trans_same hc7.2.2.2).trans_same (hm8.weaken fun _ hx => hx.elim)
  have dq8 : DMId sA s8 d m q := (((dmid_of_reads hDx hMk hHq).trans d6).trans
    ((credit_idk tf.pf hs8 side rawClose curSlot).run (fun _ => hR6') hcr).2.1).trans
    (dmid_of_reads hD8 hM8 (pfl_read_frame tf.pf hm8 fun _ _ h => h).1)
  obtain ⟨d9, hD9, hW9, st9, hI9, hK9, g9⟩ :=
    debitFree_id_frame_gsum pf hi rawClose curSlot (StackStep.room_after (need := 40) (k := 192) hR7 st8) h
  refine ⟨U2.trans ⟨dmid_other pf tf.disj dq8 hq48, dq8, by rw [hD8, hc7.2.1, v6, hDx], hq48.weaken fun _ hx => .inr hx⟩
      ⟨d9, dmid_other tf.pf (spansDisjoint_symm tf.disj) d9 hW9, by rw [hD9], hW9.weaken fun _ hx => .inl hx⟩,
    ((((K2.of_eq hDx hMk).trans k6).trans (K2.of_pfl hc7)).trans (K2.of_eq hD8 hM8)).trans
      fun a b => ⟨hI9 a, hD9 ▸ b, hK9, hD9 ▸ rfl, hD9 ▸ rfl⟩,
    StackStep.mono' (((((StackStep.of_sp_eq 0 hsp4).trans st6).trans st7).trans st8).trans st9) (by omega),
    fun hAv hg => g9 (by rwa [(pfl_read_frame pf hq48 (pflFoot_disj pf tf.disj)).2 slotIdx hi])
      (gsum_frame pf hq48 (pflFoot_disj pf tf.disj) hg),
    fun hI hC hg => gsum_frame tf.pf hW9 (pflFoot_disj tf.pf (spansDisjoint_symm tf.disj)) (gsum_frame tf.pf hm8
      (fun _ _ h => h) (creditLegRaw_gsum tf.pf hs8 s6 s7 hR6' (a6 ▸ hAq4) hcr (g6 (hMk ▸ hI) (hDx ▸ hC) (hG4 hg))))⟩

/-- **Mode-1 taker tail of `liqTail`, unconditional on `LiqInv` / `InactiveLegsClean`.** The cursor-derived taker
    portfolio `lq` is framed by `TakerFrameU` (the caller derives it from `TakerGuards`, exactly as for
    `liq_mode1_phase_preserves`); the victim leg slot is active at entry. -/
theorem mode1_id_frame_gsum {d m p : Ptr} (pf : PFrame d m p) {slotIdx : UInt64} (hi : slotIdx.toNat < 8)
    (dex mkt pfl tokProg : AccountView) (progId : Ptr) (n shortfall : UInt64) (side : UInt8)
    (rawClose curSlot mid freshCtx : UInt64) {sFee sPost : SvmState}
    (hd : AccountView.dataPtr dex = d) (hm : AccountView.dataPtr mkt = m) (hp : AccountView.dataPtr pfl = p)
    (hSp : StackRoom sFee (56 + 40 + 192 + 40))
    (hTk : ∀ lq lo : AccountView, AccountView.nextCursor tokProg sFee = .ok lq sFee →
      AccountView.nextCursor lq sFee = .ok lo sFee → TakerGuards dex pfl lq lo progId sFee →
      TakerFrameU d m p (AccountView.dataPtr lq) (AccountView.keyPtr mkt))
    (h : liqTail dex mkt pfl tokProg progId n shortfall 1 side rawClose curSlot mid freshCtx slotIdx sFee =
      .ok () sPost) :
    ∃ lq : AccountView, AccountView.nextCursor tokProg sFee = .ok lq sFee ∧
      Mode1Out d m p (AccountView.dataPtr lq) slotIdx sFee sPost := by
  obtain ⟨-, lq, lo, hlq, hlo, hg, oi, hr⟩ := liqTail_mode1_split _ _ _ _ _ _ _ _ _ _ _ _ _ h
  exact ⟨lq, hlq, mode1Rest_id pf hi _ _ _ _ _ _ _ _ _ _ hd hm hp rfl hSp (hTk lq lo hlq hlo hg) hr⟩

/-- **Item 6.** The mode-1 phase of `handleLiquidate` without `InactiveLegsClean` (and without the
    `PflMmExactRead` payload): under the market/dex invariants at `sFee`, `MktGlobalInv`, `DexBucketsConserved`, the
    market authority keys and the *guarded* locked-MM sums of both the victim and the taker survive, writes stay in the
    two portfolios' footprints and the stack drops by at most `56 + 40 + 192 + 40`. -/
theorem liqMode1_keeps_noClean {d m p : Ptr} (pf : PFrame d m p) {slotIdx : UInt64} (hi : slotIdx.toNat < 8)
    (dex mkt pfl tokProg : AccountView) (progId : Ptr) (n shortfall : UInt64) (side : UInt8)
    (rawClose curSlot mid freshCtx : UInt64) {sFee sPost : SvmState}
    (hd : AccountView.dataPtr dex = d) (hm : AccountView.dataPtr mkt = m) (hp : AccountView.dataPtr pfl = p)
    (hSp : StackRoom sFee (56 + 40 + 192 + 40))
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
      StackStep sFee sPost (56 + 40 + 192 + 40) := by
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
    (hSp : StackRoom sFee (56 + 40 + 192 + 40))
    (hTk : ∀ lq lo : AccountView, AccountView.nextCursor tokProg sFee = .ok lq sFee →
      AccountView.nextCursor lq sFee = .ok lo sFee → TakerGuards dex pfl lq lo progId sFee →
      TakerFrameU d m p (AccountView.dataPtr lq) (AccountView.keyPtr mkt))
    (h : liqTail dex mkt pfl tokProg progId n shortfall mode side rawClose curSlot mid freshCtx slotIdx sFee =
      .ok () sPost) :
    DMId sFee sPost d m p ∧ (Dex.read sPost d).vaultBalance = (Dex.read sFee d).vaultBalance ∧
      ((Leg.read sFee (legPtrAt p slotIdx)).active ≠ 0 → GSum sFee p → GSum sPost p) ∧
      StackStep sFee sPost (56 + 40 + 192 + 40) ∧
      (mode = 1 → ∃ lq : AccountView, AccountView.nextCursor tokProg sFee = .ok lq sFee ∧
        Mode1Out d m p (AccountView.dataPtr lq) slotIdx sFee sPost) ∧
      (mode ≠ 1 → Dex.read sPost d = Dex.read sFee d ∧ MemStackOr sFee sPost (PflFoot d m p)) := by
  rcases Decidable.em (mode = 1) with rfl | hmode
  · obtain ⟨lq, hlq, hO⟩ := mode1_id_frame_gsum pf hi _ _ _ _ _ _ _ _ _ _ _ _ hd hm hp hSp hTk h
    exact ⟨hO.1.1, hO.1.2.2.1, hO.2.2.2.1, hO.2.2.1, fun _ => ⟨lq, hlq, hO⟩, fun hne => absurd rfl hne⟩
  rw [liqTail_mode0 _ _ _ _ _ _ _ _ _ _ _ _ _ _ hmode, hm, hp] at h
  obtain ⟨d0, hD0, hW0, st0, g0⟩ := mode0_id_frame_gsum pf hi side rawClose curSlot (hSp.mono (by omega)) h
  exact ⟨d0, by rw [hD0], g0, StackStep.mono' st0 (by omega), fun h1 => absurd h1 hmode, fun _ => ⟨hD0, hW0⟩⟩

/-! ### Named `_id` / `_frame` / `_gsum` projections -/

theorem creditLegRaw_id {d m p : Ptr} (pf : PFrame d m p) {slot : UInt64} (hi : slot.toNat < 8) {side : UInt8}
    {rawAdd cur : UInt64} {s s' : SvmState} (hSp : StackRoom s 40)
    (h : creditLegRaw m p slot side rawAdd cur s = .ok () s') :
    DMId s s' d m p ∧ (Leg.read s' (legPtrAt p slot)).active = (Leg.read s (legPtrAt p slot)).active ∧
      StackStep s s' 40 :=
  let r := (credit_idk pf hi side rawAdd cur).run (fun _ => hSp) h
  ⟨r.2.1, r.2.2, r.1⟩

theorem creditLegRaw_frame {d m p : Ptr} (pf : PFrame d m p) {slot : UInt64} (hi : slot.toNat < 8) {side : UInt8}
    {rawAdd cur : UInt64} {s s' : SvmState} (hSp : StackRoom s 40)
    (h : creditLegRaw m p slot side rawAdd cur s = .ok () s') :
    Dex.read s' d = Dex.read s d ∧ K2 d m s s' ∧ MemStackOr s s' (PflFoot d m p) ∧ StackStep s s' 40 := by
  have k := creditLegRaw_preserves_inv pf hi s s' hSp h
  exact ⟨k.2.1, K2.of_pfl k, k.2.2.2, creditLegRaw_stack pf hi s s' hSp h⟩

theorem debitLegRaw_id {d m p : Ptr} (pf : PFrame d m p) {slot : UInt64} (hi : slot.toNat < 8)
    {rawSub cur : UInt64} {s s' : SvmState} (hSp : StackRoom s 40)
    (h : debitLegRaw m p slot rawSub cur s = .ok () s') :
    DMId s s' d m p ∧ (Leg.read s' (legPtrAt p slot)).active = (Leg.read s (legPtrAt p slot)).active ∧
      StackStep s s' 40 :=
  let r := (debit_idk pf hi rawSub cur).run (fun _ => hSp) h
  ⟨r.2.1, r.2.2, r.1⟩

theorem debitLegRaw_frame {d m p : Ptr} (pf : PFrame d m p) {slot : UInt64} (hi : slot.toNat < 8)
    {rawSub cur : UInt64} {s s' : SvmState} (hSp : StackRoom s 40)
    (h : debitLegRaw m p slot rawSub cur s = .ok () s') :
    Dex.read s' d = Dex.read s d ∧ K2 d m s s' ∧ MemStackOr s s' (PflFoot d m p) ∧ StackStep s s' 40 := by
  have k := debitLegRaw_preserves_inv pf hi s s' hSp h
  exact ⟨k.2.1, K2.of_pfl k, k.2.2.2, debitLegRaw_stack pf hi s s' hSp h⟩

theorem findOrAllocLegSlot_id {d m p : Ptr} (pf : PFrame d m p) {mktKey : Ptr}
    (hK : spansDisjoint mktKey 32 p PflOff.size) (hKnw : mktKey.toNat + 32 ≤ 2 ^ 64)
    {mid slot : UInt64} {s s' : SvmState} (h : findOrAllocLegSlot p mktKey mid s = .ok slot s') :
    slot.toNat < 8 ∧ DMId s s' d m p ∧ (Leg.read s' (legPtrAt p slot)).active ≠ 0 := by
  obtain ⟨h8, hA, hD, hM, hH, -⟩ := findOrAllocLegSlot_spec' pf hK hKnw s s' h
  exact ⟨h8, dmid_of_reads hD hM hH, hA⟩

theorem findOrAllocLegSlot_frame {d m p : Ptr} (pf : PFrame d m p) {mktKey : Ptr}
    (hK : spansDisjoint mktKey 32 p PflOff.size) (hKnw : mktKey.toNat + 32 ≤ 2 ^ 64)
    {mid slot : UInt64} {s s' : SvmState} (h : findOrAllocLegSlot p mktKey mid s = .ok slot s') :
    Dex.read s' d = Dex.read s d ∧ Market.read s' m = Market.read s m ∧ MemStackOr s s' (PflFoot d m p) ∧
      s'.stackSp = s.stackSp := by
  obtain ⟨-, -, hD, hM, -, hW, -⟩ := findOrAllocLegSlot_spec' pf hK hKnw s s' h
  exact ⟨hD, hM, hW, findOrAllocLegSlot_sp _ _ _ _ _ _ h⟩

theorem findOrAllocLegSlot_gsum {d m p : Ptr} (pf : PFrame d m p) {mktKey : Ptr}
    (hK : spansDisjoint mktKey 32 p PflOff.size) (hKnw : mktKey.toNat + 32 ≤ 2 ^ 64)
    {mid slot : UInt64} {s s' : SvmState} (h : findOrAllocLegSlot p mktKey mid s = .ok slot s') :
    GSum s p → GSum s' p :=
  (findOrAllocLegSlot_spec' pf hK hKnw s s' h).2.2.2.2.2.2

/-- Shape of the fee block: either `liqFee = 0` and nothing happens, or the pre-CPI stores reach some `sD` with the
    property `Q sD`, and the remaining action is exactly the vault-signed SPL transfer. -/
def FeeStep (liqFee : UInt64) (t1 t2 t3 t4 t5 : Ptr) (d : Ptr) (s sF : SvmState) (Q : SvmState → Prop) : Prop :=
  (liqFee = 0 ∧ sF = s) ∨
  (0 < liqFee.toNat ∧ ∃ sD : SvmState, Q sD ∧
    LeanSVM.CPI.tokenTransferCheckedSigned t1 t2 t3 t4 t2 liqFee (Dex.read s d).decimals TAG_DEX_VAULT t5
      (Dex.read s d).vaultBump sD = .ok () sF)

theorem FeeStep.map {liqFee : UInt64} {t1 t2 t3 t4 t5 d : Ptr} {s sF : SvmState} {Q R : SvmState → Prop}
    (h : FeeStep liqFee t1 t2 t3 t4 t5 d s sF Q) (hQR : ∀ x, Q x → R x) :
    FeeStep liqFee t1 t2 t3 t4 t5 d s sF R :=
  h.imp id fun h => ⟨h.1, h.2.imp fun x hx => ⟨hQR x hx.1, hx.2⟩⟩

theorem liqFeeBlock_feeStep {d m p : Ptr} (pf : PFrame d m p) {slotIdx : UInt64} (hi : slotIdx.toNat < 8)
    (freeCap legLock liqFee : UInt64) (t1 t2 t3 t4 t5 : Ptr) {s sF : SvmState}
    (hH : (PortfolioHeader.read s p).capital = freeCap) (hL : (Leg.read s (legPtrAt p slotIdx)).lockedMm = legLock)
    (hLe : liqFee.toNat ≤ freeCap.toNat + legLock.toNat)
    (h : liqFeeBlock d p (legPtrAt p slotIdx) freeCap legLock liqFee t1 t2 t3 t4 t5 s = .ok () sF) :
    FeeStep liqFee t1 t2 t3 t4 t5 d s sF (fun sD =>
      DMId s sD d m p ∧ Dex.read sD d = feeDex (Dex.read s d) liqFee ∧ Market.read sD m = Market.read s m ∧
      (Leg.read sD (legPtrAt p slotIdx)).active = (Leg.read s (legPtrAt p slotIdx)).active ∧
      MemStackOr s sD (PflFoot d m p) ∧ sD.stackSp = s.stackSp ∧
      (Dex.read sD d).totalCapital.toNat + liqFee.toNat = (Dex.read s d).totalCapital.toNat ∧
      (Dex.read sD d).vaultBalance.toNat + liqFee.toNat = (Dex.read s d).vaultBalance.toNat ∧
      ((Leg.read s (legPtrAt p slotIdx)).active ≠ 0 → GSum s p → GSum sD p) ∧
      (PortfolioHeader.read sD p).totalLockedMm.toNat + (liqFee - feeFreeOf liqFee freeCap).toNat =
        (PortfolioHeader.read s p).totalLockedMm.toNat ∧
      (Leg.read sD (legPtrAt p slotIdx)).lockedMm.toNat + (liqFee - feeFreeOf liqFee freeCap).toNat =
        legLock.toNat) := by
  refine (liqFeeBlock_id_frame_gsum pf hi freeCap legLock liqFee t1 t2 t3 t4 t5 hH hL hLe h).imp id ?_
  rintro ⟨hp, sD, a, b, c, e, f, g, i, j, k, l, n, hc⟩
  exact ⟨hp, sD, ⟨a, b, c, e, f, g, i, j, k, l, n⟩, hc⟩

/-- `liqFeeBlock_id`: market / victim `magic` and `dex` kept, `quoteMint` / `vaultPda` kept, the victim leg's
    `active` flag kept. -/
theorem liqFeeBlock_id {d m p : Ptr} (pf : PFrame d m p) {slotIdx : UInt64} (hi : slotIdx.toNat < 8)
    (freeCap legLock liqFee : UInt64) (t1 t2 t3 t4 t5 : Ptr) {s sF : SvmState}
    (hH : (PortfolioHeader.read s p).capital = freeCap) (hL : (Leg.read s (legPtrAt p slotIdx)).lockedMm = legLock)
    (hLe : liqFee.toNat ≤ freeCap.toNat + legLock.toNat)
    (h : liqFeeBlock d p (legPtrAt p slotIdx) freeCap legLock liqFee t1 t2 t3 t4 t5 s = .ok () sF) :
    FeeStep liqFee t1 t2 t3 t4 t5 d s sF (fun sD =>
      DMId s sD d m p ∧ (Dex.read sD d).quoteMint = (Dex.read s d).quoteMint ∧
      (Dex.read sD d).vaultPda = (Dex.read s d).vaultPda ∧
      (Leg.read sD (legPtrAt p slotIdx)).active = (Leg.read s (legPtrAt p slotIdx)).active) :=
  (liqFeeBlock_feeStep pf hi _ _ _ _ _ _ _ _ hH hL hLe h).map fun _ hq => ⟨hq.1, hq.2.1 ▸ rfl, hq.2.1 ▸ rfl, hq.2.2.2.1⟩

/-- `liqFeeBlock_frame`: only `{dex, mkt, victim}` data changes, `vaultBalance` and `totalCapital` both drop by
    `liqFee`, the market record is unchanged, the stack pointer is unchanged. -/
theorem liqFeeBlock_frame {d m p : Ptr} (pf : PFrame d m p) {slotIdx : UInt64} (hi : slotIdx.toNat < 8)
    (freeCap legLock liqFee : UInt64) (t1 t2 t3 t4 t5 : Ptr) {s sF : SvmState}
    (hH : (PortfolioHeader.read s p).capital = freeCap) (hL : (Leg.read s (legPtrAt p slotIdx)).lockedMm = legLock)
    (hLe : liqFee.toNat ≤ freeCap.toNat + legLock.toNat)
    (h : liqFeeBlock d p (legPtrAt p slotIdx) freeCap legLock liqFee t1 t2 t3 t4 t5 s = .ok () sF) :
    FeeStep liqFee t1 t2 t3 t4 t5 d s sF (fun sD =>
      MemStackOr s sD (PflFoot d m p) ∧ sD.stackSp = s.stackSp ∧ Market.read sD m = Market.read s m ∧
      (Dex.read sD d).totalCapital.toNat + liqFee.toNat = (Dex.read s d).totalCapital.toNat ∧
      (Dex.read sD d).vaultBalance.toNat + liqFee.toNat = (Dex.read s d).vaultBalance.toNat) :=
  (liqFeeBlock_feeStep pf hi freeCap legLock liqFee t1 t2 t3 t4 t5 hH hL hLe h).map fun _ hq =>
    ⟨hq.2.2.2.2.1, hq.2.2.2.2.2.1, hq.2.2.1, hq.2.2.2.2.2.2.1, hq.2.2.2.2.2.2.2.1⟩

/-- `liqFeeBlock_gsum`: the guarded locked-MM sum is kept (`totalLockedMm` and the leg's `lockedMm` both drop by
    `feeLock`). -/
theorem liqFeeBlock_gsum {d m p : Ptr} (pf : PFrame d m p) {slotIdx : UInt64} (hi : slotIdx.toNat < 8)
    (freeCap legLock liqFee : UInt64) (t1 t2 t3 t4 t5 : Ptr) {s sF : SvmState}
    (hH : (PortfolioHeader.read s p).capital = freeCap) (hL : (Leg.read s (legPtrAt p slotIdx)).lockedMm = legLock)
    (hLe : liqFee.toNat ≤ freeCap.toNat + legLock.toNat)
    (h : liqFeeBlock d p (legPtrAt p slotIdx) freeCap legLock liqFee t1 t2 t3 t4 t5 s = .ok () sF) :
    FeeStep liqFee t1 t2 t3 t4 t5 d s sF (fun sD =>
      ((Leg.read s (legPtrAt p slotIdx)).active ≠ 0 → GSum s p → GSum sD p) ∧
      (PortfolioHeader.read sD p).totalLockedMm.toNat + (liqFee - feeFreeOf liqFee freeCap).toNat =
        (PortfolioHeader.read s p).totalLockedMm.toNat ∧
      (Leg.read sD (legPtrAt p slotIdx)).lockedMm.toNat + (liqFee - feeFreeOf liqFee freeCap).toNat =
        legLock.toNat) :=
  (liqFeeBlock_feeStep pf hi freeCap legLock liqFee t1 t2 t3 t4 t5 hH hL hLe h).map fun _ hq =>
    ⟨hq.2.2.2.2.2.2.2.2.1, hq.2.2.2.2.2.2.2.2.2.1, hq.2.2.2.2.2.2.2.2.2.2⟩

end Percolator.Verify.TypedLiqId
