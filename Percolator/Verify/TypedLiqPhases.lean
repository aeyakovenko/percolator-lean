/- Liquidation phase boundaries, stack budgets, and state invariants. -/
import Percolator.Verify.TypedLiqMeta
import LeanSVM.Verify.SymExec

namespace Percolator.Verify.TypedLiqPhases

open LeanSVM LeanSVM.Verify LeanSVM.Math LeanSVM.Verify.MathSpecs Percolator Percolator.Core.Kernels
open Percolator.Core.Kernels.Specs Percolator.Core.Kernels.Specs.InvMkt
open Percolator.Verify.TypedKernelInvPfl
open LeanSVM.Verify.MathAuto (toNat_sub_eq)
open Percolator.Verify.TypedChainComposition (MktGlobalInv DexBucketsConserved mktFrozenFields)

local macro "adlBody " m:term:max side:term:max rawClose:term:max k:(term:max)? : term => do
  let tail ← k.toArray.mapM fun k => `(Lean.Parser.Term.doSeqItem| $k:term)
  `(do
    let oiL ← Market.get_oiLong $m
    let oiS ← Market.get_oiShort $m
    let rL  ← Market.get_rawBasisLong $m
    let rS  ← Market.get_rawBasisShort $m
    let minOi := if oiL < oiS then oiL else oiS
    let oiSide  := if $side == SIDE_LONG then oiL else oiS
    let rawSide := if $side == SIDE_LONG then rL  else rS
    let effProp ← proportionalOiForRawU64 $rawClose oiSide rawSide
    let eff := if effProp < minOi then effProp else minOi
    let rL' ← checkedSub64 rL (if $side == SIDE_LONG  then $rawClose else 0)
    let rS' ← checkedSub64 rS (if $side == SIDE_SHORT then $rawClose else 0)
    let remOi := minOi - eff
    let sameSideRem := if $side == SIDE_LONG then rL' else rS'
    let belowFloor :=
      (eff == minOi && sameSideRem > 0) ||
      (eff < minOi &&
       ((rL' > 0 && (← deriveAdlU64 remOi rL') < ADL_MIN) ||
        (rS' > 0 && (← deriveAdlU64 remOi rS') < ADL_MIN)))
    if belowFloor then
      Market.set_status $m STATUS_WINDDOWN
      if $side == SIDE_LONG then
        closeSingleLegSide $m Market.oiLongOff Market.rawBasisLongOff Market.adlLongOff $rawClose true
      else
        closeSingleLegSide $m Market.oiShortOff Market.rawBasisShortOff Market.adlShortOff $rawClose true
    else
      let oiL' := oiL - eff
      let oiS' := oiS - eff
      SolanaM.require (oiL' <= rL' && oiS' <= rS') PErr.invalidParams
      Market.set_oiLong $m oiL'
      Market.set_oiShort $m oiS'
      Market.set_rawBasisLong $m rL'
      Market.set_rawBasisShort $m rS'
      Market.set_adlLong $m (← deriveAdlU64 oiL' rL')
      Market.set_adlShort $m (← deriveAdlU64 oiS' rS')
    $tail:doSeqItem*)

/-- Mode-0 proportional-OI and ADL updates on an active market. -/
def adlActive (mData : Ptr) (side : UInt8) (rawClose : UInt64) : SolanaM Unit :=
  adlBody mData side rawClose

/-- Active-market ADL with the handler's debit and free continuation. -/
def adlActiveK (mData : Ptr) (side : UInt8) (rawClose : UInt64) (k : SolanaM Unit) : SolanaM Unit :=
  adlBody mData side rawClose k

theorem ite_bind_solana {α β : Type} (c : Prop) [Decidable c] (a b : SolanaM α) (f : α → SolanaM β) :
    ((if c then a else b) >>= f) = if c then a >>= f else b >>= f := by
  by_cases hc : c <;> simp only [hc, ↓reduceIte]

/-- Tail of `adlActive`: guard + six stores (parameterised by the joined values). -/
def adlTail (mData : Ptr) (oiL' oiS' rL' rS' : UInt64) : SolanaM Unit := do
  SolanaM.require (decide (oiL' ≤ rL') && decide (oiS' ≤ rS')) PErr.invalidParams
  Market.set_oiLong mData oiL'
  Market.set_oiShort mData oiS'
  Market.set_rawBasisLong mData rL'
  Market.set_rawBasisShort mData rS'
  let a ← deriveAdlU64 oiL' rL'
  Market.set_adlLong mData a
  let b ← deriveAdlU64 oiS' rS'
  Market.set_adlShort mData b

private theorem adl_rule {oi raw r : UInt64} {s s' : SvmState} (hSp : StackRoom s 8)
    (h : deriveAdlU64 oi raw s = .ok r s') : StackStep s s' 8 ∧ MemStackOr s s' (fun _ => False) :=
  ⟨(deriveAdlU64_spec hSp h).2.2.1, (deriveAdlU64_spec hSp h).2.2.2.1⟩

private theorem poi_rule {a b c r : UInt64} {s s' : SvmState} (hSp : StackRoom s 8)
    (h : proportionalOiForRawU64 a b c s = .ok r s') : StackStep s s' 8 ∧ MemStackOr s s' (fun _ => False) :=
  ⟨(proportionalOiForRawU64_spec hSp h).2.1, (proportionalOiForRawU64_spec hSp h).2.2.1⟩

/-- `adlTail` lowers the stack pointer by at most `16` bytes. -/
theorem adlTail_stack (m : Ptr) (oiL' oiS' rL' rS' : UInt64) {s s' : SvmState} (hSp : StackRoom s 16)
    (h : adlTail m oiL' oiS' rL' rS' s = .ok () s') : StackStep s s' 16 := by
  svm_symexec h using [adlTail, adl_rule]
  exact hstack

/-- `closeSingleLegSide` lowers the stack pointer by at most `16` bytes. -/
theorem closeSingleLegSide_stack (m oiOff rawOff adlOff rawB : UInt64) (w : Bool) {s s' : SvmState}
    (hSp : StackRoom s 16) (h : closeSingleLegSide m oiOff rawOff adlOff rawB w s = .ok () s') :
    StackStep s s' 16 := by
  svm_symexec +split h using [closeSingleLegSide, adl_rule]
  all_goals exact hstack.mono (by omega)

theorem stackLe {s1 s2 s3 s4 : SvmState} (h1 : StackStep s1 s2 8) (h2 : StackStep s2 s3 8)
    (h3 : StackStep s3 s4 8) : StackStep s1 s4 24 := (h1.trans h2).trans h3

theorem adlActive_inv {d m p : Ptr} (pf : PFrame d m p) {slotIdx : UInt64} (hi : slotIdx.toNat < 8)
    {s0 s1 s' : SvmState} {D : Dex} {M : Market} {H : PortfolioHeader} {L : Leg}
    (c : Ctx s0 s1 d m p (legPtrAt p slotIdx) D M H L) (hSp : StackRoom s1 48)
    (hI : MktGlobalInv M) (hC : DexBucketsConserved D) (side : UInt8) (rawClose : UInt64)
    (h : adlActive m side rawClose s1 = .ok () s') :
    ∃ M', Ctx s0 s' d m p (legPtrAt p slotIdx) D M' H L ∧ MktGlobalInv M' ∧ mktFrozenFields M' = mktFrozenFields M ∧
      StackStep s1 s' 40 := by
  have f := pf.leg hi
  unfold adlActive at h
  svm_symexec h using [poi_rule, adl_rule]
  have c := ((c.stackOnly f hproportionalOiForRawU64_1).stackOnly f hderiveAdlU64_1).stackOnly f hderiveAdlU64_1_1
  have hSp : StackRoom _ 16 := hstack.room_after (hSp.mono (by omega))
  rcases TypedTradeAndLiqSpecs.ifRun h with ⟨-, h⟩ | ⟨-, h⟩
  · setM Market.read_after_set_status
    have hsp := storeU8_sp hk
    have hSp := hSp.of_sp_eq hsp
    obtain ⟨M', cClose, hK, -⟩ := closeSingleLegSide_preserves_inv pf hi (side == SIDE_LONG) rawClose true _ s'
      c.rd c.rm c.rh c.rl hSp ⟨hI.1, hI.2.1, hI.2.2.1, hI.2.2.2.1, hI.2.2.2.2.1, nofun⟩ hC h
    exact ⟨M', c.trans cClose, hK.1, hK.2.1, (StackStep.of_sp hstack hsp).trans (k2 := 16)
      (by split at h <;> exact closeSingleLegSide_stack _ _ _ _ _ _ hSp h)⟩
  have hst := hstack.trans (adlTail_stack _ _ _ _ _ hSp h)
  obtain ⟨-, h⟩ := LeanSVM.Verify.bind_require_ok h
  setM Market.read_after_set_oiLong
  have hSp := hSp.of_sp_eq (storeU64_sp hk)
  setM Market.read_after_set_oiShort
  have hSp := hSp.of_sp_eq (storeU64_sp hk)
  setM Market.read_after_set_rawBasisLong
  have hSp := hSp.of_sp_eq (storeU64_sp hk)
  setM Market.read_after_set_rawBasisShort
  have hSp := hSp.of_sp_eq (storeU64_sp hk)
  bd
  obtain ⟨-, hA, hst1⟩ := deriveAdlU64_spec (hSp.mono (by omega)) hk
  have c := c.stackOnly f hst1.2.1
  have hSp := StackStep.room_after (need := 8) (k := 8) (hSp.mono (by omega)) hst1.1
  setM Market.read_after_set_adlLong
  have hSp := hSp.of_sp_eq (storeU64_sp hk)
  bd
  obtain ⟨-, hB, hst2⟩ := deriveAdlU64_spec hSp hk
  obtain ⟨r, w⟩ := Market.read_after_set_adlShort _ _ _ _ f.vm h
  rw [(c.stackOnly f hst2.2.1).rm] at r
  exact ⟨_, (c.stackOnly f hst2.2.1).wM f (by decide) (by decide) r w, ⟨UInt64.le_iff_toNat_le.mpr
    (by rwa [c_adl_one]), UInt64.le_iff_toNat_le.mpr (by rwa [c_adl_one]), hI.2.2⟩, rfl, hst⟩

/-- The three state predicates carried by every liquidation phase. -/
def LiqInv (d m p : Ptr) (s : SvmState) : Prop :=
  MktGlobalInv (Market.read s m) ∧ DexBucketsConserved (Dex.read s d) ∧ PflMmExactRead s p

/-- What every liquidation phase guarantees: under `LiqInv` the post-state satisfies `LiqInv` with unchanged
    market authority keys, and memory changed only inside the `Dex`/`Market`/portfolio footprint (plus the stack). -/
def LiqKeeps (d m p : Ptr) (s s' : SvmState) : Prop :=
  LiqInv d m p s → LiqInv d m p s' ∧ mktFrozenFields (Market.read s' m) = mktFrozenFields (Market.read s m) ∧
    MemStackOr s s' (PflFoot d m p)

theorem LiqKeeps.trans {d m p : Ptr} {s1 s2 s3 : SvmState} (h1 : LiqKeeps d m p s1 s2)
    (h2 : LiqKeeps d m p s2 s3) : LiqKeeps d m p s1 s3 := fun h =>
  ⟨(h2 (h1 h).1).1, (h2 (h1 h).1).2.1.trans (h1 h).2.1, (h1 h).2.2.trans_same (h2 (h1 h).1).2.2⟩

/-! ### Phase 3: mode-0 branch -/

/-- The mode-0 branch of `handleLiquidate` (market-status dispatch) followed by the victim-leg debit / free. -/
def mode0Phase (mData fData : Ptr) (slotIdx : UInt64) (side : UInt8) (rawClose curSlot : UInt64) :
    SolanaM Unit := do
  if (← Market.get_status mData) == STATUS_WINDDOWN then
    if side == SIDE_LONG then
      closeSingleLegSide mData Market.oiLongOff Market.rawBasisLongOff Market.adlLongOff rawClose true
    else
      closeSingleLegSide mData Market.oiShortOff Market.rawBasisShortOff Market.adlShortOff rawClose true
  else
    adlActive mData side rawClose
  debitLegRaw mData fData slotIdx rawClose curSlot
  freeLegIfEmpty fData slotIdx

/-- Portfolio exactness is needed only to establish portfolio exactness in the post-state. -/
theorem mode0_conditional {d m p : Ptr} (pf : PFrame d m p) {slotIdx : UInt64} (hi : slotIdx.toNat < 8)
    (side : UInt8) (rawClose curSlot : UInt64) {s t : SvmState} (room : StackRoom s 128)
    (run : mode0Phase m p slotIdx side rawClose curSlot s = .ok () t)
    (market : MktGlobalInv (Market.read s m)) (dex : DexBucketsConserved (Dex.read s d)) :
    MktGlobalInv (Market.read t m) ∧ mktFrozenFields (Market.read t m) = mktFrozenFields (Market.read s m) ∧
    DexBucketsConserved (Dex.read t d) ∧ (PflMmExactRead s p → PflMmExactRead t p) ∧
    MemStackOr s t (PflFoot d m p) := by
  unfold mode0Phase at run
  replace run := bind_loadU8_ok run
  rw [← ite_bind_solana, ← ite_bind_solana] at run
  obtain ⟨_, mid, close, tail⟩ := (bind_ok_iff ..).mp run
  obtain ⟨_, stop, debit, free⟩ := (bind_ok_iff ..).mp tail
  split at close
  all_goals first
    | obtain ⟨_, ctx, ⟨mkt, frozen, -⟩, -⟩ := closeSingleLegSide_preserves_inv pf hi (side == SIDE_LONG)
        rawClose true s mid rfl rfl rfl rfl (room.mono (by omega)) market dex close
      have step := (TypedTradeWire1.closeSingleLegSide_frame pf (side == SIDE_LONG) rawClose true
        (room.mono (by omega)) close).2
    | obtain ⟨_, ctx, mkt, frozen, step⟩ :=
        adlActive_inv pf hi Ctx.init (room.mono (by omega)) market dex side rawClose close
  all_goals
    obtain ⟨fp, -, fd, fm, -, -, fw⟩ := freeLegIfEmpty_preserves_lockedMm pf hi stop t free
    have db := debitLegRaw_preserves_inv pf hi mid stop
      (step.room_after (need := 40) (room.mono (by omega))) debit
    exact ⟨fm ▸ db.mkt.1 (ctx.rm ▸ mkt), (congrArg mktFrozenFields fm).trans (db.mkt.2.trans (ctx.rm ▸ frozen)),
      fd ▸ db.dex (ctx.rd ▸ dex), fp ∘ db.1 ∘ pflMm_of_ctx pf hi ctx rfl rfl,
      ((ctx.w.weaken fun _ hx => wall_pflFoot pf hi hx).trans_same db.2.2.2).trans_same
        (fw.weaken fun _ h => .inr (.inr (TypedTradeWire3.legPtrAt_inSpan_pfl pf hi h)))⟩

theorem liq_mode0_phase_preserves {d m p : Ptr} (pf : PFrame d m p) {slotIdx : UInt64}
    (hi : slotIdx.toNat < 8) (side : UInt8) (rawClose curSlot : UInt64) {s s' : SvmState}
    (hSp : StackRoom s 128)
    (h : mode0Phase m p slotIdx side rawClose curSlot s = .ok () s') :
    LiqKeeps d m p s s' := by
  rintro ⟨market, dex, sum⟩
  obtain ⟨m, frozen, d, post, frame⟩ := mode0_conditional pf hi side rawClose curSlot hSp h market dex
  exact ⟨⟨m, d, post sum⟩, frozen, frame⟩

/-! ### Phase 2: fee / CPI block -/

local macro "feeBody " dData:term:max fData:term:max lp:term:max freeCap:term:max legLock:term:max
    liqFee:term:max tokProg:term:max vaultPda:term:max mint:term:max liqTok:term:max dexKeyPtr:term:max
    k:(term:max)? : term => do
  let tail ← k.toArray.mapM fun k => `(Lean.Parser.Term.doSeqItem| $k:term)
  `(do
    if $liqFee > 0 then
      let feeFree := if $liqFee < $freeCap then $liqFee else $freeCap
      let feeLock := $liqFee - feeFree
      if feeFree > 0 then
        PortfolioHeader.set_capital $fData ($freeCap - feeFree)
      if feeLock > 0 then
        Leg.set_lockedMm $lp ($legLock - feeLock)
        let _ ← PortfolioHeader.sub_totalLockedMm $fData feeLock
      let _ ← Dex.sub_totalCapital $dData $liqFee
      let _ ← Dex.sub_vaultBalance $dData $liqFee
      let dec  ← Dex.get_decimals $dData
      let bump ← Dex.get_vaultBump $dData
      LeanSVM.CPI.tokenTransferCheckedSigned $tokProg $vaultPda $mint $liqTok $vaultPda $liqFee dec
        TAG_DEX_VAULT $dexKeyPtr bump
    $tail:doSeqItem*)

/-- Debit free capital, locked margin and dex buckets before the signed fee transfer. -/
def liqFeeBlock (dData fData lp : Ptr) (freeCap legLock liqFee : UInt64)
    (tokProg vaultPda mint liqTok dexKeyPtr : Ptr) : SolanaM Unit :=
  feeBody dData fData lp freeCap legLock liqFee tokProg vaultPda mint liqTok dexKeyPtr

/-- The fee amount charged against free capital (the rest comes out of the victim leg's lock). -/
def feeFreeOf (liqFee freeCap : UInt64) : UInt64 := if liqFee < freeCap then liqFee else freeCap

/-- Dex record after the fee: `C` and `V` both drop by the fee. -/
def feeDex (D : Dex) (fee : UInt64) : Dex :=
  { D with totalCapital := D.totalCapital - fee, vaultBalance := D.vaultBalance - fee }

theorem liqFeeBlock_readback {d m p : Ptr} (pf : PFrame d m p) {slotIdx : UInt64} (hi : slotIdx.toNat < 8)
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
      TypedLiqMeta.MPq s sD ∧ sD.stackSp = s.stackSp ∧
      LeanSVM.CPI.tokenTransferCheckedSigned t1 t2 t3 t4 t2 liqFee (Dex.read s d).decimals TAG_DEX_VAULT t5
        (Dex.read s d).vaultBump sD = .ok () sF) := by
  have f := pf.leg hi
  have c := @Ctx.init s d m p (legPtrAt p slotIdx)
  unfold liqFeeBlock at h
  refine if hp : liqFee > 0 then Or.inr ⟨UInt64.lt_iff_toNat_lt.mp hp, ?_⟩ else
    Or.inl ⟨u64_eq_zero_of_not_pos hp, ((pure_ok_iff ..).mp (by simpa only [hp, ↓reduceIte] using h)).2⟩
  unfold feeFreeOf
  have hff : (if liqFee < freeCap then liqFee else freeCap).toNat = min liqFee.toNat freeCap.toNat := by
    split <;> u64_arith
  have md : TypedLiqMeta.MPq s s := ⟨rfl, rfl⟩
  by_cases hf : (if liqFee < freeCap then liqFee else freeCap) > 0 <;>
    by_cases hl : liqFee - (if liqFee < freeCap then liqFee else freeCap) > 0 <;>
    simp only [hp, hf, hl, ↓reduceIte] at h
  iterate 2
    setH PortfolioHeader.read_after_set_capital
    have md := md.trans (TypedLiqMeta.MPq.of_pres (SvmMetaPres.st64 _ _ _) hk)
    have := storeU64_sp hk
    rotate_left
  iterate 2
    setL Leg.read_after_set_lockedMm
    have md := md.trans (TypedLiqMeta.MPq.of_pres (SvmMetaPres.st64 _ _ _) hk)
    have := storeU64_sp hk
    sbH PortfolioHeader.read_after_sub_totalLockedMm
    have md := md.trans (TypedLiqMeta.MPq.of_pres (SvmMetaPres.sub64 _ _ _ _) hk)
    have := subU64At_sp hk
    rotate_left 2
  all_goals
    sbD Dex.read_after_sub_totalCapital
    have md := md.trans (TypedLiqMeta.MPq.of_pres (SvmMetaPres.sub64 _ _ _ _) hk)
    have := subU64At_sp hk
    sbD Dex.read_after_sub_vaultBalance
    have md := md.trans (TypedLiqMeta.MPq.of_pres (SvmMetaPres.sub64 _ _ _ _) hk)
    have := subU64At_sp hk
    getD Dex.get_decimals_ok_iff
    getD Dex.get_vaultBump_ok_iff
    refine ⟨_, _, _, c, rfl, rfl, rfl, ?_, ?_, ?_, ‹_›, ‹_›, md, ?_, h⟩
    all_goals
      try dsimp only
      u64_arith

theorem liqFeeBlock_spec {d m p : Ptr} (pf : PFrame d m p) {slotIdx : UInt64} (hi : slotIdx.toNat < 8)
    (freeCap legLock liqFee : UInt64) (t1 t2 t3 t4 t5 : Ptr) {s sF : SvmState}
    (hH : (PortfolioHeader.read s p).capital = freeCap) (hL : (Leg.read s (legPtrAt p slotIdx)).lockedMm = legLock)
    (hLe : liqFee.toNat ≤ freeCap.toNat + legLock.toNat)
    (h : liqFeeBlock d p (legPtrAt p slotIdx) freeCap legLock liqFee t1 t2 t3 t4 t5 s = .ok () sF) :
    (liqFee = 0 ∧ sF = s) ∨
    (0 < liqFee.toNat ∧ ∃ (sD : SvmState) (H' : PortfolioHeader) (L' : Leg),
      Ctx s sD d m p (legPtrAt p slotIdx) (feeDex (Dex.read s d) liqFee) (Market.read s m) H' L' ∧
      H'.capital.toNat + (feeFreeOf liqFee freeCap).toNat = freeCap.toNat ∧
      H'.totalLockedMm.toNat + (liqFee - feeFreeOf liqFee freeCap).toNat =
        (PortfolioHeader.read s p).totalLockedMm.toNat ∧
      L'.lockedMm.toNat + (liqFee - feeFreeOf liqFee freeCap).toNat = legLock.toNat ∧
      liqFee.toNat ≤ (Dex.read s d).totalCapital.toNat ∧ liqFee.toNat ≤ (Dex.read s d).vaultBalance.toNat ∧
      sD.stackSp = s.stackSp ∧
      LeanSVM.CPI.tokenTransferCheckedSigned t1 t2 t3 t4 t2 liqFee (Dex.read s d).decimals TAG_DEX_VAULT t5
        (Dex.read s d).vaultBump sD = .ok () sF) := by
  exact (liqFeeBlock_readback pf hi freeCap legLock liqFee t1 t2 t3 t4 t5 hH hL hLe h).imp_right
    fun ⟨positive, state, header, leg, ctx, _, _, _, cap, total, lock, C, V, _, stack, run⟩ =>
      ⟨positive, state, header, leg, ctx, cap, total, lock, C, V, stack, run⟩

open Percolator.Core.TradeAndLiqOps Percolator.Core.Kernels
open Percolator.Verify.TypedLiqMeta (MPq mp_sEff mp_eqc mp_lcc mp_cmaf)
open Percolator.Verify.TypedTradeAndLiqSpecs (ifRun)

/-- Fee debit and signed transfer with the handler's mode dispatch as continuation. -/
def liqFeeThen (dex victim liqTok mint vault tokProg : AccountView) (lp : Ptr)
    (freeCap legLock liqFee : UInt64) (tail : SolanaM Unit) : SolanaM Unit :=
  feeBody (AccountView.dataPtr dex) (AccountView.dataPtr victim) lp freeCap legLock liqFee
    tokProg vault mint liqTok (AccountView.keyPtr dex) tail

theorem liqFeeThen_eq (dex victim liqTok mint vault tokProg : AccountView) (lp : Ptr)
    (freeCap legLock liqFee : UInt64) (tail : SolanaM Unit) :
    liqFeeThen dex victim liqTok mint vault tokProg lp freeCap legLock liqFee tail =
      (liqFeeBlock (AccountView.dataPtr dex) (AccountView.dataPtr victim) lp freeCap legLock liqFee
        tokProg vault mint liqTok (AccountView.keyPtr dex) >>= fun _ => tail) := by
  unfold liqFeeThen liqFeeBlock
  by_cases hf : liqFee > 0 <;> by_cases hA : (if liqFee < freeCap then liqFee else freeCap) > 0 <;>
    by_cases hB : (liqFee - if liqFee < freeCap then liqFee else freeCap) > 0 <;>
    simp only [hf, hA, hB, ↓reduceIte, bind_assoc, pure_bind]

theorem sideEffQty_stepOK (mData : Ptr) (side : UInt8) (rawB r : UInt64) {s s' : SvmState}
    (hSp : StackRoom s 8) (h : sideEffQty mData side rawB s = .ok r s') : StepOK s s' 8 := by
  svm_symexec h using [sideEffQty]
  exact (effQtyCeil_spec hSp (by simpa only [bind_pure] using h)).2

private theorem rk {α : Type} {m : SolanaM α} {k : Nat} (hp : SvmMetaPres m) {s s' : SvmState} {r : α}
    (h : m s = .ok r s') (st : StepOK s s' k) : StackStep s s' k ∧ StepOK s s' k ∧ MPq s s' :=
  ⟨st.1, st, MPq.of_pres hp h⟩

private theorem sEff_r {mData : Ptr} {side : UInt8} {rawB r : UInt64} {s s' : SvmState} (hSp : StackRoom s 8)
    (h : sideEffQty mData side rawB s = .ok r s') : StackStep s s' 8 ∧ StepOK s s' 8 ∧ MPq s s' :=
  rk (mp_sEff _ _ _) h (sideEffQty_stepOK _ _ _ _ hSp h)

private theorem mdc_r {a b d q : UInt64} {s s' : SvmState} (hSp : StackRoom s 8)
    (h : Math.mulDiv64Ceil a b d s = .ok q s') : StackStep s s' 8 ∧ StepOK s s' 8 ∧ MPq s s' :=
  rk (SvmMetaPres.mdc _ _ _) h (mulDiv64Ceil_step hSp h).2.2

private theorem eqc_r {rawB oi raw r : UInt64} {s s' : SvmState} (hSp : StackRoom s 8)
    (h : effQtyCeil rawB oi raw s = .ok r s') : StackStep s s' 8 ∧ StepOK s s' 8 ∧ MPq s s' :=
  rk (mp_eqc _ _ _) h (effQtyCeil_spec hSp h).2

private theorem lcc_r {rawB oi raw r : UInt64} {s s' : SvmState} (hSp : StackRoom s 8)
    (h : legCloseCap rawB oi raw s = .ok r s') : StackStep s s' 8 ∧ StepOK s s' 8 ∧ MPq s s' :=
  rk (mp_lcc _ _ _) h (legCloseCap_spec hSp h).2

private theorem cmaf_r {eff oi raw mark bps floor r : UInt64} {s s' : SvmState} (hSp : StackRoom s 16)
    (h : computeMarginWithAdlFloor eff oi raw mark bps floor s = .ok r s') :
    StackStep s s' 16 ∧ StepOK s s' 16 ∧ MPq s s' :=
  rk (mp_cmaf _ _ _ _ _ _) h (computeMarginWithAdlFloor_spec hSp h).2

/-- Everything after the freshness loop up to (and including) the mode dispatch `tail`. -/
def liqPostFresh (dex mkt victim liqTok mint vault tokProg : AccountView) (lp : Ptr)
    (posPnl rawClose remRaw freeCap legLock legMm shortfall : UInt64) (mode side : UInt8)
    (tail : SolanaM Unit) : SolanaM Unit := do
  let avail ← checkedAdd64 freeCap legLock
  let eq ← checkedAdd64 avail posPnl
  SolanaM.require (shortfall > 0 || eq < legMm) PErr.positionHealthy
  SolanaM.require (mode == 1 || shortfall > 0) PErr.invalidParams
  let mark ← Market.get_markPrice (AccountView.dataPtr mkt)
  let closeEff ← sideEffQty (AccountView.dataPtr mkt) side rawClose
  let notional ← mulDiv64Ceil closeEff mark POS_SCALE
  let maxFee ← mulDiv64 notional (← Market.get_liqFeeBps (AccountView.dataPtr mkt)) BPS_DEN
  let fee := if maxFee < avail then maxFee else avail
  if remRaw > 0 then
    let minMm ← Market.get_minMm (AccountView.dataPtr mkt)
    let mmBps ← Market.get_mmBps (AccountView.dataPtr mkt)
    let isLong := side == SIDE_LONG
    let oiSide ← loadU64 (AccountView.dataPtr mkt) (if isLong then Market.oiLongOff else Market.oiShortOff)
    let rawSide ← loadU64 (AccountView.dataPtr mkt) (if isLong then Market.rawBasisLongOff else Market.rawBasisShortOff)
    let remEff ← effQtyCeil remRaw oiSide rawSide
    let remCap ← legCloseCap remRaw oiSide rawSide
    let remMm ← computeMarginWithAdlFloor remEff oiSide rawSide mark mmBps minMm
    let postEq ← checkedAdd64 (avail - fee) posPnl
    SolanaM.require (remCap > 0 && remEff > 0 && avail - fee > 0 && postEq ≥ remMm && remMm ≥ minMm) PErr.invalidParams
  liqFeeThen dex victim liqTok mint vault tokProg lp freeCap legLock fee tail

theorem liqPostFresh_split (dex mkt victim liqTok mint vault tokProg : AccountView) (lp : Ptr)
    (posPnl rawClose remRaw freeCap legLock legMm shortfall : UInt64) (mode side : UInt8)
    (tail : SolanaM Unit) {s0 sPost : SvmState} (hSp : StackRoom s0 64)
    (h : liqPostFresh dex mkt victim liqTok mint vault tokProg lp posPnl rawClose remRaw freeCap legLock legMm
      shortfall mode side tail s0 = .ok () sPost) :
    ∃ (liqFee : UInt64) (sFeeIn sFee : SvmState), StepOK s0 sFeeIn 56 ∧
      Percolator.Verify.TypedLiqMeta.MPq s0 sFeeIn ∧
      liqFee.toNat ≤ freeCap.toNat + legLock.toNat ∧ (mode = 1 ∨ 0 < shortfall.toNat) ∧
      liqFeeBlock (AccountView.dataPtr dex) (AccountView.dataPtr victim) lp freeCap legLock liqFee
        tokProg vault mint liqTok (AccountView.keyPtr dex) sFeeIn = .ok () sFee ∧
      tail sFee = .ok () sPost := by
  unfold liqPostFresh at h
  svm_symexec +split h using [sEff_r, mdc_r, eqc_r, lcc_r, cmaf_r]
  all_goals
    rw [liqFeeThen_eq] at h
    obtain ⟨_, sFee, hblk, htail⟩ := (bind_ok_iff _ _ _ _ _).mp h
    have hmd := mulDiv64_step (StackStep.room_after (need := 8) (k := 16) (hSp.mono (by omega))
      (hsideEffQty_1.trans hmulDiv64Ceil_1).1) hmulDiv
    have st3 := (hsideEffQty_1.trans hmulDiv64Ceil_1).trans hmd.2.2
    have m3 := (hsideEffQty_2.trans hmulDiv64Ceil_2).trans (MPq.of_pres (SvmMetaPres.md _ _ _) hmulDiv)
    try have st3 := ((st3.trans heffQtyCeil_1).trans hlegCloseCap_1).trans hcomputeMarginWithAdlFloor_1
    try have m3 := ((m3.trans heffQtyCeil_2).trans hlegCloseCap_2).trans hcomputeMarginWithAdlFloor_2
    have e := LeanSVM.Verify.MathAuto.toNat_add_eq hadd
    refine ⟨_, _, sFee, st3.mono (by omega), m3, ?_, hreq_1.imp_right UInt64.lt_iff_toNat_lt.mp, hblk, htail⟩
    split
    · have := UInt64.lt_iff_toNat_lt.mp ‹_›
      omega
    · omega

/-- The victim-leg debit followed by the free-if-empty step (the join point of the mode dispatch). -/
def debitFreeK (mData fData : Ptr) (slotIdx rawClose curSlot : UInt64) : SolanaM Unit := do
  debitLegRaw mData fData slotIdx rawClose curSlot
  freeLegIfEmpty fData slotIdx

/-- Takeover operations after reading open interest on the victim side. -/
def mode1Rest (dex mkt pfl lq : AccountView) (side : UInt8) (rawClose curSlot mid freshCtx slotIdx : UInt64)
    (oiSide : UInt64) : SolanaM Unit := do
  SolanaM.require (oiSide > 0) PErr.adlHaircutActive
  let liqSlot ← findOrAllocLegSlot (AccountView.dataPtr lq) (AccountView.keyPtr mkt) mid
  let liqLp := legPtrAt (AccountView.dataPtr lq) liqSlot
  let liqSide ← Leg.get_side liqLp
  SolanaM.require (liqSide == SIDE_FLAT || liqSide == side) PErr.invalidSide
  let _ ← settleAndRefreshLeg (AccountView.dataPtr dex) (AccountView.dataPtr mkt) (AccountView.dataPtr lq)
    liqSlot curSlot false
  creditLegRaw (AccountView.dataPtr mkt) (AccountView.dataPtr lq) liqSlot side rawClose curSlot
  requirePortfolioIm (AccountView.dataPtr lq) freshCtx curSlot
  debitFreeK (AccountView.dataPtr mkt) (AccountView.dataPtr pfl) slotIdx rawClose curSlot

/-- Dispatch to takeover or ADL and finish the victim-leg debit. -/
def liqTail (dex mkt pfl tokProg : AccountView) (progId : Ptr) (n shortfall : UInt64) (mode side : UInt8)
    (rawClose curSlot mid freshCtx slotIdx : UInt64) : SolanaM Unit := do
  let mData := AccountView.dataPtr mkt
  let fData := AccountView.dataPtr pfl
  if mode == 1 then
    SolanaM.require (shortfall == 0) PErr.insufficientMargin
    SolanaM.require (n >= 9) Err.notEnoughAccountKeys
    let liqPfl   ← AccountView.nextCursor tokProg
    let liqOwner ← AccountView.nextCursor liqPfl
    requireNonDup liqPfl PErr.aliasedAccounts
    requireNonDup liqOwner PErr.aliasedAccounts
    requireSigner liqOwner
    requireWritable liqPfl
    requireKeyNe (AccountView.keyPtr pfl) (AccountView.keyPtr liqPfl) PErr.aliasedAccounts
    checkOwnedMagic liqPfl progId PflOff.size MAGIC_PORTFOLIO PErr.invalidMagic
    let lData := AccountView.dataPtr liqPfl
    PortfolioHeader.require_dex lData (AccountView.keyPtr dex) PErr.dexMismatch
    PortfolioHeader.require_owner lData (AccountView.keyPtr liqOwner) PErr.ownerMismatch
    let oiSide ← if side == SIDE_LONG then Market.get_oiLong mData else Market.get_oiShort mData
    mode1Rest dex mkt pfl liqPfl side rawClose curSlot mid freshCtx slotIdx oiSide
  else
    if (← Market.get_status mData) == STATUS_WINDDOWN then
      if side == SIDE_LONG then
        closeSingleLegSide mData Market.oiLongOff Market.rawBasisLongOff Market.adlLongOff rawClose true
      else
        closeSingleLegSide mData Market.oiShortOff Market.rawBasisShortOff Market.adlShortOff rawClose true
      debitFreeK mData fData slotIdx rawClose curSlot
    else
      adlActiveK mData side rawClose (debitFreeK mData fData slotIdx rawClose curSlot)

/-- For `mode ≠ 1` the dispatch is exactly Phase 3's `mode0Phase`. -/
theorem liqTail_mode0 (dex mkt pfl tokProg : AccountView) (progId : Ptr) (n shortfall : UInt64) (mode side : UInt8)
    (rawClose curSlot mid freshCtx slotIdx : UInt64) (hm : ¬ mode = 1) :
    liqTail dex mkt pfl tokProg progId n shortfall mode side rawClose curSlot mid freshCtx slotIdx =
      mode0Phase (AccountView.dataPtr mkt) (AccountView.dataPtr pfl) slotIdx side rawClose curSlot := by
  unfold liqTail mode0Phase debitFreeK adlActiveK adlActive
  simp only [beq_iff_eq, hm, ↓reduceIte, bind_assoc, ite_bind_solana]

/-- `m` can succeed from some state with result `v`. -/
def Run {α : Type} (m : SolanaM α) (v : α) : Prop := ∃ s s' : SvmState, m s = .ok v s'

/-- The close quantity chosen by `handleLiquidate` (bankruptcy / zero / oversize request ⟹ full leg). -/
def liqRawClose (shortfall freeCap legLock reqQty rawB : UInt64) : UInt64 :=
  if (decide (shortfall > 0) || freeCap == 0 && legLock == 0 || reqQty == 0 || decide (reqQty ≥ rawB)) = true
  then rawB else reqQty

end Percolator.Verify.TypedLiqPhases
