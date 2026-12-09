import LeanSVM.Verify.SymExec
import LeanSVM.Verify.HandlerAuto
import Percolator.Verify.TypedChainComposition
import Percolator.Verify.TypedKernelSpecs
import Percolator.Verify.TypedAdlSafety
import Percolator.Verify.PureChainInvariants

namespace Percolator.Verify.TypedPnlSolvent

open LeanSVM LeanSVM.Verify LeanSVM.Verify.MathSpecs LeanSVM.Math
open Percolator.Core.Kernels Percolator.Core.Kernels.Specs TypedChainComposition
open TypedAdlSafety (winnerGainKNat loserLossKNat ceilDivN)

abbrev D_PNL : Nat := POS_SCALE.toNat * K_SCALE.toNat

noncomputable def marketLegs (prog dex key : Pubkey) (db : AccountDb) (keys : List Pubkey) :
    List Leg := by
  classical
  exact keys.flatMap fun pk =>
    match db.accts pk with
    | none => []
    | some p =>
      if IsPflAcct prog p ∧ (pflOf p).dex = dex then
        ((List.range MAX_LEGS.toNat).map (legOf p)).filter (fun l => l.active != 0 && l.market == key)
      else []

def sideRaw (side : UInt8) (legs : List Leg) : Nat :=
  PureChainInvariants.sumBy (fun l => l.rawBasis.toNat) (legs.filter (·.side == side))

def legUnreal (k : Nat) (l : Leg) : Int := (l.rawBasis.toNat : Int) * ((l.entryK.toNat : Int) - k)

def sideUnreal (side : UInt8) (k : Nat) (legs : List Leg) : Int :=
  ((legs.filter (·.side == side)).map (legUnreal k)).sum

def unrealLong (m : Market) (legs : List Leg) : Int := sideUnreal SIDE_LONG m.kLong.toNat legs
def unrealShort (m : Market) (legs : List Leg) : Int := sideUnreal SIDE_SHORT m.kShort.toNat legs

structure MarketPnlSolvent (m : Market) (legs : List Leg) : Prop where
  balanced : m.oiLong = m.oiShort
  long_le_raw : m.oiLong.toNat ≤ m.rawBasisLong.toNat
  short_le_raw : m.oiShort.toNat ≤ m.rawBasisShort.toNat
  long_raw : m.rawBasisLong.toNat = sideRaw SIDE_LONG legs
  short_raw : m.rawBasisShort.toNat = sideRaw SIDE_SHORT legs
  long_adl : m.rawBasisLong.toNat * m.adlLong.toNat ≤ m.oiLong.toNat * ADL_ONE.toNat
  short_adl : m.rawBasisShort.toNat * m.adlShort.toNat ≤ m.oiShort.toNat * ADL_ONE.toNat
  solvent : (m.realizedPool.toNat : Int) * D_PNL + unrealLong m legs + unrealShort m legs ≥
    ((m.totalPosPnl.toNat : Int) + m.insFronted.toNat) * D_PNL

def TypedMktPnlSolventInv (prog dex : Pubkey) (db : AccountDb) (key : Pubkey) (keys : List Pubkey) : Prop :=
  keys.Nodup ∧
  (∀ pk p, db.accts pk = some p → IsPflAcct prog p → (pflOf p).dex = dex → pk ∈ keys) ∧
  ∀ a, db.accts key = some a → IsMktAcct prog a → (mktOf a).dex = dex →
    (mktOf a).status = STATUS_ACTIVE → MarketPnlSolvent (mktOf a) (marketLegs prog dex key db keys)

private theorem sideUnreal_shift (side : UInt8) (legs : List Leg) (k k' : Nat) :
    sideUnreal side k' legs = sideUnreal side k legs + (sideRaw side legs : Int) * ((k : Int) - k') := by
  unfold sideUnreal sideRaw PureChainInvariants.sumBy
  induction legs.filter (·.side == side) with
  | nil => simp
  | cons l ls ih =>
    simp only [List.map_cons, List.sum_cons, Int.natCast_add, Int.add_mul, legUnreal, ih, Int.mul_sub]
    omega

private theorem zero_unreal {side : UInt8} {k : Nat} {ls : List Leg}
    (hk : ∀ l ∈ ls, l.side = side → l.entryK.toNat = k) : sideUnreal side k ls = 0 := by
  rw [sideUnreal, List.eq_replicate_of_mem (a := (0 : Int)) (l := (ls.filter (·.side == side)).map (legUnreal k)) (by
    rintro _ hMem
    obtain ⟨l, hl, rfl⟩ := List.mem_map.mp hMem
    obtain ⟨hm, he⟩ := List.mem_filter.mp hl
    simp [legUnreal, hk l hm (beq_iff_eq.mp he)])]
  simp [List.sum_replicate_int]

private theorem settledDebt {m : Market} {ls : List Leg} (h : MarketPnlSolvent m ls)
    (hl : ∀ l ∈ ls, l.side = SIDE_LONG → l.entryK = m.kLong)
    (hs : ∀ l ∈ ls, l.side = SIDE_SHORT → l.entryK = m.kShort) :
    (m.totalPosPnl.toNat : Int) + m.insFronted.toNat ≤ m.realizedPool.toNat := by
  apply Int.le_of_mul_le_mul_right _ (show (0 : Int) < D_PNL by decide)
  simpa only [unrealLong, unrealShort, Int.add_zero,
    zero_unreal (fun l h e => congrArg UInt64.toNat (hl l h e)),
    zero_unreal (fun l h e => congrArg UInt64.toNat (hs l h e))] using h.solvent

theorem typed_bounty_not_claimable_maxFront5000 {m : Market} {legs : List Leg} {I0 SN S0 : Nat}
    (h : MarketPnlSolvent m legs) (hg : MktGlobalInv m) (hbps : m.maxFrontBps.toNat ≤ 5000)
    (hnav : I0 * SN ≤ (m.insurance.toNat + m.insFronted.toNat) * S0)
    (hcap : m.insFronted.toNat * 10000 ≤ (m.insurance.toNat + m.insFronted.toNat) * m.maxFrontBps.toNat) :
    I0 * SN ≤ 2 * m.insurance.toNat * S0 ∧
    (0 < m.insFronted.toNat → m.realizedPool = 0 ∧
      ((m.totalPosPnl.toNat : Int) + m.insFronted.toNat) * D_PNL ≤ unrealLong m legs + unrealShort m legs) ∧
    ((∀ l ∈ legs, l.side = SIDE_LONG → l.entryK = m.kLong) →
     (∀ l ∈ legs, l.side = SIDE_SHORT → l.entryK = m.kShort) →
      m.insFronted = 0 ∧ m.totalPosPnl.toNat ≤ m.realizedPool.toNat) := by
  have hmutex := hg.2.2.2.1
  have cap := Nat.le_trans hcap (Nat.mul_le_mul_left (m.insurance.toNat + m.insFronted.toNat) hbps)
  rw [Nat.add_mul] at cap
  refine ⟨Nat.le_trans hnav (Nat.mul_le_mul_right S0 (by omega)), fun hf => ?_, fun hl hr => ?_⟩
  · have hz : m.realizedPool = 0 := hmutex.resolve_right fun e => by simp [e] at hf
    exact ⟨hz, by simpa [hz] using h.solvent⟩
  · have hm := settledDebt h hl hr
    have hf : m.insFronted = 0 := hmutex.elim (fun hz => UInt64.toNat_inj.mp (by
      simp [hz] at hm
      change _ = (0 : Nat)
      omega)) id
    exact ⟨hf, by omega⟩

theorem settled_zero_of_empty_pool {m : Market} {legs : List Leg} (h : MarketPnlSolvent m legs)
    (hp : m.realizedPool = 0) (hl : ∀ l ∈ legs, l.side = SIDE_LONG → l.entryK = m.kLong)
    (hs : ∀ l ∈ legs, l.side = SIDE_SHORT → l.entryK = m.kShort) :
    m.insFronted = 0 ∧ m.totalPosPnl = 0 := by
  have hb := settledDebt h hl hs
  simp only [hp, UInt64.toNat_zero, Int.natCast_zero] at hb
  constructor <;> apply UInt64.toNat_inj.mp <;> change _ = (0 : Nat) <;> omega

theorem settled_positive_pnl_counterexample :
    ∃ m legs, MarketPnlSolvent m legs ∧ MktGlobalInv m ∧ m.maxFrontBps.toNat ≤ 5000 ∧
      m.insFronted.toNat * 10000 ≤ (m.insurance.toNat + m.insFronted.toNat) * m.maxFrontBps.toNat ∧
      (∀ l ∈ legs, l.side = SIDE_LONG → l.entryK = m.kLong) ∧
      (∀ l ∈ legs, l.side = SIDE_SHORT → l.entryK = m.kShort) ∧ m.totalPosPnl ≠ 0 := by
  let m := { Market.readBytes ByteArray.empty with realizedPool := 1, totalPosPnl := 1 }
  let l := { Leg.readBytes ByteArray.empty with active := 1, posPnl := 1 }
  refine ⟨m, [l], ⟨rfl, by decide, by decide, rfl, rfl, by decide, by decide, by decide⟩,
    ⟨by decide, by decide, by decide, Or.inr rfl, fun _ => rfl, fun _ => by decide⟩,
    by decide, by decide, ?_, ?_, by decide⟩ <;>
    (simp only [List.mem_singleton]
     rintro _ rfl _
     rfl)

private theorem oracle_rounding (oi rawW rawL deltaK : Nat) (hw : oi ≤ rawW) (hl : oi ≤ rawL) :
    rawW * winnerGainKNat oi rawW deltaK ≤ rawL * loserLossKNat oi rawL deltaK := by
  have h1 : rawW * winnerGainKNat oi rawW deltaK ≤ oi * deltaK := by
    unfold winnerGainKNat
    split
    · rename_i h
      rcases h with hz | he
      · simp [hz]
      · simp [Nat.le_antisymm hw he]
    · exact Nat.mul_comm rawW _ ▸ Nat.div_mul_le_self _ _
  have h2 : oi * deltaK ≤ rawL * loserLossKNat oi rawL deltaK := by
    unfold loserLossKNat
    split
    · have : oi = 0 := by omega
      simp [this]
    · exact Nat.mul_comm rawL _ ▸ TypedAdlSafety.le_ceilDivN_mul (by omega)
  exact Nat.le_trans h1 h2

private theorem winnerStep {oi raw delta gain : UInt64} {s t : SvmState} (sp : StackRoom s 8)
    (h : Core.SimpleOps.winnerGainK oi raw delta s = .ok gain t) :
    gain.toNat = winnerGainKNat oi.toNat raw.toNat delta.toNat ∧ StepOK s t 8 := by
  refine ⟨TypedAdlSafety.winnerGainK_toNat _ _ _ _
    ((TypedAdlSafety.winnerGainK_core_refines _ _ _ _ s sp.1).mp ⟨t, h⟩), ?_⟩
  unfold Core.SimpleOps.winnerGainK at h
  split at h
  · obtain ⟨_, rfl⟩ := (pure_ok_iff _ _ _ _).mp h
    exact StepOK.refl _ _
  · exact (mulDiv64_step sp h).2.2

private theorem loserStep {oi raw delta loss : UInt64} {s t : SvmState} (sp : StackRoom s 8)
    (h : (if raw == 0 then pure delta else mulDiv64Ceil oi delta raw) s = .ok loss t) :
    loss.toNat = loserLossKNat oi.toNat raw.toNat delta.toNat ∧ StepOK s t 8 := by
  by_cases hz : raw = 0
  · subst raw
    obtain ⟨rfl, rfl⟩ := (pure_ok_iff _ _ _ _).mp h
    exact ⟨rfl, StepOK.refl _ _⟩
  · have hb : (raw == 0) = false := by simpa using hz
    simp only [hb, Bool.false_eq_true, ↓reduceIte] at h
    obtain ⟨hpos, hval, hstep⟩ := mulDiv64Ceil_step sp h
    exact ⟨by simpa [loserLossKNat, ceilDivN, Nat.ne_of_gt hpos] using hval, hstep⟩

private theorem sidePay_preserves {m : Market} {legs : List Leg} (h : MarketPnlSolvent m legs)
    (winLong : Bool) {gain loss : UInt64}
    (hg : (if winLong then m.kLong else m.kShort).toNat + gain.toNat < 2 ^ 64)
    (hl : loss.toNat ≤ (if winLong then m.kShort else m.kLong).toNat)
    (hf : (if winLong then m.rawBasisLong else m.rawBasisShort).toNat * gain.toNat ≤
          (if winLong then m.rawBasisShort else m.rawBasisLong).toNat * loss.toNat) :
    MarketPnlSolvent (if winLong then { m with kLong := m.kLong + gain, kShort := m.kShort - loss }
      else { m with kShort := m.kShort + gain, kLong := m.kLong - loss }) legs := by
  have hs := h.solvent
  unfold unrealLong unrealShort at hs
  have hf' := Int.ofNat_le.mpr hf
  simp only [Int.natCast_mul] at hf'
  cases winLong <;> simp only [Bool.false_eq_true, ↓reduceIte] at hg hl hf' <;>
    refine ⟨h.balanced, h.long_le_raw, h.short_le_raw, h.long_raw, h.short_raw, h.long_adl, h.short_adl, ?_⟩ <;>
    simp only [unrealLong, unrealShort, Bool.false_eq_true, ↓reduceIte] <;>
    rw [sideUnreal_shift SIDE_LONG legs m.kLong.toNat,
        sideUnreal_shift SIDE_SHORT legs m.kShort.toNat, ← h.long_raw, ← h.short_raw,
        u64_add_toNat hg, u64_sub_toNat hl, Int.natCast_add, Int.ofNat_sub hl] <;>
    simp only [Int.sub_eq_add_neg, Int.mul_add, Int.mul_neg] <;>
    omega

set_option hygiene false in
local macro "finishSidePay " side:term:arg add:ident sub:ident : tactic =>
  `(tactic| (
    obtain ⟨gain, sG, hGain, run⟩ := (bind_ok_iff _ _ _ _ _).mp run
    obtain ⟨hg, gs⟩ := winnerStep (sp.mono (by decide)) hGain
    obtain ⟨_, sA, hAdd, run⟩ := (bind_ok_iff _ _ _ _ _).mp run
    obtain ⟨ha, _, _, hbound, _⟩ := $add _ _ _ _ _ hp hAdd
    have asp := ((addU64AtErr_ok_iff _ _ _ _ _ _ _).mp hAdd).2.2.2
    obtain ⟨loss, sL, hLoss, run⟩ := Percolator.Verify.KernelSpecs.do_if_val_jp_ok run
    obtain ⟨hl, ls⟩ := loserStep (by
      rw [asp]
      exact gs.1.room_after sp) hLoss
    obtain ⟨_, _, hSub, run⟩ := (bind_ok_iff _ _ _ _ _).mp run
    obtain ⟨_, rfl⟩ := (pure_ok_iff _ _ _ _).mp run
    obtain ⟨hb, _, _, hle, _⟩ := $sub _ _ _ _ _ _ hp hSub
    have rG : Market.read sG p = Market.read s p := by
      have frame := gs.2.1
      svm_frame_close
    have rL : Market.read sL p = Market.read sA p := by
      have frame := ls.2.1
      svm_frame_close
    rw [rL, ha, rG] at hb hle
    rw [rG] at hbound
    rw [hb]
    apply sidePay_preserves h $side hbound hle
    simp only [Bool.false_eq_true, ↓reduceIte]
    rw [hg, hl]
    first
    | change (Market.read s p).rawBasisShort.toNat *
          winnerGainKNat (Market.read s p).oiShort.toNat (Market.read s p).rawBasisShort.toNat
            (delta * K_SCALE).toNat ≤
        (Market.read s p).rawBasisLong.toNat *
          loserLossKNat (Market.read s p).oiLong.toNat (Market.read s p).rawBasisLong.toNat
            (delta * K_SCALE).toNat
      rw [← h.balanced]
      exact oracle_rounding _ _ _ _ (h.balanced ▸ h.short_le_raw) h.long_le_raw
    | change (Market.read s p).rawBasisLong.toNat *
          winnerGainKNat (Market.read s p).oiLong.toNat (Market.read s p).rawBasisLong.toNat
            (delta * K_SCALE).toNat ≤
        (Market.read s p).rawBasisShort.toNat *
          loserLossKNat (Market.read s p).oiShort.toNat (Market.read s p).rawBasisShort.toNat
            (delta * K_SCALE).toNat
      rw [h.balanced]
      exact oracle_rounding _ _ _ _ (h.balanced ▸ h.long_le_raw) h.short_le_raw))

theorem op4_oracle_update_preserves_pnlSolvent {p : Ptr} {s t : SvmState}
    {winLong : Bool} {delta : UInt64} {legs : List Leg}
    (hp : SpanValid p Market.size) (sp : StackRoom s 16)
    (run : Core.SimpleOps.applySidePay p winLong delta s = .ok () t)
    (h : MarketPnlSolvent (Market.read s p) legs) :
    MarketPnlSolvent (Market.read t p) legs := by
  unfold Core.SimpleOps.applySidePay Market.get_oiLong Market.get_oiShort Market.get_rawBasisLong
    Market.get_rawBasisShort at run
  by_cases hz : (delta == 0) = true
  · simp only [hz, ↓reduceIte] at run
    cases (pure_ok_iff _ _ _ _).mp run |>.2
    exact h
  simp only [hz, Bool.false_eq_true, ↓reduceIte] at run
  cases winLong
  · simp only [Bool.false_eq_true, ↓reduceIte] at run
    svm_peel_fast run
    finishSidePay false Market.read_after_add_kShort Market.read_after_sub_kLong
  · simp only [↓reduceIte] at run
    svm_peel_fast run
    finishSidePay true Market.read_after_add_kLong Market.read_after_sub_kShort

theorem oracle_price_and_funding_preserve_pnlSolvent {p : Ptr} {s a b c t : SvmState}
    {priceLong fundingLong : Bool} {priceDelta fundingDelta price slot : UInt64} {legs : List Leg}
    (hp : SpanValid p Market.size) (sp : StackRoom s 16) (sa : StackRoom a 16)
    (pricePay : Core.SimpleOps.applySidePay p priceLong priceDelta s = .ok () a)
    (fundingPay : Core.SimpleOps.applySidePay p fundingLong fundingDelta a = .ok () b)
    (setPrice : Market.set_markPrice p price b = .ok () c)
    (setSlot : Market.set_lastOracleSlot p slot c = .ok () t)
    (h : MarketPnlSolvent (Market.read s p) legs) : MarketPnlSolvent (Market.read t p) legs := by
  have hf := op4_oracle_update_preserves_pnlSolvent hp sa fundingPay
    (op4_oracle_update_preserves_pnlSolvent hp sp pricePay h)
  rw [(Market.read_after_set_lastOracleSlot _ _ _ _ hp setSlot).1,
    (Market.read_after_set_markPrice _ _ _ _ hp setPrice).1]
  exact ⟨hf.balanced, hf.long_le_raw, hf.short_le_raw, hf.long_raw, hf.short_raw,
    hf.long_adl, hf.short_adl, hf.solvent⟩

def poolNet (m : Market) : Int := (m.realizedPool.toNat : Int) - m.totalPosPnl.toNat - m.insFronted.toNat

@[local simp] private theorem unreal_append (side : UInt8) (k : Nat) (xs ys : List Leg) :
    sideUnreal side k (xs ++ ys) = sideUnreal side k xs + sideUnreal side k ys := by
  simp [sideUnreal, List.sum_append]

@[local simp] private theorem sideRaw_append (side : UInt8) (xs ys : List Leg) :
    sideRaw side (xs ++ ys) = sideRaw side xs + sideRaw side ys := by
  simp [sideRaw, PureChainInvariants.sumBy, List.sum_append]

private theorem replace_solvent {m m' : Market} {xs ys old new : List Leg}
    (h : MarketPnlSolvent m (xs ++ old ++ ys)) (hkL : m'.kLong = m.kLong) (hkS : m'.kShort = m.kShort)
    (delta : (poolNet m' - poolNet m) * D_PNL + (unrealLong m' new + unrealShort m' new) ≥
      unrealLong m old + unrealShort m old) :
    (m'.realizedPool.toNat : Int) * D_PNL +
      unrealLong m' (xs ++ new ++ ys) + unrealShort m' (xs ++ new ++ ys) ≥
      ((m'.totalPosPnl.toNat : Int) + m'.insFronted.toNat) * D_PNL := by
  have hpre := h.solvent
  simp only [poolNet, unrealLong, unrealShort, hkL, hkS, unreal_append, Int.sub_mul, Int.add_mul] at hpre delta ⊢
  omega

private theorem settled_unreal {m : Market} {ls : List Leg}
    (hs : ∀ l ∈ ls, l.entryK.toNat = TypedChainComposition.kSideOf m l.side) :
    unrealLong m ls = 0 ∧ unrealShort m ls = 0 := by
  refine ⟨zero_unreal ?_, zero_unreal ?_⟩ <;>
    (intro l hm he
     simpa [TypedChainComposition.kSideOf, he, show (SIDE_SHORT == SIDE_LONG) = false from rfl] using hs l hm)

theorem settle_noSatLoss {w : TypedWorld} {db : AccountDb} {mk pk : Pubkey} {m p : ChainAcct} {j : Nat}
    (noSat : TypedNoSatLoss w db)
    (hm : db.accts mk = some m) (ml : IsMktAcct w.progId m) (md : (mktOf m).dex = w.dexKey)
    (ma : (mktOf m).status = STATUS_ACTIVE)
    (hp : db.accts pk = some p) (pl : IsPflAcct w.progId p) (pd : (pflOf p).dex = w.dexKey)
    (hj : j < MAX_LEGS.toNat) (ha : (legOf p j).active ≠ 0) (hk : (legOf p j).market = mk)
    (hs : (legOf p j).side ≠ SIDE_FLAT) (hr : 0 < (legOf p j).rawBasis.toNat)
    (hl : TypedChainComposition.kSideOf (mktOf m) (legOf p j).side < (legOf p j).entryK.toNat) :
    (legOf p j).rawBasis.toNat * ((legOf p j).entryK.toNat - TypedChainComposition.kSideOf (mktOf m) (legOf p j).side) ≤
      (UInt64.size - 1) * D_PNL :=
  noSat mk m hm ml md ma pk p j hp pl pd hj ha hk hs hr hl

theorem settle_loss_covers_exact {raw diff loss : UInt64} {s t : SvmState} (sp : StackRoom s 8)
    (noSat : raw.toNat * diff.toNat ≤ (UInt64.size - 1) * D_PNL)
    (run : mulDiv64CeilSat raw diff (POS_SCALE * K_SCALE) s = .ok loss t) :
    raw.toNat * diff.toNat ≤ loss.toNat * D_PNL := by
  have hd : 0 < D_PNL := by decide
  obtain ⟨hv, _⟩ := mulDiv64CeilSat_spec (by decide) sp run
  change loss.toNat = min (2 ^ 64 - 1) ((raw.toNat * diff.toNat + D_PNL - 1) / D_PNL) at hv
  have hc := TypedAdlSafety.ceilDivN_le_of_le_mul hd noSat
  change (raw.toNat * diff.toNat + D_PNL - 1) / D_PNL ≤ 2 ^ 64 - 1 at hc
  rw [hv, Nat.min_eq_right hc]
  exact TypedAdlSafety.le_ceilDivN_mul hd

theorem settle_gain_le_exact {raw diff gain : UInt64} {s t : SvmState} (sp : StackRoom s 8)
    (run : mulDiv64Sat raw diff (POS_SCALE * K_SCALE) s = .ok gain t) :
    gain.toNat * D_PNL ≤ raw.toNat * diff.toNat := by
  obtain ⟨hv, _⟩ := mulDiv64Sat_spec (by decide) sp run
  rw [hv]
  exact Nat.le_trans (Nat.mul_le_mul_right _ (Nat.min_le_right ..)) (Nat.div_mul_le_self ..)

structure PositionFieldsUnchanged (m m' : Market) : Prop where
  oiLong : m'.oiLong = m.oiLong
  oiShort : m'.oiShort = m.oiShort
  rawLong : m'.rawBasisLong = m.rawBasisLong
  rawShort : m'.rawBasisShort = m.rawBasisShort
  adlLong : m'.adlLong = m.adlLong
  adlShort : m'.adlShort = m.adlShort
  kLong : m'.kLong = m.kLong
  kShort : m'.kShort = m.kShort

theorem kernel_settle_preserves_pnlSolvent {m m' : Market} {xs ys : List Leg} {l l' : Leg}
    (h : MarketPnlSolvent m (xs ++ [l] ++ ys)) (fields : PositionFieldsUnchanged m m')
    (side : l'.side = l.side) (raw : l'.rawBasis = l.rawBasis)
    (entry : l'.entryK.toNat = TypedChainComposition.kSideOf m' l'.side) {credited paid : Nat}
    (posting : poolNet m' - poolNet m = (paid : Int) - credited)
    (coverage : ((paid : Int) - credited) * D_PNL ≥ unrealLong m [l] + unrealShort m [l]) :
    MarketPnlSolvent m' (xs ++ [l'] ++ ys) := by
  have settled := settled_unreal (m := m') (ls := [l']) (by simpa using entry)
  have sameRaw (s : UInt8) : sideRaw s [l'] = sideRaw s [l] := by
    simp only [sideRaw, PureChainInvariants.sumBy, List.filter_cons, List.filter_nil, side]
    split <;> simp [raw]
  refine ⟨by simpa [fields.oiLong, fields.oiShort] using h.balanced,
    by simpa [fields.oiLong, fields.rawLong] using h.long_le_raw,
    by simpa [fields.oiShort, fields.rawShort] using h.short_le_raw,
    by simpa only [fields.rawLong, sideRaw_append, sameRaw] using h.long_raw,
    by simpa only [fields.rawShort, sideRaw_append, sameRaw] using h.short_raw,
    by simpa [fields.rawLong, fields.adlLong, fields.oiLong] using h.long_adl,
    by simpa [fields.rawShort, fields.adlShort, fields.oiShort] using h.short_adl,
    replace_solvent h fields.kLong fields.kShort (by simpa [posting, settled.1, settled.2] using coverage)⟩

theorem deriveAdl_respects_raw {oi raw adl : UInt64} {s t : SvmState} (sp : StackRoom s 8)
    (hoi : oi.toNat ≤ raw.toNat) (run : deriveAdlU64 oi raw s = .ok adl t) :
    raw.toNat * adl.toNat ≤ oi.toNat * ADL_ONE.toNat := by
  rw [(deriveAdlU64_spec sp run).1]
  split
  · rename_i h
    rcases h with rfl | he
    · simp
    · simp [Nat.le_antisymm hoi (UInt64.le_iff_toNat_le.mp he), c_adl_one]
  · rw [Nat.mul_comm raw.toNat, Nat.mul_comm oi.toNat, c_adl_one]
    exact Nat.div_mul_le_self _ _

theorem trade_open_raw_covers_qty {qty oi raw add : UInt64} {s t : SvmState} (sp : StackRoom s 8)
    (run : postAdlRawAddU64 qty oi raw s = .ok add t) : qty.toNat ≤ add.toNat := by
  rw [(postAdlRawAddU64_spec sp run).1]
  split
  · exact Nat.le_refl _
  · split <;> first | exact Nat.le_refl _ | exact Nat.le_max_left _ _

theorem kernel_trade_preserves_pnlSolvent {m m' : Market} {xs ys old new : List Leg}
    (h : MarketPnlSolvent m (xs ++ old ++ ys)) (hkL : m'.kLong = m.kLong) (hkS : m'.kShort = m.kShort)
    (sameNet : poolNet m' = poolNet m)
    (oldSettled : ∀ l ∈ old, l.entryK.toNat = TypedChainComposition.kSideOf m l.side)
    (newSettled : ∀ l ∈ new, l.entryK.toNat = TypedChainComposition.kSideOf m' l.side)
    (balance : m'.oiLong = m'.oiShort)
    (rawL : m'.rawBasisLong.toNat = sideRaw SIDE_LONG (xs ++ new ++ ys))
    (rawS : m'.rawBasisShort.toNat = sideRaw SIDE_SHORT (xs ++ new ++ ys))
    (oiL : m'.oiLong.toNat ≤ m'.rawBasisLong.toNat) (oiS : m'.oiShort.toNat ≤ m'.rawBasisShort.toNat)
    (adlL : m'.rawBasisLong.toNat * m'.adlLong.toNat ≤ m'.oiLong.toNat * ADL_ONE.toNat)
    (adlS : m'.rawBasisShort.toNat * m'.adlShort.toNat ≤ m'.oiShort.toNat * ADL_ONE.toNat) :
    MarketPnlSolvent m' (xs ++ new ++ ys) := by
  obtain ⟨ol, os⟩ := settled_unreal oldSettled
  obtain ⟨nl, ns⟩ := settled_unreal newSettled
  exact ⟨balance, oiL, oiS, rawL, rawS, adlL, adlS,
    replace_solvent h hkL hkS (by simp [sameNet, ol, os, nl, ns])⟩

theorem liquidation_dust_snap (remaining rawL rawS adlL adlS : UInt64) :
    let belowFloor := (rawL > 0 && adlL < ADL_MIN) || (rawS > 0 && adlS < ADL_MIN)
    let oi := if remaining > 0 && belowFloor then 0 else remaining
    oi = 0 ∨ (rawL > 0 → ADL_MIN ≤ adlL) ∧ (rawS > 0 → ADL_MIN ≤ adlS) := by
  dsimp only
  split
  · exact Or.inl rfl
  · rename_i h
    by_cases hpos : remaining > 0
    · right
      simpa only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, hpos, true_and,
        not_or, not_and, UInt64.not_lt] using h
    · exact Or.inl (u64_eq_zero_of_not_pos hpos)

theorem kernel_liq_and_clear_preserves_pnlSolvent {m m' : Market} {xs ys : List Leg} {l : Leg}
    (h : MarketPnlSolvent m (xs ++ [l] ++ ys)) (hkL : m'.kLong = m.kLong) (hkS : m'.kShort = m.kShort)
    (sameNet : poolNet m' = poolNet m) (settled : l.entryK.toNat = TypedChainComposition.kSideOf m l.side)
    (balance : m'.oiLong = m'.oiShort)
    (rawL : m'.rawBasisLong.toNat = sideRaw SIDE_LONG (xs ++ ys))
    (rawS : m'.rawBasisShort.toNat = sideRaw SIDE_SHORT (xs ++ ys))
    (oiL : m'.oiLong.toNat ≤ m'.rawBasisLong.toNat) (oiS : m'.oiShort.toNat ≤ m'.rawBasisShort.toNat)
    {sL tL sS tS : SvmState} (spL : StackRoom sL 8) (spS : StackRoom sS 8)
    (adlL : deriveAdlU64 m'.oiLong m'.rawBasisLong sL = .ok m'.adlLong tL)
    (adlS : deriveAdlU64 m'.oiShort m'.rawBasisShort sS = .ok m'.adlShort tS) :
    MarketPnlSolvent m' (xs ++ ys) := by
  simpa using kernel_trade_preserves_pnlSolvent (new := []) h hkL hkS sameNet
    (by simpa using settled) (by simp) balance (by simpa using rawL) (by simpa using rawS)
    oiL oiS (deriveAdl_respects_raw spL oiL adlL) (deriveAdl_respects_raw spS oiS adlS)

private def witnessDex : Ptr := ACC_MEM_LO
private def witnessMarket : Ptr := witnessDex + 1024
private def witnessShort : Ptr := witnessMarket + 1024
private def witnessLong : Ptr := witnessShort + 1024

private def witnessState (status : UInt8) : SvmState :=
  let s : SvmState := List.foldl (fun st (p, v) => st.writeU64 p v) { mem := fun _ => 0 }
    [ (witnessMarket + Market.oiLongOff, POS_SCALE), (witnessMarket + Market.oiShortOff, POS_SCALE),
      (witnessMarket + Market.rawBasisLongOff, POS_SCALE), (witnessMarket + Market.rawBasisShortOff, POS_SCALE),
      (witnessMarket + Market.adlLongOff, ADL_ONE), (witnessMarket + Market.adlShortOff, ADL_ONE),
      (witnessMarket + Market.totalPosPnlOff, 1),
      (legPtrAt witnessShort 0 + Leg.rawBasisOff, POS_SCALE), (legPtrAt witnessShort 0 + Leg.entryKOff, K_SCALE),
      (legPtrAt witnessLong 0 + Leg.rawBasisOff, POS_SCALE), (legPtrAt witnessLong 0 + Leg.posPnlOff, 1) ]
  (((s.writeU8 (witnessMarket + Market.statusOff) status).writeU8 (legPtrAt witnessShort 0 + Leg.activeOff) 1).writeU8
    (legPtrAt witnessShort 0 + Leg.sideOff) SIDE_SHORT).writeU8
    (legPtrAt witnessLong 0 + Leg.activeOff) 1 |>.writeU8 (legPtrAt witnessLong 0 + Leg.sideOff) SIDE_LONG

private def witnessLegs (s : SvmState) : List Leg :=
  [Leg.read s (legPtrAt witnessLong 0), Leg.read s (legPtrAt witnessShort 0)]

private def witnessPre : SvmState := witnessState STATUS_ACTIVE
private def witnessSettle := settleAndRefreshLeg witnessDex witnessMarket witnessShort 0 1 true witnessPre
private def witnessClose :=
  closeSingleLegSide witnessMarket Market.oiLongOff Market.rawBasisLongOff Market.adlLongOff
    POS_SCALE true (witnessState STATUS_WINDDOWN)

set_option maxRecDepth 4096 in
theorem uncovered_settlement_counterexample :
    ∃ d m p s t long : UInt64, ∃ pre post : SvmState,
      MarketPnlSolvent (Market.read pre m) [Leg.read pre (legPtrAt long 0), Leg.read pre (legPtrAt p 0)] ∧
      settleAndRefreshLeg d m p s t true pre = .ok 1 post ∧
      (Market.read post m).status = STATUS_WINDDOWN ∧
      (Leg.read pre (legPtrAt p 0)).rawBasis.toNat *
          ((Leg.read pre (legPtrAt p 0)).entryK.toNat - (Market.read pre m).kShort.toNat) ≤
        (UInt64.size - 1) * D_PNL ∧
      ¬ MarketPnlSolvent (Market.read post m)
        [Leg.read post (legPtrAt long 0), Leg.read post (legPtrAt p 0)] := by
  have obs : match witnessSettle with
      | .ok sf t => sf = 1 ∧ (Market.read t witnessMarket).status = STATUS_WINDDOWN ∧
          ¬ ((Market.read t witnessMarket).realizedPool.toNat : Int) * D_PNL +
            unrealLong (Market.read t witnessMarket) (witnessLegs t) +
            unrealShort (Market.read t witnessMarket) (witnessLegs t) ≥
            (((Market.read t witnessMarket).totalPosPnl.toNat : Int) +
              (Market.read t witnessMarket).insFronted.toNat) * D_PNL
      | .err _ _ => False := by
    change 1 = (1 : UInt64) ∧ STATUS_WINDDOWN = STATUS_WINDDOWN ∧
      ¬ ((0 : Int) * D_PNL + 0 + 0 ≥ (1 + 0) * D_PNL)
    decide
  cases hrun : witnessSettle with
  | err _ _ =>
    rw [hrun] at obs
    exact obs.elim
  | ok sf t =>
    rw [hrun] at obs
    obtain ⟨rfl, st, viol⟩ := obs
    exact ⟨witnessDex, witnessMarket, witnessShort, 0, 1, witnessLong, witnessPre, t,
      ⟨rfl, by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩,
      hrun, st, by decide, fun h => viol h.solvent⟩

theorem winddown_close_counterexample :
    ∃ m : Ptr, ∃ s t : SvmState, ∃ ls : List Leg,
      MarketPnlSolvent (Market.read s m) ls ∧ (Market.read s m).status = STATUS_WINDDOWN ∧
      closeSingleLegSide m Market.oiLongOff Market.rawBasisLongOff Market.adlLongOff POS_SCALE true s = .ok () t ∧
      (Market.read t m).oiLong ≠ (Market.read t m).oiShort := by
  have obs : match witnessClose with
      | .ok _ t => (Market.read t witnessMarket).oiLong ≠ (Market.read t witnessMarket).oiShort
      | .err _ _ => False := by
    change (0 : UInt64) ≠ POS_SCALE
    decide
  cases hrun : witnessClose with
  | err _ _ =>
    rw [hrun] at obs
    exact obs.elim
  | ok u t =>
    cases u
    rw [hrun] at obs
    let pre := witnessState STATUS_WINDDOWN
    exact ⟨witnessMarket, pre, t, witnessLegs pre,
      ⟨rfl, by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩,
      by decide, hrun, obs⟩

theorem loser_payment_poolNet {d m p lp : Ptr} {s t : SvmState} {pay : UInt64}
    (f : Frame d m p lp) (run : creditMarketFromLoser d m pay s = .ok () t) :
    poolNet (Market.read t m) = poolNet (Market.read s m) + pay.toNat := by
  obtain ⟨_, mt, ctx, _, he, _, _⟩ := creditMarketFromLoser_spec f pay s t rfl rfl rfl rfl run
  have bound := (creditMarketFromLoser_bounds f pay s t rfl rfl rfl rfl run).1
  have hm := minU_toNat pay (Market.read s m).insFronted
  have hpay : (minU pay (Market.read s m).insFronted).toNat ≤ pay.toNat := by omega
  have hfront : (minU pay (Market.read s m).insFronted).toNat ≤ (Market.read s m).insFronted.toNat := by omega
  have hrem := u64_sub_toNat hpay
  rw [ctx.rm, he]
  simp only [poolNet, u64_sub_toNat hfront, u64_add_toNat (hrem ▸ bound), hrem]
  omega

theorem winner_realization_poolNet {d m p lp : Ptr} {s t : SvmState} {pos ret : UInt64}
    (f : Frame d m p lp) (sp : StackRoom s 8) (room : (Market.read s m).insFronted.toNat + pos.toNat < 2 ^ 64)
    (run : realizeWinnerPnl d m p pos s = .ok ret t) :
    poolNet (Market.read t m) = poolNet (Market.read s m) := by
  rcases realizeWinnerPnl_spec f pos ret s t rfl rfl rfl rfl sp run with
    ⟨_, ctx⟩ | ⟨_, hpos, _, mt, _, ctx, _, _, _, _, paid⟩
  · rw [ctx.rm]
  rw [ctx.rm]
  rcases paid with ⟨hpool, _, he, _⟩ | ⟨_, he, _⟩
  · have hR : pos.toNat ≤ (Market.read s m).realizedPool.toNat := Nat.le_trans hpos hpool
    simp only [he, poolNet, u64_sub_toNat hR, u64_sub_toNat hpos]
    omega
  · let fp := minU pos (Market.read s m).realizedPool
    have hm : fp.toNat = min pos.toNat (Market.read s m).realizedPool.toNat := minU_toNat _ _
    have hR : fp.toNat ≤ (Market.read s m).realizedPool.toNat := by omega
    have hrest := u64_sub_toNat (show fp.toNat ≤ pos.toNat by omega)
    have hF : (Market.read s m).insFronted.toNat + (pos - fp).toNat < 2 ^ 64 := by
      rw [hrest]
      omega
    dsimp only [fp] at hm hR hF hrest
    simp only [he, poolNet, u64_sub_toNat hR, u64_sub_toNat hpos, u64_add_toNat hF, hrest]
    omega

theorem settleAndRefreshLeg_preserves_of_covered_posting {d m p : Ptr} {idx slot rr : UInt64}
    {s t : SvmState} {ab : Bool} {xs ys : List Leg} {paid credited : Nat}
    (pf : PFrame d m p) (hi : idx.toNat < 8) (sp : StackRoom s (40 + 8 + 8))
    (sf : ∀ pp ls sa sb x, settleFirewallLoss d m p (legPtrAt p idx) pp ls ab sa = .ok x sb → sb.stackSp = sa.stackSp)
    (rwinner : ∀ pp sa sb x, StackRoom sa 8 → realizeWinnerPnl d m p pp sa = .ok x sb → StackStep sa sb 8)
    (run : settleAndRefreshLeg d m p idx slot ab s = .ok rr t)
    (h : MarketPnlSolvent (Market.read s m) (xs ++ [Leg.read s (legPtrAt p idx)] ++ ys))
    (fields : PositionFieldsUnchanged (Market.read s m) (Market.read t m))
    (side : (Leg.read t (legPtrAt p idx)).side = (Leg.read s (legPtrAt p idx)).side)
    (raw : (Leg.read t (legPtrAt p idx)).rawBasis = (Leg.read s (legPtrAt p idx)).rawBasis)
    (entry : (Leg.read t (legPtrAt p idx)).entryK.toNat =
      TypedChainComposition.kSideOf (Market.read t m) (Leg.read t (legPtrAt p idx)).side)
    (posting : poolNet (Market.read t m) - poolNet (Market.read s m) = (paid : Int) - credited)
    (coverage : ((paid : Int) - credited) * D_PNL ≥
      unrealLong (Market.read s m) [Leg.read s (legPtrAt p idx)] +
      unrealShort (Market.read s m) [Leg.read s (legPtrAt p idx)]) :
    MarketPnlSolvent (Market.read t m) (xs ++ [Leg.read t (legPtrAt p idx)] ++ ys) ∧
    bucketSum (Dex.read t d) = bucketSum (Dex.read s d) ∧
    (∀ j : UInt64, j.toNat < 8 → j ≠ idx → Leg.read t (legPtrAt p j) = Leg.read s (legPtrAt p j)) := by
  obtain ⟨⟨_, _, _, _, _, _, _, _, _, ctx, _, buckets, _⟩, _, other⟩ :=
    settleAndRefreshLeg_spec pf hi slot ab s t rr rfl rfl rfl rfl sp sf rwinner run
  exact ⟨kernel_settle_preserves_pnlSolvent h fields side raw entry posting coverage, ctx.rd ▸ buckets, other⟩

theorem active_closeLong_readback {p rawClose : UInt64} {s t : SvmState} (hp : SpanValid p Market.size)
    (sp : StackRoom s 8)
    (run : closeSingleLegSide p Market.oiLongOff Market.rawBasisLongOff Market.adlLongOff rawClose false s = .ok () t) :
    let m := Market.read s p
    m.oiLong = 0 ∧ rawClose.toNat ≤ m.rawBasisLong.toNat ∧
    ∃ adl, Market.read t p = { m with rawBasisLong := m.rawBasisLong - rawClose, adlLong := adl } ∧
      (m.rawBasisLong - rawClose).toNat * adl.toNat = 0 := by
  unfold closeSingleLegSide at run
  svm_peel_fast run
  simp only [Bool.not_false, ↓reduceIte] at run
  obtain ⟨_, s2, req, run⟩ := (bind_ok_iff _ _ _ _ _).mp run
  obtain ⟨hz, hs2⟩ := (require_ok_iff _ _ _ _ _).mp req
  rw [hs2] at run
  have hoi : (Market.read s p).oiLong = 0 := beq_iff_eq.mp hz
  obtain ⟨r', s1sub, sub, run⟩ := (bind_ok_iff _ _ _ _ _).mp run
  obtain ⟨hle, rfl, _, hs1⟩ := (checkedSub64_ok_iff _ _ _ _ _ _).mp sub
  rw [hs1] at run
  obtain ⟨_, middle, setRaw, run⟩ := (bind_ok_iff _ _ _ _ _).mp run
  obtain ⟨adl, s1, derive, hAdl⟩ := (bind_ok_iff _ _ _ _ _).mp run
  obtain ⟨hraw, _⟩ := Market.read_after_set_rawBasisLong _ _ _ _ hp setRaw
  have hsp : StackRoom middle 8 := by
    unfold StackRoom at sp ⊢
    rw [storeU64_sp setRaw]
    exact sp
  have step := (deriveAdlU64_spec hsp derive).2.2
  obtain ⟨hAdl', _⟩ := Market.read_after_set_adlLong _ _ _ _ hp hAdl
  have hoi' : (s.readU64 (p + Market.oiLongOff)).toNat ≤
      (s.readU64 (p + Market.rawBasisLongOff) - rawClose).toNat := by
    change (Market.read s p).oiLong.toNat ≤ _
    rw [hoi]
    exact Nat.zero_le _
  have hbound := deriveAdl_respects_raw hsp hoi' derive
  refine ⟨hoi, hle, adl, ?_, ?_⟩
  · rw [hAdl']
    have frame := step.2.1
    have eqM : Market.read s1 p = Market.read middle p := by svm_frame_close
    rw [eqM, hraw]
    rfl
  · change ((Market.read s p).rawBasisLong - rawClose).toNat * adl.toNat ≤
        (Market.read s p).oiLong.toNat * ADL_ONE.toNat at hbound
    rw [hoi] at hbound
    exact Nat.eq_zero_of_le_zero hbound

theorem bilateralReduceCore_checked_sides {m p q : Ptr} {i j qty redL redS slot : UInt64}
    {s t : SvmState} {requirePosRemEff : Bool} (sp : StackRoom s 16)
    (run : bilateralReduceCore m p q i j qty redL redS slot requirePosRemEff s = .ok () t) :
    let pre := Market.read s m
    let oiL := pre.oiLong - qty
    let oiS := pre.oiShort - qty
    let rawL := pre.rawBasisLong - redL
    let rawS := pre.rawBasisShort - redS
    (pre.oiLong = pre.oiShort → oiL = oiS) ∧ oiL.toNat ≤ rawL.toNat ∧ oiS.toNat ≤ rawS.toNat ∧
    ∃ (a b : UInt64) (sa sb : SvmState),
      deriveAdlU64 oiL rawL s = .ok a sa ∧ deriveAdlU64 oiS rawS sa = .ok b sb ∧
      rawL.toNat * a.toNat ≤ oiL.toNat * ADL_ONE.toNat ∧
      rawS.toNat * b.toNat ≤ oiS.toNat * ADL_ONE.toNat := by
  unfold bilateralReduceCore Market.get_oiLong Market.get_oiShort Market.get_rawBasisLong
    Market.get_rawBasisShort Leg.get_rawBasis at run
  dsimp only at run
  svm_peel_fast run
  have bounds : (Market.read s m).oiLong - qty ≤ (Market.read s m).rawBasisLong - redL ∧
      (Market.read s m).oiShort - qty ≤ (Market.read s m).rawBasisShort - redS := by assumption
  simp only [UInt64.le_iff_toNat_le] at bounds
  obtain ⟨a, sa, deriveL, run⟩ := (bind_ok_iff _ _ _ _ _).mp run
  obtain ⟨b, sb, deriveS, _⟩ := (bind_ok_iff _ _ _ _ _).mp run
  have spL := sp.mono (by decide : 8 ≤ 16)
  have spS := (deriveAdlU64_spec spL deriveL).2.2.1.room_after sp
  exact ⟨fun he => congrArg (· - qty) he, bounds.1, bounds.2, a, b, sa, sb, deriveL, deriveS,
    deriveAdl_respects_raw spL bounds.1 deriveL, deriveAdl_respects_raw spS bounds.2 deriveS⟩

theorem typed_chain_bounty_not_claimable_maxFront5000
    {prog dex key : Pubkey} {db : AccountDb} {keys : List Pubkey} {a : ChainAcct}
    {I0 SN S0 : Nat} (h : TypedMktPnlSolventInv prog dex db key keys)
    (ha : db.accts key = some a) (live : IsMktAcct prog a) (sameDex : (mktOf a).dex = dex)
    (active : (mktOf a).status = STATUS_ACTIVE) :
    let m := mktOf a
    let legs := marketLegs prog dex key db keys
    MktGlobalInv m → m.maxFrontBps.toNat ≤ 5000 →
    I0 * SN ≤ (m.insurance.toNat + m.insFronted.toNat) * S0 →
    m.insFronted.toNat * 10000 ≤ (m.insurance.toNat + m.insFronted.toNat) * m.maxFrontBps.toNat →
    I0 * SN ≤ 2 * m.insurance.toNat * S0 ∧
      (0 < m.insFronted.toNat → m.realizedPool = 0 ∧
        ((m.totalPosPnl.toNat : Int) + m.insFronted.toNat) * D_PNL ≤ unrealLong m legs + unrealShort m legs) ∧
      ((∀ l ∈ legs, l.side = SIDE_LONG → l.entryK = m.kLong) →
       (∀ l ∈ legs, l.side = SIDE_SHORT → l.entryK = m.kShort) →
        m.insFronted = 0 ∧ m.totalPosPnl.toNat ≤ m.realizedPool.toNat) :=
  typed_bounty_not_claimable_maxFront5000 (h.2.2 a ha live sameDex active)

theorem oracle_rounding_gap (oi raw deltaK : Nat) (hraw : 0 < raw) (hoi : oi ≤ raw) :
    winnerGainKNat oi raw deltaK ≤ loserLossKNat oi raw deltaK ∧
      loserLossKNat oi raw deltaK ≤ winnerGainKNat oi raw deltaK + 1 :=
  TypedAdlSafety.gain_le_loss_le_gain_add_one oi raw deltaK hraw hoi

end Percolator.Verify.TypedPnlSolvent
