/-
  Percolator.Verify.PureKernels
  Pure-Record Core DeFi Model & Conservation/Solvency Theorems (`[propext, Classical.choice, Quot.sound]`).
-/
import Percolator.Layout

namespace Percolator.Verify.PureKernels

open Percolator

/-! ### Pure Core Records -/

structure PureDex where
  version         : UInt8 := 2
  vaultBump       : UInt8 := 0
  decimals        : UInt8 := 6
  allowFreeze     : UInt8 := 0
  nextMarketId    : UInt64 := 0
  nextPortfolioId : UInt64 := 0
  vaultBalance    : UInt64 := 0
  totalCapital    : UInt64 := 0
  totalInsurance  : UInt64 := 0
  totalResidual   : UInt64 := 0
  totalRewards    : UInt64 := 0
  totalBuffer     : UInt64 := 0
  deriving Repr, DecidableEq

structure PureMarket where
  status             : UInt8 := STATUS_ACTIVE
  maxFrontBps        : UInt16 := 0
  marketId           : UInt64 := 0
  markPrice          : UInt64 := 0
  lastOracleSlot     : UInt64 := 0
  windDownSlot       : UInt64 := 0
  exitWindow         : UInt64 := 0
  maxStaleness       : UInt64 := 0
  imBps              : UInt64 := 0
  mmBps              : UInt64 := 0
  liqFeeBps          : UInt64 := 0
  tradeFeeBps        : UInt64 := 0
  maxMoveBps         : UInt64 := 0
  maxOi              : UInt64 := 0
  realizedPool       : UInt64 := 0
  insurance          : UInt64 := 0
  totalPosPnl        : UInt64 := 0
  oiLong             : UInt64 := 0
  oiShort            : UInt64 := 0
  rawBasisLong       : UInt64 := 0
  rawBasisShort      : UInt64 := 0
  adlLong            : UInt64 := ADL_ONE
  adlShort           : UInt64 := ADL_ONE
  kLong              : UInt64 := K_ZERO
  kShort             : UInt64 := K_ZERO
  resolvedNum        : UInt64 := 0
  resolvedDen        : UInt64 := 0
  activeLegs         : UInt64 := 0
  minMm              : UInt64 := 1
  rewardAccrued      : UInt64 := 0
  fundingCfg         : UInt64 := 0
  premiumEwma        : UInt64 := PREM_ZERO
  insFronted         : UInt64 := 0
  buffer             : UInt64 := 0
  cumFronted         : UInt64 := 0
  cumRepaid          : UInt64 := 0
  cumBadDebtPaid     : UInt64 := 0
  hasInsAuth         : Bool := false
  hasRewardRecipient : Bool := false
  hasBufferAuth      : Bool := false
  deriving Repr, DecidableEq

structure PurePflHdr where
  legCount      : UInt8 := 0
  portfolioId   : UInt64 := 0
  capital       : UInt64 := 0
  totalLockedMm : UInt64 := 0
  totalMm       : UInt64 := 0
  totalIm       : UInt64 := 0
  deriving Repr, DecidableEq

structure PureLeg where
  active          : UInt8 := 0
  side            : UInt8 := SIDE_FLAT
  bankruptMark    : UInt8 := 0
  postOracle      : UInt8 := 0
  marketId        : UInt64 := 0
  rawBasis        : UInt64 := 0
  entryK          : UInt64 := 0
  posPnl          : UInt64 := 0
  cachedMm        : UInt64 := 0
  cachedIm        : UInt64 := 0
  lastRefreshSlot : UInt64 := 0
  lockedMm        : UInt64 := 0
  deriving Repr, DecidableEq

structure PurePortfolio where
  hdr  : PurePflHdr
  legs : Fin 8 → PureLeg

/-! ### Arithmetic Helpers & `sum8` Algebra -/

def D_PNL : Nat := POS_SCALE.toNat * K_SCALE.toNat
@[inline] def checkedAdd64 (a b : UInt64) : Option UInt64 := let sum := a + b; if sum >= a then some sum else none
@[inline] def checkedSub64 (a b : UInt64) : Option UInt64 := if a >= b then some (a - b) else none
def mulDiv64 (a b denom : UInt64) : Option UInt64 :=
  if denom == 0 then none else let q := (a.toNat * b.toNat) / denom.toNat
    if q < 2 ^ 64 then some (UInt64.ofNat q) else none
def mulDiv64Ceil (a b denom : UInt64) : Option UInt64 :=
  if denom == 0 then none else if a == 0 || b == 0 then some 0
  else let q := (a.toNat * b.toNat + denom.toNat - 1) / denom.toNat
    if q < 2 ^ 64 then some (UInt64.ofNat q) else none
def mulDiv64Sat (a b denom : UInt64) : Option UInt64 :=
  if denom == 0 then none else some (UInt64.ofNat (min (2 ^ 64 - 1) ((a.toNat * b.toNat) / denom.toNat)))
def mulDiv64CeilSat (a b denom : UInt64) : Option UInt64 :=
  if denom == 0 then none else if a == 0 || b == 0 then some 0
  else some (UInt64.ofNat (min (2 ^ 64 - 1) ((a.toNat * b.toNat + denom.toNat - 1) / denom.toNat)))

private theorem checkedAdd64_some_lt {a b r : UInt64} (h : checkedAdd64 a b = some r) :
    a.toNat + b.toNat < 2 ^ 64 ∧ r.toNat = a.toNat + b.toNat := by
  unfold checkedAdd64 at h; dsimp only at h
  split at h
  · cases h
    have hle := UInt64.le_iff_toNat_le.mp ‹_›; rw [UInt64.toNat_add] at hle ⊢
    have := a.toNat_lt; have := b.toNat_lt
    by_cases hov : a.toNat + b.toNat < 2 ^ 64
    · exact ⟨hov, Nat.mod_eq_of_lt hov⟩
    · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at hle; omega
  · cases h
theorem checkedAdd64_some {a b r : UInt64} (h : checkedAdd64 a b = some r) :
    a.toNat + b.toNat < 2 ^ 64 ∧ r.toNat = a.toNat + b.toNat := checkedAdd64_some_lt h
theorem checkedAdd64_eq {a b r : UInt64} (h : checkedAdd64 a b = some r) : r = a + b := by
  unfold checkedAdd64 at h; dsimp only at h; split at h <;> simp_all
private theorem checkedAdd64_iff {a b r : UInt64} :
    checkedAdd64 a b = some r ↔ a.toNat + b.toNat < 2 ^ 64 ∧ r.toNat = a.toNat + b.toNat ∧ r = a + b :=
  ⟨fun h => ⟨(checkedAdd64_some h).1, (checkedAdd64_some h).2, checkedAdd64_eq h⟩, fun ⟨hlt, _, hr⟩ => by
    subst hr; simp [checkedAdd64, UInt64.le_iff_toNat_le, UInt64.toNat_add, Nat.mod_eq_of_lt hlt]⟩
theorem checkedSub64_some {a b r : UInt64} (h : checkedSub64 a b = some r) :
    b.toNat ≤ a.toNat ∧ r.toNat + b.toNat = a.toNat := by
  unfold checkedSub64 at h; split at h
  · cases h; have hle := UInt64.le_iff_toNat_le.mp ‹_›; exact ⟨hle, by rw [UInt64.toNat_sub_of_le a b hle]; omega⟩
  · cases h
theorem checkedSub64_eq {a b r : UInt64} (h : checkedSub64 a b = some r) : r = a - b := by
  unfold checkedSub64 at h; split at h <;> simp_all
private theorem checkedSub64_iff {a b r : UInt64} :
    checkedSub64 a b = some r ↔ b.toNat ≤ a.toNat ∧ r.toNat + b.toNat = a.toNat ∧ r = a - b :=
  ⟨fun h => ⟨(checkedSub64_some h).1, (checkedSub64_some h).2, checkedSub64_eq h⟩, fun ⟨hle, _, hr⟩ => by
    subst hr; simp [checkedSub64, UInt64.le_iff_toNat_le.mpr hle]⟩
theorem mulDiv64_some {a b d r : UInt64} (h : mulDiv64 a b d = some r) :
    0 < d.toNat ∧ r.toNat = (a.toNat * b.toNat) / d.toNat ∧ r.toNat * d.toNat ≤ a.toNat * b.toNat := by
  unfold mulDiv64 at h
  by_cases hd : d == 0
  · simp [hd] at h
  · simp only [hd, Bool.false_eq_true, ↓reduceIte] at h
    split at h
    · cases h; have hN : (UInt64.ofNat ((a.toNat * b.toNat) / d.toNat)).toNat = (a.toNat * b.toNat) / d.toNat := by
        rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt ‹_›]
      exact ⟨Nat.pos_of_ne_zero fun h0 => hd (beq_iff_eq.mpr (UInt64.toNat_inj.mp h0)),
        hN, by rw [hN]; exact Nat.div_mul_le_self _ _⟩
    · cases h

private theorem u64_lt_iff_nat {a b : UInt64} : a < b ↔ a.toNat < b.toNat := UInt64.lt_iff_toNat_lt
private theorem u64_not_lt {a b : UInt64} (h : ¬ a < b) : b.toNat ≤ a.toNat :=
  Nat.le_of_not_lt fun hc => h (u64_lt_iff_nat.mpr hc)
private theorem u64_sub_toNat {a b : UInt64} (h : b.toNat ≤ a.toNat) :
    (a - b).toNat = a.toNat - b.toNat := UInt64.toNat_sub_of_le a b h
private theorem u64_zero_toNat : (0 : UInt64).toNat = 0 := rfl
private theorem u64_min_toNat (a b : UInt64) : (if a < b then a else b).toNat = min a.toNat b.toNat := by
  by_cases h : a < b
  · simp [h, Nat.le_of_lt (u64_lt_iff_nat.mp h)]
  · simp [h, u64_not_lt h]
private theorem u64_sub_min_toNat (a b : UInt64) :
    (a - if a < b then a else b).toNat = a.toNat - min a.toNat b.toNat := by
  rw [u64_sub_toNat (u64_min_toNat a b ▸ Nat.min_le_left _ _), u64_min_toNat]
private theorem u64_add_wrapping_repay {f r c rep : UInt64} (h : f + r = c) : (f - rep) + (r + rep) = c := by
  apply UInt64.toBitVec_inj.mp; simp only [UInt64.toBitVec_add, UInt64.toBitVec_sub, ← congrArg UInt64.toBitVec h]
  rw [BitVec.add_comm r.toBitVec rep.toBitVec, ← BitVec.add_assoc, BitVec.sub_add_cancel]
private theorem u64_add_wrapping_front {f r c d : UInt64} (h : f + r = c) : (f + d) + r = c + d := by
  apply UInt64.toBitVec_inj.mp; simp only [UInt64.toBitVec_add, ← congrArg UInt64.toBitVec h]
  rw [BitVec.add_assoc, BitVec.add_comm d.toBitVec r.toBitVec, ← BitVec.add_assoc]
private theorem opt_bind_eq_some {α β : Type} {x : Option α} {f : α → Option β} {r : β} :
    (x >>= f) = some r ↔ ∃ a, x = some a ∧ f a = some r := Option.bind_eq_some_iff
private theorem guard_opt {α : Type} {c : Bool} {k : Option α} {r : α}
    (h : (if c = true then none else k) = some r) : k = some r := by cases c <;> simp_all

def sum8 (f : Fin 8 → Nat) : Nat := f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6 + f 7
theorem sum8_ge_elem (f : Fin 8 → Nat) (k : Fin 8) : f k ≤ sum8 f := by
  rcases k with ⟨_ | _ | _ | _ | _ | _ | _ | _ | v, hv⟩ <;> first | omega | (simp [sum8] <;> omega)
theorem sum8_update (f : Fin 8 → Nat) (k : Fin 8) (v : Nat) :
    sum8 (fun i => if i == k then v else f i) + f k = sum8 f + v := by
  rcases k with ⟨_ | _ | _ | _ | _ | _ | _ | _ | n, hn⟩ <;>
    first | omega | (simp (config := {decide := true}) [sum8] <;> omega)
private theorem sum8_update_leg (legs : Fin 8 → PureLeg) (slotIdx : Fin 8) (newLeg : PureLeg)
    (proj : PureLeg → Nat) (tot : Nat)
    (hTot : tot + proj (legs slotIdx) = sum8 (fun i => proj (legs i)) + proj newLeg) :
    tot = sum8 (fun i => proj (if i == slotIdx then newLeg else legs i)) := by
  have := sum8_update (fun i => proj (legs i)) slotIdx (proj newLeg)
  rw [show (fun i => proj (if i == slotIdx then newLeg else legs i)) =
    (fun i => if i == slotIdx then proj newLeg else proj (legs i)) from
    funext fun i => by by_cases hi : (i == slotIdx) = true <;> simp [hi]]; omega

/-! ### Canonical Pure Invariants -/

def PureDex.bucketConserved (d : PureDex) : Prop :=
  d.totalCapital.toNat + d.totalInsurance.toNat + d.totalResidual.toNat +
    d.totalRewards.toNat + d.totalBuffer.toNat = d.vaultBalance.toNat
def PureMarket.pnlSolvent (m : PureMarket) (unrealNet : Int := 0) : Prop :=
  (m.realizedPool.toNat : Int) * D_PNL + unrealNet ≥ ((m.totalPosPnl.toNat : Int) + m.insFronted.toNat) * D_PNL
theorem PureMarket.pnlSolvent_iff_settled {m : PureMarket} :
    m.pnlSolvent ↔ m.totalPosPnl.toNat + m.insFronted.toNat ≤ m.realizedPool.toNat := by
  unfold PureMarket.pnlSolvent; have hD : (0 : Int) < D_PNL := by unfold D_PNL; decide
  constructor <;> intro h
  · exact_mod_cast Int.le_of_mul_le_mul_right (by rw [Int.natCast_add]; omega :
      ((m.totalPosPnl.toNat + m.insFronted.toNat : Nat) : Int) * D_PNL ≤ (m.realizedPool.toNat : Int) * D_PNL) hD
  · have := Int.mul_le_mul_of_nonneg_right (Int.ofNat_le.mpr h) (Int.le_of_lt hD); rw [Int.natCast_add] at this; omega
theorem PureMarket.pnlSolvent_implies_le_realized_plus_fronted {m : PureMarket}
    (h : m.pnlSolvent) : m.totalPosPnl.toNat ≤ m.realizedPool.toNat + m.insFronted.toNat := by
  have := PureMarket.pnlSolvent_iff_settled.mp h; omega
def PureMarket.potMutex (m : PureMarket) : Prop := m.realizedPool = 0 ∨ m.insFronted = 0
def PureMarket.maxFrontValid (m : PureMarket) : Prop :=
  m.maxFrontBps.toNat ≤ BPS_DEN.toNat ∧ (m.maxFrontBps = 0 → m.insFronted = 0)
def PureMarket.frontCounterInv (m : PureMarket) : Prop :=
  (m.status = STATUS_ACTIVE ∨ m.status = STATUS_WINDDOWN) → m.insFronted + m.cumRepaid = m.cumFronted
def PureMarket.frontNavBounded (m : PureMarket) : Prop :=
  m.maxFrontBps.toNat = BPS_DEN.toNat ∨
  m.insFronted.toNat * BPS_DEN.toNat ≤ (m.insurance.toNat + m.insFronted.toNat) * m.maxFrontBps.toNat
def PureMarket.resolvedFair (m : PureMarket) : Prop :=
  m.status = STATUS_RESOLVED →
  m.resolvedNum.toNat = min m.realizedPool.toNat m.totalPosPnl.toNat ∧ m.resolvedDen = m.totalPosPnl
def PureMarket.resolvedSolvent (m : PureMarket) : Prop :=
  m.status = STATUS_RESOLVED →
  m.resolvedNum.toNat ≤ m.resolvedDen.toNat ∧ m.totalPosPnl.toNat ≤ m.resolvedDen.toNat ∧
  m.totalPosPnl.toNat * m.resolvedNum.toNat ≤ m.realizedPool.toNat * m.resolvedDen.toNat
def PurePortfolio.mmTotalsExact (p : PurePortfolio) : Prop :=
  p.hdr.totalLockedMm.toNat = sum8 (fun i => (p.legs i).lockedMm.toNat) ∧
  p.hdr.totalMm.toNat       = sum8 (fun i => (p.legs i).cachedMm.toNat) ∧
  p.hdr.totalIm.toNat       = sum8 (fun i => (p.legs i).cachedIm.toNat)
def PurePortfolio.totalCap (p : PurePortfolio) : Nat := p.hdr.capital.toNat + p.hdr.totalLockedMm.toNat

/-! ### Pure Accounting & Risk Kernels -/

def pureComputeMarginReq (effQty markPrice bps : UInt64) : Option UInt64 :=
  if effQty == 0 then some 0
  else do let notional ← mulDiv64Ceil effQty markPrice POS_SCALE; mulDiv64Ceil notional bps BPS_DEN
def pureComputeMarginWithFloor (effQty markPrice bps floor : UInt64) : Option UInt64 :=
  if effQty == 0 then some 0
  else do let r ← pureComputeMarginReq effQty markPrice bps; pure (if r < floor then floor else r)
def pureLegEffectiveQty (m : PureMarket) (leg : PureLeg) : Option UInt64 :=
  if leg.side == SIDE_FLAT || leg.rawBasis == 0 then some 0
  else mulDiv64 leg.rawBasis (if leg.side == SIDE_LONG then m.adlLong else m.adlShort) ADL_ONE

def rebalanceLockedMm (hdr : PurePflHdr) (oldLock newMm : UInt64) : Option (UInt64 × UInt64 × UInt64) :=
  if oldLock > newMm then do
    let rel := oldLock - newMm; let tl ← checkedSub64 hdr.totalLockedMm rel
    let cap ← checkedAdd64 hdr.capital rel; pure (cap, tl, newMm)
  else if newMm > oldLock then
    let topUp := if newMm - oldLock < hdr.capital then newMm - oldLock else hdr.capital
    if topUp > 0 then do
      let tl ← checkedAdd64 hdr.totalLockedMm topUp; pure (hdr.capital - topUp, tl, oldLock + topUp)
    else pure (hdr.capital, hdr.totalLockedMm, oldLock)
  else pure (hdr.capital, hdr.totalLockedMm, oldLock)

def pureSyncLegMargins (m : PureMarket) (p : PurePortfolio) (slotIdx : Fin 8) (curSlot : UInt64) :
    Option PurePortfolio := do
  let leg := p.legs slotIdx; let eff ← pureLegEffectiveQty m leg
  let newMm0 ← pureComputeMarginWithFloor eff m.markPrice m.mmBps m.minMm
  let newIm0 ← pureComputeMarginWithFloor eff m.markPrice m.imBps m.minMm
  let isAct := leg.side != SIDE_FLAT && leg.rawBasis > 0
  let newMm := if isAct && newMm0 < m.minMm then m.minMm else newMm0
  let newIm := if isAct && newIm0 < m.minMm then m.minMm else newIm0
  let baseMm := if p.hdr.totalMm >= leg.cachedMm then p.hdr.totalMm - leg.cachedMm else 0
  let baseIm := if p.hdr.totalIm >= leg.cachedIm then p.hdr.totalIm - leg.cachedIm else 0
  let newTotMm ← checkedAdd64 baseMm newMm; let newTotIm ← checkedAdd64 baseIm newIm
  let (newCap, newTotLock, newLock) ← rebalanceLockedMm p.hdr leg.lockedMm newMm
  let leg' : PureLeg := { leg with
    cachedMm := newMm, cachedIm := newIm, lastRefreshSlot := curSlot, bankruptMark := 0,
    postOracle := if m.lastOracleSlot == curSlot then 1 else 0, lockedMm := newLock }
  let hdr' : PurePflHdr := { p.hdr with
    capital := newCap, totalLockedMm := newTotLock, totalMm := newTotMm, totalIm := newTotIm }
  pure { hdr := hdr', legs := fun i => if i == slotIdx then leg' else p.legs i }

def creditRepayFronted (d : PureDex) (m : PureMarket) (repay : UInt64) : Option (PureDex × PureMarket) :=
  if repay == 0 then pure (d, m) else do
    let f' ← checkedSub64 m.insFronted repay; let mi' ← checkedAdd64 m.insurance repay
    let di' ← checkedAdd64 d.totalInsurance repay
    pure ({ d with totalInsurance := di' },
          { m with insFronted := f', insurance := mi', cumRepaid := m.cumRepaid + repay })

def creditToRealized (d : PureDex) (m : PureMarket) (toR : UInt64) : Option (PureDex × PureMarket) :=
  if toR == 0 then pure (d, m) else do
    let mr' ← checkedAdd64 m.realizedPool toR; let dr' ← checkedAdd64 d.totalResidual toR
    pure ({ d with totalResidual := dr' }, { m with realizedPool := mr' })

def pureCreditMarketFromLoser (d : PureDex) (m : PureMarket) (capDeb : UInt64) : Option (PureDex × PureMarket) := do
  let repay := if capDeb < m.insFronted then capDeb else m.insFronted
  let (d1, m1) ← creditRepayFronted d m repay; creditToRealized d1 m1 (capDeb - repay)

def debitRealizedForPnl (d : PureDex) (m : PureMarket) (fromR : UInt64) : Option (PureDex × PureMarket) :=
  if fromR == 0 then pure (d, m) else do
    let mr' ← checkedSub64 m.realizedPool fromR; let dr' ← checkedSub64 d.totalResidual fromR
    pure ({ d with totalResidual := dr' }, { m with realizedPool := mr' })

def frontInsForPnl (d : PureDex) (m : PureMarket) (fromIns : UInt64) : Option (PureDex × PureMarket) :=
  if fromIns == 0 then pure (d, m) else do
    let mi' ← checkedSub64 m.insurance fromIns; let di' ← checkedSub64 d.totalInsurance fromIns
    let mf' ← checkedAdd64 m.insFronted fromIns
    pure ({ d with totalInsurance := di' },
          { m with insurance := mi', insFronted := mf', cumFronted := m.cumFronted + fromIns })

def pureRealizeFrontedPnl (d : PureDex) (m : PureMarket) (p : PurePortfolio)
    (posPnl rPool totPnl availIns : UInt64) : Option (PureDex × PureMarket × PurePortfolio × UInt64) := do
  let totAvail ← checkedAdd64 rPool availIns
  if totAvail >= totPnl && posPnl <= totPnl then do
    let fromR := if posPnl < rPool then posPnl else rPool
    let (d1, m1) ← debitRealizedForPnl d m fromR; let (d2, m2) ← frontInsForPnl d1 m1 (posPnl - fromR)
    let pc' ← checkedAdd64 p.hdr.capital posPnl; let dc' ← checkedAdd64 d2.totalCapital posPnl
    let mp' ← checkedSub64 m2.totalPosPnl posPnl
    pure ({ d2 with totalCapital := dc' }, { m2 with totalPosPnl := mp' },
          { p with hdr := { p.hdr with capital := pc' } }, 0)
  else pure (d, m, p, posPnl)

def calcCapIns (m : PureMarket) (nav : UInt64) : Option UInt64 :=
  if m.maxFrontBps.toUInt64 == BPS_DEN then pure nav else mulDiv64 nav m.maxFrontBps.toUInt64 BPS_DEN

def pureRealizeWinnerPnl (d : PureDex) (m : PureMarket) (p : PurePortfolio) (posPnl : UInt64) :
    Option (PureDex × PureMarket × PurePortfolio × UInt64) :=
  if posPnl == 0 then pure (d, m, p, 0) else if m.status != STATUS_ACTIVE then pure (d, m, p, posPnl)
  else if m.realizedPool >= m.totalPosPnl && m.totalPosPnl > 0 then do
    let mr' ← checkedSub64 m.realizedPool posPnl; let dr' ← checkedSub64 d.totalResidual posPnl
    let pc' ← checkedAdd64 p.hdr.capital posPnl; let dc' ← checkedAdd64 d.totalCapital posPnl
    let mp' ← checkedSub64 m.totalPosPnl posPnl
    pure ({ d with totalResidual := dr', totalCapital := dc' },
          { m with realizedPool := mr', totalPosPnl := mp' }, { p with hdr := { p.hdr with capital := pc' } }, 0)
  else if m.maxFrontBps > 0 && m.totalPosPnl > 0 then do
    let nav ← checkedAdd64 m.insurance m.insFronted; let capIns ← calcCapIns m nav
    let availIns := if capIns > m.insFronted then
      (if capIns - m.insFronted < m.insurance then capIns - m.insFronted else m.insurance) else 0
    pureRealizeFrontedPnl d m p posPnl m.realizedPool m.totalPosPnl availIns
  else pure (d, m, p, posPnl)

def pureWriteOffShortfall (d : PureDex) (m : PureMarket) (sf : UInt64)
    (allowBankrupt : Bool := true) : Option (PureDex × PureMarket × UInt64) :=
  if sf == 0 then pure (d, m, 0) else if !allowBankrupt then none else
    let c := if sf < m.buffer then sf else m.buffer
    if c > 0 then do
      let mb' ← checkedSub64 m.buffer c; let db' ← checkedSub64 d.totalBuffer c
      let (d2, m2) ← pureCreditMarketFromLoser { d with totalBuffer := db' }
        { m with buffer := mb', cumBadDebtPaid := m.cumBadDebtPaid + c } c
      pure (d2, m2, sf)
    else pure (d, m, sf)

def burnPosPnl (m : PureMarket) (pnlBurned : UInt64) : Option PureMarket :=
  if pnlBurned == 0 then pure m else do
    let mp' ← checkedSub64 m.totalPosPnl pnlBurned; pure { m with totalPosPnl := mp' }

def debitLegLockedMm (p : PurePortfolio) (slotIdx : Fin 8) (lockDeb : UInt64) : Option PurePortfolio :=
  if lockDeb == 0 then pure p else do
    let tl' ← checkedSub64 p.hdr.totalLockedMm lockDeb
    let leg' := { p.legs slotIdx with lockedMm := (p.legs slotIdx).lockedMm - lockDeb }
    pure { hdr := { p.hdr with totalLockedMm := tl' }, legs := fun i => if i == slotIdx then leg' else p.legs i }

def debitCapCreditMarket (d : PureDex) (m : PureMarket) (capDeb : UInt64) : Option (PureDex × PureMarket) :=
  if capDeb == 0 then pure (d, m) else do
    let dc' ← checkedSub64 d.totalCapital capDeb; pureCreditMarketFromLoser { d with totalCapital := dc' } m capDeb

def pureSettleFirewallLoss (d : PureDex) (m : PureMarket) (p : PurePortfolio)
    (slotIdx : Fin 8) (posPnl loss : UInt64) (allowBankrupt : Bool) :
    Option (PureDex × PureMarket × PurePortfolio × UInt64 × UInt64) := do
  let pnlBurned := if loss < posPnl then loss else posPnl; let m1 ← burnPosPnl m pnlBurned
  let rem1 := loss - pnlBurned; let freeDeb := if rem1 < p.hdr.capital then rem1 else p.hdr.capital
  let p1 := if freeDeb > 0 then { p with hdr := { p.hdr with capital := p.hdr.capital - freeDeb } } else p
  let rem2 := rem1 - freeDeb
  let lockDeb := if rem2 < (p1.legs slotIdx).lockedMm then rem2 else (p1.legs slotIdx).lockedMm
  let p2 ← debitLegLockedMm p1 slotIdx lockDeb
  let (d2, m2, sf) ← pureWriteOffShortfall d m1 (rem2 - lockDeb) allowBankrupt
  let (d3, m3) ← debitCapCreditMarket d2 m2 (freeDeb + lockDeb); pure (d3, m3, p2, posPnl - pnlBurned, sf)

def pureCreditSatGain (m : PureMarket) (posPnl rawGain : UInt64) : PureMarket × UInt64 :=
  let room := min (0xFFFFFFFFFFFFFFFF - posPnl) (0xFFFFFFFFFFFFFFFF - m.totalPosPnl)
  let gain := if rawGain < room then rawGain else room
  ({ m with totalPosPnl := m.totalPosPnl + gain }, posPnl + gain)

def pureSettleLegSide (d : PureDex) (m : PureMarket) (p : PurePortfolio)
    (slotIdx : Fin 8) (allowBankrupt : Bool) :
    Option (PureDex × PureMarket × PurePortfolio × UInt64 × UInt64) :=
  let leg := p.legs slotIdx
  if leg.side == SIDE_FLAT || leg.rawBasis == 0 then pure (d, m, p, leg.posPnl, 0)
  else
    let kSide := if leg.side == SIDE_LONG then m.kLong else m.kShort
    let updK := fun (p0 : PurePortfolio) =>
      { p0 with legs := fun i => if i == slotIdx then { p0.legs slotIdx with entryK := kSide } else p0.legs i }
    if kSide > leg.entryK then do
      let rawGain ← mulDiv64Sat leg.rawBasis (kSide - leg.entryK) (POS_SCALE * K_SCALE)
      let (m1, pp1) := pureCreditSatGain m leg.posPnl rawGain; pure (d, m1, updK p, pp1, 0)
    else if leg.entryK > kSide then do
      let loss ← mulDiv64CeilSat leg.rawBasis (leg.entryK - kSide) (POS_SCALE * K_SCALE)
      let (d1, m1, p1, pp1, sf1) ← pureSettleFirewallLoss d m p slotIdx leg.posPnl loss allowBankrupt
      let m2 := if sf1 > 0 && m1.status == STATUS_ACTIVE && m1.buffer == 0
                then { m1 with status := STATUS_WINDDOWN } else m1
      pure (d1, m2, updK p1, pp1, sf1)
    else pure (d, m, updK p, leg.posPnl, 0)

def pureSettleAndRefreshLeg (d : PureDex) (m : PureMarket) (p : PurePortfolio)
    (slotIdx : Fin 8) (curSlot : UInt64) (allowBankrupt : Bool := true) :
    Option (PureDex × PureMarket × PurePortfolio × UInt64) := do
  let (d1, m1, p1, pp1, sf1) ← pureSettleLegSide d m p slotIdx allowBankrupt
  let (d2, m2, p2, pp2) ← pureRealizeWinnerPnl d1 m1 p1 pp1
  let p3 := { p2 with legs := fun i => if i == slotIdx then { p2.legs slotIdx with posPnl := pp2 } else p2.legs i }
  let p4 ← pureSyncLegMargins m2 p3 slotIdx curSlot; pure (d2, m2, p4, sf1)

def pureDepositCollateral (d : PureDex) (p : PurePortfolio) (amount : UInt64) : Option (PureDex × PurePortfolio) :=
  if amount == 0 then none else do
    let vb' ← checkedAdd64 d.vaultBalance amount; let dc' ← checkedAdd64 d.totalCapital amount
    let pc' ← checkedAdd64 p.hdr.capital amount
    pure ({ d with vaultBalance := vb', totalCapital := dc' }, { p with hdr := { p.hdr with capital := pc' } })

def pureWithdrawCollateral (d : PureDex) (p : PurePortfolio) (amount : UInt64) : Option (PureDex × PurePortfolio) :=
  if amount == 0 then none else do
    let remFree ← checkedSub64 p.hdr.capital amount; let totCap ← checkedAdd64 remFree p.hdr.totalLockedMm
    if totCap >= p.hdr.totalIm then do
      let dc' ← checkedSub64 d.totalCapital amount; let vb' ← checkedSub64 d.vaultBalance amount
      pure ({ d with totalCapital := dc', vaultBalance := vb' }, { p with hdr := { p.hdr with capital := remFree } })
    else none

def pureDepositInsurance (d : PureDex) (m : PureMarket) (amount : UInt64) : Option (PureDex × PureMarket) :=
  if (m.status != STATUS_ACTIVE && m.status != STATUS_WINDDOWN) || amount == 0 then none else do
    let mi' ← checkedAdd64 m.insurance amount; let di' ← checkedAdd64 d.totalInsurance amount
    let vb' ← checkedAdd64 d.vaultBalance amount
    pure ({ d with totalInsurance := di', vaultBalance := vb' }, { m with insurance := mi' })

def pureWithdrawInsurance (d : PureDex) (m : PureMarket) (amount : UInt64) : Option (PureDex × PureMarket) :=
  if !m.hasInsAuth || amount == 0 || amount > m.insurance then none else do
    let mi' ← checkedSub64 m.insurance amount; let di' ← checkedSub64 d.totalInsurance amount
    let vb' ← checkedSub64 d.vaultBalance amount
    pure ({ d with totalInsurance := di', vaultBalance := vb' }, { m with insurance := mi' })

def pureDepositBuffer (d : PureDex) (m : PureMarket) (amount : UInt64) : Option (PureDex × PureMarket) :=
  if (m.status != STATUS_ACTIVE && m.status != STATUS_WINDDOWN) || amount == 0 then none else do
    let mb' ← checkedAdd64 m.buffer amount; let db' ← checkedAdd64 d.totalBuffer amount
    let vb' ← checkedAdd64 d.vaultBalance amount
    pure ({ d with totalBuffer := db', vaultBalance := vb' }, { m with buffer := mb' })

def pureWithdrawBuffer (d : PureDex) (m : PureMarket) (amount : UInt64) : Option (PureDex × PureMarket) :=
  if !m.hasBufferAuth || amount == 0 || amount > m.buffer then none else do
    let mb' ← checkedSub64 m.buffer amount; let db' ← checkedSub64 d.totalBuffer amount
    let vb' ← checkedSub64 d.vaultBalance amount
    pure ({ d with totalBuffer := db', vaultBalance := vb' }, { m with buffer := mb' })

def pureClaimReward (d : PureDex) (m : PureMarket) (reqAmt : UInt64) : Option (PureDex × PureMarket) :=
  if !m.hasRewardRecipient then none else
    let claimAmt := if reqAmt == 0 then m.rewardAccrued else reqAmt
    if claimAmt == 0 || claimAmt > m.rewardAccrued then none else do
      let mf' ← checkedSub64 m.rewardAccrued claimAmt; let df' ← checkedSub64 d.totalRewards claimAmt
      let vb' ← checkedSub64 d.vaultBalance claimAmt
      pure ({ d with totalRewards := df', vaultBalance := vb' }, { m with rewardAccrued := mf' })

inductive VaultBucket | collateral | insurance | buffer | reward deriving Repr, DecidableEq

def pureVaultDeposit (b : VaultBucket) (d : PureDex) (m : PureMarket) (p : PurePortfolio)
    (amount : UInt64) : Option (PureDex × PureMarket × PurePortfolio) :=
  match b with
  | .collateral => (pureDepositCollateral d p amount).map fun (d', p') => (d', m, p')
  | .insurance  => (pureDepositInsurance d m amount).map fun (d', m') => (d', m', p)
  | .buffer     => (pureDepositBuffer d m amount).map fun (d', m') => (d', m', p)
  | .reward     => none

def pureVaultWithdraw (b : VaultBucket) (d : PureDex) (m : PureMarket) (p : PurePortfolio)
    (amount : UInt64) : Option (PureDex × PureMarket × PurePortfolio) :=
  match b with
  | .collateral => (pureWithdrawCollateral d p amount).map fun (d', p') => (d', m, p')
  | .insurance  => (pureWithdrawInsurance d m amount).map fun (d', m') => (d', m', p)
  | .buffer     => (pureWithdrawBuffer d m amount).map fun (d', m') => (d', m', p)
  | .reward     => (pureClaimReward d m amount).map fun (d', m') => (d', m', p)

def sweepDustPool (d : PureDex) (m : PureMarket) : Option (PureDex × PureMarket) :=
  if m.realizedPool == 0 then pure (d, m) else do
    let dust := m.realizedPool; let dr' ← checkedSub64 d.totalResidual dust
    if m.hasInsAuth || !m.hasRewardRecipient then do
      let mi' ← checkedAdd64 m.insurance dust; let di' ← checkedAdd64 d.totalInsurance dust
      pure ({ d with totalResidual := dr', totalInsurance := di' }, { m with realizedPool := 0, insurance := mi' })
    else do
      let mf' ← checkedAdd64 m.rewardAccrued dust; let df' ← checkedAdd64 d.totalRewards dust
      pure ({ d with totalResidual := dr', totalRewards := df' }, { m with realizedPool := 0, rewardAccrued := mf' })

def sweepOrphanIns (d : PureDex) (m : PureMarket) : Option (PureDex × PureMarket) :=
  if !m.hasInsAuth && m.hasRewardRecipient && m.insurance > 0 then do
    let di' ← checkedSub64 d.totalInsurance m.insurance
    let mf' ← checkedAdd64 m.rewardAccrued m.insurance; let df' ← checkedAdd64 d.totalRewards m.insurance
    pure ({ d with totalInsurance := di', totalRewards := df' }, { m with insurance := 0, rewardAccrued := mf' })
  else pure (d, m)

def sweepOrphanBuf (d : PureDex) (m : PureMarket) : Option (PureDex × PureMarket) :=
  if !m.hasBufferAuth && m.buffer > 0 then
    if m.hasRewardRecipient then do
      let db' ← checkedSub64 d.totalBuffer m.buffer
      let mf' ← checkedAdd64 m.rewardAccrued m.buffer; let df' ← checkedAdd64 d.totalRewards m.buffer
      pure ({ d with totalBuffer := db', totalRewards := df' }, { m with buffer := 0, rewardAccrued := mf' })
    else if m.hasInsAuth then do
      let db' ← checkedSub64 d.totalBuffer m.buffer
      let mi' ← checkedAdd64 m.insurance m.buffer; let di' ← checkedAdd64 d.totalInsurance m.buffer
      pure ({ d with totalBuffer := db', totalInsurance := di' }, { m with buffer := 0, insurance := mi' })
    else pure (d, m)
  else pure (d, m)

def pureSweepResolvedDust (d : PureDex) (m : PureMarket) : Option (PureDex × PureMarket) :=
  if m.totalPosPnl != 0 then pure (d, m) else do
    let (d1, m1) ← sweepDustPool d m
    if m1.status == STATUS_RESOLVED then do
      let (d2, m2) ← sweepOrphanIns d1 { m1 with insFronted := 0 }; sweepOrphanBuf d2 m2
    else pure (d1, m1)

def pureResolveMarket (d : PureDex) (m : PureMarket) : Option (PureDex × PureMarket) :=
  if m.status != STATUS_WINDDOWN then none
  else if m.oiLong != 0 || m.oiShort != 0 || m.rawBasisLong != 0 ||
          m.rawBasisShort != 0 || m.activeLegs != 0 then none
  else pureSweepResolvedDust d { m with
    resolvedNum := if m.realizedPool < m.totalPosPnl then m.realizedPool else m.totalPosPnl,
    resolvedDen := m.totalPosPnl, status := STATUS_RESOLVED, insFronted := 0 }

def claimResolvedAmt (m : PureMarket) (posPnl : UInt64) : Option UInt64 :=
  if m.resolvedDen == 0 || posPnl == 0 then pure 0 else mulDiv64 posPnl m.resolvedNum m.resolvedDen

def claimResolvedPay (d : PureDex) (m : PureMarket) (p : PurePortfolio) (pay : UInt64) :
    Option (PureDex × PureMarket × PurePortfolio) :=
  if pay == 0 then pure (d, m, p) else do
    let mr' ← checkedSub64 m.realizedPool pay; let dr' ← checkedSub64 d.totalResidual pay
    let pc' ← checkedAdd64 p.hdr.capital pay; let dc' ← checkedAdd64 d.totalCapital pay
    pure ({ d with totalResidual := dr', totalCapital := dc' }, { m with realizedPool := mr' },
          { p with hdr := { p.hdr with capital := pc' } })

def pureClaimResolved (d : PureDex) (m : PureMarket) (p : PurePortfolio) (slotIdx : Fin 8) :
    Option (PureDex × PureMarket × PurePortfolio × UInt64) :=
  if m.status != STATUS_RESOLVED then none
  else let leg := p.legs slotIdx
    if leg.active == 0 || leg.marketId != m.marketId || leg.side != SIDE_FLAT || leg.rawBasis != 0 then none
    else do
      let pay ← claimResolvedAmt m leg.posPnl; let (d1, m1, p1) ← claimResolvedPay d m p pay
      let m2 ← burnPosPnl m1 leg.posPnl
      let leg1 : PureLeg := if leg.lockedMm == 0 then {} else { leg with posPnl := 0 }
      let p2 := { p1 with legs := fun i => if i == slotIdx then leg1 else p1.legs i }
      let (d3, m3) ← pureSweepResolvedDust d1 m2; pure (d3, m3, p2, pay)

/-! ### Machine-Checked Conservation, Solvency & Firewall Theorems -/

local macro "peel_opt" : tactic =>
  `(tactic| simp only [opt_bind_eq_some, Option.pure_def, Option.some.injEq, Prod.mk.injEq,
    Prod.exists, checkedAdd64_iff, checkedSub64_iff] at *)
local macro "bucket_omega" : tactic =>
  `(tactic| (unfold PureDex.bucketConserved at *; dsimp only at *; omega))

private abbrev MktInvT (d d' : PureDex) (m m' : PureMarket) : Prop :=
  (d.bucketConserved → d'.bucketConserved) ∧ (m.pnlSolvent → m'.pnlSolvent) ∧
  (m.potMutex → m'.potMutex) ∧ (m.maxFrontValid → m'.maxFrontValid) ∧ (m.frontCounterInv → m'.frontCounterInv)

private theorem MktInvT.refl {d : PureDex} {m : PureMarket} : MktInvT d d m m := ⟨id, id, id, id, id⟩

private theorem MktInvT.trans {d1 d2 d3 : PureDex} {m1 m2 m3 : PureMarket}
    (h1 : MktInvT d1 d2 m1 m2) (h2 : MktInvT d2 d3 m2 m3) : MktInvT d1 d3 m1 m3 :=
  ⟨fun h => h2.1 (h1.1 h), fun h => h2.2.1 (h1.2.1 h), fun h => h2.2.2.1 (h1.2.2.1 h),
   fun h => h2.2.2.2.1 (h1.2.2.2.1 h), fun h => h2.2.2.2.2 (h1.2.2.2.2 h)⟩

private theorem mkt_vault_inv {d d' : PureDex} {m m' : PureMarket}
    (hc : d.bucketConserved → d'.bucketConserved)
    (hp : m'.totalPosPnl = m.totalPosPnl := by rfl) (hf : m'.insFronted = m.insFronted := by rfl)
    (hr : m'.realizedPool = m.realizedPool := by rfl) (hm : m'.maxFrontBps = m.maxFrontBps := by rfl)
    (hs : m'.status = m.status := by rfl) (hcf : m'.cumFronted = m.cumFronted := by rfl)
    (hcr : m'.cumRepaid = m.cumRepaid := by rfl) : MktInvT d d' m m' :=
  ⟨hc, fun hS => by rw [PureMarket.pnlSolvent_iff_settled] at hS ⊢; rw [hp, hf, hr]; exact hS,
   fun hPM => by unfold PureMarket.potMutex at hPM ⊢; rw [hr, hf]; exact hPM,
   fun ⟨h1, h2⟩ => by unfold PureMarket.maxFrontValid; rw [hm, hf]; exact ⟨h1, h2⟩,
   fun hFC hSt => by unfold PureMarket.frontCounterInv at hFC; rw [hf, hcr, hcf]; exact hFC (hs ▸ hSt)⟩

private theorem rebalanceLockedMm_spec {hdr : PurePflHdr} {oldLock newMm newCap newTotLock newLock : UInt64}
    (hOk : rebalanceLockedMm hdr oldLock newMm = some (newCap, newTotLock, newLock)) :
    newTotLock.toNat + oldLock.toNat = hdr.totalLockedMm.toNat + newLock.toNat ∧
    newCap.toNat + newTotLock.toNat = hdr.capital.toNat + hdr.totalLockedMm.toNat := by
  unfold rebalanceLockedMm at hOk
  by_cases h1 : newMm < oldLock <;> simp only [h1, ↓reduceIte] at hOk
  · peel_opt; rcases hOk with ⟨_, ⟨_, ht, _⟩, _, ⟨_, hc, _⟩, rfl, rfl, rfl⟩
    have hle := Nat.le_of_lt (u64_lt_iff_nat.mp h1)
    rw [u64_sub_toNat hle] at ht hc; omega
  · by_cases h2 : oldLock < newMm <;> simp only [h2, ↓reduceIte] at hOk
    · have hLtN := u64_lt_iff_nat.mp h2
      let topUp := if newMm - oldLock < hdr.capital then newMm - oldLock else hdr.capital
      by_cases h3 : (0 : UInt64) < topUp
      · simp only [topUp] at h3; simp only [h3, ↓reduceIte] at hOk
        peel_opt; rcases hOk with ⟨_, ⟨_, ht, _⟩, rfl, rfl, rfl⟩
        have hCapLe : topUp.toNat ≤ hdr.capital.toNat := u64_min_toNat _ _ ▸ Nat.min_le_right _ _
        have hDiffLe : topUp.toNat ≤ newMm.toNat - oldLock.toNat :=
          u64_min_toNat _ _ ▸ u64_sub_toNat (Nat.le_of_lt hLtN) ▸ Nat.min_le_left _ _
        have hNoOv : oldLock.toNat + topUp.toNat < 2 ^ 64 := by have := newMm.toNat_lt; omega
        dsimp only [topUp] at hCapLe hDiffLe hNoOv ⊢
        rw [u64_sub_toNat hCapLe, UInt64.toNat_add, Nat.mod_eq_of_lt hNoOv]; omega
      · simp only [topUp] at h3; simp only [h3, ↓reduceIte] at hOk
        peel_opt; rcases hOk with ⟨rfl, rfl, rfl⟩; omega
    · peel_opt; rcases hOk with ⟨rfl, rfl, rfl⟩; omega

private theorem pureSyncLegMargins_facts {m : PureMarket} {p p' : PurePortfolio} {slotIdx : Fin 8}
    {curSlot : UInt64} (hOk : pureSyncLegMargins m p slotIdx curSlot = some p') :
    (p.mmTotalsExact → p'.mmTotalsExact) ∧ p'.totalCap = p.totalCap ∧
    (∀ j : Fin 8, j ≠ slotIdx → (p'.legs j).lockedMm = (p.legs j).lockedMm) := by
  unfold pureSyncLegMargins at hOk; peel_opt; rcases hOk with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, hReb, rfl⟩
  have ⟨_, hRebCap⟩ := rebalanceLockedMm_spec hReb
  refine ⟨fun ⟨hL, hM, hI⟩ => ?_, by simpa [PurePortfolio.totalCap] using hRebCap,
    fun j hj => by simp [beq_false_of_ne hj]⟩
  have hMmGe : (p.legs slotIdx).cachedMm.toNat ≤ p.hdr.totalMm.toNat :=
    hM ▸ sum8_ge_elem (fun i => (p.legs i).cachedMm.toNat) slotIdx
  have hImGe : (p.legs slotIdx).cachedIm.toNat ≤ p.hdr.totalIm.toNat :=
    hI ▸ sum8_ge_elem (fun i => (p.legs i).cachedIm.toNat) slotIdx
  simp only [UInt64.le_iff_toNat_le.mpr hMmGe, UInt64.le_iff_toNat_le.mpr hImGe, ↓reduceIte] at *
  rw [u64_sub_toNat hMmGe, hM] at *; rw [u64_sub_toNat hImGe, hI] at *
  exact ⟨sum8_update_leg p.legs slotIdx _ (fun l => l.lockedMm.toNat) _ (by dsimp only; omega),
         sum8_update_leg p.legs slotIdx _ (fun l => l.cachedMm.toNat) _ (by dsimp only; omega),
         sum8_update_leg p.legs slotIdx _ (fun l => l.cachedIm.toNat) _ (by dsimp only; omega)⟩

theorem pureSyncLegMargins_preserves_mmTotalsExact
    {m : PureMarket} {p p' : PurePortfolio} {slotIdx : Fin 8} {curSlot : UInt64}
    (hExact : p.mmTotalsExact) (hOk : pureSyncLegMargins m p slotIdx curSlot = some p') : p'.mmTotalsExact :=
  (pureSyncLegMargins_facts hOk).1 hExact
theorem pureSyncLegMargins_preserves_totalCap
    {m : PureMarket} {p p' : PurePortfolio} {slotIdx : Fin 8} {curSlot : UInt64}
    (hOk : pureSyncLegMargins m p slotIdx curSlot = some p') : p'.totalCap = p.totalCap :=
  (pureSyncLegMargins_facts hOk).2.1
theorem pureSyncLegMargins_other_legs_lockedMm_unchanged
    {m : PureMarket} {p p' : PurePortfolio} {slotIdx j : Fin 8} {curSlot : UInt64}
    (hNe : j ≠ slotIdx) (hOk : pureSyncLegMargins m p slotIdx curSlot = some p') :
    (p'.legs j).lockedMm = (p.legs j).lockedMm := (pureSyncLegMargins_facts hOk).2.2 j hNe

private theorem creditRepayFronted_spec {d d1 : PureDex} {m m1 : PureMarket} {repay : UInt64}
    (hOk : creditRepayFronted d m repay = some (d1, m1)) :
    ∃ di' f' mi' cr', d1 = { d with totalInsurance := di' } ∧
    m1 = { m with insFronted := f', insurance := mi', cumRepaid := cr' } ∧
    di'.toNat = d.totalInsurance.toNat + repay.toNat ∧ mi'.toNat = m.insurance.toNat + repay.toNat ∧
    f'.toNat + repay.toNat = m.insFronted.toNat ∧ (m.frontCounterInv → m1.frontCounterInv) := by
  unfold creditRepayFronted at hOk; split at hOk <;> peel_opt
  · rcases hOk with ⟨rfl, rfl⟩; obtain rfl := beq_iff_eq.mp (by assumption); exact ⟨_, _, _, _, rfl, rfl, by simp⟩
  · rcases hOk with ⟨_, ⟨_, hf, hSub⟩, _, ⟨_, hmi, _⟩, _, ⟨_, hdi, _⟩, rfl, rfl⟩
    exact ⟨_, _, _, _, rfl, rfl, hdi, hmi, hf, fun hFC hSt => by
      dsimp only; rw [hSub]; exact u64_add_wrapping_repay (hFC hSt)⟩

private theorem creditToRealized_spec {d1 d' : PureDex} {m1 m' : PureMarket} {toR : UInt64}
    (hOk : creditToRealized d1 m1 toR = some (d', m')) :
    ∃ dr' mr', d' = { d1 with totalResidual := dr' } ∧ m' = { m1 with realizedPool := mr' } ∧
    dr'.toNat = d1.totalResidual.toNat + toR.toNat ∧ mr'.toNat = m1.realizedPool.toNat + toR.toNat := by
  unfold creditToRealized at hOk; split at hOk <;> peel_opt
  · rcases hOk with ⟨rfl, rfl⟩; obtain rfl := beq_iff_eq.mp (by assumption); exact ⟨_, _, rfl, rfl, by simp⟩
  · rcases hOk with ⟨_, ⟨_, hmr, _⟩, _, ⟨_, hdr, _⟩, rfl, rfl⟩; exact ⟨_, _, rfl, rfl, hdr, hmr⟩

theorem pureCreditMarketFromLoser_spec {d d' : PureDex} {m m' : PureMarket} {capDeb : UInt64}
    (hOk : pureCreditMarketFromLoser d m capDeb = some (d', m')) :
    let repay := min capDeb.toNat m.insFronted.toNat
    d'.vaultBalance = d.vaultBalance ∧ d'.totalCapital = d.totalCapital ∧
    d'.totalRewards = d.totalRewards ∧ d'.totalBuffer = d.totalBuffer ∧
    d'.totalInsurance.toNat = d.totalInsurance.toNat + repay ∧
    d'.totalResidual.toNat  = d.totalResidual.toNat + (capDeb.toNat - repay) ∧
    m'.insurance.toNat = m.insurance.toNat + repay ∧
    m'.insFronted.toNat = m.insFronted.toNat - repay ∧
    m'.realizedPool.toNat = m.realizedPool.toNat + (capDeb.toNat - repay) ∧
    m'.totalPosPnl = m.totalPosPnl ∧ m'.maxFrontBps = m.maxFrontBps ∧
    m'.status = m.status ∧ m'.buffer = m.buffer ∧
    (m.potMutex → m'.potMutex) ∧ (m.maxFrontValid → m'.maxFrontValid) ∧ (m.frontCounterInv → m'.frontCounterInv) := by
  unfold pureCreditMarketFromLoser at hOk; peel_opt; rcases hOk with ⟨d1, m1, hS1, hS2⟩
  obtain ⟨di', f', mi', cr', rfl, rfl, hDI, hMI, hMF, hFC⟩ := creditRepayFronted_spec hS1
  obtain ⟨dr', mr', rfl, rfl, hDR2, hMR2⟩ := creditToRealized_spec hS2
  rw [u64_min_toNat] at hDI hMI hMF; rw [u64_sub_min_toNat] at hDR2 hMR2; dsimp only at *
  refine ⟨rfl, rfl, rfl, rfl, hDI, hDR2, hMI, by omega, hMR2, rfl, rfl, rfl, rfl, ?_, ?_, hFC⟩
  · intro hPM; by_cases hAll : capDeb.toNat ≤ m.insFronted.toNat
    · rcases hPM with hR0 | hF0
      · left; exact UInt64.toNat_inj.mp (by dsimp only; rw [hMR2, hR0, u64_zero_toNat, Nat.min_eq_left hAll]; omega)
      · right; exact UInt64.toNat_inj.mp (by dsimp only; rw [hF0, u64_zero_toNat] at hMF; rw [u64_zero_toNat]; omega)
    · right; exact UInt64.toNat_inj.mp (by
        dsimp only; rw [Nat.min_eq_right (by omega : m.insFronted.toNat ≤ capDeb.toNat)] at hMF
        rw [u64_zero_toNat]; omega)
  · intro ⟨hBnd, h0⟩; refine ⟨hBnd, fun hZ => UInt64.toNat_inj.mp ?_⟩
    have hF0 := h0 hZ; dsimp only; rw [hF0, u64_zero_toNat] at hMF; rw [u64_zero_toNat]; omega

theorem pureCreditMarketFromLoser_preserves_pnlSolvent
    {d d' : PureDex} {m m' : PureMarket} {capDeb : UInt64} {unrealNet : Int}
    (hSolv : m.pnlSolvent unrealNet) (hOk : pureCreditMarketFromLoser d m capDeb = some (d', m')) :
    m'.pnlSolvent unrealNet := by
  rcases pureCreditMarketFromLoser_spec hOk with ⟨_, _, _, _, _, _, _, hMF, hMR, hMP, _⟩
  unfold PureMarket.pnlSolvent at hSolv ⊢; rw [hMP]; have hD : (0 : Int) < D_PNL := by unfold D_PNL; decide
  have := Int.mul_le_mul_of_nonneg_right (by omega : (m'.insFronted.toNat : Int) ≤ m.insFronted.toNat)
    (Int.le_of_lt hD)
  have := Int.mul_le_mul_of_nonneg_right (by omega : (m.realizedPool.toNat : Int) ≤ m'.realizedPool.toNat)
    (Int.le_of_lt hD)
  rw [Int.add_mul] at hSolv ⊢; omega

private theorem creditLoser_mkt {d d1 d' : PureDex} {m m1 m' : PureMarket} {c : UInt64}
    (hCr : pureCreditMarketFromLoser d1 m1 c = some (d', m'))
    (hB : d.bucketConserved → d1.totalCapital.toNat + d1.totalInsurance.toNat + d1.totalResidual.toNat +
      d1.totalRewards.toNat + d1.totalBuffer.toNat + c.toNat = d1.vaultBalance.toNat)
    (hS : m.pnlSolvent → m1.pnlSolvent) (hPM : m.potMutex → m1.potMutex)
    (hMax : m.maxFrontValid → m1.maxFrontValid) (hFC : m.frontCounterInv → m1.frontCounterInv) :
    MktInvT d d' m m' := by
  rcases pureCreditMarketFromLoser_spec hCr with ⟨hVB, hDC, hDF, hDB, hDI, hDR, _, _, _, _, _, _, _, hP', hM', hF'⟩
  have := Nat.min_le_left c.toNat m1.insFronted.toNat
  exact ⟨fun hC => by have := hB hC; unfold PureDex.bucketConserved; rw [hVB, hDC, hDF, hDB, hDI, hDR]; omega,
    fun h => pureCreditMarketFromLoser_preserves_pnlSolvent (hS h) hCr,
    fun h => hP' (hPM h), fun h => hM' (hMax h), fun h => hF' (hFC h)⟩

private theorem debitRealizedForPnl_spec {d d1 : PureDex} {m m1 : PureMarket} {fromR : UInt64}
    (hOk : debitRealizedForPnl d m fromR = some (d1, m1)) :
    ∃ dr' mr', d1 = { d with totalResidual := dr' } ∧ m1 = { m with realizedPool := mr' } ∧
    dr'.toNat + fromR.toNat = d.totalResidual.toNat ∧ mr'.toNat + fromR.toNat = m.realizedPool.toNat := by
  unfold debitRealizedForPnl at hOk; split at hOk <;> peel_opt
  · rcases hOk with ⟨rfl, rfl⟩; obtain rfl := beq_iff_eq.mp (by assumption); exact ⟨_, _, rfl, rfl, by simp, by simp⟩
  · rcases hOk with ⟨_, ⟨_, hmr, _⟩, _, ⟨_, hdr, _⟩, rfl, rfl⟩; exact ⟨_, _, rfl, rfl, hdr, hmr⟩

private theorem frontInsForPnl_spec {d1 d2 : PureDex} {m1 m2 : PureMarket} {fromIns : UInt64}
    (hOk : frontInsForPnl d1 m1 fromIns = some (d2, m2)) :
    ∃ di' mi' mf' cf', d2 = { d1 with totalInsurance := di' } ∧
    m2 = { m1 with insurance := mi', insFronted := mf', cumFronted := cf' } ∧
    di'.toNat + fromIns.toNat = d1.totalInsurance.toNat ∧ mi'.toNat + fromIns.toNat = m1.insurance.toNat ∧
    mf'.toNat = m1.insFronted.toNat + fromIns.toNat ∧ (m1.frontCounterInv → m2.frontCounterInv) := by
  unfold frontInsForPnl at hOk; split at hOk <;> peel_opt
  · rcases hOk with ⟨rfl, rfl⟩; obtain rfl := beq_iff_eq.mp (by assumption)
    exact ⟨_, _, _, _, rfl, rfl, by simp, by simp, by simp, id⟩
  · rcases hOk with ⟨_, ⟨_, hmi, _⟩, _, ⟨_, hdi, _⟩, _, ⟨_, hmf, hMF⟩, rfl, rfl⟩
    exact ⟨_, _, _, _, rfl, rfl, hdi, hmi, hmf, fun hFC hSt => by
      dsimp only; rw [hMF]; exact u64_add_wrapping_front (hFC hSt)⟩

private theorem pureRealizeFrontedPnl_legs
    {d d' : PureDex} {m m' : PureMarket} {p p' : PurePortfolio} {posPnl rPool totPnl availIns ret : UInt64}
    (hOk : pureRealizeFrontedPnl d m p posPnl rPool totPnl availIns = some (d', m', p', ret)) : p'.legs = p.legs := by
  unfold pureRealizeFrontedPnl at hOk; peel_opt; rcases hOk with ⟨_, _, hOk⟩; split at hOk <;> peel_opt
  · rcases hOk with ⟨_, _, _, _, _, _, _, _, _, _, _, _, rfl, rfl, rfl, rfl⟩; rfl
  · rcases hOk with ⟨rfl, rfl, rfl, rfl⟩; rfl

theorem pureRealizeFrontedPnl_spec
    {d d' : PureDex} {m m' : PureMarket} {p p' : PurePortfolio} {posPnl rPool totPnl availIns ret : UInt64}
    (hOk : pureRealizeFrontedPnl d m p posPnl rPool totPnl availIns = some (d', m', p', ret)) :
    (ret = 0 ∨ ret = posPnl) ∧ (ret ≠ 0 → d' = d ∧ m' = m ∧ p' = p) ∧
    (d.bucketConserved → d'.bucketConserved) ∧ (p.mmTotalsExact → p'.mmTotalsExact) ∧
    m'.maxFrontBps = m.maxFrontBps ∧
    m'.insurance.toNat + m'.insFronted.toNat = m.insurance.toNat + m.insFronted.toNat ∧
    m.insFronted.toNat ≤ m'.insFronted.toNat ∧ m'.insFronted.toNat ≤ m.insFronted.toNat + availIns.toNat ∧
    m'.totalPosPnl.toNat + m'.insFronted.toNat + m.realizedPool.toNat =
      m.totalPosPnl.toNat + m.insFronted.toNat + m'.realizedPool.toNat ∧
    (rPool = m.realizedPool → m.potMutex → m'.potMutex) ∧ (m.frontCounterInv → m'.frontCounterInv) := by
  unfold pureRealizeFrontedPnl at hOk; peel_opt; rcases hOk with ⟨_, _, hOk⟩; split at hOk
  · rename_i hCond; simp only [Bool.and_eq_true, decide_eq_true_eq] at hCond
    have := UInt64.le_iff_toNat_le.mp hCond.1; have := UInt64.le_iff_toNat_le.mp hCond.2
    peel_opt; rcases hOk with ⟨d1, m1, hS1, d2, m2, hS2, pc', ⟨_, _, rfl⟩, dc', ⟨_, hdc, _⟩, mp',
      ⟨_, hmp, _⟩, rfl, rfl, rfl, rfl⟩
    obtain ⟨dr', mr', rfl, rfl, hDR1, hMR1⟩ := debitRealizedForPnl_spec hS1
    obtain ⟨di', mi', mf', cf', rfl, rfl, hDI2, hMI2, hMF2, hFC2⟩ := frontInsForPnl_spec hS2
    rw [u64_min_toNat] at hDR1 hMR1; rw [u64_sub_min_toNat] at hDI2 hMI2 hMF2
    dsimp only at hdc hmp hDI2 hMI2 hMF2 ⊢
    refine ⟨Or.inl rfl, fun h => absurd rfl h, fun hC => by bucket_omega, id, rfl,
      by omega, by omega, by omega, by omega, ?_, hFC2⟩
    intro hrEq hPM; subst hrEq; by_cases hIns : posPnl.toNat ≤ m.realizedPool.toNat
    · rcases hPM with hR0 | hF0
      · left; exact UInt64.toNat_inj.mp (by dsimp only; rw [hR0, u64_zero_toNat] at hMR1; rw [u64_zero_toNat]; omega)
      · right; exact UInt64.toNat_inj.mp (by dsimp only; rw [hF0, u64_zero_toNat] at hMF2; rw [u64_zero_toNat]; omega)
    · left; exact UInt64.toNat_inj.mp (by dsimp only; rw [u64_zero_toNat]; omega)
  · peel_opt; rcases hOk with ⟨rfl, rfl, rfl, rfl⟩
    exact ⟨Or.inr rfl, fun _ => ⟨rfl, rfl, rfl⟩, id, id, rfl, rfl, Nat.le_refl _, by omega, rfl, fun _ => id, id⟩

theorem pureRealizeFrontedPnl_preserves_pnlSolvent
    {d d' : PureDex} {m m' : PureMarket} {p p' : PurePortfolio} {posPnl rPool totPnl availIns ret : UInt64}
    {unrealNet : Int} (hSolv : m.pnlSolvent unrealNet)
    (hOk : pureRealizeFrontedPnl d m p posPnl rPool totPnl availIns = some (d', m', p', ret)) :
    m'.pnlSolvent unrealNet := by
  have ⟨_, _, _, _, _, _, _, _, hEq, _, _⟩ := pureRealizeFrontedPnl_spec hOk
  unfold PureMarket.pnlSolvent at hSolv ⊢
  have : ((m'.totalPosPnl.toNat : Int) + m'.insFronted.toNat) * D_PNL - (m'.realizedPool.toNat : Int) * D_PNL =
      ((m.totalPosPnl.toNat : Int) + m.insFronted.toNat) * D_PNL - (m.realizedPool.toNat : Int) * D_PNL := by
    rw [← Int.sub_mul, ← Int.sub_mul, show (m'.totalPosPnl.toNat : Int) + m'.insFronted.toNat - m'.realizedPool.toNat =
      (m.totalPosPnl.toNat : Int) + m.insFronted.toNat - m.realizedPool.toNat by omega]
  omega

private theorem pureRealizeWinnerPnl_legs
    {d d' : PureDex} {m m' : PureMarket} {p p' : PurePortfolio} {posPnl ret : UInt64}
    (hOk : pureRealizeWinnerPnl d m p posPnl = some (d', m', p', ret)) : p'.legs = p.legs := by
  unfold pureRealizeWinnerPnl at hOk
  split at hOk; · peel_opt; rcases hOk with ⟨rfl, rfl, rfl, rfl⟩; rfl
  · split at hOk; · peel_opt; rcases hOk with ⟨rfl, rfl, rfl, rfl⟩; rfl
    · split at hOk; · peel_opt; rcases hOk with ⟨_, _, _, _, _, _, _, _, _, _, rfl, rfl, rfl, rfl⟩; rfl
      · split at hOk; · peel_opt; rcases hOk with ⟨_, _, _, _, hRF⟩; exact pureRealizeFrontedPnl_legs hRF
        · peel_opt; rcases hOk with ⟨rfl, rfl, rfl, rfl⟩; rfl

theorem pureRealizeWinnerPnl_spec
    {d d' : PureDex} {m m' : PureMarket} {p p' : PurePortfolio} {posPnl ret : UInt64}
    (hOk : pureRealizeWinnerPnl d m p posPnl = some (d', m', p', ret)) :
    (ret = 0 ∨ ret = posPnl) ∧ (d.bucketConserved → d'.bucketConserved) ∧
    (m.pnlSolvent → m'.pnlSolvent) ∧ (p.mmTotalsExact → p'.mmTotalsExact) ∧
    m'.insurance.toNat + m'.insFronted.toNat = m.insurance.toNat + m.insFronted.toNat ∧
    (m.potMutex → m'.potMutex) ∧ (m.maxFrontValid → m'.maxFrontValid) ∧
    (m.frontCounterInv → m'.frontCounterInv) ∧ (m.frontNavBounded → m'.frontNavBounded) := by
  unfold pureRealizeWinnerPnl at hOk; split at hOk
  · peel_opt; rcases hOk with ⟨rfl, rfl, rfl, rfl⟩; exact ⟨Or.inl rfl, id, id, id, rfl, id, id, id, id⟩
  · split at hOk
    · peel_opt; rcases hOk with ⟨rfl, rfl, rfl, rfl⟩; exact ⟨Or.inr rfl, id, id, id, rfl, id, id, id, id⟩
    · split at hOk
      · peel_opt; rcases hOk with ⟨mr', ⟨_, hmr, _⟩, _, _, _, _, _, _, _, _, rfl, rfl, rfl, rfl⟩
        refine ⟨Or.inl rfl, fun hC => by bucket_omega,
          fun hS => by rw [PureMarket.pnlSolvent_iff_settled] at hS ⊢; dsimp only; omega, id, rfl, ?_, id, id, id⟩
        intro hPM; rcases hPM with hR0 | hF0
        · left; exact UInt64.toNat_inj.mp (by dsimp only; rw [u64_zero_toNat]; rw [hR0, u64_zero_toNat] at hmr; omega)
        · right; exact hF0
      · split at hOk
        · rename_i hFr; peel_opt; rcases hOk with ⟨nav, ⟨_, hNavNat, _⟩, capIns, hCap, hRF⟩
          have ⟨hRet, _, hCons, hEx, hMaxEq, hNavEq, _, hFLe, _, hPM, hFC⟩ := pureRealizeFrontedPnl_spec hRF
          refine ⟨hRet, hCons, fun h => pureRealizeFrontedPnl_preserves_pnlSolvent h hRF, hEx, hNavEq,
            hPM rfl, ?_, hFC, ?_⟩
          · intro ⟨hBnd, _⟩; simp only [Bool.and_eq_true, decide_eq_true_eq] at hFr
            have hPosBps : m.maxFrontBps ≠ 0 := fun hz => by rw [hz] at hFr; exact absurd hFr.1 (by decide)
            exact ⟨by rw [hMaxEq]; exact hBnd, fun hz => absurd hz (by rw [hMaxEq]; exact hPosBps)⟩
          · intro hFB; by_cases hFull : m.maxFrontBps.toUInt64 == BPS_DEN
            · left; rw [hMaxEq]; exact congrArg UInt64.toNat (beq_iff_eq.mp hFull)
            · right; unfold calcCapIns at hCap; simp only [hFull, Bool.false_eq_true, ↓reduceIte] at hCap
              have ⟨_, _, hCapMul⟩ := mulDiv64_some hCap; rw [hMaxEq, hNavEq]
              by_cases hGt : capIns > m.insFronted
              · have : (if capIns > m.insFronted then if capIns - m.insFronted < m.insurance
                    then capIns - m.insFronted else m.insurance else 0).toNat ≤ capIns.toNat - m.insFronted.toNat := by
                  simp only [hGt, ↓reduceIte]
                  rw [← u64_sub_toNat (Nat.le_of_lt (u64_lt_iff_nat.mp hGt)), u64_min_toNat]; exact Nat.min_le_left _ _
                have := u64_lt_iff_nat.mp hGt
                calc m'.insFronted.toNat * BPS_DEN.toNat ≤ capIns.toNat * BPS_DEN.toNat :=
                      Nat.mul_le_mul_right _ (by omega)
                  _ ≤ nav.toNat * m.maxFrontBps.toUInt64.toNat := hCapMul
                  _ = (m.insurance.toNat + m.insFronted.toNat) * m.maxFrontBps.toNat := by rw [hNavNat]; rfl
              · simp only [hGt, ↓reduceIte, u64_zero_toNat] at hFLe
                rw [show m'.insFronted = m.insFronted from UInt64.toNat_inj.mp (by omega)]
                exact hFB.resolve_left fun hB => hFull (beq_iff_eq.mpr (UInt64.toNat_inj.mp hB))
        · peel_opt; rcases hOk with ⟨rfl, rfl, rfl, rfl⟩; exact ⟨Or.inr rfl, id, id, id, rfl, id, id, id, id⟩

theorem pureWriteOffShortfall_spec {d d' : PureDex} {m m' : PureMarket} {sf sfOut : UInt64} {allowBankrupt : Bool}
    (hOk : pureWriteOffShortfall d m sf allowBankrupt = some (d', m', sfOut)) :
    sfOut = sf ∧ MktInvT d d' m m' := by
  unfold pureWriteOffShortfall at hOk; split at hOk <;> peel_opt
  · rcases hOk with ⟨rfl, rfl, rfl⟩; exact ⟨(beq_iff_eq.mp (by assumption)).symm, id, id, id, id, id⟩
  · cases allowBankrupt; · simp at hOk
    · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hOk
      by_cases hC : (if sf < m.buffer then sf else m.buffer) > 0
      · simp only [hC, ↓reduceIte] at hOk; peel_opt; rcases hOk with ⟨mb', _, db', hdb, d2, m2, hCr, rfl, rfl, rfl⟩
        exact ⟨rfl, creditLoser_mkt hCr (fun h => by unfold PureDex.bucketConserved at h; dsimp only; omega)
          (fun h => by rw [PureMarket.pnlSolvent_iff_settled] at h ⊢; exact h) id id id⟩
      · simp only [hC, ↓reduceIte] at hOk; peel_opt; rcases hOk with ⟨rfl, rfl, rfl⟩; exact ⟨rfl, id, id, id, id, id⟩

private theorem debitLegLockedMm_spec {p p2 : PurePortfolio} {slotIdx : Fin 8} {lockDeb : UInt64}
    (hLe : lockDeb.toNat ≤ (p.legs slotIdx).lockedMm.toNat) (hOk : debitLegLockedMm p slotIdx lockDeb = some p2) :
    (p.mmTotalsExact → p2.mmTotalsExact) ∧ (∀ j : Fin 8, j ≠ slotIdx → (p2.legs j).lockedMm = (p.legs j).lockedMm) ∧
    p2.hdr.capital = p.hdr.capital ∧ (p2.legs slotIdx).lockedMm = (p.legs slotIdx).lockedMm - lockDeb := by
  unfold debitLegLockedMm at hOk; split at hOk <;> peel_opt
  · subst hOk; simp [beq_iff_eq.mp (by assumption)]
  · rcases hOk with ⟨tl', _, rfl⟩
    refine ⟨fun ⟨hL, hM, hI⟩ => ⟨sum8_update_leg p.legs slotIdx _ (fun l => l.lockedMm.toNat) tl'.toNat
      (by dsimp only; rw [u64_sub_toNat hLe]; omega),
      sum8_update_leg p.legs slotIdx _ (fun l => l.cachedMm.toNat) p.hdr.totalMm.toNat (by dsimp only; omega),
      sum8_update_leg p.legs slotIdx _ (fun l => l.cachedIm.toNat) p.hdr.totalIm.toNat (by dsimp only; omega)⟩,
      fun j hj => by simp [beq_false_of_ne hj], rfl, by simp⟩

private theorem debitCapCreditMarket_spec {d2 d3 : PureDex} {m2 m3 : PureMarket} {capDeb : UInt64}
    (hCr : debitCapCreditMarket d2 m2 capDeb = some (d3, m3)) : MktInvT d2 d3 m2 m3 := by
  unfold debitCapCreditMarket at hCr; split at hCr <;> peel_opt
  · rcases hCr with ⟨rfl, rfl⟩; exact ⟨id, id, id, id, id⟩
  · rcases hCr with ⟨_, _, hCr'⟩
    exact creditLoser_mkt hCr' (fun h => by unfold PureDex.bucketConserved at h; dsimp only; omega) id id id id

private theorem burnPosPnl_spec {m m1 : PureMarket} {b : UInt64} (hOk : burnPosPnl m b = some m1) :
    ∃ mp', m1 = { m with totalPosPnl := mp' } ∧ b.toNat ≤ m.totalPosPnl.toNat ∧
    mp'.toNat + b.toNat = m.totalPosPnl.toNat := by
  unfold burnPosPnl at hOk; split at hOk <;> peel_opt
  · subst hOk; obtain rfl := beq_iff_eq.mp (by assumption); exact ⟨_, rfl, by simp⟩
  · rcases hOk with ⟨_, ⟨hLe, hNat, _⟩, rfl⟩; exact ⟨_, rfl, hLe, hNat⟩

theorem pureSettleFirewallLoss_spec
    {d d' : PureDex} {m m' : PureMarket} {p p' : PurePortfolio}
    {slotIdx : Fin 8} {posPnl loss posPnl' sf : UInt64} {allowBankrupt : Bool}
    (hOk : pureSettleFirewallLoss d m p slotIdx posPnl loss allowBankrupt = some (d', m', p', posPnl', sf)) :
    (d.bucketConserved → d'.bucketConserved) ∧ (m.pnlSolvent → m'.pnlSolvent) ∧
    (p.mmTotalsExact → p'.mmTotalsExact) ∧
    (∀ j : Fin 8, j ≠ slotIdx → (p'.legs j).lockedMm = (p.legs j).lockedMm) ∧
    (sf > 0 → p'.hdr.capital = 0 ∧ (p'.legs slotIdx).lockedMm = 0) ∧
    (m.potMutex → m'.potMutex) ∧ (m.maxFrontValid → m'.maxFrontValid) ∧ (m.frontCounterInv → m'.frontCounterInv) := by
  unfold pureSettleFirewallLoss at hOk; peel_opt
  rcases hOk with ⟨m1, hM1, p2, hP2, d2, m2, sfOut, hWO, d3, m3, hCr, rfl, rfl, rfl, rfl, rfl⟩
  obtain ⟨mp', rfl, _, hm1Tot⟩ := burnPosPnl_spec hM1
  let pnlBurned := if loss < posPnl then loss else posPnl; let rem1 := loss - pnlBurned
  let freeDeb := if rem1 < p.hdr.capital then rem1 else p.hdr.capital
  let p1 := if freeDeb > 0 then { p with hdr := { p.hdr with capital := p.hdr.capital - freeDeb } } else p
  let rem2 := rem1 - freeDeb
  let lockDeb := if rem2 < (p1.legs slotIdx).lockedMm then rem2 else (p1.legs slotIdx).lockedMm
  have hp1_mm : p.mmTotalsExact → p1.mmTotalsExact := fun hEx => by dsimp only [p1]; split <;> exact hEx
  have hp1_legs : p1.legs = p.legs := by by_cases hfd : freeDeb > 0 <;> simp [p1, hfd]
  have hp1_cap : p1.hdr.capital = p.hdr.capital - freeDeb := by
    dsimp only [p1]; split; · rfl
    · have h0 : freeDeb = 0 := UInt64.toNat_inj.mp
        (by have := u64_not_lt (by assumption); rw [u64_zero_toNat] at *; omega)
      rw [h0, UInt64.sub_zero]
  have hLockLe : lockDeb.toNat ≤ (p1.legs slotIdx).lockedMm.toNat :=
    u64_min_toNat _ _ ▸ Nat.min_le_right _ _
  have ⟨hp2_mm, hp2_other, hp2_cap, hp2_lock⟩ := debitLegLockedMm_spec hLockLe hP2
  have ⟨hsf, hWOm⟩ := pureWriteOffShortfall_spec hWO; subst hsf
  have ⟨hC3, hS3, hP3, hM3, hF3⟩ := debitCapCreditMarket_spec hCr
  refine ⟨fun h => hC3 (hWOm.1 h),
    fun h => hS3 (hWOm.2.1 (by rw [PureMarket.pnlSolvent_iff_settled] at h ⊢; dsimp only; omega)),
    fun h => hp2_mm (hp1_mm h), fun j hj => by rw [hp2_other j hj, hp1_legs], ?_,
    fun hPM => hP3 (hWOm.2.2.1 hPM), fun hMax => hM3 (hWOm.2.2.2.1 hMax), fun hFC => hF3 (hWOm.2.2.2.2 hFC)⟩
  intro hSfPos; have hSfNat : 0 < (rem2 - lockDeb).toNat := u64_lt_iff_nat.mp hSfPos
  have hMinSelf (a b : UInt64) (hPos : 0 < (a - if a < b then a else b).toNat) :
      (if a < b then a else b) = b := by
    by_cases h : a < b; · simp only [h, ↓reduceIte, UInt64.sub_self, u64_zero_toNat] at hPos; omega
    · simp [h]
  have hLockEq : lockDeb = (p1.legs slotIdx).lockedMm := hMinSelf _ _ hSfNat
  have hFreeEq : freeDeb = p.hdr.capital := by
    by_cases h : rem1 < p.hdr.capital
    · have hF : freeDeb = rem1 := by simp [freeDeb, h]
      have hR0 : rem2 = 0 := UInt64.toNat_inj.mp
        (by rw [u64_zero_toNat]; change (rem1 - freeDeb).toNat = 0; rw [hF]; simp)
      have hSub0 : (rem2 - lockDeb).toNat = 0 := by
        dsimp only [lockDeb]; rw [u64_sub_min_toNat, hR0, u64_zero_toNat]; simp
      omega
    · simp [freeDeb, h]
  exact ⟨by rw [hp2_cap, hp1_cap, hFreeEq, UInt64.sub_self], by rw [hp2_lock, hLockEq, UInt64.sub_self]⟩

private theorem mmTotalsExact_upd_leg_same (p : PurePortfolio) (slotIdx : Fin 8) (newLeg : PureLeg)
    (hL : newLeg.lockedMm = (p.legs slotIdx).lockedMm) (hM : newLeg.cachedMm = (p.legs slotIdx).cachedMm)
    (hI : newLeg.cachedIm = (p.legs slotIdx).cachedIm) (hEx : p.mmTotalsExact) :
    ({ p with legs := fun i => if i == slotIdx then newLeg else p.legs i } : PurePortfolio).mmTotalsExact :=
  ⟨sum8_update_leg p.legs slotIdx _ (fun l => l.lockedMm.toNat) _ (by rw [hL, hEx.1]),
   sum8_update_leg p.legs slotIdx _ (fun l => l.cachedMm.toNat) _ (by rw [hM, hEx.2.1]),
   sum8_update_leg p.legs slotIdx _ (fun l => l.cachedIm.toNat) _ (by rw [hI, hEx.2.2])⟩

private theorem pureSettleLegSide_spec
    {d d1 : PureDex} {m m1 : PureMarket} {p p1 : PurePortfolio} {slotIdx : Fin 8} {allowBankrupt : Bool}
    {pp1 sf1 : UInt64} (hS1 : pureSettleLegSide d m p slotIdx allowBankrupt = some (d1, m1, p1, pp1, sf1)) :
    (d.bucketConserved → d1.bucketConserved) ∧ (p.mmTotalsExact → p1.mmTotalsExact) ∧
    (∀ j : Fin 8, j ≠ slotIdx → (p1.legs j).lockedMm = (p.legs j).lockedMm) := by
  unfold pureSettleLegSide at hS1; dsimp only at hS1
  by_cases h0 : (p.legs slotIdx).side == SIDE_FLAT || (p.legs slotIdx).rawBasis == 0
  · simp only [h0, ↓reduceIte, Option.pure_def, Option.some.injEq, Prod.mk.injEq] at hS1
    rcases hS1 with ⟨rfl, rfl, rfl, _, _⟩; exact ⟨id, id, fun _ _ => rfl⟩
  · simp only [h0, Bool.false_eq_true, ↓reduceIte] at hS1
    let kSide := if (p.legs slotIdx).side == SIDE_LONG then m.kLong else m.kShort
    change (if kSide > (p.legs slotIdx).entryK then _
      else if (p.legs slotIdx).entryK > kSide then _ else _) = _ at hS1
    by_cases hG : kSide > (p.legs slotIdx).entryK
    · simp only [hG, ↓reduceIte] at hS1; peel_opt; rcases hS1 with ⟨_, _, rfl, _, rfl, _, _⟩
      exact ⟨id, mmTotalsExact_upd_leg_same p slotIdx _ rfl rfl rfl, fun j hj => by simp [beq_false_of_ne hj]⟩
    · simp only [hG, ↓reduceIte] at hS1
      by_cases hL : (p.legs slotIdx).entryK > kSide
      · simp only [hL, ↓reduceIte] at hS1; peel_opt; rcases hS1 with ⟨_, _, _, _, pa, _, _, hSFL, rfl, _, rfl, _, _⟩
        have ⟨hC, _, hEx, hIso, _⟩ := pureSettleFirewallLoss_spec hSFL
        exact ⟨hC, fun h => mmTotalsExact_upd_leg_same pa slotIdx _ rfl rfl rfl (hEx h),
          fun j hj => by dsimp only; simp only [beq_false_of_ne hj, Bool.false_eq_true, ↓reduceIte]; exact hIso j hj⟩
      · simp only [hL, ↓reduceIte, Option.pure_def, Option.some.injEq, Prod.mk.injEq] at hS1
        rcases hS1 with ⟨rfl, _, rfl, _, _⟩
        exact ⟨id, mmTotalsExact_upd_leg_same p slotIdx _ rfl rfl rfl, fun j hj => by simp [beq_false_of_ne hj]⟩

theorem pureSettleAndRefreshLeg_spec
    {d d' : PureDex} {m m' : PureMarket} {p p' : PurePortfolio} {slotIdx : Fin 8} {curSlot sf : UInt64}
    {allowBankrupt : Bool}
    (hOk : pureSettleAndRefreshLeg d m p slotIdx curSlot allowBankrupt = some (d', m', p', sf)) :
    (d.bucketConserved → d'.bucketConserved) ∧ (p.mmTotalsExact → p'.mmTotalsExact) ∧
    (∀ j : Fin 8, j ≠ slotIdx → (p'.legs j).lockedMm = (p.legs j).lockedMm) := by
  unfold pureSettleAndRefreshLeg at hOk; peel_opt
  rcases hOk with ⟨_, _, p1, pp1, _, hS1, _, _, p2, pp2, hRW, p4, hSync, rfl, rfl, rfl, rfl⟩
  have hSide := pureSettleLegSide_spec hS1; have ⟨_, hC2, _, hEx2, _⟩ := pureRealizeWinnerPnl_spec hRW
  refine ⟨fun h => hC2 (hSide.1 h), fun h => pureSyncLegMargins_preserves_mmTotalsExact
      (mmTotalsExact_upd_leg_same p2 slotIdx { p2.legs slotIdx with posPnl := pp2 } rfl rfl rfl (hEx2 (hSide.2.1 h)))
      hSync,
    fun j hj => by
      rw [pureSyncLegMargins_other_legs_lockedMm_unchanged hj hSync]; dsimp only
      simp only [beq_false_of_ne hj, Bool.false_eq_true, ↓reduceIte, pureRealizeWinnerPnl_legs hRW, hSide.2.2 j hj]⟩

/-! #### Vault Deposits & Withdrawals (`C + I + R + F + B = V`) -/

theorem pureDepositCollateral_conserves_buckets {d d' : PureDex} {p p' : PurePortfolio} {amount : UInt64}
    (hOk : pureDepositCollateral d p amount = some (d', p')) :
    (d.bucketConserved → d'.bucketConserved) ∧ (p.mmTotalsExact → p'.mmTotalsExact) := by
  unfold pureDepositCollateral at hOk; have hOk := guard_opt hOk; peel_opt
  rcases hOk with ⟨_, _, _, _, _, _, rfl, rfl⟩; exact ⟨fun h => by bucket_omega, id⟩

theorem pureWithdrawCollateral_conserves_buckets {d d' : PureDex} {p p' : PurePortfolio} {amount : UInt64}
    (hOk : pureWithdrawCollateral d p amount = some (d', p')) :
    (d.bucketConserved → d'.bucketConserved) ∧ (p.mmTotalsExact → p'.mmTotalsExact) := by
  unfold pureWithdrawCollateral at hOk; have hOk := guard_opt hOk; peel_opt
  rcases hOk with ⟨_, _, _, _, hOk⟩; split at hOk
  · peel_opt; rcases hOk with ⟨_, _, _, _, rfl, rfl⟩; exact ⟨fun h => by bucket_omega, id⟩
  · cases hOk

theorem pureDepositInsurance_conserves_buckets {d d' : PureDex} {m m' : PureMarket} {amount : UInt64}
    (hOk : pureDepositInsurance d m amount = some (d', m')) :
    (d.bucketConserved → d'.bucketConserved) ∧ (m.pnlSolvent → m'.pnlSolvent) ∧
    (m.potMutex → m'.potMutex) ∧ (m.maxFrontValid → m'.maxFrontValid) ∧ (m.frontCounterInv → m'.frontCounterInv) := by
  unfold pureDepositInsurance at hOk; have hOk := guard_opt hOk; peel_opt
  rcases hOk with ⟨_, _, _, _, _, _, rfl, rfl⟩; exact mkt_vault_inv fun h => by bucket_omega

theorem pureWithdrawInsurance_conserves_buckets {d d' : PureDex} {m m' : PureMarket} {amount : UInt64}
    (hOk : pureWithdrawInsurance d m amount = some (d', m')) :
    (d.bucketConserved → d'.bucketConserved) ∧ (m.pnlSolvent → m'.pnlSolvent) ∧
    (m.potMutex → m'.potMutex) ∧ (m.maxFrontValid → m'.maxFrontValid) ∧ (m.frontCounterInv → m'.frontCounterInv) := by
  unfold pureWithdrawInsurance at hOk; have hOk := guard_opt hOk; peel_opt
  rcases hOk with ⟨_, _, _, _, _, _, rfl, rfl⟩; exact mkt_vault_inv fun h => by bucket_omega

theorem pureDepositBuffer_conserves_buckets {d d' : PureDex} {m m' : PureMarket} {amount : UInt64}
    (hOk : pureDepositBuffer d m amount = some (d', m')) :
    (d.bucketConserved → d'.bucketConserved) ∧ (m.pnlSolvent → m'.pnlSolvent) ∧
    (m.potMutex → m'.potMutex) ∧ (m.maxFrontValid → m'.maxFrontValid) ∧ (m.frontCounterInv → m'.frontCounterInv) := by
  unfold pureDepositBuffer at hOk; have hOk := guard_opt hOk; peel_opt
  rcases hOk with ⟨_, _, _, _, _, _, rfl, rfl⟩; exact mkt_vault_inv fun h => by bucket_omega

theorem pureWithdrawBuffer_conserves_buckets {d d' : PureDex} {m m' : PureMarket} {amount : UInt64}
    (hOk : pureWithdrawBuffer d m amount = some (d', m')) :
    (d.bucketConserved → d'.bucketConserved) ∧ (m.pnlSolvent → m'.pnlSolvent) ∧
    (m.potMutex → m'.potMutex) ∧ (m.maxFrontValid → m'.maxFrontValid) ∧ (m.frontCounterInv → m'.frontCounterInv) := by
  unfold pureWithdrawBuffer at hOk; have hOk := guard_opt hOk; peel_opt
  rcases hOk with ⟨_, _, _, _, _, _, rfl, rfl⟩; exact mkt_vault_inv fun h => by bucket_omega

theorem pureClaimReward_conserves_buckets {d d' : PureDex} {m m' : PureMarket} {reqAmt : UInt64}
    (hOk : pureClaimReward d m reqAmt = some (d', m')) :
    (d.bucketConserved → d'.bucketConserved) ∧ (m.pnlSolvent → m'.pnlSolvent) ∧
    (m.potMutex → m'.potMutex) ∧ (m.maxFrontValid → m'.maxFrontValid) ∧ (m.frontCounterInv → m'.frontCounterInv) := by
  unfold pureClaimReward at hOk; have hOk := guard_opt hOk; dsimp only at hOk; have hOk := guard_opt hOk; peel_opt
  rcases hOk with ⟨_, _, _, _, _, _, rfl, rfl⟩; exact mkt_vault_inv fun h => by bucket_omega

theorem pureVaultDeposit_conserves_buckets {b : VaultBucket} {d d' : PureDex} {m m' : PureMarket}
    {p p' : PurePortfolio} {amount : UInt64} (hOk : pureVaultDeposit b d m p amount = some (d', m', p')) :
    d.bucketConserved → d'.bucketConserved := by
  cases b <;> unfold pureVaultDeposit at hOk <;> simp only [Option.map_eq_some_iff, Prod.mk.injEq, Prod.exists] at hOk
  · rcases hOk with ⟨_, _, h, rfl, rfl, rfl⟩; exact (pureDepositCollateral_conserves_buckets h).1
  · rcases hOk with ⟨_, _, h, rfl, rfl, rfl⟩; exact (pureDepositInsurance_conserves_buckets h).1
  · rcases hOk with ⟨_, _, h, rfl, rfl, rfl⟩; exact (pureDepositBuffer_conserves_buckets h).1
  · cases hOk

theorem pureVaultWithdraw_conserves_buckets {b : VaultBucket} {d d' : PureDex} {m m' : PureMarket}
    {p p' : PurePortfolio} {amount : UInt64} (hOk : pureVaultWithdraw b d m p amount = some (d', m', p')) :
    d.bucketConserved → d'.bucketConserved := by
  cases b <;> unfold pureVaultWithdraw at hOk <;> simp only [Option.map_eq_some_iff, Prod.mk.injEq, Prod.exists] at hOk
  · rcases hOk with ⟨_, _, h, rfl, rfl, rfl⟩; exact (pureWithdrawCollateral_conserves_buckets h).1
  · rcases hOk with ⟨_, _, h, rfl, rfl, rfl⟩; exact (pureWithdrawInsurance_conserves_buckets h).1
  · rcases hOk with ⟨_, _, h, rfl, rfl, rfl⟩; exact (pureWithdrawBuffer_conserves_buckets h).1
  · rcases hOk with ⟨_, _, h, rfl, rfl, rfl⟩; exact (pureClaimReward_conserves_buckets h).1

/-! #### `pureSweepResolvedDust`, `pureResolveMarket`, `pureClaimResolved` -/

private def SweepPres (d d1 : PureDex) (m m1 : PureMarket) : Prop :=
  (d.bucketConserved → d1.bucketConserved) ∧ m1.status = m.status ∧ m1.totalPosPnl = m.totalPosPnl ∧
  m1.resolvedNum = m.resolvedNum ∧ m1.resolvedDen = m.resolvedDen ∧ m1.realizedPool = m.realizedPool

private theorem sweepDustPool_spec {d d1 : PureDex} {m m1 : PureMarket}
    (hOk : sweepDustPool d m = some (d1, m1)) :
    (d.bucketConserved → d1.bucketConserved) ∧ m1.status = m.status ∧ m1.totalPosPnl = m.totalPosPnl ∧
    m1.resolvedNum = m.resolvedNum ∧ m1.resolvedDen = m.resolvedDen ∧ m1.realizedPool = 0 := by
  unfold sweepDustPool at hOk; split at hOk <;> peel_opt
  · rcases hOk with ⟨rfl, rfl⟩; exact ⟨id, rfl, rfl, rfl, rfl, beq_iff_eq.mp (by assumption)⟩
  · rcases hOk with ⟨_, _, hOk⟩; split at hOk <;> peel_opt <;>
      · rcases hOk with ⟨_, _, _, _, rfl, rfl⟩; exact ⟨fun h => by bucket_omega, rfl, rfl, rfl, rfl, rfl⟩

private theorem sweepOrphanIns_spec {d d1 : PureDex} {m m1 : PureMarket}
    (hOk : sweepOrphanIns d m = some (d1, m1)) : SweepPres d d1 m m1 := by
  unfold sweepOrphanIns at hOk; split at hOk <;> peel_opt
  · rcases hOk with ⟨_, _, _, _, _, _, rfl, rfl⟩; exact ⟨fun h => by bucket_omega, rfl, rfl, rfl, rfl, rfl⟩
  · rcases hOk with ⟨rfl, rfl⟩; exact ⟨id, rfl, rfl, rfl, rfl, rfl⟩

private theorem sweepOrphanBuf_spec {d d1 : PureDex} {m m1 : PureMarket}
    (hOk : sweepOrphanBuf d m = some (d1, m1)) : SweepPres d d1 m m1 := by
  unfold sweepOrphanBuf at hOk; split at hOk
  · split at hOk <;> peel_opt
    · rcases hOk with ⟨_, _, _, _, _, _, rfl, rfl⟩; exact ⟨fun h => by bucket_omega, rfl, rfl, rfl, rfl, rfl⟩
    · split at hOk <;> peel_opt
      · rcases hOk with ⟨_, _, _, _, _, _, rfl, rfl⟩; exact ⟨fun h => by bucket_omega, rfl, rfl, rfl, rfl, rfl⟩
      · rcases hOk with ⟨rfl, rfl⟩; exact ⟨id, rfl, rfl, rfl, rfl, rfl⟩
  · peel_opt; rcases hOk with ⟨rfl, rfl⟩; exact ⟨id, rfl, rfl, rfl, rfl, rfl⟩

theorem pureSweepResolvedDust_spec {d d' : PureDex} {m m' : PureMarket}
    (hOk : pureSweepResolvedDust d m = some (d', m')) :
    (d.bucketConserved → d'.bucketConserved) ∧ m'.status = m.status ∧
    m'.totalPosPnl = m.totalPosPnl ∧ m'.resolvedNum = m.resolvedNum ∧
    m'.resolvedDen = m.resolvedDen ∧ (m.totalPosPnl = 0 → m'.realizedPool = 0) ∧
    (m.totalPosPnl ≠ 0 → m'.realizedPool = m.realizedPool) := by
  unfold pureSweepResolvedDust at hOk; split at hOk <;> peel_opt
  · rcases hOk with ⟨rfl, rfl⟩; have hNe := bne_iff_ne.mp (by assumption)
    exact ⟨id, rfl, rfl, rfl, rfl, fun hz => absurd hz hNe, fun _ => rfl⟩
  · rename_i hP0; have hPeq0 : m.totalPosPnl = 0 := Classical.not_not.mp fun h => hP0 (bne_iff_ne.mpr h)
    rcases hOk with ⟨d1, m1, hS1, hS2⟩; have ⟨hC1, hSt1, hP1, hRN1, hRD1, hRP1⟩ := sweepDustPool_spec hS1
    split at hS2 <;> peel_opt
    · rcases hS2 with ⟨d2, m2, hI, hB⟩
      have ⟨hC2, hSt2, hP2, hRN2, hRD2, hRP2⟩ := sweepOrphanIns_spec hI
      have ⟨hC3, hSt3, hP3, hRN3, hRD3, hRP3⟩ := sweepOrphanBuf_spec hB
      exact ⟨fun h => hC3 (hC2 (hC1 h)), hSt3.trans (hSt2.trans hSt1), hP3.trans (hP2.trans hP1),
        hRN3.trans (hRN2.trans hRN1), hRD3.trans (hRD2.trans hRD1), fun _ => hRP3.trans (hRP2.trans hRP1),
        fun hne => absurd hPeq0 hne⟩
    · rcases hS2 with ⟨rfl, rfl⟩; exact ⟨hC1, hSt1, hP1, hRN1, hRD1, fun _ => hRP1, fun hne => absurd hPeq0 hne⟩

theorem pureResolveMarket_spec {d d' : PureDex} {m m' : PureMarket}
    (hOk : pureResolveMarket d m = some (d', m')) :
    (d.bucketConserved → d'.bucketConserved) ∧ m'.status = STATUS_RESOLVED ∧
    m'.resolvedFair ∧ m'.resolvedSolvent := by
  unfold pureResolveMarket at hOk
  have ⟨hCons, hSt, hP, hRN, hRD, hRP0, hRPne⟩ := pureSweepResolvedDust_spec (guard_opt (guard_opt hOk))
  have hMin0 : (if m.realizedPool < (0 : UInt64) then m.realizedPool else 0) = 0 := by
    split; exact absurd (u64_lt_iff_nat.mp ‹_›) (Nat.not_lt_zero _); rfl
  refine ⟨hCons, hSt, fun _ => ?_, fun _ => ?_⟩
  · rw [hRN, hRD, hP]; dsimp only; by_cases h0 : m.totalPosPnl = 0
    · rw [hRP0 h0, h0, hMin0]; simp
    · rw [hRPne h0]; exact ⟨u64_min_toNat _ _, rfl⟩
  · rw [hRN, hRD, hP]; dsimp only; by_cases h0 : m.totalPosPnl = 0
    · rw [hRP0 h0, h0, hMin0]; simp
    · rw [hRPne h0]; by_cases hlt : m.realizedPool < m.totalPosPnl
      · simp only [hlt, ↓reduceIte]
        exact ⟨Nat.le_of_lt (u64_lt_iff_nat.mp hlt), Nat.le_refl _, Nat.le_of_eq (Nat.mul_comm _ _)⟩
      · simp only [hlt, ↓reduceIte]; exact ⟨Nat.le_refl _, Nat.le_refl _, Nat.mul_le_mul_right _ (u64_not_lt hlt)⟩

private theorem claimResolvedPay_spec {d d1 : PureDex} {m m1 : PureMarket} {p p1 : PurePortfolio} {pay0 : UInt64}
    (hOk : claimResolvedPay d m p pay0 = some (d1, m1, p1)) :
    ∃ mr1 pc1 dc1 dr1, (d.bucketConserved → d1.bucketConserved) ∧
    mr1.toNat + pay0.toNat = m.realizedPool.toNat ∧
    d1 = { d with totalResidual := dr1, totalCapital := dc1 } ∧
    m1 = { m with realizedPool := mr1 } ∧ p1 = { p with hdr := { p.hdr with capital := pc1 } } := by
  unfold claimResolvedPay at hOk; by_cases hp : pay0 == 0
  · simp only [hp, ↓reduceIte, Option.pure_def, Option.some.injEq, Prod.mk.injEq] at hOk
    rcases hOk with ⟨rfl, rfl, rfl⟩; obtain rfl := beq_iff_eq.mp hp
    exact ⟨_, _, _, _, id, by simp, rfl, rfl, rfl⟩
  · simp only [hp, Bool.false_eq_true, ↓reduceIte] at hOk; peel_opt
    rcases hOk with ⟨_, ⟨_, hmr, _⟩, _, _, _, _, _, _, rfl, rfl, rfl⟩
    exact ⟨_, _, _, _, fun h => by bucket_omega, hmr, rfl, rfl, rfl⟩

theorem pureClaimResolved_spec
    {d d' : PureDex} {m m' : PureMarket} {p p' : PurePortfolio} {slotIdx : Fin 8} {pay : UInt64}
    (hSolv : m.resolvedSolvent) (hOk : pureClaimResolved d m p slotIdx = some (d', m', p', pay)) :
    (d.bucketConserved → d'.bucketConserved) ∧ m'.resolvedSolvent ∧
    pay.toNat ≤ m.realizedPool.toNat ∧ m'.totalPosPnl.toNat ≤ m.totalPosPnl.toNat ∧
    ((p.legs slotIdx).posPnl > 0 → m'.totalPosPnl.toNat < m.totalPosPnl.toNat) ∧
    ((p.legs slotIdx).lockedMm = 0 → (p.legs slotIdx).cachedMm = 0 → (p.legs slotIdx).cachedIm = 0 →
      p.mmTotalsExact → p'.mmTotalsExact) := by
  unfold pureClaimResolved at hOk; split at hOk; · cases hOk
  · rename_i hSt; have ⟨hNumLeDen, _, hProdSolv⟩ := hSolv (Classical.not_not.mp fun h => hSt (bne_iff_ne.mpr h))
    dsimp only at hOk; split at hOk; · cases hOk
    · peel_opt; rcases hOk with ⟨pay0, hPay, d1, m1, p1, hStep1, m2, hStep2, d3, m3, hSw, rfl, rfl, rfl, rfl⟩
      have hPaySpec : pay0.toNat * m.resolvedDen.toNat ≤ (p.legs slotIdx).posPnl.toNat * m.resolvedNum.toNat := by
        unfold claimResolvedAmt at hPay; by_cases hz : (m.resolvedDen == 0 || (p.legs slotIdx).posPnl == 0) = true
        · simp only [hz, ↓reduceIte, Option.pure_def, Option.some.injEq] at hPay; subst hPay; simp
        · simp only [hz, Bool.false_eq_true, ↓reduceIte] at hPay; exact (mulDiv64_some hPay).2.2
      obtain ⟨mr1', pc1', dc1', dr1', hC1, hMR1, rfl, rfl, rfl⟩ := claimResolvedPay_spec hStep1
      obtain ⟨mp2', rfl, hPosLeTot, hMP2⟩ := burnPosPnl_spec hStep2
      have hPayLePool : pay0.toNat ≤ m.realizedPool.toNat := by
        by_cases hz : m.resolvedDen.toNat = 0
        · unfold claimResolvedAmt at hPay
          have hDen0 : m.resolvedDen = 0 := UInt64.toNat_inj.mp (by rw [u64_zero_toNat]; exact hz)
          simp [hDen0] at hPay; subst hPay; exact Nat.zero_le _
        · have hProd : pay0.toNat * m.resolvedDen.toNat ≤ m.realizedPool.toNat * m.resolvedDen.toNat :=
            calc pay0.toNat * m.resolvedDen.toNat ≤ (p.legs slotIdx).posPnl.toNat * m.resolvedNum.toNat := hPaySpec
              _ ≤ m.totalPosPnl.toNat * m.resolvedNum.toNat := Nat.mul_le_mul_right _ hPosLeTot
              _ ≤ m.realizedPool.toNat * m.resolvedDen.toNat := hProdSolv
          exact Nat.le_of_mul_le_mul_right hProd (Nat.pos_of_ne_zero hz)
      have ⟨hC3, _, hP3, hRN3, hRD3, _, hRPne⟩ := pureSweepResolvedDust_spec hSw
      dsimp only at hMP2
      refine ⟨fun h => hC3 (hC1 h), fun _ => ?_, hPayLePool, by rw [hP3]; dsimp only at *; omega,
        fun hPos => by have := u64_lt_iff_nat.mp hPos; rw [hP3]; dsimp only at *; omega, ?_⟩
      · rw [hRN3, hRD3, hP3]; dsimp only; refine ⟨hNumLeDen, by omega, ?_⟩
        by_cases h0 : mp2' = 0
        · rw [h0, u64_zero_toNat]; simp
        · rw [hRPne h0]; dsimp only
          have hProdNew : mp2'.toNat * m.resolvedNum.toNat + (p.legs slotIdx).posPnl.toNat * m.resolvedNum.toNat ≤
              mr1'.toNat * m.resolvedDen.toNat + pay0.toNat * m.resolvedDen.toNat := by
            rw [← Nat.add_mul, ← Nat.add_mul, hMP2, hMR1]; exact hProdSolv
          omega
      · intro hLock0 hMm0 hIm0 ⟨hL, hM, hI⟩
        refine ⟨sum8_update_leg p.legs slotIdx _ (fun l => l.lockedMm.toNat) _ (by simp [hL, hLock0]),
                sum8_update_leg p.legs slotIdx _ (fun l => l.cachedMm.toNat) _ (by simp [hM, hLock0, hMm0]),
                sum8_update_leg p.legs slotIdx _ (fun l => l.cachedIm.toNat) _ (by simp [hI, hLock0, hIm0])⟩

end Percolator.Verify.PureKernels
