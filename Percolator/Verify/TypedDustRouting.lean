import Percolator.Verify.TypedChainSums
import LeanSVM.Verify.Hygiene
/-!
# Exhaustive routing of `sweepResolvedDust`

Residual dust, orphan insurance and orphan buffer on a resolved market, for every
`(hasInsAuth, hasBufAuth, hasRewRec)` combination, with exact conservation of the dex buckets.
-/
namespace Percolator.Verify.TypedDustRouting
open LeanSVM LeanSVM.Verify LeanSVM.Math Percolator Percolator.Core.Kernels Percolator.Core.Kernels.Specs
open LeanSVM.Verify.PeelFrameAuto hiding pubkeyIsZero StackRoom StackStep

/-- Stage 1: residual `rem = realizedPool` (only when `rem > 0`): to insurance when `hasIns`, else to rewards
when `hasRew`, else (compiled fallback) to insurance. -/
def stageResidual (hasIns hasRew : Bool) (D : Dex) (M : Market) : Dex × Market :=
  if M.realizedPool > 0 then
    if hasIns then
      ({ D with totalResidual := D.totalResidual - M.realizedPool,
                totalInsurance := D.totalInsurance + M.realizedPool },
       { M with realizedPool := 0, insurance := M.insurance + M.realizedPool })
    else if hasRew then
      ({ D with totalResidual := D.totalResidual - M.realizedPool,
                totalRewards := D.totalRewards + M.realizedPool },
       { M with realizedPool := 0, rewardAccrued := M.rewardAccrued + M.realizedPool })
    else
      ({ D with totalResidual := D.totalResidual - M.realizedPool,
                totalInsurance := D.totalInsurance + M.realizedPool },
       { M with realizedPool := 0, insurance := M.insurance + M.realizedPool })
  else (D, M)

/-- Stage 2 (resolved market): `insFronted := 0`, orphan insurance (`!hasIns`, `insurance > 0`) to rewards when
`hasRew`. -/
def stageOrphanIns (hasIns hasRew : Bool) (D : Dex) (M : Market) : Dex × Market :=
  if !hasIns && hasRew then
    if M.insurance > 0 then
      ({ D with totalInsurance := D.totalInsurance - M.insurance, totalRewards := D.totalRewards + M.insurance },
       { M with insFronted := 0, insurance := 0, rewardAccrued := M.rewardAccrued + M.insurance })
    else (D, { M with insFronted := 0 })
  else (D, { M with insFronted := 0 })

/-- Stage 3: orphan buffer (`!hasBuf`, `buffer > 0`): to rewards when `hasRew`, else to insurance when `hasIns`,
else it stays in `buffer`. -/
def stageOrphanBuf (hasIns hasBuf hasRew : Bool) (D : Dex) (M : Market) : Dex × Market :=
  if !hasBuf && M.buffer > 0 then
    if hasRew then
      ({ D with totalBuffer := D.totalBuffer - M.buffer, totalRewards := D.totalRewards + M.buffer },
       { M with buffer := 0, rewardAccrued := M.rewardAccrued + M.buffer })
    else if hasIns then
      ({ D with totalBuffer := D.totalBuffer - M.buffer, totalInsurance := D.totalInsurance + M.buffer },
       { M with buffer := 0, insurance := M.insurance + M.buffer })
    else (D, M)
  else (D, M)

/-- Stages 2 and 3 in order. -/
def dustTailSpec (hasIns hasBuf hasRew : Bool) (D : Dex) (M : Market) : Dex × Market :=
  let r2 := stageOrphanIns hasIns hasRew D M
  stageOrphanBuf hasIns hasBuf hasRew r2.1 r2.2

/-- The three compiled stages in order. -/
def dustSweepSpec (hasIns hasBuf hasRew : Bool) (D : Dex) (M : Market) : Dex × Market :=
  let r1 := stageResidual hasIns hasRew D M
  let r2 := stageOrphanIns hasIns hasRew r1.1 r1.2
  stageOrphanBuf hasIns hasBuf hasRew r2.1 r2.2

/-- Sum of the four `Dex` buckets that move between insurance, buffer, rewards and residual (as naturals). -/
def bucketSum (D : Dex) : Nat :=
  D.totalResidual.toNat + D.totalInsurance.toNat + D.totalBuffer.toNat + D.totalRewards.toNat

/-- The orphan-buffer block of `sweepResolvedDust`. -/
def bufProg (d m : Ptr) (hasIns hasRew : Bool) : SolanaM Unit := do
  let hasBufAuth := !(← pubkeyIsZero (Market.ptr_bufferAuth m))
  if !hasBufAuth then
    let orphanBuf ← Market.get_buffer m
    if orphanBuf > 0 then
      if hasRew then
        Market.set_buffer m 0
        let _ ← Dex.sub_totalBuffer d orphanBuf
        let _ ← Market.add_rewardAccrued m orphanBuf
        let _ ← Dex.add_totalRewards d orphanBuf
      else if hasIns then
        Market.set_buffer m 0
        let _ ← Dex.sub_totalBuffer d orphanBuf
        let _ ← Market.add_insurance m orphanBuf
        let _ ← Dex.add_totalInsurance d orphanBuf

theorem buf_spec {d m p lp : Ptr} (f : Frame d m p lp) {s0 st t : SvmState} {D : Dex} {M : Market}
    {H : PortfolioHeader} {L : Leg} (c : Ctx s0 st d m p lp D M H L) (hasIns hasRew : Bool)
    (h : bufProg d m hasIns hasRew st = .ok () t) :
    Ctx s0 t d m p lp (stageOrphanBuf hasIns (decide (M.bufferAuth ≠ Pubkey.zero)) hasRew D M).1
      (stageOrphanBuf hasIns (decide (M.bufferAuth ≠ Pubkey.zero)) hasRew D M).2 H L ∧
    bucketSum (stageOrphanBuf hasIns (decide (M.bufferAuth ≠ Pubkey.zero)) hasRew D M).1 = bucketSum D := by
  have eB : readPubkey st (Market.ptr_bufferAuth m) = M.bufferAuth := c.rm ▸ rfl
  unfold bufProg at h
  repeat' (first | ctx_peel_step h | split at h)
  all_goals
    fin
    refine ⟨?_, ?_⟩
    all_goals simp_all [stageOrphanBuf, bucketSum]
    all_goals omega

/-- The resolved-market tail of `sweepResolvedDust` (`insFronted := 0`, orphan insurance, orphan buffer). -/
def tailProg (d m : Ptr) (hasIns hasRew : Bool) : SolanaM Unit := do
  if (← Market.get_status m) == STATUS_RESOLVED then
    Market.set_insFronted m 0
    if !hasIns && hasRew then
      let orphanIns ← Market.get_insurance m
      if orphanIns > 0 then
        Market.set_insurance m 0
        let _ ← Dex.sub_totalInsurance d orphanIns
        let _ ← Market.add_rewardAccrued m orphanIns
        let _ ← Dex.add_totalRewards d orphanIns
    bufProg d m hasIns hasRew

theorem tail_spec {d m p lp : Ptr} (f : Frame d m p lp) {s0 st t : SvmState} {D : Dex} {M : Market}
    {H : PortfolioHeader} {L : Leg} (c : Ctx s0 st d m p lp D M H L) (hasIns hasBuf hasRew : Bool)
    (hB : hasBuf = decide (M.bufferAuth ≠ Pubkey.zero)) (hRes : M.status = STATUS_RESOLVED)
    (h : tailProg d m hasIns hasRew st = .ok () t) :
    Ctx s0 t d m p lp (dustTailSpec hasIns hasBuf hasRew D M).1 (dustTailSpec hasIns hasBuf hasRew D M).2 H L ∧
    bucketSum (dustTailSpec hasIns hasBuf hasRew D M).1 = bucketSum D := by
  unfold tailProg at h
  repeat' (first | ctx_peel_step h | split at h)
  all_goals
    first
    | exact absurd hRes (by simpa using ‹¬(M.status == STATUS_RESOLVED) = true›)
    | skip
  all_goals
    have hb := buf_spec f c hasIns hasRew h
    cases hasIns
    all_goals cases hasRew
    all_goals refine ⟨?_, ?_⟩
    all_goals simp_all [dustTailSpec, stageOrphanIns, bucketSum]
    all_goals omega

theorem dust_sweep_post {d m p : Ptr} (pf : PFrame d m p) {s t : SvmState} {hasInsAuth hasBufAuth hasRewRec : Bool}
    (hI : hasInsAuth = decide ((Market.read s m).insuranceAuth ≠ Pubkey.zero))
    (hB : hasBufAuth = decide ((Market.read s m).bufferAuth ≠ Pubkey.zero))
    (hR : hasRewRec = decide ((Market.read s m).rewardRecipient ≠ Pubkey.zero))
    (hPos : (Market.read s m).totalPosPnl = 0) (hRes : (Market.read s m).status = STATUS_RESOLVED)
    (h : sweepResolvedDust d m s = .ok () t) :
    Dex.read t d = (dustSweepSpec hasInsAuth hasBufAuth hasRewRec (Dex.read s d) (Market.read s m)).1 ∧
    Market.read t m = (dustSweepSpec hasInsAuth hasBufAuth hasRewRec (Dex.read s d) (Market.read s m)).2 ∧
    bucketSum (Dex.read t d) = bucketSum (Dex.read s d) := by
  let f := pf.leg (i := 0) (by decide)
  have c : Ctx s s d m p (legPtrAt p 0) (Dex.read s d) (Market.read s m)
      (PortfolioHeader.read s p) (Leg.read s (legPtrAt p 0)) := ⟨rfl, rfl, rfl, rfl, MemStackOr.refl _ _⟩
  subst hI hB hR
  have eI : readPubkey s (Market.ptr_insuranceAuth m) = (Market.read s m).insuranceAuth := rfl
  have eR : readPubkey s (Market.ptr_rewardRecipient m) = (Market.read s m).rewardRecipient := rfl
  rcases Classical.em ((Market.read s m).insuranceAuth = Pubkey.zero) with zI | zI
  all_goals rcases Classical.em ((Market.read s m).bufferAuth = Pubkey.zero) with zB | zB
  all_goals rcases Classical.em ((Market.read s m).rewardRecipient = Pubkey.zero) with zR | zR
  all_goals
    unfold sweepResolvedDust at h
    ctx_peel h
    split at h
    · ctx_peel h
      generalize tailEq : (Market.get_status m >>= _) = tail at h
      have tailEq' : tail = tailProg d m (!decide (readPubkey s (Market.ptr_insuranceAuth m) = Pubkey.zero))
          (!decide (readPubkey s (Market.ptr_rewardRecipient m) = Pubkey.zero)) := tailEq.symm.trans rfl
      subst tailEq'
      clear tailEq
      repeat' (first | ctx_peel_step h | split at h)
      all_goals
        first
        | (exfalso
           simp_all
           done)
        | (have hs := tail_spec f c _ (decide ((Market.read s m).bufferAuth ≠ Pubkey.zero)) _ rfl
             (by simpa using hRes) h
           refine ⟨hs.1.rd.trans ?_, hs.1.rm.trans ?_, hs.1.rd ▸ ?_⟩
           all_goals simp_all [dustSweepSpec, stageResidual, dustTailSpec, stageOrphanIns, stageOrphanBuf, bucketSum]
           all_goals omega)
    · exfalso
      simp_all

/-- Guard-free closed form of the final market fields, for every `(hasIns, hasBuf, hasRew)` combination. -/
theorem dust_sweep_market_fields (hasIns hasBuf hasRew : Bool) (D : Dex) (M r : Market)
    (hr : r = (dustSweepSpec hasIns hasBuf hasRew D M).2) :
    r.realizedPool = 0 ∧ r.insFronted = 0 ∧
    r.insurance = (if !hasIns && hasRew then 0 else M.insurance + (if hasIns || !hasRew then M.realizedPool else 0)) +
      (if !hasBuf && !hasRew && hasIns then M.buffer else 0) ∧
    r.rewardAccrued = M.rewardAccrued + (if hasIns || !hasRew then 0 else M.realizedPool) +
      (if !hasIns && hasRew then M.insurance else 0) + (if !hasBuf && hasRew then M.buffer else 0) ∧
    r.buffer = (if !hasBuf && (hasRew || hasIns) then 0 else M.buffer) := by
  have z : ∀ x : UInt64, ¬ x > 0 → x = 0 := fun x hx => by
    apply UInt64.toNat_inj.mp
    have : ¬ 0 < x.toNat := fun h => hx (UInt64.lt_iff_toNat_lt.mpr h)
    simpa using this
  subst hr
  cases hasIns
  all_goals cases hasBuf
  all_goals cases hasRew
  all_goals
    by_cases h1 : M.realizedPool > 0
    all_goals by_cases h2 : M.insurance > 0
    all_goals by_cases h3 : M.buffer > 0
    all_goals simp [dustSweepSpec, stageResidual, stageOrphanIns, stageOrphanBuf, h1, h2, h3,
      z M.realizedPool, z M.insurance, z M.buffer]

/-- Every routing case of the three stages, as exact field equations over the stage results (`r1` residual,
`r2` after orphan insurance, `r3` final). Note the compiled fallback: with neither `insuranceAuth` nor
`rewardRecipient`, the residual still goes to `insurance` (`realizedPool` is always cleared). -/
def DustRouting (hasIns hasBuf hasRew : Bool) (D : Dex) (M : Market) : Prop :=
  let r1 := stageResidual hasIns hasRew D M
  let r2 := stageOrphanIns hasIns hasRew r1.1 r1.2
  let r3 := dustSweepSpec hasIns hasBuf hasRew D M
  (M.realizedPool > 0 → hasIns = true → r1.2.realizedPool = 0 ∧ r1.2.insurance = M.insurance + M.realizedPool ∧
    r1.1.totalResidual = D.totalResidual - M.realizedPool ∧
    r1.1.totalInsurance = D.totalInsurance + M.realizedPool) ∧
  (M.realizedPool > 0 → hasIns = false → hasRew = true → r1.2.realizedPool = 0 ∧
    r1.2.rewardAccrued = M.rewardAccrued + M.realizedPool ∧ r1.2.insurance = M.insurance ∧
    r1.1.totalResidual = D.totalResidual - M.realizedPool ∧
    r1.1.totalRewards = D.totalRewards + M.realizedPool) ∧
  (M.realizedPool > 0 → hasIns = false → hasRew = false → r1.2.realizedPool = 0 ∧
    r1.2.insurance = M.insurance + M.realizedPool ∧ r1.1.totalResidual = D.totalResidual - M.realizedPool ∧
    r1.1.totalInsurance = D.totalInsurance + M.realizedPool) ∧
  (hasIns = false → hasRew = true → r1.2.insurance > 0 → r2.2.insurance = 0 ∧
    r2.2.rewardAccrued = r1.2.rewardAccrued + r1.2.insurance ∧
    r2.1.totalInsurance = r1.1.totalInsurance - r1.2.insurance ∧
    r2.1.totalRewards = r1.1.totalRewards + r1.2.insurance) ∧
  ((hasIns = true ∨ hasRew = false) → r2.2.insurance = r1.2.insurance ∧
    r2.2.rewardAccrued = r1.2.rewardAccrued ∧ r2.1 = r1.1) ∧
  (hasBuf = false → r2.2.buffer > 0 → hasRew = true → r3.2.buffer = 0 ∧
    r3.2.rewardAccrued = r2.2.rewardAccrued + r2.2.buffer ∧
    r3.1.totalBuffer = r2.1.totalBuffer - r2.2.buffer ∧ r3.1.totalRewards = r2.1.totalRewards + r2.2.buffer) ∧
  (hasBuf = false → r2.2.buffer > 0 → hasRew = false → hasIns = true → r3.2.buffer = 0 ∧
    r3.2.insurance = r2.2.insurance + r2.2.buffer ∧
    r3.1.totalBuffer = r2.1.totalBuffer - r2.2.buffer ∧
    r3.1.totalInsurance = r2.1.totalInsurance + r2.2.buffer) ∧
  (hasBuf = false → r2.2.buffer > 0 → hasRew = false → hasIns = false → r3 = (r2.1, r2.2)) ∧
  ((hasBuf = true ∨ ¬ r2.2.buffer > 0) → r3 = (r2.1, r2.2))

theorem stageOrphanBuf_noop {hasIns hasBuf hasRew : Bool} {D : Dex} {M : Market}
    (h : hasBuf = true ∨ ¬ M.buffer > 0) : stageOrphanBuf hasIns hasBuf hasRew D M = (D, M) := by
  unfold stageOrphanBuf
  rcases h with h | h
  · simp [h]
  · simp [h]

theorem stageOrphanBuf_none {hasIns hasBuf hasRew : Bool} {D : Dex} {M : Market}
    (h1 : hasBuf = false) (h2 : M.buffer > 0) (h3 : hasRew = false) (h4 : hasIns = false) :
    stageOrphanBuf hasIns hasBuf hasRew D M = (D, M) := by
  unfold stageOrphanBuf
  simp [h1, h2, h3, h4]

theorem stageOrphanIns_noop {hasIns hasRew : Bool} {D : Dex} {M : Market}
    (h : hasIns = true ∨ hasRew = false) : stageOrphanIns hasIns hasRew D M = (D, { M with insFronted := 0 }) := by
  unfold stageOrphanIns
  rcases h with h | h
  · simp [h]
  · simp [h]

theorem dust_routing_cases (hasIns hasBuf hasRew : Bool) (D : Dex) (M : Market) :
    DustRouting hasIns hasBuf hasRew D M := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, fun h1 h2 h3 h4 => ?_, fun h => ?_⟩
  · intro h1 h2
    subst h2
    simp [stageResidual, h1]
  · intro h1 h2 h3
    subst h2 h3
    simp [stageResidual, h1]
  · intro h1 h2 h3
    subst h2 h3
    simp [stageResidual, h1]
  · intro h1 h2 h3
    subst h1 h2
    simp [stageOrphanIns, h3]
  · intro h
    refine ⟨?_, ?_, ?_⟩
    all_goals simp [stageOrphanIns_noop h]
  · intro h1 h2 h3
    subst h1 h3
    simp [dustSweepSpec, stageOrphanBuf, h2]
  · intro h1 h2 h3 h4
    subst h1 h3 h4
    simp [dustSweepSpec, stageOrphanBuf, h2]
  · exact stageOrphanBuf_none h1 h2 h3 h4
  · exact stageOrphanBuf_noop h

theorem dust_sweep_capital (hasIns hasBuf hasRew : Bool) (D : Dex) (M : Market) :
    (dustSweepSpec hasIns hasBuf hasRew D M).1.totalCapital = D.totalCapital := by
  cases hasIns
  all_goals cases hasBuf
  all_goals cases hasRew
  all_goals
    by_cases h1 : M.realizedPool > 0
    all_goals by_cases h2 : M.insurance > 0
    all_goals by_cases h3 : M.buffer > 0
    all_goals simp [dustSweepSpec, stageResidual, stageOrphanIns, stageOrphanBuf, h1, h2, h3]

/-- **P0.8: exhaustive routing of residual dust, orphan insurance and orphan buffer in the compiled
`sweepResolvedDust`.** For a successful run on a resolved market with `totalPosPnl = 0`, with
`hasInsAuth` / `hasBufAuth` / `hasRewRec` the non-zero-ness of `insuranceAuth` / `bufferAuth` /
`rewardRecipient`, writing `D` / `M` for the dex and market before:
* the final dex and market are exactly `dustSweepSpec` (residual → insurance if `hasInsAuth`, else rewards if
  `hasRewRec`, else — compiled fallback — insurance, always clearing `realizedPool`. Orphan insurance
  (`¬hasInsAuth`) → rewards if `hasRewRec`, else stays. Orphan buffer (`¬hasBufAuth`) → rewards if `hasRewRec`,
  else insurance if `hasInsAuth`, else stays), with the matching `dex.total*` moves,
* every routing case holds as an exact field equation (`DustRouting`),
* the guard-free closed form of the five touched market fields holds for all eight flag combinations,
* the four buckets `totalResidual + totalInsurance + totalBuffer + totalRewards` are conserved exactly (in `ℕ`,
  no wrap: the checked adds/subs succeeded) and `totalCapital` is untouched. -/
theorem resolved_dust_routing_exhaustive {d m p : Ptr} (pf : PFrame d m p) {s t : SvmState}
    {hasInsAuth hasBufAuth hasRewRec : Bool}
    (hI : hasInsAuth = decide ((Market.read s m).insuranceAuth ≠ Pubkey.zero))
    (hB : hasBufAuth = decide ((Market.read s m).bufferAuth ≠ Pubkey.zero))
    (hR : hasRewRec = decide ((Market.read s m).rewardRecipient ≠ Pubkey.zero))
    (hPos : (Market.read s m).totalPosPnl = 0) (hRes : (Market.read s m).status = STATUS_RESOLVED)
    (h : sweepResolvedDust d m s = .ok () t) :
    (Dex.read t d = (dustSweepSpec hasInsAuth hasBufAuth hasRewRec (Dex.read s d) (Market.read s m)).1 ∧
      Market.read t m = (dustSweepSpec hasInsAuth hasBufAuth hasRewRec (Dex.read s d) (Market.read s m)).2) ∧
    DustRouting hasInsAuth hasBufAuth hasRewRec (Dex.read s d) (Market.read s m) ∧
    ((Market.read t m).realizedPool = 0 ∧ (Market.read t m).insFronted = 0 ∧
      (Market.read t m).insurance =
        (if !hasInsAuth && hasRewRec then 0 else (Market.read s m).insurance +
          (if hasInsAuth || !hasRewRec then (Market.read s m).realizedPool else 0)) +
        (if !hasBufAuth && !hasRewRec && hasInsAuth then (Market.read s m).buffer else 0) ∧
      (Market.read t m).rewardAccrued = (Market.read s m).rewardAccrued +
        (if hasInsAuth || !hasRewRec then 0 else (Market.read s m).realizedPool) +
        (if !hasInsAuth && hasRewRec then (Market.read s m).insurance else 0) +
        (if !hasBufAuth && hasRewRec then (Market.read s m).buffer else 0) ∧
      (Market.read t m).buffer =
        (if !hasBufAuth && (hasRewRec || hasInsAuth) then 0 else (Market.read s m).buffer)) ∧
    (bucketSum (Dex.read t d) = bucketSum (Dex.read s d) ∧
      (Dex.read t d).totalCapital = (Dex.read s d).totalCapital) := by
  obtain ⟨hD, hM, hSum⟩ := dust_sweep_post pf hI hB hR hPos hRes h
  refine ⟨⟨hD, hM⟩, dust_routing_cases _ _ _ _ _, ?_, hSum, ?_⟩
  · rw [hM]
    exact dust_sweep_market_fields _ _ _ _ _ _ rfl
  · rw [hD]
    exact dust_sweep_capital _ _ _ _ _

#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedDustRouting."
end Percolator.Verify.TypedDustRouting
