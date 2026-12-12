import Percolator.Verify.TypedIncentivesSpecs
open LeanSVM.AccountView (dataPtr keyPtr ownerPtr nextCursor)
open LeanSVM LeanSVM.Input LeanSVM.CPI LeanSVM.Verify LeanSVM.Verify.DoStep
  LeanSVM.Verify.SvmPeel
open Percolator Percolator.GovernanceModule Percolator.IncentivesModule
open Percolator.Verify.TypedIncentivesSpecs
namespace Percolator.Verify.TypedIncentivesGenesisSpecs

private theorem my_cpiFree_bind {α β : Type}
    {m : SolanaM α} {f : α → SolanaM β}
    (hm : CpiHandlerFree m)
    (hf : ∀ a, CpiHandlerFree (f a)) :
    CpiHandlerFree (m >>= f) := by
  intro h2 s s' b h
  obtain ⟨a, s1, h1, h2'⟩ :=
    (bind_ok_iff m f b s s').mp h
  exact (bind_ok_iff m f b _ _).mpr
    ⟨a, { s1 with cpiHandler := h2 },
      hm h2 s s1 a h1, hf a h2 s1 s' b h2'⟩

private theorem my_cpiFree_ite {α : Type}
    (p : Prop) [Decidable p]
    {a b : SolanaM α}
    (ha : CpiHandlerFree a) (hb : CpiHandlerFree b) :
    CpiHandlerFree (if p then a else b) := by
  split
  · assumption
  · assumption

private theorem cpiFree_initGenesisTarget
    (cfg target : AccountView) (progId ixEntry : Ptr)
    (idx maxTargets weightSum : UInt64) :
    CpiHandlerFree (initGenesisTarget cfg target
      progId ixEntry idx maxTargets weightSum) := by
  unfold initGenesisTarget
  cpi_free

private theorem cpiFree_initGenesisDone (cfg : AccountView) (idx weightSum : UInt64) :
    CpiHandlerFree (initGenesisDone cfg idx weightSum) := by
  unfold initGenesisDone
  cpi_free

private theorem cpiFree_initGenesisStep (n : UInt64) (cfg : AccountView) (progId ixBase : Ptr)
    (cur : AccountView) (idx count maxTargets weightSum : UInt64)
    {k : AccountView → UInt64 → UInt64 → SolanaM Unit}
    (hk : ∀ c i w, CpiHandlerFree (k c i w)) :
    CpiHandlerFree (initGenesisStep n cfg progId ixBase cur idx count maxTargets weightSum k) := by
  unfold initGenesisStep
  apply my_cpiFree_ite
  · apply my_cpiFree_bind
    · cpi_free
    intro _
    apply my_cpiFree_bind
    · exact cpiFree_initGenesisTarget cfg cur progId (ixBase + idx * 73) idx maxTargets weightSum
    intro newSum
    apply my_cpiFree_ite
    · apply my_cpiFree_bind
      · cpi_free
      intro next
      exact hk next (idx + 1) newSum
    · exact cpiFree_initGenesisDone cfg (idx + 1) newSum
  · exact cpiFree_initGenesisDone cfg idx weightSum

private theorem cpiFree_initGenesisBound15 (n : UInt64) (cfg : AccountView) (progId ixBase : Ptr)
    (cur : AccountView) (count maxTargets : UInt64) :
    CpiHandlerFree (initGenesisBound15 n cfg progId ixBase cur count maxTargets) := by
  unfold initGenesisBound15
  iterate 15
    apply cpiFree_initGenesisStep
    intro _ _ _
  exact cpiFree_initGenesisDone cfg _ _

theorem incentives_initWithGenesis_cpi_free
    (input : Ptr) :
    CpiHandlerFree
      (handleInitWithGenesisTargets input) := by
  unfold handleInitWithGenesisTargets
  apply my_cpiFree_bind
  · cpi_free
  · intro _
    apply my_cpiFree_bind
    · cpi_free
    · intro ⟨n, cfg, ix, progId⟩
      apply my_cpiFree_ite
      · apply my_cpiFree_bind
        · cpi_free
        intro _
        apply my_cpiFree_bind
        · cpi_free
        intro initCount
        apply my_cpiFree_bind
        · cpi_free
        intro _
        apply my_cpiFree_bind
        · cpi_free
        intro entryBytes
        apply my_cpiFree_bind
        · cpi_free
        intro needed
        apply my_cpiFree_bind
        · cpi_free
        intro _
        apply my_cpiFree_bind
        · cpi_free
        intro maxTargets
        apply my_cpiFree_bind
        · cpi_free
        intro _
        apply my_cpiFree_bind
        · cpi_free
        intro _
        apply my_cpiFree_bind
        · cpi_free
        intro mint
        apply my_cpiFree_bind
        · cpi_free
        intro tokProg
        apply my_cpiFree_bind
        · cpi_free
        intro firstTarget
        exact cpiFree_initGenesisBound15 n cfg progId (ix.ptr + 114) firstTarget
          initCount.toUInt64 maxTargets
      · cpi_free

private theorem effValue_zero_activate
    (v : UInt64) (e : UInt64) :
    effValue v 0 (0 : UInt64) e = v := by
  unfold effValue
  simp

abbrev GenesisLiveness
    (initEpochMint terminalEpochMint : UInt64)
    (genesisWeight : UInt64) : Prop :=
  0 < initEpochMint.toNat ∧
  initEpochMint.toNat <= terminalEpochMint.toNat ∧
  0 < genesisWeight.toNat ∧
  genesisWeight.toNat <= 10_000 ∧
  0 < targetEpochCapNat initEpochMint.toNat genesisWeight.toNat

theorem incentives_genesis_bootstrap_epoch0_cap
    (init ramp terminal : UInt64)
    (_hInit : 0 < init.toNat)
    (hLe : init.toNat <= terminal.toNat) :
    (baseEpochMint init ramp terminal 0).toNat =
      init.toNat := by
  rw [baseEpochMint_toNat _ _ _ _
    (UInt64.le_iff_toNat_le.mpr hLe)]
  unfold baseEpochMintNat
  have : (0 : UInt64).toNat = 0 := rfl
  rw [this]
  omega

theorem incentives_genesis_sole_submitter_payout
    (score cap totalScore : UInt64)
    (hSole : score = totalScore)
    (hPos : 0 < totalScore.toNat)
    (_hCap : 0 < cap.toNat) :
    score.toNat * cap.toNat / totalScore.toNat =
      cap.toNat := by
  rw [hSole]
  exact Nat.mul_div_cancel_left cap.toNat hPos

theorem incentives_genesis_liveness_chain
    (initEpochMint rampStep terminalEpochMint : UInt64)
    (genesisWeight : UInt64)
    (live : GenesisLiveness initEpochMint
      terminalEpochMint genesisWeight) :
    let base := baseEpochMintNat initEpochMint.toNat
      rampStep.toNat terminalEpochMint.toNat 0
    let cap := targetEpochCapNat base genesisWeight.toNat
    0 < cap ∧ cap = targetEpochCapNat initEpochMint.toNat genesisWeight.toNat ∧
    (∀ shares : Nat, 0 < shares → shares * cap / shares = cap ∧ 0 < shares * cap / shares) ∧
    (forall e : UInt64,
      effValue genesisWeight 0 0 e = genesisWeight) := by
  obtain ⟨_, hLe, _, _, hSlice⟩ := live
  have baseEq : baseEpochMintNat initEpochMint.toNat
      rampStep.toNat terminalEpochMint.toNat 0 = initEpochMint.toNat := by
    unfold baseEpochMintNat
    omega
  simp only [baseEq]
  refine ⟨hSlice, True.intro, fun shares positive => ?_, fun e => effValue_zero_activate _ e⟩
  rw [Nat.mul_div_cancel_left _ positive]
  exact ⟨rfl, hSlice⟩

theorem incentives_initGenesis_target_immediately_active
    (cfg target : AccountView) (progId ixEntry : Ptr)
    (idx maxTargets weightSum : UInt64)
    (s s' : SvmState) (newSum : UInt64)
    (hLo : 265 <= s.stackSp.toNat)
    (hHi : s.stackSp.toNat <= STACK_MEM_HI.toNat)
    (h : initGenesisTarget cfg target progId ixEntry
      idx maxTargets weightSum s = .ok newSum s')
    (valid : SpanValid (dataPtr target)
      IncentiveTarget.size) :
    let t := IncentiveTarget.read s' (dataPtr target)
    t.pendingActivateEpoch = 0 ∧
    t.pendingWeight = 0 ∧
    0 < t.activeWeight.toNat ∧
    t.activeWeight.toNat <= 10_000 ∧
    (forall e : UInt64,
      effValue t.activeWeight t.pendingWeight
        t.pendingActivateEpoch e =
          t.activeWeight) := by
  unfold initGenesisTarget checkSized checkPdaKey at h
  simp only [bind_assoc] at h
  svm_symexec h
  have hActEq : (IncentiveTarget.read s'
      (dataPtr target)).activeWeight =
      s.readU64 (ixEntry + 65) := by
    svm_struct_update
  have hPendEq : (IncentiveTarget.read s'
      (dataPtr target)).pendingWeight = 0 := by
    svm_struct_update
  have hEpochEq : (IncentiveTarget.read s'
      (dataPtr target)).pendingActivateEpoch =
        0 := by
    svm_struct_update
  refine ⟨hEpochEq, hPendEq, ?_, ?_,
    fun e => ?_⟩
  · rw [hActEq]
    exact UInt64.lt_iff_toNat_lt.mp hreq_5.1
  · rw [hActEq]
    exact UInt64.le_iff_toNat_le.mp hreq_5.2
  · rw [hEpochEq, hPendEq]
    exact effValue_zero_activate _ e

theorem incentives_initGenesis_weight_bounded
    (cfg target : AccountView) (progId ixEntry : Ptr)
    (idx maxTargets weightSum : UInt64)
    (s s' : SvmState) (newSum : UInt64)
    (hLo : 265 <= s.stackSp.toNat)
    (hHi : s.stackSp.toNat <= STACK_MEM_HI.toNat)
    (h : initGenesisTarget cfg target progId ixEntry
      idx maxTargets weightSum s = .ok newSum s') :
    0 < (s.readU64 (ixEntry + 65)).toNat ∧
    (s.readU64 (ixEntry + 65)).toNat <= 10_000 ∧
    newSum.toNat <= 10_000 ∧
    idx.toNat < maxTargets.toNat ∧
    maxTargets.toNat <= 1024 := by
  unfold initGenesisTarget checkSized checkPdaKey at h
  simp only [bind_assoc] at h
  svm_symexec h
  exact ⟨UInt64.lt_iff_toNat_lt.mp hreq_5.1,
    UInt64.le_iff_toNat_le.mp hreq_5.2,
    hret ▸ UInt64.le_iff_toNat_le.mp hreq_6,
    UInt64.lt_iff_toNat_lt.mp hreq_8.1,
    UInt64.le_iff_toNat_le.mp hreq_8.2⟩

/-- The compiled genesis guard establishes the positive epoch-zero slice used by liveness. -/
theorem incentives_initGenesis_positive_slice
    (cfg target : AccountView) (progId ixEntry : Ptr)
    (idx maxTargets weightSum : UInt64) (s s' : SvmState) (newSum : UInt64)
    (hLo : 265 ≤ s.stackSp.toNat) (hHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (h : initGenesisTarget cfg target progId ixEntry idx maxTargets weightSum s = .ok newSum s') :
    0 < targetEpochCapNat (IncentiveConfig.read s (dataPtr cfg)).initEpochMint.toNat
      (s.readU64 (ixEntry + 65)).toNat := by
  unfold initGenesisTarget checkSized checkPdaKey at h
  simp only [bind_assoc] at h
  svm_symexec h
  have positive := UInt64.lt_iff_toNat_lt.mp hreq_9
  rw [hmulDiv_2] at positive
  exact positive

/-- Each successful genesis-loop iteration adds exactly its target weight to the reservation accumulator. -/
theorem incentives_initGenesis_reserve_added
    (cfg target : AccountView) (progId ixEntry : Ptr)
    (idx maxTargets weightSum : UInt64) (s s' : SvmState) (newSum : UInt64)
    (hLo : 265 ≤ s.stackSp.toNat) (hHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (h : initGenesisTarget cfg target progId ixEntry idx maxTargets weightSum s = .ok newSum s') :
    newSum.toNat = weightSum.toNat + (s.readU64 (ixEntry + 65)).toNat ∧ newSum.toNat ≤ BPS_DEN.toNat := by
  unfold initGenesisTarget checkSized checkPdaKey at h
  simp only [bind_assoc] at h
  svm_symexec h
  constructor
  · rw [hret, MathAuto.toNat_add_eq hadd]
  · exact hret ▸ UInt64.le_iff_toNat_le.mp hreq_6

/-- The terminal genesis step publishes exactly its accumulated reservation and target count. -/
theorem incentives_initGenesisDone_publishes_reserve
    (cfg : AccountView) (idx weightSum : UInt64)
    (s s' : SvmState) (valid : SpanValid (dataPtr cfg) IncentiveConfig.size)
    (h : initGenesisDone cfg idx weightSum s = .ok () s') :
    (IncentiveConfig.read s' (dataPtr cfg)).weightReserve = weightSum ∧
    (IncentiveConfig.read s' (dataPtr cfg)).targetCount = idx := by
  have hEq : IncentiveConfig.read s' (dataPtr cfg) =
      { IncentiveConfig.read s (dataPtr cfg) with targetCount := idx, weightReserve := weightSum } := by
    unfold initGenesisDone at h
    svm_symexec h
    svm_struct_update
  rw [hEq]
  exact ⟨rfl, rfl⟩

private theorem initGenesisTarget_step_bound
    (cfg target : AccountView) (progId ixEntry : Ptr)
    (idx maxTargets weightSum newSum : UInt64)
    (s s' : SvmState)
    (h : initGenesisTarget cfg target progId ixEntry
      idx maxTargets weightSum s = .ok newSum s') :
    newSum.toNat ≤ 10_000 := by
  unfold initGenesisTarget at h
  iterate 8 (obtain ⟨_, _, _, h⟩ :=
    (bind_ok_iff ..).mp h)
  obtain ⟨sum, _, _, h⟩ := (bind_ok_iff ..).mp h
  obtain ⟨_, _, hreq, h⟩ := (bind_ok_iff ..).mp h
  have hle : sum ≤ BPS_DEN :=
    of_decide_eq_true
      ((require_ok_iff ..).mp hreq |>.1)
  iterate 14 (obtain ⟨_, _, _, h⟩ :=
    (bind_ok_iff ..).mp h)
  rw [(pure_ok_iff ..).mp h |>.1]
  exact hle

theorem initGenesisStep_bounded_decomposition
    (n : UInt64) (cfg : AccountView) (progId ixBase : Ptr)
    (cur : AccountView) (idx count maxTargets weightSum : UInt64)
    (k : AccountView → UInt64 → UInt64 → SolanaM Unit)
    (s s' : SvmState) (hlt : idx < count)
    (h : initGenesisStep n cfg progId ixBase cur idx count
      maxTargets weightSum k s = .ok () s') :
    n ≥ idx + 4 ∧
    ∃ (newSum : UInt64) (s₁ : SvmState),
    initGenesisTarget cfg cur progId
      (ixBase + idx * 73) idx maxTargets
      weightSum s = .ok newSum s₁ ∧
    newSum.toNat ≤ 10_000 ∧
    (if idx + 1 < count then
      ∃ (next : AccountView) (s₂ : SvmState),
        nextCursor cur s₁ = .ok next s₂ ∧
        k next (idx + 1) newSum s₂ = .ok () s'
    else
      initGenesisDone cfg (idx + 1) newSum s₁ = .ok () s') := by
  unfold initGenesisStep at h
  simp only [hlt, ↓reduceIte] at h
  obtain ⟨_, s₀, hReq, h1⟩ := (bind_ok_iff ..).mp h
  have ⟨hN, hEq0⟩ := (require_ok_iff ..).mp hReq
  rw [hEq0] at h1
  obtain ⟨newSum, s₁, hStep, h2⟩ := (bind_ok_iff ..).mp h1
  refine ⟨of_decide_eq_true hN, newSum, s₁, hStep,
    initGenesisTarget_step_bound cfg cur progId
      _ idx maxTargets weightSum newSum s s₁ hStep, ?_⟩
  by_cases hMore : idx + 1 < count
  · simp only [hMore, ↓reduceIte] at h2 ⊢
    obtain ⟨next, s₂, hCur, hK⟩ := (bind_ok_iff ..).mp h2
    exact ⟨next, s₂, hCur, hK⟩
  · simp only [hMore, ↓reduceIte] at h2 ⊢
    exact h2

theorem handleInitWithGenesisTargets_init_first
    (input : Ptr) (s s' : SvmState)
    (h : handleInitWithGenesisTargets input s =
      .ok () s') :
    ∃ s₀,
    handleInitIncentives input s = .ok () s₀ := by
  unfold handleInitWithGenesisTargets at h
  obtain ⟨_, s₀, hInit, _⟩ :=
    (bind_ok_iff ..).mp h
  exact ⟨s₀, hInit⟩

/-- A positive raw share-time score receives the positive target slice when it is the sole score. -/
theorem incentives_genesis_to_governance_supply
    (initMint _ramp terminal weight : UInt64)
    (live : GenesisLiveness initMint terminal weight)
    (shares : Nat) (hStake : 0 < shares)
    (payout mintSupply : UInt64)
    (hPayout : payout.toNat = shares * targetEpochCapNat initMint.toNat weight.toNat / shares)
    (hMint : payout.toNat ≤ mintSupply.toNat) :
    0 < shares ∧ 0 < targetEpochCapNat initMint.toNat weight.toNat ∧
    0 < payout.toNat ∧ 0 < mintSupply.toNat := by
  have positive := live.2.2.2.2
  rw [Nat.mul_div_cancel_left _ hStake] at hPayout
  exact ⟨hStake, positive, by omega, by omega⟩

story_theorem story_incentives_genesis_bootstrap :=
  incentives_initWithGenesis_cpi_free ∧
  incentives_initGenesis_target_immediately_active ∧
  incentives_genesis_liveness_chain ∧
  incentives_genesis_bootstrap_epoch0_cap ∧
  incentives_genesis_sole_submitter_payout ∧
  incentives_initGenesis_weight_bounded ∧
  incentives_initGenesis_positive_slice ∧
  incentives_initGenesis_reserve_added ∧
  incentives_initGenesisDone_publishes_reserve ∧
  incentives_genesis_registry ∧
  incentives_registry_trace_global_cap ∧
  initGenesisStep_bounded_decomposition ∧
  handleInitWithGenesisTargets_init_first ∧
  incentives_genesis_to_governance_supply

/-- Genesis weights allocate a separate slice. Rounding can leave dust but cannot exceed the budget. -/
theorem incentives_genesis_target_slice (budget weight : Nat) (bounded : weight ≤ 10_000) :
    targetEpochCapNat budget weight ≤ budget ∧
    (0 < targetEpochCapNat budget weight ↔ 10_000 ≤ budget * weight) := by
  constructor
  · exact Nat.div_le_of_le_mul (Nat.mul_comm 10_000 _ ▸ Nat.mul_le_mul_left budget bounded)
  · unfold targetEpochCapNat
    omega

/-- A sole genesis depositor receives its target's slice using the unweighted share-time denominator. -/
theorem incentives_genesis_isolated_sole_payout (shares budget weight : Nat) (positive : 0 < shares) :
    shares * targetEpochCapNat budget weight / shares = targetEpochCapNat budget weight :=
  Nat.mul_div_cancel_left _ positive

end Percolator.Verify.TypedIncentivesGenesisSpecs
