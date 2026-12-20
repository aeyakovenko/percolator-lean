import Percolator.Core.Proofs.LiquidateNVM0

/-!
# Percolator.Core.Proofs.LiquidateNVM1Helpers

Shared helpers for Mode-1 takeover non-vacuity (`PlainState`, `PlainPres`, `m1_data_props`,
`m1_alloc_taker_leg_fwd`, `m1_credit_taker_fwd`), split cleanly from `LiquidateNV.lean` for
fast incremental compilation (`<= 1,200L` leaf rule).
-/
namespace Percolator.Core.Proofs

open LeanSVM hiding getClockSlot
open LeanSVM.Verify LeanSVM.Verify.MathSpecs LeanSVM.Verify.SymExec LeanSVM.Verify.TxForward
open LeanSVM.Verify.ConstructiveChainAuto LeanSVM.Verify.TxCommitFrame
open LeanSVM.Verify.HandlerContract LeanSVM.Verify.SplTransferAuto
open LeanSVM.Verify.ConstructivePdaTransferAuto
open Percolator Percolator.Core Percolator.Core.Impl Percolator.Core.Audit
open Percolator.Core.Kernels Percolator.Core.Kernels.Specs Percolator.Core.TradeAndLiqOps
open Percolator.Verify.TypedChainComposition Percolator.Verify.PromiseCoreWaveHandlers
open Percolator.Verify.PromiseCoreWaveHandlersLiqFee
open Percolator.Verify.PromiseCoreKernelFwd

/-! ### 1. Plain-State Preservation (`mem`/`stackSp` Only) & Concrete Fast-Path Helpers -/

def PlainState (s0 s : SvmState) : Prop :=
  s = { s0 with mem := s.mem, stackSp := s.stackSp }

theorem PlainState.refl (s : SvmState) : PlainState s s := by
  cases s
  rfl

theorem PlainState.trans {s0 s1 s2 : SvmState}
    (h1 : PlainState s0 s1) (h2 : PlainState s1 s2) : PlainState s0 s2 := by
  unfold PlainState at h1 h2 ⊢
  rw [h2, h1]

def PlainPres {α : Type} (m : SolanaM α) : Prop :=
  ∀ s r t, m s = .ok r t → PlainState s t

theorem PlainPres.of_pureM {α : Type} {m : SolanaM α} (hp : PureM m) : PlainPres m := by
  intro s r t h
  rw [hp s r t h]
  exact PlainState.refl s

theorem PlainPres.bind {α β : Type} {m : SolanaM α} {f : α → SolanaM β}
    (hm : PlainPres m) (hf : ∀ a, PlainPres (f a)) : PlainPres (m >>= f) := by
  intro s r t h
  obtain ⟨a, s1, h1, h2⟩ := (bind_ok_iff ..).mp h
  exact (hm s a s1 h1).trans (hf a s1 r t h2)

theorem PlainPres.ite {α : Type} (c : Prop) [Decidable c] {a b : SolanaM α}
    (ha : PlainPres a) (hb : PlainPres b) : PlainPres (if c then a else b) := by
  split
  · exact ha
  · exact hb

theorem PlainPres.dite {α : Type} (c : Prop) [Decidable c] {a : c → SolanaM α} {b : ¬ c → SolanaM α}
    (ha : ∀ h, PlainPres (a h)) (hb : ∀ h, PlainPres (b h)) : PlainPres (if h : c then a h else b h) := by
  split
  · exact ha _
  · exact hb _

theorem PlainPres.store8 (p o : UInt64) (v : UInt8) : PlainPres (storeU8 p o v) := by
  intro s r t h
  cases h
  exact PlainState.refl _

theorem PlainPres.store64 (p o v : UInt64) : PlainPres (storeU64 p o v) := by
  intro s r t h
  cases h
  exact PlainState.refl _

theorem PlainPres.alloc (n : UInt64) : PlainPres (stackAlloc n) := by
  intro s r t h
  cases h
  exact PlainState.refl _

theorem PlainPres.sub (p o d e : UInt64) : PlainPres (subU64At p o d e) := by
  intro s r t h
  obtain ⟨_, _, _, rfl⟩ := (subU64At_ok_iff ..).mp h
  exact PlainState.refl _

theorem PlainPres.add (p o d : UInt64) : PlainPres (addU64At p o d) := by
  intro s r t h
  obtain ⟨_, _, _, rfl⟩ := (addU64At_ok_iff ..).mp h
  exact PlainState.refl _

theorem PlainPres.addErr (p o d e : UInt64) : PlainPres (addU64AtErr p o d e) := by
  intro s r t h
  obtain ⟨_, _, _, rfl⟩ := (addU64AtErr_ok_iff ..).mp h
  exact PlainState.refl _

theorem PlainPres.md (a b d : UInt64) : PlainPres (Math.mulDiv64 a b d) := by
  intro s r t h
  rcases MathSpecs.mulDiv64_state_eq a b d r s t h with rfl | rfl
  · exact PlainState.refl _
  · exact PlainState.refl _

theorem PlainPres.clock (p : UInt64) : PlainPres (sysGetClock p) := by
  intro s r t h
  unfold sysGetClock at h
  split at h
  · cases h
    exact PlainState.refl _
  · split at h
    · exact nomatch h
    · cases h
      exact PlainState.refl _

macro "plain_pres" " [" rules:term,* "]" : tactic => `(tactic| repeat' first
  | exact PlainPres.of_pureM SvmPeel.PureOp.pureM
  | with_reducible refine PlainPres.bind ?_ (fun _ => ?_)
  | with_reducible refine PlainPres.ite _ ?_ ?_
  | with_reducible refine PlainPres.dite _ (fun _ => ?_) (fun _ => ?_)
  | with_reducible first
    | exact PlainPres.md _ _ _
    | exact PlainPres.store64 _ _ _
    | exact PlainPres.store8 _ _ _
    | exact PlainPres.alloc _
    | exact PlainPres.sub _ _ _ _
    | exact PlainPres.add _ _ _
    | exact PlainPres.addErr _ _ _ _
    | exact PlainPres.clock _
    $[| exact $rules]*
  | rt_delta)

private theorem sync_plain_pres (m p i c : UInt64) : PlainPres (Kernels.syncLegMargins m p i c) := by
  plain_pres []

private theorem winner_plain_pres (d m f a : UInt64) : PlainPres (realizeWinnerPnl d m f a) := by
  plain_pres []

private theorem creditMkt_plain_pres (d m c : UInt64) : PlainPres (creditMarketFromLoser d m c) := by
  plain_pres []

private theorem writeOff_plain_pres (d m s : UInt64) (ab : Bool) : PlainPres (writeOffShortfall d m s ab) := by
  plain_pres []

private theorem firewall_plain_pres (d m p lp a b : UInt64) (ab : Bool) :
    PlainPres (settleFirewallLoss d m p lp a b ab) := by
  plain_pres [creditMkt_plain_pres _ _ _, writeOff_plain_pres _ _ _ _]

theorem settleAndRefreshLeg_plain {d m p i cur : UInt64} {ab : Bool} {s t : SvmState} {r : UInt64}
    (h : settleAndRefreshLeg d m p i cur ab s = .ok r t) : PlainState s t := by
  have hp : PlainPres (settleAndRefreshLeg d m p i cur ab) := by
    plain_pres [sync_plain_pres _ _ _ _, winner_plain_pres _ _ _ _, firewall_plain_pres _ _ _ _ _ _ _]
  exact hp s r t h

private theorem findMktArr_plain (a k i c : UInt64) : PlainPres (findMktInArrLoop a k i c) :=
  PlainPres.of_pureM (Percolator.Verify.AbstractTradeAndLiqSpecs.findMktInArrLoop_pure a k i c)

private theorem findMktTrail_plain (c k r : UInt64) : PlainPres (findMktInTrailLoop c k r) :=
  PlainPres.of_pureM (fun _ _ _ h => (Percolator.Verify.AbstractTradeAndLiqSpecs.findMktInTrailLoop_readback h).1)

theorem freshLoop_plain_pres (pf fc cur idx : UInt64) (rl : Bool) :
    PlainPres (checkAllLegsFreshLoop pf fc cur idx rl) := by
  rw [checkAllLegsFreshLoop]
  plain_pres [findMktArr_plain _ _ _ _, findMktTrail_plain _ _ _, freshLoop_plain_pres pf fc cur (idx + 1) rl]
termination_by MAX_LEGS.toNat - idx.toNat
decreasing_by
  all_goals
    have := UInt64.not_le.mp ‹¬ idx ≥ MAX_LEGS›
    have := LoopAuto.idx_succ_toNat this
    have := UInt64.lt_iff_toNat_lt.mp ‹idx < MAX_LEGS›
    omega

theorem checkAllLegsFreshLoop_plain {pf fc cur idx : UInt64} {rl : Bool} {s t : SvmState}
    (h : checkAllLegsFreshLoop pf fc cur idx rl s = .ok () t) : PlainState s t :=
  freshLoop_plain_pres pf fc cur idx rl s () t h

theorem mulDiv64_1m_1m_ok (s : SvmState) :
    Math.mulDiv64 1_000_000 1_000_000 POS_SCALE s = .ok 1_000_000 s := by
  unfold Math.mulDiv64
  rw [bind_ok_nv (require_succeeds _ _ _ (by decide)), ite_eq_right (by decide),
    ite_eq_left (by decide)]
  rfl

theorem mulDiv64Ceil_1m_1m_ok (s : SvmState) :
    Math.mulDiv64Ceil 1_000_000 1_000_000 POS_SCALE s = .ok 1_000_000 s := by
  unfold Math.mulDiv64Ceil
  rw [bind_ok_nv (require_succeeds _ _ _ (by decide)), ite_eq_right (by decide),
    bind_ok_nv (mulDiv64_1m_1m_ok s), ite_eq_left (by decide), ite_eq_left (by decide)]
  rfl

theorem mulDiv64_1m_500_ok (s : SvmState) :
    Math.mulDiv64 1_000_000 500 BPS_DEN s = .ok 50_000 s := by
  unfold Math.mulDiv64
  rw [bind_ok_nv (require_succeeds _ _ _ (by decide)), ite_eq_right (by decide),
    ite_eq_left (by decide)]
  rfl

/-! ### 2. Concrete Mode-1 Fixture Byte Facts (`decide +kernel`) -/

theorem m1_data_props :
    let d := Core.Abi.mkLiqDexAcct 1_000_000 800_000 200_000
    let m := Core.Abi.mkLiqMktAcct 1_000_000 200_000
    let p := Core.Abi.mkLiqVictimPflAcct 0 200_000 1_000_000
    let lp := Core.Abi.mkLiqTakerPflAcct 600_000
    let dv := Dex.readBytes d.data
    let mv := Market.readBytes m.data
    let pv := PortfolioHeader.readBytes p.data
    let l0 := legAt p.data 0
    let lv := PortfolioHeader.readBytes lp.data
    (d.data.size = Dex.size.toNat ∧
      dv.magic = MAGIC_DEX ∧ dv.decimals = 6 ∧ dv.vaultBump = 255 ∧
      dv.quoteMint = lMintK ∧ dv.vaultPda = lVaultK ∧
      dv.vaultBalance = 1_000_000 ∧ dv.totalCapital = 800_000 ∧ dv.totalBuffer = 200_000 ∧
      dexBucketsConserved dv) ∧
    (m.data.size = Market.size.toNat ∧
      mv.magic = MAGIC_MARKET ∧ mv.status = STATUS_ACTIVE ∧ mv.dex = lDexK ∧
      mv.markPrice = 1_000_000 ∧ mv.lastOracleSlot = 1 ∧ mv.maxStaleness = 10 ∧
      mv.imBps = 5000 ∧ mv.mmBps = 2800 ∧ mv.liqFeeBps = 500 ∧
      mv.oiLong = 2_000_000 ∧ mv.oiShort = 2_000_000 ∧
      mv.rawBasisLong = 2_000_000 ∧ mv.rawBasisShort = 2_000_000 ∧
      mv.adlLong = ADL_ONE ∧ mv.adlShort = ADL_ONE ∧
      mv.kLong = 1_000_000 ∧ mv.kShort = 1_000_000 ∧
      mv.activeLegs = 2 ∧ mv.minMm = 100 ∧ mv.buffer = 200_000 ∧
      mv.marketId = 0) ∧
    (p.data.size = PflOff.size.toNat ∧
      pv.magic = MAGIC_PORTFOLIO ∧ pv.dex = lDexK ∧ pv.owner = Core.Abi.abiWOwnerKey ∧
      pv.capital = 0 ∧ pv.totalLockedMm = 200_000 ∧
      pv.totalMm = 280_000 ∧ pv.totalIm = 500_000 ∧
      l0.active = 1 ∧ l0.side = SIDE_LONG ∧ l0.postOracle = 1 ∧ l0.bankruptMark = 0 ∧
      l0.marketId = 0 ∧ l0.market = lMktK ∧ l0.rawBasis = 1_000_000 ∧
      l0.entryK = 1_000_000 ∧ l0.posPnl = 0 ∧ l0.cachedMm = 280_000 ∧
      l0.cachedIm = 500_000 ∧ l0.lastRefreshSlot = 1 ∧ l0.lockedMm = 200_000 ∧
      (∀ j : Fin 7, (legAt p.data (j.val + 1)).active = 0)) ∧
    (lp.data.size = PflOff.size.toNat ∧
      lv.magic = MAGIC_PORTFOLIO ∧ lv.dex = lDexK ∧ lv.owner = lLiqOwnK ∧
      lv.capital = 600_000 ∧ lv.totalLockedMm = 0 ∧ lv.totalMm = 0 ∧ lv.totalIm = 0 ∧
      (∀ j : Fin 8, (legAt lp.data j.val).active = 0)) ∧
    SplTransferFacts (Core.Abi.mkTokAcct lVaultK lVaultK 1_000_000) Core.Abi.abiMintAcct
      (Core.Abi.mkTokAcct lDestK lLiqOwnK 0) lMintK lVaultK 50_000 6 := by
  dsimp only
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · unfold dexBucketsConserved
    decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · constructor
    all_goals decide +kernel

/-! ### 3. Taker Leg Allocation & Credit Forward Lemmas -/

theorem findLegLoop_idle_nv (p mid : Ptr) (s : SvmState)
    (hIdle : ∀ j : Nat, j < 8 → (Leg.read s (legPtrAt p (UInt64.ofNat j))).active = 0) :
    ∀ k : Nat, k ≤ 8 → findLegLoop p mid (UInt64.ofNat (8 - k)) s = .ok MAX_LEGS s := by
  intro k hk
  induction k with
  | zero =>
    unfold findLegLoop
    rw [dite_eq_left_of_eq_true (eq_true (by decide))]
    rfl
  | succ k ih =>
    have hLt : 8 - (k + 1) < 8 := by omega
    have hGeF : ¬ (UInt64.ofNat (8 - (k + 1)) ≥ MAX_LEGS) := by
      intro hGe
      have h1 := UInt64.le_iff_toNat_le.mp hGe
      rw [u64_ofNat_small_nv _ (by omega)] at h1
      have hM : MAX_LEGS.toNat = 8 := rfl
      omega
    have hAct : Leg.get_active (legPtrAt p (UInt64.ofNat (8 - (k + 1)))) s = .ok 0 s := by
      change SvmStep.ok (Leg.read s (legPtrAt p (UInt64.ofNat (8 - (k + 1))))).active s = _
      rw [hIdle _ hLt]
    have hNext : UInt64.ofNat (8 - (k + 1)) + 1 = UInt64.ofNat (8 - k) := by
      apply UInt64.toNat_inj.mp
      have h1 : (1 : UInt64).toNat = 1 := rfl
      rw [u64_add_toNat_noWrap (by rw [u64_ofNat_small_nv _ (by omega)]; omega),
        u64_ofNat_small_nv _ (by omega), u64_ofNat_small_nv _ (by omega)]
      omega
    unfold findLegLoop
    rw [dite_eq_right_of_eq_false (eq_false hGeF), bind_ok_nv hAct, ite_eq_right (by decide), hNext]
    exact ih (by omega)

theorem findEmptySlotLoop_zero_nv (p : Ptr) (s : SvmState)
    (hAct0 : (Leg.read s (legPtrAt p 0)).active = 0) :
    findEmptySlotLoop p 0 s = .ok 0 s := by
  unfold findEmptySlotLoop
  rw [dite_eq_right_of_eq_false (eq_false (by decide))]
  have hAct : Leg.get_active (legPtrAt p 0) s = .ok 0 s := by
    change SvmStep.ok (Leg.read s (legPtrAt p 0)).active s = _
    rw [hAct0]
  rw [bind_ok_nv hAct, ite_eq_left (by decide)]
  rfl

theorem leg_read_after_pubkeyCopy_nv {lp src : Ptr} {s : SvmState}
    (hVl : SpanValid lp Leg.size) (hSrcNW : src.toNat + 32 ≤ 2 ^ 64)
    (hDisj : spansDisjoint src 32 lp Leg.size) :
    let t := writePubkey s (lp + Leg.marketOff) (readPubkey s src)
    pubkeyCopy (lp + Leg.marketOff) src s = .ok () t ∧
    Leg.read t lp = { Leg.read s lp with market := readPubkey s src } ∧
    StructMemWrites lp [{ off := Leg.marketOff, size := 32 }] s t := by
  have hMktOff : Leg.marketOff.toNat = 16 := rfl
  have hSz : Leg.size.toNat = 104 := by decide
  have h32 : (32 : UInt64).toNat = 32 := rfl
  have h8 : (8 : UInt64).toNat = 8 := rfl
  have h16 : (16 : UInt64).toNat = 16 := rfl
  have h24 : (24 : UInt64).toNat = 24 := rfl
  have hBaseNW : lp.toNat + 104 < 2 ^ 64 := by
    have := hVl.2
    omega
  have hMktPtr : (lp + Leg.marketOff).toNat = lp.toNat + 16 := u64_add_toNat_noWrap (by omega)
  have hPkNW : (lp + Leg.marketOff).toNat + 32 ≤ 2 ^ 64 := by omega
  have hOut : ∀ x, ¬ inSpan (lp + Leg.marketOff) 32 x →
      (writePubkey s (lp + Leg.marketOff) (readPubkey s src)).mem x = s.mem x :=
    fun x hx => mem_writePubkey_outside_span s (lp + Leg.marketOff) x (readPubkey s src) hPkNW hx
  have hOutField (off sz : UInt64) (hDisjF : off.toNat + sz.toNat ≤ 16 ∨ 48 ≤ off.toNat)
      (hFit : off.toNat + sz.toNat ≤ 104) :
      memEqRange (writePubkey s (lp + Leg.marketOff) (readPubkey s src)).mem s.mem (lp + off) sz := by
    intro x hx
    apply hOut
    intro hIn
    have hAdd : (lp + off).toNat = lp.toNat + off.toNat := u64_add_toNat_noWrap (by omega)
    have h1 : (lp + off).toNat ≤ x.toNat ∧ x.toNat < (lp + off).toNat + sz.toNat := hx
    have h2 : (lp + Leg.marketOff).toNat ≤ x.toNat ∧ x.toNat < (lp + Leg.marketOff).toNat + 32 := hIn
    omega
  have hRd8 (off : UInt64) (hD : off.toNat + 1 ≤ 16 ∨ 48 ≤ off.toNat) (hF : off.toNat + 1 ≤ 104) :
      (writePubkey s (lp + Leg.marketOff) (readPubkey s src)).readU8 (lp + off) = s.readU8 (lp + off) := by
    change (writePubkey s (lp + Leg.marketOff) (readPubkey s src)).mem (lp + off) = s.mem (lp + off)
    have h1 : (1 : UInt64).toNat = 1 := rfl
    exact hOutField off 1 hD hF (lp + off) ⟨Nat.le_refl _, by omega⟩
  have hRd64 (off : UInt64) (hD : off.toNat + 8 ≤ 16 ∨ 48 ≤ off.toNat) (hF : off.toNat + 8 ≤ 104) :
      (writePubkey s (lp + Leg.marketOff) (readPubkey s src)).readU64 (lp + off) = s.readU64 (lp + off) :=
    readU64_eq_of_memEqRange (by
      have hAdd : (lp + off).toNat = lp.toNat + off.toNat := u64_add_toNat_noWrap (by omega)
      omega) (hOutField off 8 hD hF)
  have hPkRun : pubkeyCopy (lp + Leg.marketOff) src s =
      .ok () (writePubkey s (lp + Leg.marketOff) (readPubkey s src)) := by
    let dst := lp + Leg.marketOff
    have hDst : dst.toNat = lp.toNat + 16 := hMktPtr
    have hDsp (k1 k2 : UInt64) (hk1 : k1.toNat ≤ 24) (hk2 : k2.toNat ≤ 24) :
        spansDisjoint (dst + k1) 8 (src + k2) 8 := by
      have ha1 := u64_add_toNat_noWrap (a := dst) (b := k1) (by omega)
      have ha2 := u64_add_toNat_noWrap (a := src) (b := k2) (by omega)
      rcases hDisj with h1 | h2
      · right
        omega
      · left
        omega
    have hRdW (st : SvmState) (k1 k2 : UInt64) (v : UInt64) (hk1 : k1.toNat ≤ 24) (hk2 : k2.toNat ≤ 24) :
        (st.writeU64 (dst + k1) v).readU64 (src + k2) = st.readU64 (src + k2) :=
      readU64_writeU64_disjoint_span st (dst + k1) (src + k2) v
        (by have := u64_add_toNat_noWrap (a := dst) (b := k1) (by omega); omega)
        (by have := u64_add_toNat_noWrap (a := src) (b := k2) (by omega); omega)
        (hDsp k1 k2 hk1 hk2)
    have hRdW0 (st : SvmState) (k2 : UInt64) (v : UInt64) (hk2 : k2.toNat ≤ 24) :
        (st.writeU64 dst v).readU64 (src + k2) = st.readU64 (src + k2) := by
      have h0 : dst + 0 = dst := UInt64.add_zero dst
      rw [← h0]
      exact hRdW st 0 k2 v (by decide) hk2
    let w0 := s.readU64 src
    let s1 := s.writeU64 dst w0
    let w1 := s.readU64 (src + 8)
    let s2 := s1.writeU64 (dst + 8) w1
    let w2 := s.readU64 (src + 16)
    let s3 := s2.writeU64 (dst + 16) w2
    let w3 := s.readU64 (src + 24)
    have h1 : rawLoadU64 (src + 8) s1 = .ok w1 s1 := by
      change SvmStep.ok (s1.readU64 (src + 8)) s1 = _
      rw [hRdW0 s 8 w0 (by decide)]
    have h2 : rawLoadU64 (src + 16) s2 = .ok w2 s2 := by
      change SvmStep.ok (s2.readU64 (src + 16)) s2 = _
      rw [hRdW s1 8 16 w1 (by decide) (by decide), hRdW0 s 16 w0 (by decide)]
    have h3 : rawLoadU64 (src + 24) s3 = .ok w3 s3 := by
      change SvmStep.ok (s3.readU64 (src + 24)) s3 = _
      rw [hRdW s2 16 24 w2 (by decide) (by decide), hRdW s1 8 24 w1 (by decide) (by decide),
        hRdW0 s 24 w0 (by decide)]
    unfold pubkeyCopy writePubkey readPubkey
    rw [bind_ok_nv (rfl : rawLoadU64 src s = .ok w0 s),
      bind_ok_nv (rfl : rawStoreU64 dst w0 s = .ok () s1),
      bind_ok_nv h1, bind_ok_nv (rfl : rawStoreU64 (dst + 8) w1 s1 = .ok () s2),
      bind_ok_nv h2, bind_ok_nv (rfl : rawStoreU64 (dst + 16) w2 s2 = .ok () s3),
      bind_ok_nv h3]
    rfl
  refine ⟨hPkRun, ?_, ?_⟩
  · unfold Leg.read
    rw [hRd8 Leg.activeOff (by decide) (by decide),
      hRd8 Leg.sideOff (by decide) (by decide),
      hRd8 Leg.bankruptMarkOff (by decide) (by decide),
      hRd8 Leg.postOracleOff (by decide) (by decide),
      hRd64 Leg.marketIdOff (by decide) (by decide),
      readPubkey_writePubkey_same s (lp + Leg.marketOff) (readPubkey s src) hPkNW,
      hRd64 Leg.rawBasisOff (by decide) (by decide),
      hRd64 Leg.entryKOff (by decide) (by decide),
      hRd64 Leg.posPnlOff (by decide) (by decide),
      hRd64 Leg.cachedMmOff (by decide) (by decide),
      hRd64 Leg.cachedImOff (by decide) (by decide),
      hRd64 Leg.lastRefreshSlotOff (by decide) (by decide),
      hRd64 Leg.lockedMmOff (by decide) (by decide)]
  · intro x hx
    apply hOut
    intro hIn
    exact hx (Or.inr ⟨{ off := Leg.marketOff, size := 32 }, List.mem_cons_self, hIn⟩)

theorem m1_alloc_taker_leg_fwd {d m p keyPtr : Ptr} (pf : PFrame d m p) {s0 s : SvmState}
    {D : Dex} {M : Market} {H : PortfolioHeader} {L : Leg}
    (c : Ctx s0 s d m p (legPtrAt p 0) D M H L)
    (hIdle : ∀ j : Nat, j < 8 → (Leg.read s (legPtrAt p (UInt64.ofNat j))).active = 0)
    (hKey : readPubkey s keyPtr = lMktK)
    (hKeyDisj : spansDisjoint keyPtr 32 (legPtrAt p 0) Leg.size)
    (hKeyLo : STACK_MEM_HI.toNat ≤ keyPtr.toNat)
    (hKeyNW : keyPtr.toNat + 32 ≤ 2 ^ 64) :
    let L1 : Leg := { L with
      active := 1, side := SIDE_FLAT, marketId := 0, market := lMktK,
      rawBasis := 0, entryK := K_ZERO, posPnl := 0, cachedMm := 0,
      cachedIm := 0, lastRefreshSlot := 0, lockedMm := 0 }
    ∃ sAl,
      findOrAllocLegSlot p keyPtr 0 s = .ok 0 sAl ∧
      sAl.stackSp = s.stackSp ∧
      Ctx s0 sAl d m p (legPtrAt p 0) D M H L1 := by
  have f0 := pf.leg (by decide : (0 : UInt64).toNat < 8)
  have hFl : findLegLoop p 0 0 s = .ok MAX_LEGS s := findLegLoop_idle_nv p 0 s hIdle 8 (Nat.le_refl 8)
  have hFe := findEmptySlotLoop_zero_nv p s (hIdle 0 (by decide))
  let lp := legPtrAt p 0
  let s1 := s.writeU8 (lp + Leg.activeOff) 1
  have hR1 := Leg.read_after_set_active lp 1 s s1 f0.vl rfl
  have c1 := c.wL f0 (by decide) (by decide) (hR1.1.trans (by rw [c.rl])) hR1.2
  let s2 := s1.writeU8 (lp + Leg.sideOff) SIDE_FLAT
  have hR2 := Leg.read_after_set_side lp SIDE_FLAT s1 s2 f0.vl rfl
  have c2 := c1.wL f0 (by decide) (by decide) (hR2.1.trans (by rw [c1.rl])) hR2.2
  let s3 := s2.writeU64 (lp + Leg.marketIdOff) 0
  have hR3 := Leg.read_after_set_marketId lp 0 s2 s3 f0.vl rfl
  have c3 := c2.wL f0 (by decide) (by decide) (hR3.1.trans (by rw [c2.rl])) hR3.2
  have hKey3 : readPubkey s3 keyPtr = lMktK := by
    have hSz : Leg.size.toNat = 104 := by decide
    have h32 : (32 : UInt64).toNat = 32 := rfl
    have hLpN : lp.toNat = (legPtrAt p 0).toNat := rfl
    have hDisjOff (off sz : UInt64) (hFit : off.toNat + sz.toNat ≤ 104) {x : Ptr}
        (hx : inSpan keyPtr 32 x) : ¬ inSpan (lp + off) sz x := by
      intro hIn
      have hNW : lp.toNat + off.toNat < 2 ^ 64 := by have := f0.vl.2; omega
      have hAdd := u64_add_toNat_noWrap hNW
      have a1 : keyPtr.toNat ≤ x.toNat ∧ x.toNat < keyPtr.toNat + 32 := hx
      have a2 : (lp + off).toNat ≤ x.toNat ∧ x.toNat < (lp + off).toNat + sz.toNat := hIn
      rcases hKeyDisj with h1 | h2
      · omega
      · omega
    have hEq := readPubkey_eq_of_memEqRange hKeyNW (s1 := s3) (s2 := s) fun x hx => by
      have hNotStk : ¬ x.toNat < STACK_MEM_HI.toNat := by have := hx.1; omega
      have h1 := hR1.2 x (fun hBad => by
        rcases hBad with hStk | ⟨f, hf, hIn⟩
        · exact hNotStk hStk
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
          subst hf
          exact hDisjOff Leg.activeOff 1 (by decide) hx hIn)
      have h2 := hR2.2 x (fun hBad => by
        rcases hBad with hStk | ⟨f, hf, hIn⟩
        · exact hNotStk hStk
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
          subst hf
          exact hDisjOff Leg.sideOff 1 (by decide) hx hIn)
      have h3 := hR3.2 x (fun hBad => by
        rcases hBad with hStk | ⟨f, hf, hIn⟩
        · exact hNotStk hStk
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
          subst hf
          exact hDisjOff Leg.marketIdOff 8 (by decide) hx hIn)
      rw [h3, h2, h1]
    exact hEq.trans hKey
  obtain ⟨hPkRun, hPkRd, hPkWr⟩ := leg_read_after_pubkeyCopy_nv (src := keyPtr) (s := s3) f0.vl hKeyNW hKeyDisj
  let s4 := writePubkey s3 (lp + Leg.marketOff) (readPubkey s3 keyPtr)
  have c4 := c3.wL f0 (by decide) (by decide) (hPkRd.trans (by rw [c3.rl, hKey3])) hPkWr
  let s5 := s4.writeU64 (lp + Leg.rawBasisOff) 0
  have hR5 := Leg.read_after_set_rawBasis lp 0 s4 s5 f0.vl rfl
  have c5 := c4.wL f0 (by decide) (by decide) (hR5.1.trans (by rw [c4.rl])) hR5.2
  let s6 := s5.writeU64 (lp + Leg.entryKOff) K_ZERO
  have hR6 := Leg.read_after_set_entryK lp K_ZERO s5 s6 f0.vl rfl
  have c6 := c5.wL f0 (by decide) (by decide) (hR6.1.trans (by rw [c5.rl])) hR6.2
  let s7 := s6.writeU64 (lp + Leg.posPnlOff) 0
  have hR7 := Leg.read_after_set_posPnl lp 0 s6 s7 f0.vl rfl
  have c7 := c6.wL f0 (by decide) (by decide) (hR7.1.trans (by rw [c6.rl])) hR7.2
  let s8 := s7.writeU64 (lp + Leg.cachedMmOff) 0
  have hR8 := Leg.read_after_set_cachedMm lp 0 s7 s8 f0.vl rfl
  have c8 := c7.wL f0 (by decide) (by decide) (hR8.1.trans (by rw [c7.rl])) hR8.2
  let s9 := s8.writeU64 (lp + Leg.cachedImOff) 0
  have hR9 := Leg.read_after_set_cachedIm lp 0 s8 s9 f0.vl rfl
  have c9 := c8.wL f0 (by decide) (by decide) (hR9.1.trans (by rw [c8.rl])) hR9.2
  let s10 := s9.writeU64 (lp + Leg.lastRefreshSlotOff) 0
  have hR10 := Leg.read_after_set_lastRefreshSlot lp 0 s9 s10 f0.vl rfl
  have c10 := c9.wL f0 (by decide) (by decide) (hR10.1.trans (by rw [c9.rl])) hR10.2
  let s11 := s10.writeU64 (lp + Leg.lockedMmOff) 0
  have hR11 := Leg.read_after_set_lockedMm lp 0 s10 s11 f0.vl rfl
  have c11 := c10.wL f0 (by decide) (by decide) (hR11.1.trans (by rw [c10.rl])) hR11.2
  have hLEq : ∀ l : Leg,
      ({ ({ ({ ({ ({ ({ ({ ({ ({ ({ ({ l with active := 1 }) with side := SIDE_FLAT }) with
        marketId := 0 }) with market := lMktK }) with rawBasis := 0 }) with
        entryK := K_ZERO }) with posPnl := 0 }) with cachedMm := 0 }) with
        cachedIm := 0 }) with lastRefreshSlot := 0 }) with lockedMm := 0 }) =
      { l with
        active := 1, side := SIDE_FLAT, marketId := 0, market := lMktK,
        rawBasis := 0, entryK := K_ZERO, posPnl := 0, cachedMm := 0,
        cachedIm := 0, lastRefreshSlot := 0, lockedMm := 0 } := fun l => by
    cases l
    rfl
  have c11' := (hLEq L) ▸ c11
  refine ⟨s11, ?_, rfl, c11'⟩
  unfold findOrAllocLegSlot
  rw [bind_ok_nv hFl, ite_eq_right (by decide), bind_ok_nv hFe,
    bind_ok_nv (require_succeeds _ _ _ (by decide)),
    bind_ok_nv (rfl : Leg.set_active lp 1 s = .ok () s1),
    bind_ok_nv (rfl : Leg.set_side lp SIDE_FLAT s1 = .ok () s2),
    bind_ok_nv (rfl : Leg.set_marketId lp 0 s2 = .ok () s3),
    bind_ok_nv hPkRun,
    bind_ok_nv (rfl : Leg.set_rawBasis lp 0 s4 = .ok () s5),
    bind_ok_nv (rfl : Leg.set_entryK lp K_ZERO s5 = .ok () s6),
    bind_ok_nv (rfl : Leg.set_posPnl lp 0 s6 = .ok () s7),
    bind_ok_nv (rfl : Leg.set_cachedMm lp 0 s7 = .ok () s8),
    bind_ok_nv (rfl : Leg.set_cachedIm lp 0 s8 = .ok () s9),
    bind_ok_nv (rfl : Leg.set_lastRefreshSlot lp 0 s9 = .ok () s10),
    bind_ok_nv (rfl : Leg.set_lockedMm lp 0 s10 = .ok () s11)]
  rfl

theorem m1_credit_taker_fwd {d m p : Ptr} (pf : PFrame d m p) {s0 s : SvmState}
    {D : Dex} {M : Market} {H : PortfolioHeader} {L : Leg}
    (c : Ctx s0 s d m p (legPtrAt p 0) D M H L)
    (hRoom : StackRoom s 120)
    (hM : M.markPrice = 1_000_000 ∧ M.lastOracleSlot = 1 ∧ M.imBps = 5000 ∧ M.mmBps = 2800 ∧
      M.oiLong = 2_000_000 ∧ M.rawBasisLong = 2_000_000 ∧ M.kLong = 1_000_000 ∧
      M.activeLegs = 2 ∧ M.minMm = 100)
    (hH : H.capital = 600_000 ∧ H.totalLockedMm = 0 ∧ H.totalMm = 0 ∧ H.totalIm = 0)
    (hL : L.active = 1 ∧ L.side = SIDE_FLAT ∧ L.rawBasis = 0 ∧ L.posPnl = 0 ∧
      L.cachedMm = 0 ∧ L.cachedIm = 0 ∧ L.lockedMm = 0 ∧ L.market = lMktK) :
    let M' : Market := { M with activeLegs := 3 }
    let H' : PortfolioHeader := { H with
      capital := 320_000, totalLockedMm := 280_000, totalMm := 280_000, totalIm := 500_000 }
    let L' : Leg := { L with
      side := SIDE_LONG, entryK := 1_000_000, rawBasis := 1_000_000,
      lockedMm := 280_000, cachedMm := 280_000, cachedIm := 500_000,
      lastRefreshSlot := 1, bankruptMark := 0, postOracle := 1 }
    ∃ sCr,
      (do
        let _ ← settleAndRefreshLeg d m p 0 1 false
        creditLegRaw m p 0 SIDE_LONG 1_000_000 1) s = .ok () sCr ∧
      StackStep s sCr 80 ∧
      Ctx s0 sCr d m p (legPtrAt p 0) D M' H' L' := by
  obtain ⟨hMMark, hMLast, hMIm, hMMm, hMOiL, hMRawL, hMKL, hMActL, hMMin⟩ := hM
  obtain ⟨hHCap, hHLk, hHMm, hHIm⟩ := hH
  obtain ⟨hLAct, hLSide, hLRaw, hLPnl, hLCmm, hLCim, hLLk, hLMkt⟩ := hL
  have f0 := pf.leg (by decide : (0 : UInt64).toNat < 8)
  have hFlatSync : SyncFits L M H := by
    have hEffZ : effNat L M = 0 := (flat_margin hLSide M M.mmBps).1
    have hMmZ : newMarginNat L M M.mmBps = 0 := (flat_margin hLSide M M.mmBps).2
    have hImZ : newMarginNat L M M.imBps = 0 := (flat_margin hLSide M M.imBps).2
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [hEffZ, hMMark]
      decide
    · intro b _
      rw [hEffZ]
      unfold marginReqNat adlDustNat
      simp only [Nat.zero_add, or_true, ↓reduceIte]
      decide
    · rw [hMmZ, hHMm, hLCmm]
      decide
    · rw [hImZ, hHIm, hLCim]
      decide
    · rw [hHLk, hLLk]
      decide
    · rw [hHCap, hHLk]
      decide
  obtain ⟨s1, hSetOk, nM1, nI1, hSt1, hNM1, hNI1, c1Raw, _⟩ := settleAndRefreshLeg_fwd pf (by decide) 1 false c
    ⟨Nat.le_trans (by decide) hRoom.1, hRoom.2⟩ hFlatSync (fun hF => absurd hLSide hF) hLPnl
  have hMm1 : nM1 = 0 := by
    have hZ := (flat_margin hLSide M M.mmBps).2
    rw [hZ] at hNM1
    exact UInt64.toNat_inj.mp hNM1
  have hIm1 : nI1 = 0 := by
    have hZ := (flat_margin hLSide M M.imBps).2
    rw [hZ] at hNI1
    exact UInt64.toNat_inj.mp hNI1
  have hH1Eq : syncHdr H L nM1 nI1 = H := by
    unfold syncHdr lockRebal
    rw [hMm1, hIm1, hHCap, hHLk, hHMm, hHIm, hLCmm, hLCim, hLLk]
    cases H
    dsimp only at hHCap hHLk hHMm hHIm
    subst hHCap hHLk hHMm hHIm
    rfl
  let L1 : Leg := { L with lastRefreshSlot := 1, bankruptMark := 0, postOracle := 1 }
  have hL1Eq : syncLeg H L M 1 nM1 nI1 = L1 := by
    unfold syncLeg lockRebal
    rw [hMm1, hIm1, hHCap, hHLk, hLLk, hMLast]
    cases L
    dsimp only at hLCmm hLCim hLLk
    subst hLCmm hLCim hLLk
    rfl
  have c1 : Ctx s0 s1 d m p (legPtrAt p 0) D M H L1 := by
    rw [hH1Eq, hL1Eq] at c1Raw
    exact c1Raw
  let lp := legPtrAt p 0
  have hGetSide1 : Leg.get_side lp s1 = .ok SIDE_FLAT s1 := by
    change SvmStep.ok (Leg.read s1 lp).side s1 = _
    rw [c1.rl]
    dsimp only [L1]
    rw [hLSide]
  have hR2 := Leg.read_after_set_side lp SIDE_LONG s1 _ f0.vl rfl
  have c2 := c1.wL f0 (by decide) (by decide) (hR2.1.trans (by rw [c1.rl])) hR2.2
  let s2 := s1.writeU8 (lp + Leg.sideOff) SIDE_LONG
  have hLdKL : loadU64 m Market.kLongOff s2 = .ok 1_000_000 s2 := by
    change SvmStep.ok (Market.read s2 m).kLong s2 = _
    rw [c2.rm, hMKL]
  have hR3 := Leg.read_after_set_entryK lp 1_000_000 s2 _ f0.vl rfl
  have c3 := c2.wL f0 (by decide) (by decide) (hR3.1.trans (by rw [c2.rl])) hR3.2
  let s3 := s2.writeU64 (lp + Leg.entryKOff) 1_000_000
  have hAddActL : (Market.add_activeLegs m 1) s3 = .ok 3 (s3.writeU64 (m + Market.activeLegsOff) 3) := by
    unfold Market.add_activeLegs
    exact addU64AtErr_exact (by
      change (Market.read s3 m).activeLegs = 2
      rw [c3.rm, hMActL]) (by decide) rfl
  let s4 := s3.writeU64 (m + Market.activeLegsOff) 3
  have hR4 := Market.read_after_set_activeLegs m 3 s3 s4 f0.vm rfl
  have c4 := c3.wM f0 (by decide) (by decide) (hR4.1.trans (by rw [c3.rm])) hR4.2
  have hRaw4 : s4.readU64 (lp + Leg.rawBasisOff) = 0 := by
    change (Leg.read s4 lp).rawBasis = 0
    rw [c4.rl]
    exact hLRaw
  have hAddRaw : (Leg.add_rawBasis lp 1_000_000) s4 = .ok 1_000_000 (s4.writeU64 (lp + Leg.rawBasisOff) 1_000_000) := by
    unfold Leg.add_rawBasis
    exact addU64AtErr_exact hRaw4 (by decide) rfl
  let s5 := s4.writeU64 (lp + Leg.rawBasisOff) 1_000_000
  have hR5 := Leg.read_after_set_rawBasis lp 1_000_000 s4 s5 f0.vl rfl
  have c5 := c4.wL f0 (by decide) (by decide) (hR5.1.trans (by rw [c4.rl])) hR5.2
  let M' : Market := { M with activeLegs := 3 }
  let L5 : Leg := { L1 with side := SIDE_LONG, entryK := 1_000_000, rawBasis := 1_000_000 }
  have hL5Eq : ∀ l : Leg,
      ({ ({ ({ l with side := SIDE_LONG }) with entryK := 1_000_000 }) with rawBasis := 1_000_000 }) =
      { l with side := SIDE_LONG, entryK := 1_000_000, rawBasis := 1_000_000 } := fun l => by
    cases l
    rfl
  have c5' : Ctx s0 s5 d m p lp D M' H L5 := by
    rw [hL5Eq L1] at c5
    exact c5
  have hEff5 : effNat L5 M' = 1_000_000 := by
    unfold effNat
    dsimp only [L5, M']
    rw [hMOiL, hMRawL]
    simp only [↓reduceIte]
    decide
  have hMm5 : newMarginNat L5 M' M'.mmBps = 280_000 := by
    unfold newMarginNat
    rw [hEff5]
    dsimp only [L5, M']
    rw [hMMark, hMMm, hMMin, hMOiL, hMRawL]
    unfold marginAdlFloorNat marginReqNat adlDustNat
    simp only [↓reduceIte]
    decide
  have hIm5 : newMarginNat L5 M' M'.imBps = 500_000 := by
    unfold newMarginNat
    rw [hEff5]
    dsimp only [L5, M']
    rw [hMMark, hMIm, hMMin, hMOiL, hMRawL]
    unfold marginAdlFloorNat marginReqNat adlDustNat
    simp only [↓reduceIte]
    decide
  have hSync5 : SyncFits L5 M' H := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [hEff5]
      dsimp only [M']
      rw [hMMark]
      decide
    · intro b hb
      rcases hb with hEq | hEq
      · rw [hEq, hEff5]
        unfold marginReqNat adlDustNat oiOf rawOf
        dsimp only [L5, M']
        rw [hMMark, hMMm, hMOiL, hMRawL]
        simp only [↓reduceIte]
        decide
      · rw [hEq, hEff5]
        unfold marginReqNat adlDustNat oiOf rawOf
        dsimp only [L5, M']
        rw [hMMark, hMIm, hMOiL, hMRawL]
        simp only [↓reduceIte]
        decide
    · rw [hMm5, hHMm]
      dsimp only [L5, L1]
      rw [hLCmm]
      decide
    · rw [hIm5, hHIm]
      dsimp only [L5, L1]
      rw [hLCim]
      decide
    · dsimp only [L5, L1]
      rw [hHLk, hLLk]
      decide
    · rw [hHCap, hHLk]
      decide
  have hRoom5 : StackRoom s5 40 := by
    have h1 := hRoom.1
    have h2 := hSt1.1
    have h3 := hSt1.2
    exact ⟨by change 40 ≤ s1.stackSp.toNat; omega, by change s1.stackSp.toNat ≤ _; exact Nat.le_trans h3 hRoom.2⟩
  obtain ⟨sCr, hSyncOk, nM2, nI2, hSt2, hNM2, hNI2, cCr, _⟩ := syncLegMargins_fwd pf (by decide) 1 c5' hRoom5 hSync5
  have hNM2Eq : nM2 = 280_000 := UInt64.toNat_inj.mp (hNM2.trans hMm5)
  have hNI2Eq : nI2 = 500_000 := UInt64.toNat_inj.mp (hNI2.trans hIm5)
  let H' : PortfolioHeader := { H with
    capital := 320_000, totalLockedMm := 280_000, totalMm := 280_000, totalIm := 500_000 }
  let L' : Leg := { L with
    side := SIDE_LONG, entryK := 1_000_000, rawBasis := 1_000_000,
    lockedMm := 280_000, cachedMm := 280_000, cachedIm := 500_000,
    lastRefreshSlot := 1, bankruptMark := 0, postOracle := 1 }
  have hH'Eq : syncHdr H L5 nM2 nI2 = H' := by
    unfold syncHdr lockRebal
    rw [hNM2Eq, hNI2Eq]
    dsimp only [L5, L1]
    rw [hHCap, hHLk, hHMm, hHIm, hLCmm, hLCim, hLLk]
    cases H
    rfl
  have hL'Eq : syncLeg H L5 M' 1 nM2 nI2 = L' := by
    unfold syncLeg lockRebal
    rw [hNM2Eq, hNI2Eq]
    dsimp only [L5, L1, M']
    rw [hHCap, hHLk, hLLk, hMLast]
    cases L
    rfl
  rw [hH'Eq, hL'Eq] at cCr
  have hStAll : StackStep s sCr 80 := by
    have h1 := hSt1.1
    have h2 : s1.stackSp.toNat - 40 ≤ sCr.stackSp.toNat := hSt2.1
    have h3 : sCr.stackSp.toNat ≤ s1.stackSp.toNat := hSt2.2
    have h4 := hSt1.2
    exact ⟨by omega, by omega⟩
  refine ⟨sCr, ?_, hStAll, cCr⟩
  rw [bind_ok_nv hSetOk]
  unfold creditLegRaw
  rw [bind_ok_nv hGetSide1, ite_eq_left (by decide),
    bind_ok_nv (rfl : Leg.set_side lp SIDE_LONG s1 = .ok () s2),
    ite_eq_left (by decide), bind_ok_nv hLdKL,
    bind_ok_nv (rfl : Leg.set_entryK lp 1_000_000 s2 = .ok () s3),
    bind_ok_nv hAddActL]
  dsimp only
  rw [bind_ok_nv hAddRaw]
  exact hSyncOk

end Percolator.Core.Proofs
