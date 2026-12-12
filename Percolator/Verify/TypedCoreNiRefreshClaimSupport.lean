import Percolator.Verify.TypedCoreNoninterference
import Percolator.Verify.TypedTradeAndLiqSpecs

namespace Percolator.Verify.TypedCoreNiRefreshClaimSupport
open LeanSVM LeanSVM.Verify LeanSVM.Math LeanSVM.Verify.MathSpecs
open Percolator.Core.Kernels Percolator.Core.Kernels.Specs
/-! State effects and the account commit bridge for permissionless flat-portfolio operations. -/
open TypedChainComposition TypedCoreNoninterference TypedTradeWire1 TypedKernelInvPfl

def Flat (s : SvmState) (p : Ptr) : Prop :=
  (∀ i : UInt64, i.toNat < 8 →
    (Leg.read s (legPtrAt p i)).active = 0 ∨ (Leg.read s (legPtrAt p i)).side = SIDE_FLAT) ∧
  (PortfolioHeader.read s p).totalIm = 0 ∧ (PortfolioHeader.read s p).totalLockedMm = 0

def HR (a b : PortfolioHeader) : Prop :=
  b.magic = a.magic ∧ b.dex = a.dex ∧ b.owner = a.owner ∧ b.matcherCtx = a.matcherCtx ∧
  b.totalIm = a.totalIm ∧ b.totalLockedMm = a.totalLockedMm ∧ a.capital.toNat ≤ b.capital.toNat

theorem hr_refl (a : PortfolioHeader) : HR a a := ⟨rfl, rfl, rfl, rfl, rfl, rfl, Nat.le_refl _⟩
theorem hr_trans {a b c : PortfolioHeader} (h : HR a b) (g : HR b c) : HR a c :=
  ⟨g.1.trans h.1, g.2.1.trans h.2.1, g.2.2.1.trans h.2.2.1,
    g.2.2.2.1.trans h.2.2.2.1, g.2.2.2.2.1.trans h.2.2.2.2.1,
    g.2.2.2.2.2.1.trans h.2.2.2.2.2.1, Nat.le_trans h.2.2.2.2.2.2 g.2.2.2.2.2.2⟩

def Effect (s t : SvmState) (d m p : Ptr) : Prop :=
  MemStackOr s t (PflFoot d m p) ∧
  (Flat s p → HR (PortfolioHeader.read s p) (PortfolioHeader.read t p) ∧ Flat t p)

theorem effect_trans {s t u : SvmState} {d m p : Ptr}
    (a : Effect s t d m p) (b : Effect t u d m p) : Effect s u d m p := by
  refine ⟨a.1.trans_same b.1, fun h => ?_⟩
  obtain ⟨ha, fa⟩ := a.2 h
  obtain ⟨hb, fb⟩ := b.2 fa
  exact ⟨hr_trans ha hb, fb⟩

theorem effect_ctx {s t : SvmState} {d m p i : Ptr} (pf : PFrame d m p)
    (hi : i.toNat < 8) {D M H L} (c : Ctx s t d m p (legPtrAt p i) D M H L)
    (hr : HR (PortfolioHeader.read s p) H)
    (hl : (Leg.read s (legPtrAt p i)).active = 0 ∨
      (Leg.read s (legPtrAt p i)).side = SIDE_FLAT → L.active = 0 ∨ L.side = SIDE_FLAT) :
    Effect s t d m p := by
  refine ⟨c.w.weaken (fun _ h => wall_pflFoot pf hi h), fun h => ⟨c.rh ▸ hr, ?_⟩⟩
  refine ⟨fun j hj => ?_, c.rh ▸ hr.2.2.2.2.1.trans h.2.1,
    c.rh ▸ hr.2.2.2.2.2.1.trans h.2.2⟩
  by_cases eq : j = i
  · subst j
    exact c.rl ▸ hl (h.1 i hi)
  · rw [Ctx.other_leg pf hi hj (Ne.symm eq) c]
    exact h.1 j hj

theorem effect_stack {s t : SvmState} {d m p : Ptr} (pf : PFrame d m p)
    (h : MemStackOr s t (fun _ => False)) : Effect s t d m p := by
  have f := pf.leg (show (0 : UInt64).toNat < 8 from by decide)
  have c := (Ctx.init : Ctx s s d m p (legPtrAt p 0) _ _ _ _).stackOnly f h
  exact effect_ctx pf (by decide) c (hr_refl _) id

theorem effect_free {s t : SvmState} {d m p i : Ptr} (pf : PFrame d m p)
    (hi : i.toNat < 8) (run : freeLegIfEmpty p i s = .ok () t) : Effect s t d m p := by
  obtain ⟨_, _, hh, other, _, _, _, _⟩ := TypedTradeWire3.freeLegIfEmpty_pres pf hi run
  have rel := release_effect (pf.leg hi).vl run
  refine ⟨(o13_free_cert pf hi run).1, fun h => ⟨hh ▸ hr_refl _, ?_⟩⟩
  refine ⟨fun j hj => ?_, hh ▸ h.2⟩
  by_cases eq : j = i
  · subst j
    by_cases empty : releasable (Leg.read s (legPtrAt p i))
    · exact Or.inl (congrArg Leg.active (rel.clear empty))
    · exact rel.keep empty ▸ h.1 i hi
  · rw [other j hj eq]
    exact h.1 j hj

theorem effect_winner {s t : SvmState} {d m p i : Ptr} (pf : PFrame d m p)
    (hi : i.toNat < 8) {pp r : UInt64} (room : StackRoom s 8)
    (run : realizeWinnerPnl d m p pp s = .ok r t) : Effect s t d m p := by
  have win := realizeWinnerPnl_spec (pf.leg hi) pp r s t rfl rfl rfl rfl room run
  rcases win with ⟨_, c⟩ | ⟨_, _, D, M, H, c, cap, _, _, _, casesH⟩
  · exact effect_ctx pf hi c (hr_refl _) id
  · have eq : H = { PortfolioHeader.read s p with capital := (PortfolioHeader.read s p).capital + pp } := by
      rcases casesH with ⟨_, _, _, eq⟩ | ⟨_, _, eq⟩
      all_goals exact eq
    subst H
    exact effect_ctx pf hi c ⟨rfl, rfl, rfl, rfl, rfl, rfl, by omega⟩ id

theorem effect_sync {s t : SvmState} {d m p i : Ptr} (pf : PFrame d m p)
    (hi : i.toNat < 8) (slot : UInt64) (room : StackRoom s 40)
    (run : syncLegMargins m p i slot s = .ok () t)
    (active : (Leg.read s (legPtrAt p i)).active ≠ 0) : Effect s t d m p := by
  refine ⟨(o13_sync_cert pf hi slot room active run).1, fun flat => ?_⟩
  have side := (flat.1 i hi).resolve_left active
  obtain ⟨mm, im, hm, hi', c, locks, _⟩ :=
    syncLegMargins_spec pf hi slot s t rfl rfl rfl rfl room run
  have zeros : mm = 0 ∧ im = 0 := by
    have zero (bps : UInt64) : newMarginNat (Leg.read s (legPtrAt p i)) (Market.read s m) bps = 0 := by
      simp [newMarginNat, effNat, side, marginAdlFloorNat]
    exact ⟨UInt64.toNat_inj.mp (hm.trans (zero _)), UInt64.toNat_inj.mp (hi'.trans (zero _))⟩
  obtain ⟨rfl, rfl⟩ := zeros
  have lock : (Leg.read s (legPtrAt p i)).lockedMm = 0 := by
    have h := locks.2
    rw [flat.2.2] at h
    simp only [lockRebal, UInt64.not_lt_zero, ↓reduceIte, UInt64.toNat_zero, Nat.zero_add] at h
    split at h
    · dsimp only at h
      simp only [UInt64.toNat_zero] at h
      apply UInt64.toNat_inj.mp
      change (Leg.read s (legPtrAt p i)).lockedMm.toNat = 0
      omega
    · exact u64_eq_zero_of_not_pos (by assumption)
  refine (effect_ctx pf hi c ?_ (fun _ => Or.inr side)).2 flat
  simp only [HR, lock, lockRebal, UInt64.lt_irrefl, ↓reduceIte, flat.2.1]
  simp only [UInt64.le_zero_iff]
  split
  all_goals simp_all

theorem effect_settle {s t : SvmState} {d m p i : Ptr} (pf : PFrame d m p)
    (hi : i.toNat < 8) (slot : UInt64) (room : StackRoom s 56)
    (active : (Leg.read s (legPtrAt p i)).active ≠ 0)
    {r : UInt64} (run : settleAndRefreshLeg d m p i slot false s = .ok r t) : Effect s t d m p := by
  refine ⟨(o13_settle_cert pf hi room active run).1.1, fun flat => ?_⟩
  have side := (flat.1 i hi).resolve_left active
  have h := run
  unfold settleAndRefreshLeg at h
  have f := pf.leg hi
  have c := (Ctx.init : Ctx s s d m p (legPtrAt p i) _ _ _ _)
  ctx_peel h
  simp only [side, bne_self_eq_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte] at h
  bdn pp s1 hw
  have ew := effect_winner pf hi (room.mono (by omega)) hw
  have win := realizeWinnerPnl_spec f _ pp s s1 rfl rfl rfl rfl (room.mono (by omega)) hw
  obtain ⟨D, M, H, c1, _, _, _, _⟩ := winner_norm win
  have c := (Ctx.init : Ctx s1 s1 d m p (legPtrAt p i) _ _ _ _)
  setL Leg.read_after_set_posPnl
  have ez := effect_ctx pf hi c ⟨rfl, rfl, rfl, rfl, rfl, rfl, Nat.le_refl _⟩ id
  bdn _ s3 hs
  obtain ⟨_, rfl⟩ := (pure_ok_iff ..).mp h
  have stack := (TypedCommitAndSplBridge.settleAndRefreshLeg_hSF_hRW_discharge d m p i false).2
  have sw := stack _ _ _ _ (room.mono (by omega)) hw
  have rs : StackRoom _ 40 := (StackStep.of_sp sw (storeU64_sp hk)).room_after (room.mono (by omega))
  have es := effect_sync pf hi slot rs (by simpa using hs) (by
    rw [c.rl, c1.rl]
    exact active)
  exact (effect_trans ew (effect_trans ez es)).2 flat

theorem effect_sweep {s t : SvmState} {d m p : Ptr} (pf : PFrame d m p)
    (run : sweepResolvedDust d m s = .ok () t) : Effect s t d m p := by
  obtain ⟨_, hh, legs⟩ := sweepResolvedDust_id pf run
  refine ⟨(sweepResolvedDust_frame pf run).weaken (fun _ h => h.elim Or.inl (Or.inr ∘ Or.inl)), ?_⟩
  intro h
  exact ⟨hh ▸ hr_refl _, fun j hj => (legs j hj) ▸ h.1 j hj, hh ▸ h.2⟩

theorem claim_finish {s t post : SvmState} {d m p i : Ptr} (pf : PFrame d m p)
    (hi : i.toNat < 8) {D M H L} (c : Ctx s t d m p (legPtrAt p i) D M H L)
    (hr : HR (PortfolioHeader.read s p) H)
    (hl : L = Leg.read s (legPtrAt p i)) (pos : UInt64)
    (h : (do
      if pos > 0 then
        let _ ← Market.sub_totalPosPnl m pos
      Leg.set_posPnl (legPtrAt p i) 0
      freeLegIfEmpty p i
      sweepResolvedDust d m : SolanaM Unit) t = .ok () post) : Effect s post d m p := by
  subst L
  have f := pf.leg hi
  dsimp only at h
  split at h
  · sbM Market.read_after_sub_totalPosPnl
    setL Leg.read_after_set_posPnl
    bdn _ afterFree hf
    exact effect_trans (effect_ctx pf hi c hr id)
      (effect_trans (effect_free pf hi hf) (effect_sweep pf h))
  · setL Leg.read_after_set_posPnl
    bdn _ afterFree hf
    exact effect_trans (effect_ctx pf hi c hr id)
      (effect_trans (effect_free pf hi hf) (effect_sweep pf h))

theorem effect_claim {s post : SvmState} {d m p i : Ptr} (pf : PFrame d m p)
    (hi : i.toNat < 8) (pay pos : UInt64)
    (h : (do
      if pay > 0 then
        let _ ← Market.sub_realizedPool m pay
        let _ ← Dex.sub_totalResidual d pay
        let _ ← PortfolioHeader.add_capital p pay
        let _ ← Dex.add_totalCapital d pay
      if pos > 0 then
        let _ ← Market.sub_totalPosPnl m pos
      Leg.set_posPnl (legPtrAt p i) 0
      freeLegIfEmpty p i
      sweepResolvedDust d m : SolanaM Unit) s = .ok () post) : Effect s post d m p := by
  have f := pf.leg hi
  have c := (Ctx.init : Ctx s s d m p (legPtrAt p i) _ _ _ _)
  dsimp only at h
  split at h
  · sbM Market.read_after_sub_realizedPool
    sbD Dex.read_after_sub_totalResidual
    adH PortfolioHeader.read_after_add_capital
    have cap : (PortfolioHeader.read s p).capital.toNat ≤
        ((PortfolioHeader.read s p).capital + pay).toNat := by
      rw [← rv, rn]
      omega
    adD Dex.read_after_add_totalCapital
    exact claim_finish pf hi c ⟨rfl, rfl, rfl, rfl, rfl, rfl, cap⟩ rfl pos h
  · exact claim_finish pf hi c (hr_refl _) rfl pos h

theorem commit_flat {c : AccountDb} {metas : List TxAccMeta} {sg : List Pubkey}
    {ix : ByteArray} {pid dex owner key : Pubkey} {n : Nat} {post : SvmState}
    (u : DMPCtx c metas sg ix pid)
    (eff : Effect (serializeTx c metas sg ix pid) post (u.b.dataPtr 0) (u.b.dataPtr 1) (u.b.dataPtr 2))
    (flat : FlatNonDelegatedPortfolioAt pid dex owner c key n) :
    FlatNonDelegatedPortfolioAt pid dex owner (commitTx c metas sg post) key n := by
  change Effect u.b.sPre post (u.b.dataPtr 0) (u.b.dataPtr 1) (u.b.dataPtr 2) at eff
  obtain ⟨a, ha, live, hd, ho, legs, im, lock, ctx, cap⟩ := flat
  have frame := eff.1.weaken (fun _ h => dmp_foot_dirty u h)
  have ne0 : key ≠ u.b.key 0 := by
    intro eq
    have same := Option.some.inj ((eq ▸ ha).symm.trans u.hD)
    have sz := same ▸ live.2.1
    rw [u.szD] at sz
    exact (by decide : Dex.size.toNat ≠ portfolioLayout.totalSize.toNat) sz
  have ne1 : key ≠ u.b.key 1 := by
    intro eq
    have same := Option.some.inj ((eq ▸ ha).symm.trans u.hM)
    have sz := same ▸ live.2.1
    rw [u.szM] at sz
    exact (by decide : Market.size.toNat ≠ portfolioLayout.totalSize.toNat) sz
  by_cases eq : key = u.b.key 2
  · subst key
    obtain rfl := Option.some.inj (ha.symm.trans u.hP)
    have hp := chain_hdr_eq_read u.pf.vp u.agP
    have hl := fun j hj => chain_leg_eq_read u.pf.vp u.agP (j := j) hj
    have fs : Flat u.b.sPre (u.b.dataPtr 2) := by
      refine ⟨fun j hj => ?_, hp ▸ im, hp ▸ lock⟩
      have eq := hl j.toNat hj
      rw [UInt64.ofNat_toNat] at eq
      rw [← eq]
      exact legs ⟨j.toNat, hj⟩
    obtain ⟨hr, fl⟩ := eff.2 fs
    have rb := (TxCommitFrame.readback_of_header ⟨u.hnd 2, u.wP⟩
      (u.b.hdr_unchanged_of_inDirtyDataSlots frame (u.hnd 2))).1
    have sz : (u.b.acct 2).data.size = portfolioLayout.totalSize.toNat := by
      rw [dmp_acct_eq u.b u.hP, u.szP, portfolioLayout_totalSize]
    obtain ⟨rh, rl⟩ := rb.readArray portfolioLayout (Nat.le_of_eq sz.symm)
    change pflOf ((commitTx c metas sg post).acctOrEmpty (u.b.key 2)) =
      PortfolioHeader.read post (u.b.dataPtr 2) at rh
    have own := rb.owner_eq.trans ((congrArg ChainAcct.owner (dmp_acct_eq u.b u.hP)).trans u.ownP)
    refine ⟨_, rb.lookup, ⟨own, rb.data_size_eq.trans sz, ?_⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · exact (congrArg PortfolioHeader.magic rh).trans (hr.1.trans ((congrArg PortfolioHeader.magic hp).symm.trans
        u.magP))
    · exact (congrArg PortfolioHeader.dex rh).trans (hr.2.1.trans ((congrArg PortfolioHeader.dex hp).symm.trans hd))
    · exact (congrArg PortfolioHeader.owner rh).trans
        (hr.2.2.1.trans ((congrArg PortfolioHeader.owner hp).symm.trans ho))
    · intro j
      have hj : (UInt64.ofNat j.val).toNat < 8 := by
        rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega : j.val < 2 ^ 64)]
        exact j.isLt
      have read := rl j.val j.isLt
      change legOf _ j.val = portfolioLayout.readSlot post (u.b.dataPtr 2) (UInt64.ofNat j.val) at read
      rw [TypedStructArray.readSlot, TypedStructArray.slotPtr_eq_slotAddr] at read
      change legOf _ j.val = Leg.read post (legPtrAt (u.b.dataPtr 2) (UInt64.ofNat j.val)) at read
      rw [read]
      exact fl.1 _ hj
    · exact (congrArg PortfolioHeader.totalIm rh).trans fl.2.1
    · exact (congrArg PortfolioHeader.totalLockedMm rh).trans fl.2.2
    · exact (congrArg PortfolioHeader.matcherCtx rh).trans
        (hr.2.2.2.1.trans ((congrArg PortfolioHeader.matcherCtx hp).symm.trans ctx))
    · rw [rh]
      rw [hp] at cap
      exact Nat.le_trans cap hr.2.2.2.2.2.2
  · have lookup := u.b.commitTx_untouched_of_memStackOr rfl
      (frame.weaken (fun _ => u.b.inDirtyDataSlots_sub_inDirtySlots))
      (fun i _ heq _ => by
        have casesI : i = 0 ∨ i = 1 ∨ i = 2 := by omega
        rcases casesI with rfl | rfl | rfl
        · exact ne0 heq.symm
        · exact ne1 heq.symm
        · exact eq heq.symm) (fun missing => by simp [ha] at missing)
    exact ⟨a, lookup.trans ha, live, hd, ho, legs, im, lock, ctx, cap⟩

end Percolator.Verify.TypedCoreNiRefreshClaimSupport

#audit_namespace "Percolator.Verify.TypedCoreNiRefreshClaimSupport."
