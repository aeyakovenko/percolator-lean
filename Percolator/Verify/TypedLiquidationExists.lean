import Percolator.Verify.TypedLiqForwardHelpers

namespace Percolator.Verify.TypedLiquidationExists
open LeanSVM LeanSVM.Verify LeanSVM.Math LeanSVM.Verify.MathSpecs
open Percolator Percolator.Core.Kernels Percolator.Core.Kernels.Specs
open Percolator.Verify.TypedWindDownTrace Percolator.Verify.TypedWindDownAndLiveness
open Percolator.Verify.TypedGeneralLiveness Percolator.Verify.TypedLiqForwardHelpers

/-- The exact positive bad debt returned by the constructed settlement. -/
def Mode0Debt {input : Ptr} {s : SvmState} (h : Mode0Conditions input s) : Prop :=
  ∃ (sf : UInt64) (t : SvmState),
    settleAndRefreshLeg (AccountView.dataPtr h.dex) (AccountView.dataPtr h.mkt)
      (AccountView.dataPtr h.victim) h.i h.slot true h.sIn = .ok sf t ∧ 0 < sf.toNat ∧
    sf.toNat = min (2 ^ 64 - 1) ((h.L.rawBasis.toNat * (h.L.entryK - kSideOf h.L h.M).toNat +
      (POS_SCALE * K_SCALE).toNat - 1) / (POS_SCALE * K_SCALE).toNat)

/-- Exact exhausted-buffer Mode 0 result. `closeWdM` removes proportional OI and derives ADL
on the closed side, preserving insurance and all other market fields. The whole leg is freed. -/
def Mode0Post {input : Ptr} {s : SvmState} (h : Mode0Conditions input s) (t : SvmState) : Prop :=
  Dex.read t (AccountView.dataPtr h.dex) = h.D ∧
  Market.read t (AccountView.dataPtr h.mkt) =
    { closeWdM { h.M with status := STATUS_WINDDOWN } h.L.side h.L.rawBasis with
      activeLegs := h.M.activeLegs - 1 } ∧
  PortfolioHeader.read t (AccountView.dataPtr h.victim) =
    { h.H with totalMm := if h.H.totalMm ≥ h.L.cachedMm then h.H.totalMm - h.L.cachedMm else 0
               totalIm := if h.H.totalIm ≥ h.L.cachedIm then h.H.totalIm - h.L.cachedIm else 0
               capital := 0 } ∧
  Leg.read t (legPtrAt (AccountView.dataPtr h.victim) h.i) = zeroLeg ∧
  (Leg.read t (legPtrAt (AccountView.dataPtr h.victim) h.i)).rawBasis = 0 ∧
  (Leg.read t (legPtrAt (AccountView.dataPtr h.victim) h.i)).side = SIDE_FLAT ∧
  (Leg.read t (legPtrAt (AccountView.dataPtr h.victim) h.i)).rawBasis.toNat < h.L.rawBasis.toNat ∧
  Mode0Debt h ∧
  ∀ j : UInt64, j.toNat < 8 → j ≠ h.i →
    Leg.read t (legPtrAt (AccountView.dataPtr h.victim) j) =
      Leg.read h.sIn (legPtrAt (AccountView.dataPtr h.victim) j)

/-- Construct the actual handler and Op 12 dispatch, without an owner-signature hypothesis.
The positive shortfall is the exact saturating loss, insurance is untouched, the empty buffer
forces wind-down, and `Mode0Post` gives the exact proportional OI/ADL and portfolio accounting. -/
theorem liquidate_mode0_constructive_framed {input : Ptr} {s : SvmState} (h : Mode0Conditions input s) :
    ∃ sPost, Core.TradeAndLiqOps.handleLiquidate input s = .ok () sPost ∧
      Core.dispatch input s = .ok () sPost ∧ Mode0Post h sPost ∧
      MemStackOr h.sIn sPost (Op17Wall (AccountView.dataPtr h.dex) (AccountView.dataPtr h.mkt)
        (AccountView.dataPtr h.victim) (legPtrAt (AccountView.dataPtr h.victim) h.i)) := by
  let d := AccountView.dataPtr h.dex
  let m := AccountView.dataPtr h.mkt
  let p := AccountView.dataPtr h.victim
  have f := h.frame.leg h.idx
  obtain ⟨sf, t, nM, nI, settle, positive, value, ct, st, valM, valI⟩ :=
    settleAndRefreshLeg_exists h.frame h.idx h.slot h.reads (h.room.mono (by omega))
      h.openLeg h.risk h.loss h.noPnl h.noCapital h.noLock h.noBuffer h.activeMarket h.fits h.positiveLoss
  let a := freshSetupState h.mkt h.pid 0 0 t
  obtain ⟨setup, nonzero, ast, amem⟩ := freshSetup_exists h.mkt h.pid 0 0 t
    ((st.room_after h.room).mono (by omega))
  have ca := ct.stackOnly f amem
  have aroom : StackRoom a 104 := ((st.trans ast).room_after h.room).mono (by omega)
  obtain ⟨supplied⟩ := h.supplied t nM nI (st.room_after h.room) ct valM valI
  obtain ⟨b, fresh, cb, broom⟩ := checkAllLegsFreshLoop_single_live_exists h.frame h.idx ca
    a.stackSp h.slot nonzero aroom rfl h.other supplied
  obtain ⟨eff, e, effRun, effVal, effStep⟩ := sideEffQty_exists cb.rm h.L h.openLeg h.risk
    (broom.mono (by omega))
  have ce := cb.stackOnly f effStep.2.1
  have eroom := effStep.1.room_after broom
  have effVal' : eff.toNat = effNat h.L h.M := by simpa only [effNat] using effVal
  obtain ⟨notional, v, notRun, _, _, notStep, notMem, _⟩ :=
    mulDiv64Ceil_succeeds_full eff h.M.markPrice POS_SCALE e (by decide)
      (by
        change (eff.toNat * h.M.markPrice.toNat + 1000000 - 1) / 1000000 < 2 ^ 64
        rw [effVal']
        exact h.fits.1) (eroom.mono (by omega))
  have cv := ce.stackOnly f (memStackOr_false_of_stack notMem)
  have vroom : StackRoom v 64 := notStep.room_after eroom
  have baseM : (if h.H.totalMm ≥ h.L.cachedMm then h.H.totalMm - h.L.cachedMm else 0).toNat +
      nM.toNat < 2 ^ 64 := valM ▸ h.fits.2.2.2.2.2.1
  have baseI : (if h.H.totalIm ≥ h.L.cachedIm then h.H.totalIm - h.L.cachedIm else 0).toNat +
      nI.toNat < 2 ^ 64 := valI ▸ h.fits.2.2.2.2.2.2.1
  have backM := tot_back _ nM baseM
  have backI := tot_back _ nI baseI
  obtain ⟨sPost, tail, dex, market, header, leg, risk, wall⟩ := liquidate_mode0_windDown_tail_exists
    h.frame h.idx h.slot cv (vroom.mono (by omega)) rfl h.activeLeg h.risk rfl rfl h.rawFits h.count
      (by simpa only [backM] using h.mm) (by simpa only [backI] using h.im)
      (by simpa only [h.noCapital, UInt64.toNat_zero, Nat.zero_add] using h.fits.2.2.2.2.2.2.2.2)
  have sfPos : sf > 0 := UInt64.lt_iff_toNat_lt.mpr positive
  have sfBool : decide (sf > 0) = true := decide_eq_true sfPos
  have feeZero : mulDiv64 notional 0 BPS_DEN v = .ok 0 v := by
    simp only [mulDiv64, show (BPS_DEN != 0) = true from rfl, Bool.or_true, beq_self_eq_true,
      ↓reduceIte, SolanaM.require]
    rfl
  have after : (do
      let ctx ← freshSetup h.mkt h.pid 0 0
      checkAllLegsFreshLoop p ctx h.slot 0 false
      TypedLiqPhases.liqPostFresh h.dex h.mkt h.victim h.liqTok h.mint h.vault h.tokProg
        (legPtrAt p h.i) 0 h.L.rawBasis 0 0 0 nM sf 0 h.L.side
        (TypedLiqPhases.mode0Phase m p h.i h.L.side h.L.rawBasis h.slot)) t = .ok () sPost := by
    refine bind_step setup (bind_step fresh ?_)
    unfold TypedLiqPhases.liqPostFresh
    refine bind_step (checkedAdd64_succeeds 0 0 b (by decide))
      (bind_step (checkedAdd64_succeeds 0 0 b (by decide)) ?_)
    simp only [UInt64.add_zero, sfBool, Bool.true_or]
    refine bind_step (guard rfl) (bind_step (guard rfl) (bind_step (fieldRun Market.markPrice cb.rm) ?_))
    refine bind_step effRun (bind_step notRun (bind_step (fieldRun Market.liqFeeBps cv.rm) ?_))
    rw [h.noFee]
    refine bind_step feeZero ?_
    simp only [↓reduceIte, (show ¬ (0 : UInt64) > 0 by decide)]
    unfold TypedLiqPhases.liqFeeThen
    simp only [(show ¬ (0 : UInt64) > 0 by decide), ↓reduceIte]
    exact tail
  have run := mode0_wire_prefix h sfPos settle ct after
  refine ⟨sPost, run, ?_, ⟨dex, market, ?_, leg, ?_, ?_, risk, ⟨sf, t, settle, positive, value⟩, ?_⟩, wall⟩
  · rw [TypedChainComposition.dispatch_eq_route h.parse h.ixLen, h.opcode]
    exact run
  · simpa only [backM, backI] using header
  · rw [leg]
    rfl
  · rw [leg]
    rfl
  · intro j hj ne
    exact op17_other_leg h.frame h.idx hj ne wall

theorem liquidate_mode0_constructive {input : Ptr} {s : SvmState} (h : Mode0Conditions input s) :
    ∃ sPost, Core.TradeAndLiqOps.handleLiquidate input s = .ok () sPost ∧
      Core.dispatch input s = .ok () sPost ∧ Mode0Post h sPost := by
  obtain ⟨t, handler, dispatch, post, _⟩ := liquidate_mode0_constructive_framed h
  exact ⟨t, handler, dispatch, post⟩

/-- Exact chain accounting of the unsigned dead-leg exit, including the zeroed leg and sibling frame. -/
def DeadPost {c : Chain} {pid dexKey mktKey pflKey : Pubkey}
    (h : DeadConditions c pid dexKey mktKey pflKey) (t : SvmState) : Prop :=
      let post := commitTx c (op17Metas dexKey mktKey pflKey) [] t
      let l := portfolioLayout.readSlotBytes h.f.data h.idx.toNat
      let hdr := PortfolioHeader.readBytes h.f.data
      (∃ d' m' f', post.accts dexKey = some d' ∧ post.accts mktKey = some m' ∧ post.accts pflKey = some f' ∧
        d'.owner = pid ∧ m'.owner = pid ∧ f'.owner = pid ∧ d'.data.size = h.d.data.size ∧ m'.data.size = h.m.data.size ∧
        f'.data.size = h.f.data.size ∧ Dex.readBytes d'.data = Dex.readBytes h.d.data ∧ Market.readBytes m'.data =
          { closeM (Market.readBytes h.m.data) l.side l.rawBasis with
            activeLegs := (Market.readBytes h.m.data).activeLegs - 1 } ∧ PortfolioHeader.readBytes f'.data =
          { hdr with
            totalMm := if hdr.totalMm ≥ l.cachedMm then hdr.totalMm - l.cachedMm else 0
            totalIm := if hdr.totalIm ≥ l.cachedIm then hdr.totalIm - l.cachedIm else 0
            capital := hdr.capital + l.lockedMm
            totalLockedMm := hdr.totalLockedMm - l.lockedMm } ∧
        portfolioLayout.readSlotBytes f'.data h.idx.toNat = Core.Kernels.Specs.zeroLeg ∧ (∀ j, j < 8 → j ≠ h.idx.toNat →
          portfolioLayout.readSlotBytes f'.data j = portfolioLayout.readSlotBytes h.f.data j)) ∧
      ∀ key, key ≠ dexKey → key ≠ mktKey → key ≠ pflKey → post.accts key = c.accts key

/-- Unsigned liquidation covers bankrupt positive-shortfall Mode 0 and zero-OI dead-leg cleanup
via Op 13 `ClearDeadLeg`. This theorem's live branch currently requires a single open leg.
Solvent below-MM takeover with zero shortfall uses Mode 1 signed by any keeper or liquidator,
without a victim signature, and belongs to Part 2. -/
theorem bankrupt_or_dead_portfolio_admits_unsigned_liquidation
    (c : Chain) (pid dexKey mktKey pflKey : Pubkey)
    (conditions : Nonempty (DeadConditions c pid dexKey mktKey pflKey) ∨
      ∃ (metas : List TxAccMeta) (ix : ByteArray)
        (h : Mode0Conditions ACC_MEM_LO (serializeTx c metas [] ix pid)),
        readPubkey (serializeTx c metas [] ix pid) (AccountView.keyPtr h.victim) = pflKey) :
    ∃ (metas : List TxAccMeta) (ix : ByteArray) (t : SvmState),
      Core.dispatch ACC_MEM_LO (serializeTx c metas [] ix pid) = .ok () t ∧
      ((∃ h : DeadConditions c pid dexKey mktKey pflKey,
          metas = op17Metas dexKey mktKey pflKey ∧ ix = clearDeadIx ∧ DeadPost h t) ∨
        (∃ h : Mode0Conditions ACC_MEM_LO (serializeTx c metas [] ix pid),
          readPubkey (serializeTx c metas [] ix pid) (AccountView.keyPtr h.victim) = pflKey ∧
          Core.TradeAndLiqOps.handleLiquidate ACC_MEM_LO (serializeTx c metas [] ix pid) = .ok () t ∧
          Mode0Post h t)) := by
  rcases conditions with dead | ⟨metas, ix, h, key⟩
  · obtain ⟨h⟩ := dead
    obtain ⟨t, run, post⟩ := op13_clearDeadLeg_constructive c pid dexKey mktKey pflKey h.d h.m h.f
      h.bounds h.distinct h.hd h.hm h.hf h.owner h.size h.magic h.linked h.live h.idx h.idxLt h.first
      h.target h.settled h.zeroOi h.rawFits h.legsLeft h.mmFits h.imFits h.lockFits h.capFits
    exact ⟨op17Metas dexKey mktKey pflKey, clearDeadIx, t, run, Or.inl ⟨h, rfl, rfl, post⟩⟩
  · obtain ⟨t, handler, run, post⟩ := liquidate_mode0_constructive h
    exact ⟨metas, ix, t, run, Or.inr ⟨h, key, handler, post⟩⟩

end Percolator.Verify.TypedLiquidationExists

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedLiquidationExists."
