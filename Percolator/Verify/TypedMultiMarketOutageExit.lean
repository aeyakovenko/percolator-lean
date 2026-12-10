/-
  Percolator.Verify.TypedMultiMarketOutageExit -- PDD fix for Issue #44 Finding 1.

  The exiting user's OWN portfolio holds open legs in TWO markets (the wound-down `m0` and a
  stale sibling `m1 ≠ m0`).  This file proves, directly against the compiled `Core.dispatch`:
    (a) the stale sibling leg is refreshed by a permissionless Op 10 (`RefreshLeg`), so freshness
        at `curSlot` is NOT assumed;
    (b) the `m0` wind-down exit runs (Op 14 -> Op 13 -> Op 16);
    (c) the owner withdraws free capital with Op 7 passing `m1` as the trailing account while the
        `m1` leg is still open.
-/
import Percolator.Verify.TypedOutageExit
import Percolator.Verify.TypedLiqMeta
import LeanSVM.Verify.TxForward

namespace Percolator.Verify.TypedMultiMarketOutageExit

open LeanSVM hiding addU64At subU64At requireNonDup requireSigner requireWritable requireKeyEq requireKeyNe getClockSlot
open LeanSVM.Verify
open TxForward WireAuto TxCommitFrame
open LeanSVM.Verify.DoStep
open LeanSVM.Verify.MathSpecs
open LeanSVM.Verify.SplTokenSpecs
open LeanSVM.Verify.ChainLiveness
open LeanSVM.Input
open Percolator.Verify.TypedWindDownAndLiveness
open Percolator.Verify.TypedWindDownTrace
open Percolator.Verify.TypedOutageExit
open Percolator.TypedAccounts
open Percolator.Core.Kernels.Specs

/-- Portfolio header right after the Op 10 refresh of open leg `l` of a zero-effective-position market
record with floor `minMm`. -/
@[reducible] def refreshedH (H : PortfolioHeader) (l : Leg) (minMm : UInt64) : PortfolioHeader :=
  { H with totalMm := (if H.totalMm ≥ l.cachedMm then H.totalMm - l.cachedMm else 0) + minMm
           totalIm := (if H.totalIm ≥ l.cachedIm then H.totalIm - l.cachedIm else 0) + minMm
           capital := (lockRebal l.lockedMm minMm H.capital H.totalLockedMm).2.1
           totalLockedMm := (lockRebal l.lockedMm minMm H.capital H.totalLockedMm).2.2 }

/-- Leg record right after the Op 10 refresh. -/
@[reducible] def refreshedL (l : Leg) (M : Market) (H : PortfolioHeader) (slot : UInt64) : Leg :=
  { l with cachedMm := M.minMm, cachedIm := M.minMm, lastRefreshSlot := slot, bankruptMark := 0
           postOracle := (if (M.lastOracleSlot == slot) = true then 1 else 0)
           lockedMm := (lockRebal l.lockedMm M.minMm H.capital H.totalLockedMm).1 }

/-- A side-selected 64-bit load is the side-selected field. -/
theorem load_sideSel (s : SvmState) (mData : Ptr) (side : UInt8) (offL offS vL vS : UInt64)
    (hL : s.readU64 (mData + offL) = vL) (hS : s.readU64 (mData + offS) = vS) :
    loadU64 mData (if (side == SIDE_LONG) = true then offL else offS) s =
      .ok (if side = SIDE_LONG then vL else vS) s := by
  by_cases h : side = SIDE_LONG
  all_goals
    simp only [beq_iff_eq, h, ite_true, ite_false]
    svm_fwd

/-- `settleAndRefreshLeg ... (allowBankrupt := false)` (the Op 10 call) on a settled open leg of a
zero-effective-position (stale/abandoned) market refreshes the cached margins to exactly `minMm`. -/
private theorem settle_run_f {d m p : Ptr} (pf : PFrame d m p) {i : UInt64} (hi : i.toNat < 8) (curSlot : UInt64)
    {s0 s : SvmState} {D : Dex} {M : Market} {H : PortfolioHeader} {L : Leg}
    (c : Ctx s0 s d m p (Core.Kernels.legPtrAt p i) D M H L) (hSp : MathSpecs.StackRoom s 40)
    (hs : L.side ≠ SIDE_FLAT) (hr : 0 < L.rawBasis.toNat)
    (hk : L.entryK = (if L.side = SIDE_LONG then M.kLong else M.kShort)) (hp : L.posPnl = 0)
    (h0 : (if L.side = SIDE_LONG then M.oiLong else M.oiShort) = 0)
    (hMm : (if H.totalMm ≥ L.cachedMm then H.totalMm - L.cachedMm else 0).toNat + M.minMm.toNat < 2 ^ 64)
    (hIm : (if H.totalIm ≥ L.cachedIm then H.totalIm - L.cachedIm else 0).toNat + M.minMm.toNat < 2 ^ 64)
    (hlock : L.lockedMm.toNat ≤ H.totalLockedMm.toNat)
    (hcap : H.capital.toNat + H.totalLockedMm.toNat < 2 ^ 64) :
    ∃ (b : UInt64) (s' : SvmState), Core.Kernels.settleAndRefreshLeg d m p i curSlot false s = .ok b s' ∧
      Ctx s0 s' d m p (Core.Kernels.legPtrAt p i) D M (refreshedH H L M.minMm) (refreshedL L M H curSlot) ∧
      LockFacts L.lockedMm M.minMm H.capital H.totalLockedMm := by
  have f := pf.leg hi
  unfold Core.Kernels.settleAndRefreshLeg
  dsimp only
  refine bind_totQ L.side ((Leg.get_side_ok_iff ..).mpr ⟨(congrArg Leg.side c.rl).symm, rfl⟩) ?_
  refine bind_totQ L.rawBasis ((Leg.get_rawBasis_ok_iff ..).mpr ⟨(congrArg Leg.rawBasis c.rl).symm, rfl⟩) ?_
  refine bind_totQ L.posPnl ((Leg.get_posPnl_ok_iff ..).mpr ⟨(congrArg Leg.posPnl c.rl).symm, rfl⟩) ?_
  have pos : (0 : UInt64) < L.rawBasis := UInt64.lt_iff_toNat_lt.mpr hr
  rw [ite_eq_left ((Bool.and_eq_true _ _).mpr ⟨bne_iff_ne.mpr hs, decide_eq_true pos⟩)]
  refine bind_totQ _ (load_sideSel s m L.side Market.kLongOff Market.kShortOff _ _ (congrArg Market.kLong c.rm)
    (congrArg Market.kShort c.rm)) ?_
  refine bind_totQ L.entryK ((Leg.get_entryK_ok_iff ..).mpr ⟨(congrArg Leg.entryK c.rl).symm, rfl⟩) ?_
  have irr : ¬ L.entryK > L.entryK := fun h => absurd (UInt64.lt_iff_toNat_lt.mp h) (Nat.lt_irrefl _)
  rw [← hk, ite_eq_right irr, ite_eq_right irr, hp]
  obtain ⟨s1, h1, sp1, c1⟩ := ctx_set_Leg_entryK f c L.entryK
  refine bind_totQ () h1 (bind_totQ 0 (by rfl) ?_)
  obtain ⟨s2, h2, sp2, c2⟩ := ctx_set_Leg_posPnl f c1 0
  refine bind_totQ () h2 ?_
  have c2' := c2.cc rfl rfl rfl (by rw [← hp] : ({ { L with entryK := L.entryK } with posPnl := 0 } : Leg) = L)
  have h0' : L.side = SIDE_FLAT ∨ L.rawBasis = 0 ∨ (if L.side = SIDE_LONG then M.oiLong else M.oiShort) = 0 :=
    Or.inr (Or.inr h0)
  have room : MathSpecs.StackRoom s2 40 := by simpa only [MathSpecs.StackRoom, sp2, sp1] using hSp
  obtain ⟨s', run, -⟩ := sync_total pf hi curSlot c2' h0' hMm hIm hlock hcap
  obtain ⟨nM, nI, hnM, hnI, cs, hLF, -⟩ := syncLegMargins_spec pf hi curSlot s2 s' c2'.rd c2'.rm c2'.rh c2'.rl room run
  have key (bps : UInt64) : newMarginNat L M bps = M.minMm.toNat := by
    unfold newMarginNat
    simp only [effNat_zero h0', marginAdlFloorNat, ↓reduceIte]
    by_cases hm : 0 < M.minMm.toNat
    · simp [hs, hr, hm]
    · simp [Nat.eq_zero_of_not_pos hm]
  obtain rfl : nM = M.minMm := UInt64.toNat_inj.mp (hnM.trans (key _))
  obtain rfl : nI = M.minMm := UInt64.toNat_inj.mp (hnI.trans (key _))
  exact bind_totQ () run ⟨0, s', rfl, c2'.trans cs, hLF⟩

private theorem freeLegIfEmpty_open (p i : UInt64) (s : SvmState) (L : Leg)
    (hL : Leg.read s (Core.Kernels.legPtrAt p i) = L) (hs : L.side ≠ SIDE_FLAT) :
    Core.Kernels.freeLegIfEmpty p i s = .ok () s := by
  have side : s.readU8 (Core.Kernels.legPtrAt p i + Leg.sideOff) ≠ SIDE_FLAT := by
    change (Leg.read s (Core.Kernels.legPtrAt p i)).side ≠ SIDE_FLAT
    rwa [hL]
  let ptr := Core.Kernels.legPtrAt p i
  have nonempty : ¬ (s.readU8 (ptr + Leg.sideOff) == SIDE_FLAT &&
        s.readU64 (ptr + Leg.rawBasisOff) == 0 && s.readU64 (ptr + Leg.posPnlOff) == 0 &&
        s.readU64 (ptr + Leg.lockedMmOff) == 0) = true := by
    have ne : (s.readU8 (ptr + Leg.sideOff) == SIDE_FLAT) = false := beq_false_of_ne side
    simp only [ne, Bool.false_and, Bool.false_eq_true, not_false_eq_true]
  by_cases active : (s.readU8 (ptr + Leg.activeOff) != 0) = true
  all_goals svm_fwd

/-- Byte-level hypotheses of an Op 10 refresh of slot `idx` of market `m` in portfolio `f`. -/
def RefreshHyps (dexKey mktKey : Pubkey) (m f d : ChainAcct) (idx : UInt64) : Prop :=
  ((Dex.readBytes d.data).magic = MAGIC_DEX ∧
        (Market.readBytes m.data).magic = MAGIC_MARKET ∧
        (PortfolioHeader.readBytes f.data).magic = MAGIC_PORTFOLIO) ∧
  ((Market.readBytes m.data).dex = dexKey ∧ (PortfolioHeader.readBytes f.data).dex = dexKey) ∧
  ((Market.readBytes m.data).status = STATUS_ACTIVE ∨
        (Market.readBytes m.data).status = STATUS_WINDDOWN) ∧
  (idx.toNat < 8) ∧
  (∀ j < idx.toNat, let l := portfolioLayout.readSlotBytes f.data j
                    l.active = 0 ∨ l.marketId ≠ (Market.readBytes m.data).marketId) ∧
  (let l := portfolioLayout.readSlotBytes f.data idx.toNat
   l.active ≠ 0 ∧ l.marketId = (Market.readBytes m.data).marketId ∧ l.market = mktKey ∧
          l.side ≠ SIDE_FLAT ∧ 0 < l.rawBasis.toNat) ∧
  (let l := portfolioLayout.readSlotBytes f.data idx.toNat
   l.entryK = (if l.side = SIDE_LONG then (Market.readBytes m.data).kLong
          else (Market.readBytes m.data).kShort) ∧ l.posPnl = 0) ∧
  (let l := portfolioLayout.readSlotBytes f.data idx.toNat
   (if l.side = SIDE_LONG then (Market.readBytes m.data).oiLong
          else (Market.readBytes m.data).oiShort) = 0) ∧
  (let l := portfolioLayout.readSlotBytes f.data idx.toNat
   let h := PortfolioHeader.readBytes f.data
   (if h.totalMm ≥ l.cachedMm then h.totalMm - l.cachedMm else 0).toNat +
          (Market.readBytes m.data).minMm.toNat < 2 ^ 64) ∧
  (let l := portfolioLayout.readSlotBytes f.data idx.toNat
   let h := PortfolioHeader.readBytes f.data
   (if h.totalIm ≥ l.cachedIm then h.totalIm - l.cachedIm else 0).toNat +
          (Market.readBytes m.data).minMm.toNat < 2 ^ 64) ∧
  ((portfolioLayout.readSlotBytes f.data idx.toNat).lockedMm.toNat ≤
        (PortfolioHeader.readBytes f.data).totalLockedMm.toNat) ∧
  ((PortfolioHeader.readBytes f.data).capital.toNat +
        (PortfolioHeader.readBytes f.data).totalLockedMm.toNat < 2 ^ 64)

def refreshIx : ByteArray := ⟨#[IxOp.refreshLeg]⟩

theorem op10_refreshLeg_constructive
    (c : Chain) (pid dexKey mktKey pflKey : Pubkey) (d m f : ChainAcct)
    (bounds : AgaveTxBounds c (op17Metas dexKey mktKey pflKey) [] refreshIx)
    (distinct : [dexKey, mktKey, pflKey].Nodup)
    (hd : c.accts dexKey = some d) (hm : c.accts mktKey = some m)
    (hf : c.accts pflKey = some f)
    (owner : d.owner = pid ∧ m.owner = pid ∧ f.owner = pid)
    (size : d.data.size = Dex.size.toNat ∧ m.data.size = Market.size.toNat ∧
      f.data.size = portfolioLayout.totalSize.toNat)
    (idx : UInt64) (H : RefreshHyps dexKey mktKey m f d idx) :
    ∃ t,
      Core.dispatch ACC_MEM_LO (serializeTx c (op17Metas dexKey mktKey pflKey) [] refreshIx pid) =
        .ok () t ∧
      let post := commitTx c (op17Metas dexKey mktKey pflKey) [] t
      let l := portfolioLayout.readSlotBytes f.data idx.toNat
      let h := PortfolioHeader.readBytes f.data
      let M0 := Market.readBytes m.data
      (∃ d' m' f', post.accts dexKey = some d' ∧ post.accts mktKey = some m' ∧
        post.accts pflKey = some f' ∧
        d'.owner = pid ∧ m'.owner = pid ∧ f'.owner = pid ∧
        d'.data.size = d.data.size ∧ m'.data.size = m.data.size ∧ f'.data.size = f.data.size ∧
        Dex.readBytes d'.data = Dex.readBytes d.data ∧
        Market.readBytes m'.data = M0 ∧
        PortfolioHeader.readBytes f'.data =
          { h with totalMm := (if h.totalMm ≥ l.cachedMm then h.totalMm - l.cachedMm else 0) + M0.minMm
                   totalIm := (if h.totalIm ≥ l.cachedIm then h.totalIm - l.cachedIm else 0) + M0.minMm
                   capital := (lockRebal l.lockedMm M0.minMm h.capital h.totalLockedMm).2.1
                   totalLockedMm := (lockRebal l.lockedMm M0.minMm h.capital h.totalLockedMm).2.2 } ∧
        portfolioLayout.readSlotBytes f'.data idx.toNat =
          { l with cachedMm := M0.minMm, cachedIm := M0.minMm, lastRefreshSlot := c.slot, bankruptMark := 0
                   postOracle := (if (M0.lastOracleSlot == c.slot) = true then 1 else 0)
                   lockedMm := (lockRebal l.lockedMm M0.minMm h.capital h.totalLockedMm).1 } ∧
        (∀ j, j < 8 → j ≠ idx.toNat →
          portfolioLayout.readSlotBytes f'.data j = portfolioLayout.readSlotBytes f.data j) ∧
        LockFacts l.lockedMm M0.minMm h.capital h.totalLockedMm) ∧
      ∀ key, key ≠ dexKey → key ≠ mktKey → key ≠ pflKey → post.accts key = c.accts key := by
  obtain ⟨magic, linked, live, idxLt, first, target, settled, zeroOi, mmFits, imFits, lockFits, capFits⟩ := H
  let metas := op17Metas dexKey mktKey pflKey
  let b : TxSlotBundle c metas [] refreshIx pid 3 := mkStrictBundle bounds (by simp [metas, op17Metas]) (fun j =>
    txAccSpecs_all_nonDup_of_nodup c metas [] (by simpa [metas, op17Metas] using distinct) j.val j.isLt)
  let dp := b.dataPtr (0 : Fin 3)
  let mp := b.dataPtr (1 : Fin 3)
  let fp := b.dataPtr (2 : Fin 3)
  have nd (i : Fin 3) : b.nonDup i = true := rfl
  have wr (i : Fin 3) : metaIsWritable metas (b.key i) = true := by
    match i with
    | 0 | 1 | 2 => simp [metas, op17Metas, TxSlotBundle.key, TxSlotBundle.accMeta, metaIsWritable]
  have getD : c.accts (b.key 0) = some d := hd
  have getM : c.accts (b.key 1) = some m := hm
  have getF : c.accts (b.key 2) = some f := hf
  have ownD := owned_magic b (nd 0) getD owner.1 size.1 (by decide) magic.1 (err := PErr.invalidMagic)
  have ownM := owned_magic b (nd 1) getM owner.2.1 size.2.1 (by decide) magic.2.1 (err := PErr.invalidMagic)
  have ownF := owned_magic b (nd 2) getF owner.2.2 size.2.2 (by decide) magic.2.2 (err := PErr.invalidMagic)
  obtain ⟨_, _, _, _, _, _, dspan⟩ := b.lift_checkOwnedMagic (nd 0) (by decide) ownD
  obtain ⟨_, _, _, _, _, _, mspan⟩ := b.lift_checkOwnedMagic (nd 1) (by decide) ownM
  obtain ⟨_, _, _, _, _, _, fspan⟩ := b.lift_checkOwnedMagic (nd 2) (by decide) ownF
  have ds : Dex.size.toNat ≤ (b.acct 0).data.size := Nat.le_of_eq (by rw [slot_acct b getD, size.1])
  have ms : Market.size.toNat ≤ (b.acct 1).data.size := Nat.le_of_eq (by rw [slot_acct b getM, size.2.1])
  have fs : portfolioLayout.totalSize.toNat ≤ (b.acct 2).data.size :=
    Nat.le_of_eq (by rw [slot_acct b getF, size.2.2])
  have preD := Dex.readBytes_eq_read_pre b (nd 0) ds
  have preM := Market.readBytes_eq_read_pre b (nd 1) ms
  obtain ⟨preF, preLeg, _⟩ := portfolioLayout.readBytes_pre b (i := 2) (nd 2) fs
  rw [slot_acct b getD] at preD
  rw [slot_acct b getM] at preM
  rw [slot_acct b getF] at preF preLeg
  change PortfolioHeader.readBytes f.data = PortfolioHeader.read b.sPre fp at preF
  obtain ⟨clk, clock, clockFrame, clockSp⟩ := clock_sample b
  have leg (j : UInt64) (hj : j.toNat < 8) :
      portfolioLayout.readSlot clk fp j = portfolioLayout.readSlotBytes f.data j.toNat := by
    rw [leg_read_of_frame fspan hj clockFrame]
    simpa only [UInt64.ofNat_toNat] using (preLeg j.toNat hj).symm
  have market : Market.read clk mp = Market.readBytes m.data :=
    (Market.read_eq_of_memStackOr mspan clockFrame (by simp)).trans preM.symm
  have dexKeyRead := b.lift_read_keyPtr (i := 0) (nd 0)
  have mkeyClock : readPubkey clk (AccountView.keyPtr (b.slotPtr 1)) = mktKey := by
    have eq := clockFrame.readPubkey_outside (b.keyPtr_spanValid (i := 1) (nd 1)) (off := 0) (by decide) (by simp)
    exact (u64_add_0 _ ▸ eq).trans (b.lift_read_keyPtr (i := 1) (nd 1))
  have pf : PFrame dp mp fp :=
    ⟨dspan, mspan, fspan, b.lift_disj_data (i := 0) (j := 1) (by decide) (nd 0) (nd 1) ds ms,
      b.lift_disj_data (i := 0) (j := 2) (by decide) (nd 0) (nd 2) ds fs,
      b.lift_disj_data (i := 1) (j := 2) (by decide) (nd 1) (nd 2) ms fs⟩
  have c0 : Ctx clk clk dp mp fp (Core.Kernels.legPtrAt fp idx) (Dex.readBytes d.data)
      (Market.readBytes m.data) (PortfolioHeader.readBytes f.data)
      (portfolioLayout.readSlotBytes f.data idx.toNat) :=
    ⟨(Dex.read_eq_of_memStackOr dspan clockFrame (by simp)).trans preD.symm, market,
      (PortfolioHeader.read_eq_of_memStackOr (portfolioLayout.frame_of_spanValid fspan).hdr_spanValid
        clockFrame (by simp)).trans preF.symm, leg idx idxLt, MemStackOr.refl _ _⟩
  have room : MathSpecs.StackRoom clk 40 := by
    rw [MathSpecs.StackRoom, clockSp]
    decide
  obtain ⟨_, sa, hsettle, cs, hLF1⟩ := settle_run_f pf idxLt c.slot c0 room
    target.2.2.2.1 target.2.2.2.2 settled.1 settled.2 zeroOi mmFits imFits lockFits capFits
  have hrun : Core.TradeAndLiqOps.handleRefreshLeg ACC_MEM_LO b.sPre = .ok () sa := by
    unfold Core.TradeAndLiqOps.handleRefreshLeg
    refine bind_step (dexMarketPortfolio_unpack b (nd 0) (nd 1) (nd 2)) ?_
    dsimp only
    refine bind_step (bind_step (writable b (i := 0) (nd 0) (wr 0)) (bind_step (writable b (i := 1) (nd 1) (wr 1))
      (bind_step (writable b (i := 2) (nd 2) (wr 2)) (bind_step ownD (bind_step ownM ownF))))) ?_
    refine bind_step ((Market.require_dex_ok_iff ..).mpr ⟨(congrArg Market.dex preM).symm.trans
      (linked.1.trans dexKeyRead.symm), rfl⟩) ?_
    refine bind_step ((PortfolioHeader.require_dex_ok_iff ..).mpr ⟨(congrArg PortfolioHeader.dex preF).symm.trans
      (linked.2.trans dexKeyRead.symm), rfl⟩) ?_
    refine bind_step ((Market.get_status_ok_iff ..).mpr ⟨congrArg Market.status preM, rfl⟩) ?_
    refine bind_step (guard ((Bool.or_eq_true _ _).mpr (live.imp beq_iff_eq.mpr beq_iff_eq.mpr))) ?_
    refine bind_step clock (bind_step ((Market.get_marketId_ok_iff ..).mpr ⟨congrArg Market.marketId market.symm,
      rfl⟩) ?_)
    refine bind_step (find_leg_from_slots idxLt leg first ⟨target.1, target.2.1⟩) ?_
    refine bind_step (guard (decide_eq_true (UInt64.lt_iff_toNat_lt.mpr idxLt))) ?_
    refine bind_step ((Leg.require_market_ok_iff ..).mpr ⟨(congrArg Leg.market (leg idx idxLt)).trans
      (target.2.2.1.trans mkeyClock.symm), rfl⟩) ?_
    rw [ite_eq_right (by decide : ¬ (UInt64.ofNat refreshIx.size ≥ 2))]
    refine bind_step ((pure_ok_iff ..).mpr ⟨rfl, rfl⟩) ?_
    rw [ite_eq_right (by decide : ¬ ((0 : UInt8) == 2) = true)]
    refine bind_step (guard (by decide : ((0 : UInt8) == 0) = true)) (bind_step hsettle ?_)
    exact freeLegIfEmpty_open fp idx sa _ cs.rl (by simpa using target.2.2.2.1)
  have writes : MemStackOr b.sPre sa (b.inDirtyDataSlots [0, 1, 2]) :=
    WireAuto.MemStackOr.stack_then clockFrame ((op17_wall_of_ctx (pf.leg idxLt) cs).weaken
      fun _ => op17_wall_slots b (nd 0) (nd 1) (nd 2) ds ms fs idxLt fspan)
  obtain ⟨d', hd', dOwn, dSz, _, dRead⟩ := Dex.readBytes_commitTx b rfl writes (nd 0) getD
    (Nat.le_of_eq size.1.symm) (wr 0)
  obtain ⟨m', hm', mOwn, mSz, _, mRead⟩ := Market.readBytes_commitTx b rfl writes (nd 1) getM
    (Nat.le_of_eq size.2.1.symm) (wr 1)
  obtain ⟨f', hf', fOwn, fSz, _, fHdr, fSlots, _⟩ := portfolioLayout.readBytes_commitTx b rfl writes (nd 2) getF
    (Nat.le_of_eq size.2.2.symm) (wr 2)
  refine ⟨sa, (route_serialized bounds (by decide)).trans hrun, ⟨d', m', f', hd', hm', hf',
    dOwn.trans owner.1, mOwn.trans owner.2.1, fOwn.trans owner.2.2, dSz, mSz, fSz, dRead.trans cs.rd,
    mRead.trans cs.rm, (fHdr : _ = PortfolioHeader.read sa fp).trans cs.rh, ?_, fun j hj hne => ?_, hLF1⟩, ?_⟩
  · rw [fSlots idx.toNat idxLt, UInt64.ofNat_toNat]
    exact cs.rl
  · have hjn : (UInt64.ofNat j).toNat = j := by rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
    rw [fSlots j hj]
    refine (Ctx.other_leg pf idxLt (by omega : (UInt64.ofNat j).toNat < 8)
      (fun e => hne (hjn.symm.trans (congrArg UInt64.toNat e.symm))) cs).trans ?_
    simpa only [hjn] using! leg (UInt64.ofNat j) (by omega)
  · intro key h1 h2 h3
    apply commitTx_not_writable_eq
    simp [op17Metas, metaIsWritable, beq_false_of_ne (Ne.symm h1), beq_false_of_ne (Ne.symm h2),
      beq_false_of_ne (Ne.symm h3)]

private theorem freshContext_writes (s : SvmState) (buf progId trail : Ptr)
    (bound : buf.toNat + 40 ≤ STACK_MEM_HI.toNat) :
    let t := (((s.writeU64 (buf + 0) progId).writeU64 (buf + 8) 0).writeU64 (buf + 16) 0).writeU64
      (buf + 24) trail |>.writeU64 (buf + 32) 1
    MemStackOr s t (fun _ => False) ∧ t.readU64 (buf + 0) = progId ∧ t.readU64 (buf + 8) = 0 ∧
      t.readU64 (buf + 16) = 0 ∧ t.readU64 (buf + 24) = trail ∧ t.readU64 (buf + 32) = 1 := by
  have width : STACK_MEM_HI.toNat < 2 ^ 64 := by decide
  have top (off : UInt64) (fit : off.toNat + 8 ≤ 40) :
      (buf + off).toNat + 8 ≤ STACK_MEM_HI.toNat := by
    rw [u64_add_toNat_noWrap (by omega)]
    omega
  dsimp only
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact (CpiBufAuto.stackOnly_writeU64 progId (top 0 (by decide))).trans_same
      ((CpiBufAuto.stackOnly_writeU64 0 (top 8 (by decide))).trans_same
        ((CpiBufAuto.stackOnly_writeU64 0 (top 16 (by decide))).trans_same
          ((CpiBufAuto.stackOnly_writeU64 trail (top 24 (by decide))).trans_same
            (CpiBufAuto.stackOnly_writeU64 1 (top 32 (by decide))))))
  all_goals svm_raw_read

theorem op7_core_withdraw_open
    {input : Ptr} {dex pfl owner destTok mint vaultPda tokProg : AccountView}
    {ix : LeanSVM.ByteSlice} {progId : Ptr} {amount : UInt64}
    {trailStart : Ptr} {s : SvmState}
    (hParse      : parseStrict7Trail input PErr.aliasedAccounts s =
                     .ok (dex, pfl, owner, destTok, mint, vaultPda, tokProg, trailStart, 1, ix, progId) s)
    (hCpi        : s.cpiHandler = defaultCpiHandler)
    (hSpLo       : 1024 ≤ s.stackSp.toNat) (hSpHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (hTxAlloc    : s.txDataAllocated ≤ MAX_TX_DATA_ALLOC) (hCallerL : s.callerProgramId.length = 32)
    (hDexHi      : STACK_MEM_HI.toNat ≤ dex.toNat) (hDexNW : dex.toNat + 88 + DexOff.size.toNat ≤ 2 ^ 64)
    (hPflHi      : STACK_MEM_HI.toNat ≤ pfl.toNat) (hPflNW : pfl.toNat + 88 + PflOff.size.toNat ≤ 2 ^ 64)
    (hTokHi      : STACK_MEM_HI.toNat ≤ tokProg.toNat) (hTokNW : tokProg.toNat + 88 < 2 ^ 64)
    (hVaultHi    : STACK_MEM_HI.toNat ≤ vaultPda.toNat) (hVaultNW : vaultPda.toNat + 88 + 165 < 2 ^ 64)
    (hMintHi     : STACK_MEM_HI.toNat ≤ mint.toNat) (hMintNW : mint.toNat + 88 + 82 < 2 ^ 64)
    (hDestHi     : STACK_MEM_HI.toNat ≤ destTok.toNat) (hDestNW : destTok.toNat + 88 + 165 < 2 ^ 64)
    (hDisjDP     : spansDisjoint dex (88 + DexOff.size) pfl (88 + PflOff.size))
    (hDisjDV     : spansDisjoint dex (88 + DexOff.size) vaultPda (88 + 165))
    (hDisjDM     : spansDisjoint dex (88 + DexOff.size) mint (88 + 82))
    (hDisjDD     : spansDisjoint dex (88 + DexOff.size) destTok (88 + 165))
    (hDisjDT     : spansDisjoint dex (88 + DexOff.size) tokProg 88)
    (hDisjPV     : spansDisjoint pfl (88 + PflOff.size) vaultPda (88 + 165))
    (hDisjPM     : spansDisjoint pfl (88 + PflOff.size) mint (88 + 82))
    (hDisjPD     : spansDisjoint pfl (88 + PflOff.size) destTok (88 + 165))
    (hDisjPT     : spansDisjoint pfl (88 + PflOff.size) tokProg 88)
    (hDisjVD     : spansDisjoint (AccountView.dataPtr vaultPda + 64) 8 (AccountView.dataPtr destTok + 64) 8)
    (hIxLen      : ix.len ≥ 9) (hAmtLoad : s.readU64 (ix.ptr + 1) = amount) (hAmtPos : amount > 0)
    (hOwnerSig   : s.mem (owner + ABI.accIsSignerOffset) ≠ 0)
    (hDexWr      : s.mem (dex + ABI.accIsWritableOffset) ≠ 0) (hPflWr : s.mem (pfl + ABI.accIsWritableOffset) ≠ 0)
    (hVaultWr    : s.mem (vaultPda + ABI.accIsWritableOffset) ≠ 0) (hDestWr : s.mem (destTok + ABI.accIsWritableOffset)
        ≠ 0)
    (hDexOwn     : accOwner s dex = readPubkey s progId) (hDexLen : s.readU64 (dex + ABI.accDataLenOffset) =
        DexOff.size)
    (hDexMagic   : s.readU32 (AccountView.dataPtr dex + DexOff.magic) = MAGIC_DEX)
    (hPflOwn     : accOwner s pfl = readPubkey s progId) (hPflLen : s.readU64 (pfl + ABI.accDataLenOffset) =
        PflOff.size)
    (hPflMagic   : s.readU32 (AccountView.dataPtr pfl + PflOff.magic) = MAGIC_PORTFOLIO)
    (hPflDex     : accKey s dex = readPubkey s (AccountView.dataPtr pfl + PflOff.dex))
    (hPflOwner   : accKey s owner = readPubkey s (AccountView.dataPtr pfl + PflOff.owner))
    (hTokND      : s.mem tokProg = ABI.nonDupMarker) (hMintND : s.mem mint = ABI.nonDupMarker) (hVaultND : s.mem
        vaultPda = ABI.nonDupMarker)
    (hTokId      : accKey s tokProg = splTokenProgId)
    (hDexMint    : accKey s mint = readPubkey s (AccountView.dataPtr dex + DexOff.quoteMint))
    (hDexVault   : accKey s vaultPda = readPubkey s (AccountView.dataPtr dex + DexOff.vaultPda))
    (hDestNeV    : accKey s destTok ≠ accKey s vaultPda) (hMintNeD : accKey s mint ≠ accKey s destTok)
    (hSpAlign    : s.stackSp.toNat % 8 = 0)
    (hLoop       : ∀ (fc : Ptr) (sF0 : SvmState), fc.toNat = s.stackSp.toNat - 80 →
                     (∀ x : UInt64, STACK_MEM_HI.toNat ≤ x.toNat → sF0.mem x = s.mem x) →
                     sF0.readU64 (fc + 0) = progId → sF0.readU64 (fc + 8) = 0 →
                     sF0.readU64 (fc + 16) = 0 → sF0.readU64 (fc + 24) = trailStart →
                     sF0.readU64 (fc + 32) = 1 → sF0.stackSp = fc → sF0.cpiHandler = s.cpiHandler →
                     sF0.callerProgramId = s.callerProgramId → sF0.txDataAllocated = s.txDataAllocated →
                     ∃ sF : SvmState,
                       Core.Kernels.checkAllLegsFreshLoop (AccountView.dataPtr pfl) fc s.slot 0 true sF0 = .ok () sF ∧
                       512 ≤ sF.stackSp.toNat ∧ sF.stackSp.toNat ≤ fc.toNat ∧
                       (∀ x : UInt64, STACK_MEM_HI.toNat ≤ x.toNat → sF.mem x = sF0.mem x) ∧
                       sF.cpiHandler = sF0.cpiHandler ∧ sF.callerProgramId = sF0.callerProgramId ∧
                       sF.txDataAllocated = sF0.txDataAllocated)
    (hCapGe      : amount.toNat ≤ (s.readU64 (AccountView.dataPtr pfl + PflOff.capital)).toNat)
    (hNoOvTot    : ((s.readU64 (AccountView.dataPtr pfl + PflOff.capital)).toNat - amount.toNat) +
                     (s.readU64 (AccountView.dataPtr pfl + PflOff.totalLockedMm)).toNat < 2 ^ 64)
    (hImOk       : (s.readU64 (AccountView.dataPtr pfl + PflOff.totalIm)).toNat ≤
                     ((s.readU64 (AccountView.dataPtr pfl + PflOff.capital)).toNat - amount.toNat) +
                     (s.readU64 (AccountView.dataPtr pfl + PflOff.totalLockedMm)).toNat)
    (hTotCapGe   : amount.toNat ≤ (s.readU64 (AccountView.dataPtr dex + DexOff.totalCapital)).toNat)
    (hVaultBalGe : amount.toNat ≤ (s.readU64 (AccountView.dataPtr dex + DexOff.vaultBalance)).toNat)
    (hVaultOwn   : accOwner s vaultPda = splTokenProgId) (hMintOwn : accOwner s mint = splTokenProgId) (hDestOwn :
        accOwner s destTok = splTokenProgId)
    (hVaultSz    : s.readU64 (vaultPda + ABI.accDataLenOffset) = 165) (hMintSz : s.readU64 (mint + ABI.accDataLenOffset)
        = 82)
    (hDestSz     : s.readU64 (destTok + ABI.accDataLenOffset) = 165)
    (hMintInit   : s.mem (AccountView.dataPtr mint + 45) = 1)
    (hMintDec    : s.mem (AccountView.dataPtr mint + 44) = s.mem (AccountView.dataPtr dex + DexOff.decimals))
    (hVaultSt    : s.mem (AccountView.dataPtr vaultPda + 108) = 1) (hDestSt : s.mem (AccountView.dataPtr destTok + 108)
        = 1)
    (hVaultMint  : readPubkey s (AccountView.dataPtr vaultPda) = accKey s mint) (hDestMint : readPubkey s
        (AccountView.dataPtr destTok) = accKey s mint)
    (hVaultNN    : s.readU32 (AccountView.dataPtr vaultPda + 109) = 0) (hDestNN : s.readU32 (AccountView.dataPtr destTok
        + 109) = 0)
    (hVaultAuth  : readPubkey s (AccountView.dataPtr vaultPda + 32) = accKey s vaultPda)
    (hSplBal     : amount.toNat ≤ (splBalance s vaultPda).toNat) (hSplNoOv : (splBalance s destTok).toNat + amount.toNat
        < 2 ^ 64)
    (hPda        : pdaDerive (pda3SeedsBytes TAG_DEX_VAULT (accKey s dex)
                     (s.mem (AccountView.dataPtr dex + DexOff.vaultBump))) s.callerProgramId = pubkeyToBytes (accKey s
                         vaultPda))
    (hPdaOffCurve : ConcreteIsOffCurvePda (accKey s vaultPda)) :
    ∃ s',
      Core.VaultOps.handleWithdrawCollateral input s = .ok () s' ∧
      s'.readU64 (AccountView.dataPtr pfl + PflOff.capital) = s.readU64 (AccountView.dataPtr pfl + PflOff.capital) -
          amount ∧
      s'.readU64 (AccountView.dataPtr dex + DexOff.totalCapital) = s.readU64 (AccountView.dataPtr dex +
          DexOff.totalCapital) - amount ∧
      s'.readU64 (AccountView.dataPtr dex + DexOff.vaultBalance) = s.readU64 (AccountView.dataPtr dex +
          DexOff.vaultBalance) - amount ∧
      splBalance s' vaultPda = splBalance s vaultPda - amount ∧
      splBalance s' destTok = splBalance s destTok + amount ∧
      (∀ x : UInt64, STACK_MEM_HI.toNat ≤ x.toNat →
        ¬ inSpan (AccountView.dataPtr pfl + PflOff.capital) 8 x →
        ¬ inSpan (AccountView.dataPtr dex + DexOff.totalCapital) 8 x →
        ¬ inSpan (AccountView.dataPtr dex + DexOff.vaultBalance) 8 x →
        ¬ inSpan (AccountView.dataPtr vaultPda + 64) 8 x →
        ¬ inSpan (AccountView.dataPtr destTok + 64) 8 x → s'.mem x = s.mem x) := by
  have hiN : STACK_MEM_HI.toNat = 12884901888 := rfl
  simp only [spansDisjoint, DexOff.size, Dex.size, PflOff.size, UInt64.reduceAdd, UInt64.reduceToNat]
    at hDisjDP hDexNW hPflNW
  have c8 : (8 : UInt64).toNat = 8 := rfl
  have c40 : (40 : UInt64).toNat = 40 := rfl
  have c82 : (82 : UInt64).toNat = 82 := rfl
  have c88 : (88 : UInt64).toNat = 88 := rfl
  have c165 : (165 : UInt64).toNat = 165 := rfl
  have c170 : ((88 : UInt64) + 82).toNat = 170 := rfl
  have c253 : ((88 : UInt64) + 165).toNat = 253 := rfl
  have cD : (88 + DexOff.size).toNat = 224 := rfl
  have cP : (88 + PflOff.size).toNat = 1064 := rfl
  have dD := dataPtr_toNat_of_lt (a := dex) (by omega)
  have dF := dataPtr_toNat_of_lt (a := pfl) (by omega)
  have dV := dataPtr_toNat_of_lt (a := vaultPda) (by omega)
  have dM := dataPtr_toNat_of_lt (a := mint) (by omega)
  have dT := dataPtr_toNat_of_lt (a := destTok) (by omega)
  -- Step A: clock slot, `freshCtx`, and the freshness loop (read-only above the stack).
  obtain ⟨sClk, hClkOk, hClkSp, hClkCpi, hClkCid, hClkAl, hClkHi⟩ := op7_clock s (by omega) hSpHi hSpAlign
  have hClkSpN : sClk.stackSp.toNat = s.stackSp.toNat - 40 :=
    (congrArg UInt64.toNat hClkSp).trans ((u64_sub_toNat_noWrap (by omega)).trans (by omega))
  let fc : Ptr := sClk.stackSp - 40
  have hFcNat : fc.toNat = s.stackSp.toNat - 80 := (u64_sub_toNat_noWrap (by omega)).trans (by omega)
  obtain ⟨freshFrame, r0, r8, r16, r24, r32⟩ :=
    freshContext_writes { sClk with stackSp := fc } fc progId trailStart (by omega)
  have hFc (x : Ptr) (hx : STACK_MEM_HI.toNat ≤ x.toNat) :=
    (CpiBufAuto.stackOnly_iff.mp freshFrame x hx).trans (hClkHi x hx)
  obtain ⟨sF, hFreshOk, hFSpLo, hFSpHi, hFHi, hFCpi, hFCid, hFAl⟩ :=
    hLoop fc _ hFcNat hFc r0 r8 r16 r24 r32 rfl hClkCpi hClkCid hClkAl
  have hF (x : Ptr) (hx : STACK_MEM_HI.toNat ≤ x.toNat) : sF.mem x = s.mem x := (hFHi x hx).trans (hFc x hx)
  -- Step B: the three accounting writes.
  let cap := AccountView.dataPtr pfl + PflOff.capital
  let tc := AccountView.dataPtr dex + DexOff.totalCapital
  let vb := AccountView.dataPtr dex + DexOff.vaultBalance
  have oC : PflOff.capital.toNat = 88 := rfl
  have oT : DexOff.totalCapital.toNat = 96 := rfl
  have oV : DexOff.vaultBalance.toNat = 88 := rfl
  have capN : cap.toNat = pfl.toNat + 176 := (u64_add_toNat_noWrap (by omega)).trans (by omega)
  have tcN : tc.toNat = dex.toNat + 184 := (u64_add_toNat_noWrap (by omega)).trans (by omega)
  have vbN : vb.toNat = dex.toNat + 176 := (u64_add_toNat_noWrap (by omega)).trans (by omega)
  let sW1 := sF.writeU64 cap (s.readU64 cap - amount)
  let sW2 := sW1.writeU64 tc (s.readU64 tc - amount)
  let sW3 := sW2.writeU64 vb (s.readU64 vb - amount)
  have dj (a b : Ptr) (h : a.toNat + 8 ≤ b.toNat ∨ b.toNat + 8 ≤ a.toNat) : spansDisjoint a 8 b 8 := by
    unfold spansDisjoint
    omega
  have rdF (p : Ptr) (lo : STACK_MEM_HI.toNat ≤ p.toNat) (hi : p.toNat + 8 ≤ 2 ^ 64) :
      sF.readU64 p = s.readU64 p :=
    op7_readU64_of_eqHi hF lo hi
  have tcEq : sW1.readU64 tc = s.readU64 tc :=
    (readU64_writeU64_disjoint_span sF cap tc _ (by omega) (by omega) (dj cap tc (by omega))).trans
      (rdF tc (by omega) (by omega))
  have vbEq : sW2.readU64 vb = s.readU64 vb :=
    (readU64_writeU64_disjoint_span sW1 tc vb _ (by omega) (by omega) (dj tc vb (by omega))).trans
      ((readU64_writeU64_disjoint_span sF cap vb _ (by omega) (by omega) (dj cap vb (by omega))).trans
        (rdF vb (by omega) (by omega)))
  have hSubTC : Dex.sub_totalCapital (AccountView.dataPtr dex) amount Err.arithmeticOverflow sW1 =
      .ok (s.readU64 tc - amount) sW2 := by
    have eq : sW1.readU64 (AccountView.dataPtr dex + Dex.totalCapitalOff) = s.readU64 tc := tcEq
    have step := fwd_subU64AtErr (AccountView.dataPtr dex) Dex.totalCapitalOff amount Err.arithmeticOverflow sW1
      (Nat.le_trans hTotCapGe (Nat.le_of_eq (congrArg UInt64.toNat eq.symm))) (by omega : tc.toNat + 8 ≤ 2 ^ 64)
    rw [eq] at step
    exact step.run
  have hSubVB : Dex.sub_vaultBalance (AccountView.dataPtr dex) amount Err.arithmeticOverflow sW2 =
      .ok (s.readU64 vb - amount) sW3 := by
    have eq : sW2.readU64 (AccountView.dataPtr dex + Dex.vaultBalanceOff) = s.readU64 vb := vbEq
    have step := fwd_subU64AtErr (AccountView.dataPtr dex) Dex.vaultBalanceOff amount Err.arithmeticOverflow sW2
      (Nat.le_trans hVaultBalGe (Nat.le_of_eq (congrArg UInt64.toNat eq.symm))) (by omega : vb.toNat + 8 ≤ 2 ^ 64)
    rw [eq] at step
    exact step.run
  have capW : sW3.readU64 cap = s.readU64 cap - amount :=
    (readU64_writeU64_disjoint_span sW2 vb cap _ (by omega) (by omega) (dj vb cap (by omega))).trans
      ((readU64_writeU64_disjoint_span sW1 tc cap _ (by omega) (by omega) (dj tc cap (by omega))).trans
        (SvmState.readU64_writeU64_same ..))
  have tcW : sW3.readU64 tc = s.readU64 tc - amount :=
    (readU64_writeU64_disjoint_span sW2 vb tc _ (by omega) (by omega) (dj vb tc (by omega))).trans
      (SvmState.readU64_writeU64_same ..)
  have hW3Out (x : Ptr) (hx : STACK_MEM_HI.toNat ≤ x.toNat) (h1 : ¬ inSpan cap 8 x) (h2 : ¬ inSpan tc 8 x)
      (h3 : ¬ inSpan vb 8 x) : sW3.mem x = s.mem x := by
    rw [mem_writeU64_outside_span _ _ _ _ (by omega) h3, mem_writeU64_outside_span _ _ _ _ (by omega) h2,
      mem_writeU64_outside_span _ _ _ _ (by omega) h1]
    exact hF x hx
  have away (x : Ptr) (hx : STACK_MEM_HI.toNat ≤ x.toNat) (hp : x.toNat < pfl.toNat + 176 ∨ pfl.toNat + 184 ≤ x.toNat)
      (hd : x.toNat < dex.toNat + 176 ∨ dex.toNat + 192 ≤ x.toNat) : s.mem x = sW3.mem x := by
    refine (hW3Out x hx ?_ ?_ ?_).symm
    all_goals
      unfold inSpan
      omega
  -- Step C: the signed SPL transfer reads only bytes that Step B did not write.
  have unch (a : AccountView) (n p m : UInt64) (lo : STACK_MEM_HI.toNat ≤ a.toNat)
      (hD : spansDisjoint dex (88 + DexOff.size) a n) (hP : spansDisjoint pfl (88 + PflOff.size) a n)
      (sub : a.toNat ≤ p.toNat ∧ p.toNat + m.toNat ≤ a.toNat + n.toNat) : AccMemUnchanged s sW3 p m := by
    unfold spansDisjoint at hD hP
    exact fun x ⟨_, _⟩ => away x (by omega) (by omega) (by omega)
  have hdr (a : AccountView) (n : UInt64) (lo : STACK_MEM_HI.toNat ≤ a.toNat) (hi : a.toNat + 88 < 2 ^ 64)
      (hD : spansDisjoint dex (88 + DexOff.size) a n) (hP : spansDisjoint pfl (88 + PflOff.size) a n)
      (big : 88 ≤ n.toNat) : CpiBufAuto.HdrEq s sW3 a :=
    CpiBufAuto.HdrEq.of_unchanged ⟨lo, by omega⟩ (unch a n a 88 lo hD hP ⟨Nat.le_refl _, by omega⟩)
  have hV := hdr vaultPda _ hVaultHi (by omega) hDisjDV hDisjPV (by omega)
  have hT := hdr destTok _ hDestHi (by omega) hDisjDD hDisjPD (by omega)
  have hM := hdr mint _ hMintHi (by omega) hDisjDM hDisjPM (by omega)
  have hK := hdr tokProg _ hTokHi hTokNW hDisjDT hDisjPT (by omega)
  have vV : SpanValid (AccountView.dataPtr vaultPda) 165 := ⟨by omega, by omega⟩
  have vT : SpanValid (AccountView.dataPtr destTok) 165 := ⟨by omega, by omega⟩
  have vM : SpanValid (AccountView.dataPtr mint) 82 := ⟨by omega, by omega⟩
  have uV := unch vaultPda _ (AccountView.dataPtr vaultPda) 165 hVaultHi hDisjDV hDisjPV ⟨by omega, by omega⟩
  have uT := unch destTok _ (AccountView.dataPtr destTok) 165 hDestHi hDisjDD hDisjPD ⟨by omega, by omega⟩
  have uM := unch mint _ (AccountView.dataPtr mint) 82 hMintHi hDisjDM hDisjPM ⟨by omega, by omega⟩
  have kD := keyPtr_toNat_of_lt (a := dex) (by omega)
  have c32 : (32 : UInt64).toNat = 32 := rfl
  have dexKey : accKey sW3 dex = accKey s dex :=
    (readPubkey_eq_of_memEqRange (by omega) fun x ⟨_, _⟩ => away x (by omega) (by omega) (by omega)).symm
  have pk0 {a : AccountView} {n : UInt64} (u : AccMemUnchanged s sW3 (AccountView.dataPtr a) n)
      (v : SpanValid (AccountView.dataPtr a) n) (fit : (0 : UInt64).toNat + 32 ≤ n.toNat) :
      readPubkey sW3 (AccountView.dataPtr a) = readPubkey s (AccountView.dataPtr a) := by
    simpa only [u64_add_0] using (u.readPubkey v (off := 0) fit).symm
  have balV : splBalance sW3 vaultPda = splBalance s vaultPda := (uV.readU64 vV (off := 64) (by decide)).symm
  have balT : splBalance sW3 destTok = splBalance s destTok := (uT.readU64 vT (off := 64) (by decide)).symm
  have cid : sW3.callerProgramId = s.callerProgramId := hFCid.trans hClkCid
  obtain ⟨sCpi, hCpiRun, hCpiVBal, hCpiDBal, hCpiFrame⟩ :=
    tokenTransferCheckedSigned_succeeds_agave (tokProg := tokProg) (vaultPda := vaultPda) (mint := mint)
      (destTok := destTok) (dex := dex) (amount := amount) (dec := s.mem (AccountView.dataPtr dex + DexOff.decimals))
      (bump := s.mem (AccountView.dataPtr dex + DexOff.vaultBump)) (tagU32 := TAG_DEX_VAULT) (s := sW3)
      (hFCpi.trans (hClkCpi.trans hCpi)) hFSpLo (Nat.le_trans hFSpHi (by omega))
      ((congrArg (· ≤ MAX_TX_DATA_ALLOC) (hFAl.trans hClkAl)).mpr hTxAlloc) ((congrArg List.length cid).trans hCallerL)
      hDexHi (by omega) hTokHi hTokNW hVaultHi hVaultNW hMintHi hMintNW hDestHi hDestNW
      (fun h => hVaultWr (hV.isWritable.symm.trans h)) (fun h => hDestWr (hT.isWritable.symm.trans h))
      (hK.key.trans hTokId) (hV.owner.trans hVaultOwn) (hM.owner.trans hMintOwn) (hT.owner.trans hDestOwn)
      (hV.dataLen.trans hVaultSz) (hM.dataLen.trans hMintSz) (hT.dataLen.trans hDestSz)
      ((uM.readU8 vM (off := 45) (by decide)).symm.trans hMintInit)
      ((uM.readU8 vM (off := 44) (by decide)).symm.trans hMintDec)
      ((uV.readU8 vV (off := 108) (by decide)).symm.trans hVaultSt)
      ((uT.readU8 vT (off := 108) (by decide)).symm.trans hDestSt)
      ((pk0 uV vV (by decide)).trans (hVaultMint.trans hM.key.symm))
      ((pk0 uT vT (by decide)).trans (hDestMint.trans hM.key.symm))
      ((uV.readU32 vV (off := 109) (by decide)).symm.trans hVaultNN)
      ((uT.readU32 vT (off := 109) (by decide)).symm.trans hDestNN)
      ((uV.readPubkey vV (off := 32) (by decide)).symm.trans (hVaultAuth.trans hV.key.symm))
      (fun h => hDestNeV (hT.key.symm.trans (h.symm.trans hV.key)))
      (fun h => hMintNeD (hM.key.symm.trans (h.trans hT.key))) hDisjVD
      (Nat.le_trans hSplBal (Nat.le_of_eq (congrArg UInt64.toNat balV.symm)))
      (Nat.lt_of_le_of_lt (Nat.le_of_eq (congrArg (fun v => v.toNat + amount.toNat) balT)) hSplNoOv)
      (by simpa only [dexKey, hV.key, cid] using hPda) (by simpa only [hV.key] using hPdaOffCurve)
  -- Post-state readbacks: the transfer writes only the two SPL balance words.
  have c64 : (64 : UInt64).toNat = 64 := rfl
  have v64 : (AccountView.dataPtr vaultPda + 64).toNat = vaultPda.toNat + 152 :=
    (u64_add_toNat_noWrap (by omega)).trans (by omega)
  have d64 : (AccountView.dataPtr destTok + 64).toNat = destTok.toNat + 152 :=
    (u64_add_toNat_noWrap (by omega)).trans (by omega)
  have cpiRd (a : AccountView) (n : UInt64) (p : Ptr) (lo : STACK_MEM_HI.toNat ≤ a.toNat)
      (hV : spansDisjoint a n vaultPda (88 + 165)) (hD : spansDisjoint a n destTok (88 + 165))
      (sub : a.toNat ≤ p.toNat ∧ p.toNat + 8 ≤ a.toNat + n.toNat) (hi : p.toNat + 8 ≤ 2 ^ 64) :
      sCpi.readU64 p = sW3.readU64 p := by
    unfold spansDisjoint at hV hD
    refine readU64_eq_of_memEqRange hi fun x ⟨_, _⟩ => hCpiFrame x (by omega) ?_ ?_
    all_goals
      unfold inSpan
      omega
  refine ⟨sCpi, ?_, (cpiRd pfl _ cap hPflHi hDisjPV hDisjPD ⟨by omega, by omega⟩ (by omega)).trans capW,
    (cpiRd dex _ tc hDexHi hDisjDV hDisjDD ⟨by omega, by omega⟩ (by omega)).trans tcW,
    (cpiRd dex _ vb hDexHi hDisjDV hDisjDD ⟨by omega, by omega⟩ (by omega)).trans
      (SvmState.readU64_writeU64_same ..),
    hCpiVBal.trans (congrArg (· - amount) balV), hCpiDBal.trans (congrArg (· + amount) balT),
    fun x hx hnp hnt hnv hnvb hndb => (hCpiFrame x hx hnvb hndb).trans (hW3Out x hx hnp hnt hnv)⟩
  -- The compiled handler, step by step.
  unfold Core.VaultOps.handleWithdrawCollateral
  refine bind_step hParse (op7_req (by simp [hIxLen]) ?_)
  refine bind_step ((requireSigner_ok_iff ..).mpr ⟨hOwnerSig, rfl⟩) ?_
  refine bind_step ((requireWritable_ok_iff ..).mpr ⟨hDexWr, rfl⟩) ?_
  refine bind_step ((requireWritable_ok_iff ..).mpr ⟨hPflWr, rfl⟩) ?_
  refine bind_step (op7_checkOwnedMagic hDexOwn hDexLen (by simpa [DexOff.magic, u64_add_0] using hDexMagic)) ?_
  refine bind_step (op7_checkOwnedMagic hPflOwn hPflLen (by simpa [PflOff.magic, u64_add_0] using hPflMagic)) ?_
  refine bind_step ((requireKeyEq_ok_iff ..).mpr ⟨hPflDex, rfl⟩) ?_
  refine bind_step ((requireKeyEq_ok_iff ..).mpr ⟨hPflOwner, rfl⟩) ?_
  refine bind_step (op7_checkDexVault hTokND hMintND hVaultND hTokId hDexMint hDexVault) ?_
  refine bind_step ((requireKeyNe_ok_iff ..).mpr ⟨hDestNeV, rfl⟩) (op7_ld64 ?_)
  rw [hAmtLoad]
  refine op7_req (by simpa using hAmtPos) (bind_step hClkOk ?_)
  refine bind_step ((stackAlloc_ok_iff 40 fc sClk { sClk with stackSp := fc }).mpr ⟨rfl, rfl⟩) ?_
  refine op7_st64 (op7_st64 (op7_st64 (op7_st64 (op7_st64 (bind_step hFreshOk (op7_ld64 ?_))))))
  have rdP (off : UInt64) (fit : off.toNat + 8 ≤ 976) :
      sF.readU64 (AccountView.dataPtr pfl + off) = s.readU64 (AccountView.dataPtr pfl + off) := by
    have := u64_add_toNat_noWrap (a := AccountView.dataPtr pfl) (b := off) (by omega)
    exact rdF _ (by omega) (by omega)
  have remN : (s.readU64 cap - amount).toNat = (s.readU64 cap).toNat - amount.toNat := u64_sub_toNat_noWrap hCapGe
  have totN := Nat.lt_of_le_of_lt (Nat.le_of_eq (congrArg (· + _) remN)) hNoOvTot
  rw [rdP PortfolioHeader.capitalOff (by decide)]
  refine bind_step ((checkedSub64_ok_iff ..).mpr ⟨hCapGe, rfl, remN, rfl⟩) ?_
  unfold PortfolioHeader.get_totalLockedMm
  refine op7_ld64 ?_
  rw [rdP PortfolioHeader.totalLockedMmOff (by decide)]
  refine bind_step ((checkedAdd64_ok_iff ..).mpr ⟨totN, rfl, u64_add_toNat_noWrap totN, rfl⟩) ?_
  unfold PortfolioHeader.get_totalIm
  refine op7_ld64 ?_
  rw [rdP PortfolioHeader.totalImOff (by decide)]
  refine op7_req (decide_eq_true (UInt64.le_iff_toNat_le.mpr (Nat.le_trans hImOk
    (Nat.le_of_eq ((u64_add_toNat_noWrap totN).trans (congrArg (· + _) remN)).symm)))) ?_
  unfold PortfolioHeader.set_capital
  refine op7_st64 ?_
  refine bind_step hSubTC (bind_step hSubVB ?_)
  unfold Dex.get_decimals Dex.get_vaultBump
  have dexByte (off : UInt64) (fit : off.toNat < 8) :
      sW3.mem (AccountView.dataPtr dex + off) = s.mem (AccountView.dataPtr dex + off) := by
    have := u64_add_toNat_noWrap (a := AccountView.dataPtr dex) (b := off) (by omega)
    exact (away _ (by omega) (by omega) (by omega)).symm
  refine op7_ld8 ?_
  rw [show sW3.readU8 (AccountView.dataPtr dex + Dex.decimalsOff) = s.mem (AccountView.dataPtr dex + DexOff.decimals)
      from dexByte DexOff.decimals (by decide)]
  refine op7_ld8 ?_
  rw [show sW3.readU8 (AccountView.dataPtr dex + Dex.vaultBumpOff) = s.mem (AccountView.dataPtr dex + DexOff.vaultBump)
      from dexByte DexOff.vaultBump (by decide)]
  exact hCpiRun

private theorem cmaf_zero (a b c d e : UInt64) (s : SvmState) :
    Core.Kernels.computeMarginWithAdlFloor 0 a b c d e s = .ok 0 s := by
  unfold Core.Kernels.computeMarginWithAdlFloor
  simp only [beq_self_eq_true, ↓reduceIte]
  rfl

theorem findMktInTrailLoop_first (mkt lpKey : UInt64) (s : SvmState)
    (hND : s.mem mkt = ABI.nonDupMarker)
    (hKey : readPubkey s (AccountView.keyPtr mkt) = readPubkey s lpKey) :
    Core.Kernels.findMktInTrailLoop mkt lpKey 1 s = .ok mkt s := by
  have hND' : s.readU8 mkt = ABI.nonDupMarker := hND
  rw [Core.Kernels.findMktInTrailLoop]
  svm_fwd

/-- The Op 7 freshness loop over a portfolio whose only open leg (slot `i0`) passes every check against its
market (the single trailing account `mkt`): the loop is a read-only walk. -/
private theorem freshLoop_open {p ctx progId mkt slot i0 : UInt64} {s : SvmState} {key : Pubkey} {L : Leg}
    {M : Market}
    (flat : ∀ j : UInt64, j.toNat < 8 → j ≠ i0 → (Leg.read s (Core.Kernels.legPtrAt p j)).active = 0 ∨
      (Leg.read s (Core.Kernels.legPtrAt p j)).side = SIDE_FLAT)
    (hL : Leg.read s (Core.Kernels.legPtrAt p i0) = L) (hM : Market.read s (AccountView.dataPtr mkt) = M)
    (c0 : s.readU64 (ctx + Core.Kernels.FreshCtx.progIdOff) = progId)
    (c16 : s.readU64 (ctx + Core.Kernels.FreshCtx.nArrOff) = 0)
    (c24 : s.readU64 (ctx + Core.Kernels.FreshCtx.trailStartOff) = mkt)
    (c32 : s.readU64 (ctx + Core.Kernels.FreshCtx.trailCntOff) = 1) (ctxNe : ctx ≠ 0) (mktNe : mkt ≠ 0)
    (hND : s.mem mkt = ABI.nonDupMarker) (hKey : readPubkey s (AccountView.keyPtr mkt) = key)
    (hOwn : accOwner s mkt = readPubkey s progId) (hLen : s.readU64 (mkt + ABI.accDataLenOffset) = Market.size)
    (hMagic : M.magic = MAGIC_MARKET)
    (openLeg : L.active ≠ 0 ∧ L.side ≠ SIDE_FLAT ∧ L.market = key ∧ L.lastRefreshSlot = slot ∧
      L.bankruptMark = 0 ∧ L.cachedMm.toNat ≤ L.lockedMm.toNat ∧ L.cachedMm = M.minMm ∧
      L.cachedIm = M.minMm ∧ L.entryK = (if L.side = SIDE_LONG then M.kLong else M.kShort) ∧
      (M.lastOracleSlot ≠ slot ∨ L.postOracle = 1) ∧ 0 < L.rawBasis.toNat ∧
      (if L.side = SIDE_LONG then M.oiLong else M.oiShort) = 0) (idx : UInt64) :
    Core.Kernels.checkAllLegsFreshLoop p ctx slot idx true s = .ok () s := by
  obtain ⟨act, side, hmk, fresh, hbk, lk, hcm, hci, hk, horac, hr, hoi⟩ := openLeg
  have hreq (v : UInt64) (hv : v = M.minMm) :
      (v == if (decide (L.rawBasis > 0) && decide ((0 : UInt64) < M.minMm)) = true then M.minMm else 0) = true := by
    have hr' : decide (L.rawBasis > 0) = true := decide_eq_true (UInt64.lt_iff_toNat_lt.mpr hr)
    by_cases hm0 : (0 : UInt64) < M.minMm
    · simp [hv, hr', hm0]
    · have hz : M.minMm = 0 := UInt64.toNat_inj.mp (Nat.eq_zero_of_not_pos fun h => hm0 (UInt64.lt_iff_toNat_lt.mpr h))
      simp [hv, hz]
  have market : Core.Kernels.verifyLegFreshAgainstMkt p (Core.Kernels.legPtrAt p i0) mkt progId slot true s =
      .ok () s := by
    unfold Core.Kernels.verifyLegFreshAgainstMkt AccountView.dataLen
    refine bind_step ((requireKeyEq_ok_iff ..).mpr ⟨hOwn, rfl⟩) ?_
    refine bind_step ((rawLoadU64_ok_iff ..).mpr ⟨rfl, rfl⟩) (bind_step (guard (beq_iff_eq.mpr hLen)) ?_)
    refine bind_step ((Market.get_magic_ok_iff ..).mpr ⟨congrArg Market.magic hM.symm, rfl⟩) ?_
    refine bind_step (guard (beq_iff_eq.mpr hMagic)) ?_
    refine bind_step ((Leg.get_side_ok_iff ..).mpr ⟨congrArg Leg.side hL.symm, rfl⟩) ?_
    refine bind_step (load_sideSel s _ L.side Market.kLongOff Market.kShortOff M.kLong M.kShort
      (hM ▸ rfl) (hM ▸ rfl)) ?_
    refine bind_step ((Leg.get_entryK_ok_iff ..).mpr ⟨congrArg Leg.entryK hL.symm, rfl⟩) ?_
    refine bind_step ((Leg.get_bankruptMark_ok_iff ..).mpr ⟨congrArg Leg.bankruptMark hL.symm, rfl⟩) ?_
    rw [ite_eq_left (Bool.or_true _)]
    refine bind_step (guard (beq_iff_eq.mpr hbk)) (bind_step (guard (beq_iff_eq.mpr hk)) ?_)
    refine bind_step ((Market.get_lastOracleSlot_ok_iff ..).mpr ⟨congrArg Market.lastOracleSlot hM.symm, rfl⟩) ?_
    refine bind_step ((Leg.get_postOracle_ok_iff ..).mpr ⟨congrArg Leg.postOracle hL.symm, rfl⟩) ?_
    refine bind_step (guard (by rcases horac with h | h <;> simp [h])) ?_
    refine bind_step ((Leg.get_rawBasis_ok_iff ..).mpr ⟨congrArg Leg.rawBasis hL.symm, rfl⟩) ?_
    refine bind_step (load_sideSel s _ L.side Market.oiLongOff Market.oiShortOff M.oiLong M.oiShort
      (hM ▸ rfl) (hM ▸ rfl)) ?_
    refine bind_step (load_sideSel s _ L.side Market.rawBasisLongOff Market.rawBasisShortOff
      M.rawBasisLong M.rawBasisShort (hM ▸ rfl) (hM ▸ rfl)) ?_
    refine bind_step ((Market.get_markPrice_ok_iff ..).mpr ⟨congrArg Market.markPrice hM.symm, rfl⟩) ?_
    refine bind_step ((Market.get_mmBps_ok_iff ..).mpr ⟨congrArg Market.mmBps hM.symm, rfl⟩) ?_
    refine bind_step ((Market.get_minMm_ok_iff ..).mpr ⟨congrArg Market.minMm hM.symm, rfl⟩) ?_
    refine bind_step ((Market.get_imBps_ok_iff ..).mpr ⟨congrArg Market.imBps hM.symm, rfl⟩) ?_
    rw [hoi]
    refine bind_step (effQ_zero_oi _ _ _) (bind_step (cmaf_zero _ _ _ _ _ _) ?_)
    refine bind_step ((Leg.get_cachedMm_ok_iff ..).mpr ⟨congrArg Leg.cachedMm hL.symm, rfl⟩) ?_
    refine bind_step (guard (hreq _ hcm)) ?_
    rw [ite_eq_left rfl]
    refine bind_step (cmaf_zero _ _ _ _ _ _) ?_
    refine bind_step ((Leg.get_cachedIm_ok_iff ..).mpr ⟨congrArg Leg.cachedIm hL.symm, rfl⟩) ?_
    exact guard (hreq _ hci)
  have hv : Core.Kernels.verifyLegMktFresh p (Core.Kernels.legPtrAt p i0) ctx slot true s = .ok () s := by
    have trail : Core.Kernels.findMktInTrailLoop (s.readU64 (ctx + Core.Kernels.FreshCtx.trailStartOff))
        (Core.Kernels.legPtrAt p i0 + Leg.marketOff) (s.readU64 (ctx + Core.Kernels.FreshCtx.trailCntOff)) s =
          .ok mkt s := by
      simpa only [c24, c32] using findMktInTrailLoop_first mkt _ s hND
        (hKey.trans (hmk.symm.trans (congrArg Leg.market hL.symm)))
    have positive : s.readU64 (ctx + Core.Kernels.FreshCtx.trailCntOff) > 0 := c32 ▸ by decide
    have found : (mkt != 0) = true := bne_iff_ne.mpr mktNe
    svm_fwd using [fwd_of_eq trail, fwd_of_eq (c0 ▸ market)]
  subst hL
  have ctxOpen : (ctx != 0) = true := bne_iff_ne.mpr ctxNe
  induction idx using Core.Kernels.checkAllLegsFreshLoop.induct p with
  | case1 idx h =>
    rw [Core.Kernels.checkAllLegsFreshLoop, dite_eq_left h]
    rfl
  | case2 idx h next =>
    have hLt : idx.toNat < 8 := Nat.lt_of_not_le fun e => h (UInt64.le_iff_toNat_le.mpr e)
    rw [Core.Kernels.checkAllLegsFreshLoop, dite_eq_right h]
    by_cases hi : idx = i0
    · subst idx
      have active : (s.readU8 (Core.Kernels.legPtrAt p i0 + Leg.activeOff) != 0) = true := bne_iff_ne.mpr act
      have openSide : (s.readU8 (Core.Kernels.legPtrAt p i0 + Leg.sideOff) != SIDE_FLAT) = true :=
        bne_iff_ne.mpr side
      have stamp : (s.readU64 (Core.Kernels.legPtrAt p i0 + Leg.lastRefreshSlotOff) == slot) = true :=
        beq_iff_eq.mpr fresh
      have safe : (s.readU8 (Core.Kernels.legPtrAt p i0 + Leg.bankruptMarkOff) == 0 &&
          decide (s.readU64 (Core.Kernels.legPtrAt p i0 + Leg.cachedMmOff) ≤
            s.readU64 (Core.Kernels.legPtrAt p i0 + Leg.lockedMmOff))) = true :=
        (Bool.and_eq_true _ _).mpr ⟨beq_iff_eq.mpr hbk, decide_eq_true (UInt64.le_iff_toNat_le.mpr lk)⟩
      svm_fwd using [fwd_of_eq hv, fwd_of_eq next]
    · rcases flat idx hLt hi with inactive | flatSide
      · have stopped : ¬ (s.readU8 (Core.Kernels.legPtrAt p idx + Leg.activeOff) != 0) = true :=
          fun h => (bne_iff_ne.mp h) inactive
        svm_fwd using [fwd_of_eq next]
      · have flat' : ¬ (s.readU8 (Core.Kernels.legPtrAt p idx + Leg.sideOff) != SIDE_FLAT) = true :=
          fun h => (bne_iff_ne.mp h) flatSide
        by_cases active : (s.readU8 (Core.Kernels.legPtrAt p idx + Leg.activeOff) != 0) = true
        all_goals svm_fwd using [fwd_of_eq next]

def withdrawOpenMetas (dexKey pflKey ownerKey destKey mintKey vaultKey tokKey mktKey : Pubkey) :
    List TxAccMeta :=
  withdrawMetas dexKey pflKey ownerKey destKey mintKey vaultKey tokKey ++ [⟨mktKey, false⟩]

theorem op7_withdraw_open_constructive
    (c : Chain) (pid dexKey pflKey ownerKey destKey mintKey vaultKey tokKey mktKey : Pubkey)
    (d f dst mnt vlt m1 : ChainAcct) (ix : ByteArray) (amount : UInt64)
    (bounds : AgaveTxBounds c
      (withdrawOpenMetas dexKey pflKey ownerKey destKey mintKey vaultKey tokKey mktKey) [ownerKey] ix)
    (distinct : [dexKey, pflKey, ownerKey, destKey, mintKey, vaultKey, tokKey, mktKey].Nodup)
    (hd : c.accts dexKey = some d) (hf : c.accts pflKey = some f)
    (hdst : c.accts destKey = some dst) (hmnt : c.accts mintKey = some mnt)
    (hvlt : c.accts vaultKey = some vlt) (hm1 : c.accts mktKey = some m1)
    (ixOp : byteArrayRead ix 0 = IxOp.withdrawCollateral) (ixLen : 9 ≤ ix.size)
    (ixAmt : byteArrayReadU64 ix 1 = amount) (amtPos : 0 < amount.toNat)
    (owner : d.owner = pid ∧ f.owner = pid)
    (m1own : m1.owner = pid) (m1sz : m1.data.size = Market.size.toNat)
    (m1magic : (Market.readBytes m1.data).magic = MAGIC_MARKET)
    (size : d.data.size = Dex.size.toNat ∧ f.data.size = portfolioLayout.totalSize.toNat)
    (magic : (Dex.readBytes d.data).magic = MAGIC_DEX ∧
      (PortfolioHeader.readBytes f.data).magic = MAGIC_PORTFOLIO)
    (linked : (PortfolioHeader.readBytes f.data).dex = dexKey ∧
      (PortfolioHeader.readBytes f.data).owner = ownerKey)
    (tokId : tokKey = splTokenProgId)
    (dexMint : (Dex.readBytes d.data).quoteMint = mintKey)
    (dexVault : (Dex.readBytes d.data).vaultPda = vaultKey)
    (idx : UInt64) (idxLt : idx.toNat < 8)
    (flat8 : ∀ j : UInt64, j.toNat < 8 → j ≠ idx →
      (portfolioLayout.readSlotBytes f.data j.toNat).active = 0 ∨
      (portfolioLayout.readSlotBytes f.data j.toNat).side = SIDE_FLAT)
    (openLeg : let l := portfolioLayout.readSlotBytes f.data idx.toNat
      let M := Market.readBytes m1.data
      l.active ≠ 0 ∧ l.side ≠ SIDE_FLAT ∧ l.market = mktKey ∧ l.lastRefreshSlot = c.slot ∧
        l.bankruptMark = 0 ∧ l.cachedMm.toNat ≤ l.lockedMm.toNat ∧ l.cachedMm = M.minMm ∧
        l.cachedIm = M.minMm ∧ l.entryK = (if l.side = SIDE_LONG then M.kLong else M.kShort) ∧
        (M.lastOracleSlot ≠ c.slot ∨ l.postOracle = 1) ∧ 0 < l.rawBasis.toNat ∧
        (if l.side = SIDE_LONG then M.oiLong else M.oiShort) = 0)
    (capGe : amount.toNat ≤ (PortfolioHeader.readBytes f.data).capital.toNat)
    (noOv : ((PortfolioHeader.readBytes f.data).capital.toNat - amount.toNat) +
      (PortfolioHeader.readBytes f.data).totalLockedMm.toNat < 2 ^ 64)
    (imOk : (PortfolioHeader.readBytes f.data).totalIm.toNat ≤
      ((PortfolioHeader.readBytes f.data).capital.toNat - amount.toNat) +
      (PortfolioHeader.readBytes f.data).totalLockedMm.toNat)
    (totCapGe : amount.toNat ≤ (Dex.readBytes d.data).totalCapital.toNat)
    (vaultBalGe : amount.toNat ≤ (Dex.readBytes d.data).vaultBalance.toNat)
    (splOwn : vlt.owner = splTokenProgId ∧ mnt.owner = splTokenProgId ∧ dst.owner = splTokenProgId)
    (splSz : vlt.data.size = 165 ∧ mnt.data.size = 82 ∧ dst.data.size = 165)
    (mintInit : byteArrayRead mnt.data 45 = 1)
    (mintDec : byteArrayRead mnt.data 44 = (Dex.readBytes d.data).decimals)
    (vaultSt : byteArrayRead vlt.data 108 = 1) (destSt : byteArrayRead dst.data 108 = 1)
    (vaultMint : byteArrayReadPubkey vlt.data 0 = mintKey)
    (destMint : byteArrayReadPubkey dst.data 0 = mintKey)
    (vaultNN : byteArrayReadU32 vlt.data 109 = 0) (destNN : byteArrayReadU32 dst.data 109 = 0)
    (vaultAuth : byteArrayReadPubkey vlt.data 32 = vaultKey)
    (splBal : amount.toNat ≤ vlt.splAmount.toNat)
    (splNoOv : dst.splAmount.toNat + amount.toNat < 2 ^ 64)
    (pda : pdaDerive (pda3SeedsBytes TAG_DEX_VAULT dexKey (Dex.readBytes d.data).vaultBump)
      (pubkeyToBytes pid) = pubkeyToBytes vaultKey)
    (offCurve : ConcreteIsOffCurvePda vaultKey) :
    ∃ t,
      Core.dispatch ACC_MEM_LO (serializeTx c
        (withdrawOpenMetas dexKey pflKey ownerKey destKey mintKey vaultKey tokKey mktKey) [ownerKey] ix pid) =
        .ok () t ∧
      (∀ (isOffCurve : IsOffCurvePda) (isProgPda allowedSigners allowedInboundPdas : Pubkey → Prop)
        (matcherIxGuard : ByteArray → Prop),
        allowedSigners ownerKey ∧ ¬ isOffCurve ownerKey →
        ProgramAgaveStep pid Core.dispatch isOffCurve isProgPda allowedSigners allowedInboundPdas
          matcherIxGuard c
          (commitTx c (withdrawOpenMetas dexKey pflKey ownerKey destKey mintKey vaultKey tokKey mktKey)
            [ownerKey] t) [ownerKey]) ∧
      (∀ key, key ≠ dexKey → key ≠ pflKey → key ≠ destKey → key ≠ vaultKey →
        (commitTx c (withdrawOpenMetas dexKey pflKey ownerKey destKey mintKey vaultKey tokKey mktKey)
          [ownerKey] t).accts key = c.accts key) ∧
      (let post := commitTx c
        (withdrawOpenMetas dexKey pflKey ownerKey destKey mintKey vaultKey tokKey mktKey) [ownerKey] t
      ∃ d' f' vlt' dst', post.accts dexKey = some d' ∧ post.accts pflKey = some f' ∧
        post.accts vaultKey = some vlt' ∧ post.accts destKey = some dst' ∧
        d'.owner = pid ∧ f'.owner = pid ∧ vlt'.owner = vlt.owner ∧ dst'.owner = dst.owner ∧
        d'.data.size = d.data.size ∧ f'.data.size = f.data.size ∧
        vlt'.data.size = vlt.data.size ∧ dst'.data.size = dst.data.size ∧
        (Dex.readBytes d'.data).totalCapital = (Dex.readBytes d.data).totalCapital - amount ∧
        (Dex.readBytes d'.data).vaultBalance = (Dex.readBytes d.data).vaultBalance - amount ∧
        (PortfolioHeader.readBytes f'.data).capital =
          (PortfolioHeader.readBytes f.data).capital - amount ∧
        vlt'.splAmount = vlt.splAmount - amount ∧ dst'.splAmount = dst.splAmount + amount) := by
  let metas := withdrawOpenMetas dexKey pflKey ownerKey destKey mintKey vaultKey tokKey mktKey
  let b : TxSlotBundle c metas [ownerKey] ix pid 8 := AgaveConstructiveStep.ofBounds (progId := pid) bounds distinct
  have nd (i : Fin 8) : b.nonDup i = true := rfl
  let b7 : TxSlotBundle c metas [ownerKey] ix pid 7 :=
    ⟨bounds, Nat.le_succ 7, fun _ => true, fun i _ => b.hNonDup ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ rfl⟩
  obtain ⟨vsz, msz, tsz⟩ := splSz
  have a0 := slot_acct b (i := 0) hd
  have a1 := slot_acct b (i := 1) hf
  have a3 := slot_acct b (i := 3) hdst
  have a4 := slot_acct b (i := 4) hmnt
  have a5 := slot_acct b (i := 5) hvlt
  have a7 := slot_acct b (i := 7) hm1
  have sz0 : (b.acct 0).data.size = 136 := a0 ▸ size.1
  have sz1 : (b.acct 1).data.size = 976 := a1 ▸ size.2
  have sz3 : (b.acct 3).data.size = 165 := a3 ▸ tsz
  have sz4 : (b.acct 4).data.size = 82 := a4 ▸ msz
  have sz5 : (b.acct 5).data.size = 165 := a5 ▸ vsz
  have sz7 : (b.acct 7).data.size = 464 := a7 ▸ m1sz
  have preD := (TxBuilderAuto.readStruct b (nd 0) (svm_codec Dex) (Nat.le_of_eq sz0.symm)).symm
  change Dex.readBytes (b.acct 0).data = Dex.read b.sPre (b.dataPtr 0) at preD
  obtain ⟨preH, preL, _⟩ := portfolioLayout.readBytes_pre b (nd 1) (Nat.le_of_eq sz1.symm)
  have preM := Market.readBytes_eq_read_pre b (nd 7) (Nat.le_of_eq sz7.symm)
  rw [a0] at preD
  rw [a1] at preH preL
  rw [a7] at preM
  change PortfolioHeader.readBytes f.data = PortfolioHeader.read b.sPre (b.dataPtr 1) at preH
  have key (i : Fin 8) : accKey b.sPre (b.slotPtr i.val) = b.key i := (TxBuilderAuto.slotHeader b (nd i)).key
  have own (i : Fin 8) : accOwner b.sPre (b.slotPtr i.val) = (b.acct i).owner :=
    (TxBuilderAuto.slotHeader b (nd i)).owner
  have len (i : Fin 8) {n : Nat} (size : (b.acct i).data.size = n) :
      b.sPre.readU64 (b.slotPtr i.val + ABI.accDataLenOffset) = UInt64.ofNat n :=
    size ▸ (slot_basic b (nd i)).2.2.2.2.2.1
  have wr (i : Fin 8) (h : metaIsWritable metas (b.key i) = true) := (slot_basic b (nd i)).2.2.2.2.2.2.2.mpr h
  have above (i : Fin 8) := (slot_basic b (nd i)).1
  have fits (i : Fin 8) (w : Nat) (hw : w ≤ (b.acct i).data.size) : (b.slotPtr i.val).toNat + 88 + w < 2 ^ 64 := by
    have := (slot_basic b (nd i)).2.1
    omega
  have dis {i j : Fin 8} {w v : UInt64} (h : i ≠ j)
      (hw : w.toNat ≤ (b.acct i).data.size) (hv : v.toNat ≤ (b.acct j).data.size) :=
    slot_disj88 b h (nd i) (nd j) hw hv
  have le {i : Fin 8} {n : Nat} (h : (b.acct i).data.size = n) : n ≤ (b.acct i).data.size := Nat.le_of_eq h.symm
  have ixB := bounds.2.2
  have hIx : (TxBuilderAuto.ixSlice b).len.toNat = ix.size := Nat.mod_eq_of_lt (by omega)
  have sB5 : splBalance b.sPre (b.slotPtr 5) = vlt.splAmount := slot_splAmt b (nd 5) hvlt (by omega)
  have sB3 : splBalance b.sPre (b.slotPtr 3) = dst.splAmount := slot_splAmt b (nd 3) hdst (by omega)
  have k0 : accKey b.sPre (b.slotPtr 0) = dexKey := key 0
  have k3 : accKey b.sPre (b.slotPtr 3) = destKey := key 3
  have k4 : accKey b.sPre (b.slotPtr 4) = mintKey := key 4
  have k5 : accKey b.sPre (b.slotPtr 5) = vaultKey := key 5
  have spN : b.sPre.stackSp.toNat = 12884901888 := rfl
  have hiN : STACK_MEM_HI.toNat = 12884901888 := rfl
  have mDec := mintDec
  rw [preD, dex_decimals_eq] at mDec
  have pdaRun := pda
  rw [preD, dex_bump_eq, ← k0, ← k5] at pdaRun
  have callerLen : b.sPre.callerProgramId.length = 32 := by
    change (pubkeyToBytes pid).length = 32
    simp [pubkeyToBytes, u64ToLeBytes]
  have wrK (k : Pubkey) (hk : k = dexKey ∨ k = pflKey ∨ k = destKey ∨ k = vaultKey) :
      metaIsWritable metas k = true := by
    rcases hk with rfl | rfl | rfl | rfl <;> simp [metaIsWritable, metas, withdrawOpenMetas, withdrawMetas]
  have neDV : accKey b.sPre (b.slotPtr 3) ≠ accKey b.sPre (b.slotPtr 5) := fun e => by
    simp [k3.symm.trans (e.trans k5)] at distinct
  have neMD : accKey b.sPre (b.slotPtr 4) ≠ accKey b.sPre (b.slotPtr 3) := fun e => by
    simp [k4.symm.trans (e.trans k3)] at distinct
  have core :=
    op7_core_withdraw_open (dex := b.slotPtr 0) (pfl := b.slotPtr 1) (owner := b.slotPtr 2)
      (destTok := b.slotPtr 3) (mint := b.slotPtr 4) (vaultPda := b.slotPtr 5) (tokProg := b.slotPtr 6)
      (ix := TxBuilderAuto.ixSlice b) (progId := b.progIdPtr) (amount := amount) (trailStart := b.slotPtr 7)
      (s := b.sPre)
      (parse7_exists b7 (fun _ => rfl)) rfl (by omega) (by omega)
      (show (0 : UInt64) ≤ MAX_TX_DATA_ALLOC by decide) callerLen
      (above 0) (Nat.le_of_lt (fits 0 _ (le sz0))) (above 1) (Nat.le_of_lt (fits 1 _ (le sz1)))
      (above 6) (fits 6 0 (Nat.zero_le _)) (above 5) (fits 5 165 (le sz5)) (above 4) (fits 4 82 (le sz4))
      (above 3) (fits 3 165 (le sz3))
      (dis (i := 0) (j := 1) (by decide) (le sz0) (le sz1)) (dis (i := 0) (j := 5) (by decide) (le sz0) (le sz5))
      (dis (i := 0) (j := 4) (by decide) (le sz0) (le sz4)) (dis (i := 0) (j := 3) (by decide) (le sz0) (le sz3))
      (dis (i := 0) (j := 6) (v := 0) (by decide) (le sz0) (Nat.zero_le _))
      (dis (i := 1) (j := 5) (by decide) (le sz1) (le sz5)) (dis (i := 1) (j := 4) (by decide) (le sz1) (le sz4))
      (dis (i := 1) (j := 3) (by decide) (le sz1) (le sz3))
      (dis (i := 1) (j := 6) (v := 0) (by decide) (le sz1) (Nat.zero_le _))
      (data_field_disj b (i := 5) (j := 3) (by decide) (nd _) (nd _) (by simp [sz5]) (by simp [sz3]))
      (UInt64.le_iff_toNat_le.mpr (hIx ▸ ixLen)) ((TxBuilderAuto.readIxWord b 1 ixLen).trans ixAmt)
      (UInt64.lt_iff_toNat_lt.mpr amtPos) ((slot_basic b (nd 2)).2.2.2.2.2.2.1.mpr (List.mem_singleton_self _))
      (wr 0 (wrK _ (.inl rfl))) (wr 1 (wrK _ (.inr (.inl rfl)))) (wr 5 (wrK _ (.inr (.inr (.inr rfl)))))
      (wr 3 (wrK _ (.inr (.inr (.inl rfl)))))
      ((own 0).trans ((congrArg ChainAcct.owner a0).trans (owner.1.trans b.lift_progId.symm)))
      (len 0 sz0) (by simpa only [preD] using! magic.1)
      ((own 1).trans ((congrArg ChainAcct.owner a1).trans (owner.2.trans b.lift_progId.symm)))
      (len 1 sz1) (by simpa only [preH] using! magic.2) (k0.trans (by simpa only [preH] using! linked.1.symm))
      ((key 2).trans (by simpa only [preH] using! linked.2.symm))
      (slot_basic b (nd 6)).2.2.1 (slot_basic b (nd 4)).2.2.1 (slot_basic b (nd 5)).2.2.1
      ((key 6).trans tokId) (k4.trans (by simpa only [preD] using! dexMint.symm))
      (k5.trans (by simpa only [preD] using! dexVault.symm))
      neDV neMD
      (serializeTx_stack_aligned c metas [ownerKey] ix pid).2 ?hLoop
      (by simpa only [preH] using! capGe) (by simpa only [preH] using! noOv)
      (by simpa only [preH] using! imOk) (by simpa only [preD] using! totCapGe)
      (by simpa only [preD] using! vaultBalGe)
      ((own 5).trans ((congrArg ChainAcct.owner a5).trans splOwn.1))
      ((own 4).trans ((congrArg ChainAcct.owner a4).trans splOwn.2.1))
      ((own 3).trans ((congrArg ChainAcct.owner a3).trans splOwn.2.2)) (len 5 sz5) (len 4 sz4) (len 3 sz3)
      ((slot_rd8 b (nd 4) hmnt 45 (by simp [msz])).trans mintInit)
      ((slot_rd8 b (nd 4) hmnt 44 (by simp [msz])).trans mDec)
      ((slot_rd8 b (nd 5) hvlt 108 (by simp [vsz])).trans vaultSt)
      ((slot_rd8 b (nd 3) hdst 108 (by simp [tsz])).trans destSt)
      (k4 ▸ by simpa only [u64_add_0] using! (slot_rdPk b (nd 5) hvlt 0 (by simp [vsz])).trans vaultMint)
      (k4 ▸ by simpa only [u64_add_0] using! (slot_rdPk b (nd 3) hdst 0 (by simp [tsz])).trans destMint)
      ((slot_rd32 b (nd 5) hvlt 109 (by simp [vsz])).trans vaultNN)
      ((slot_rd32 b (nd 3) hdst 109 (by simp [tsz])).trans destNN)
      ((slot_rdPk b (nd 5) hvlt 32 (by simp [vsz])).trans (vaultAuth.trans k5.symm))
      (sB5 ▸ splBal) (sB3 ▸ splNoOv) pdaRun (k5 ▸ offCurve)
  case hLoop =>
    intro fc sF0 hfc hAg r0 _ r16 r24 r32 hsp _ _ _
    subst hsp
    refine ⟨sF0, ?_, by omega, Nat.le_refl _, fun _ _ => rfl, rfl, rfl, rfl⟩
    have frame : MemStackOr b.sPre sF0 (fun _ => False) := fun x h => hAg x (Nat.le_of_not_gt (h ∘ Or.inl))
    have fspan : SpanValid (b.dataPtr (1 : Fin 8)) portfolioLayout.totalSize := by
      have v := (b.slot_spanValid (nd 1)).1
      rwa [sz1] at v
    have mspan : SpanValid (b.dataPtr (7 : Fin 8)) Market.size := by
      have v := (b.slot_spanValid (nd 7)).1
      rwa [sz7] at v
    have legs (j : UInt64) (hj : j.toNat < 8) : Leg.read sF0 (Core.Kernels.legPtrAt (b.dataPtr (1 : Fin 8)) j) =
        portfolioLayout.readSlotBytes f.data j.toNat :=
      (leg_read_of_frame fspan hj frame).trans (by simpa only [UInt64.ofNat_toNat] using (preL j.toNat hj).symm)
    have hiP : STACK_MEM_HI.toNat ≤ b.progIdPtr.toNat ∧ b.progIdPtr.toNat + 32 ≤ 2 ^ 64 := by
      have := b.disj_progId (nd 7)
      have := above 7
      omega
    have span : SpanValid (b.slotPtr 7) 88 := SpanValid.mono (by simp [sz7]) (b.slot_spanValid (nd 7)).2
    have hdr := CpiBufAuto.HdrEq.of_unchanged span (fun x hx => (hAg x (Nat.le_trans span.1 hx.1)).symm)
    refine freshLoop_open (fun j hj hne => (legs j hj).symm ▸ flat8 j hj hne) (legs idx idxLt)
      ((Market.read_eq_of_memStackOr mspan frame (by simp)).trans preM.symm) r0 r16 r24 r32 ?_
      (fun h => absurd (h ▸ above 7) (by decide)) ((hAg _ (above 7)).trans (slot_basic b (nd 7)).2.2.1)
      (hdr.key.trans ((key 7).trans rfl)) (hdr.owner.trans (((own 7).trans ((congrArg ChainAcct.owner
        a7).trans (m1own.trans b.lift_progId.symm))).trans (op7_readPubkey_of_eqHi hAg hiP.1
        hiP.2).symm)) (hdr.dataLen.trans ((len 7 sz7).trans rfl)) m1magic openLeg 0
    intro h
    rw [h, UInt64.toNat_zero] at hfc
    omega
  obtain ⟨t, run, capOut, totalOut, vaultOut, srcOut, dstOut, frame⟩ := core
  have disp : Core.dispatch ACC_MEM_LO b.sPre = .ok () t := by
    refine (route_serialized bounds (by omega)).trans ?_
    rw [ixOp]
    exact run
  have writes : MemStackOr b.sPre t (b.inDirtyDataSlots [0, 1, 3, 5]) := by
    intro x hx
    have ⟨hs, hd⟩ := not_or.mp hx
    apply frame x (Nat.le_of_not_gt hs)
    · exact fun h => hd (span_dirty b (i := 1) (by decide) (nd _) (Nat.le_trans (by decide) (le sz1)) h)
    · exact fun h => hd (span_dirty b (i := 0) (by decide) (nd _) (Nat.le_trans (by decide) (le sz0)) h)
    · exact fun h => hd (span_dirty b (i := 0) (by decide) (nd _) (Nat.le_trans (by decide) (le sz0)) h)
    · exact fun h => hd (span_dirty b (i := 5) (by decide) (nd _) (Nat.le_trans (by decide) (le sz5)) h)
    · exact fun h => hd (span_dirty b (i := 3) (by decide) (nd _) (Nat.le_trans (by decide) (le sz3)) h)
  obtain ⟨d', hd', dOwn, dSz, -, dRead⟩ :=
    Dex.readBytes_commitTx b rfl writes (nd 0) hd (Nat.le_of_eq size.1.symm) (wrK _ (.inl rfl))
  obtain ⟨f', hf', fOwn, fSz, -, fRead⟩ := PortfolioHeader.readBytes_commitTx b rfl writes (nd 1) hf
    (Nat.le_trans (by decide) (Nat.le_of_eq size.2.symm)) (wrK _ (.inr (.inl rfl)))
  obtain ⟨v', hv', vOwn, vSz, -, -, -, -, vRd, -⟩ :=
    b.commitTx_dirty_readback_of_dataWrites rfl writes (nd 5) hvlt (wrK _ (.inr (.inr (.inr rfl))))
  obtain ⟨t', ht', tOwn, tSz, -, -, -, -, tRd, -⟩ :=
    b.commitTx_dirty_readback_of_dataWrites rfl writes (nd 3) hdst (wrK _ (.inr (.inr (.inl rfl))))
  refine ⟨t, disp, fun _ _ _ _ _ h => agaveStep_of_dispatch_ok bounds disp (by simpa using h), ?_,
    d', f', v', t', hd', hf', hv', ht', dOwn.trans owner.1, fOwn.trans owner.2, vOwn, tOwn, dSz, fSz, vSz, tSz,
    (congrArg Dex.totalCapital dRead).trans (by simpa only [preD] using! totalOut),
    (congrArg Dex.vaultBalance dRead).trans (by simpa only [preD] using! vaultOut),
    (congrArg PortfolioHeader.capital fRead).trans (by simpa only [preH] using! capOut),
    (vRd 64 (by omega)).trans (srcOut.trans (congrArg (· - amount) sB5)),
    (tRd 64 (by omega)).trans (dstOut.trans (congrArg (· + amount) sB3))⟩
  intro key h1 h2 h3 h4
  apply commitTx_not_writable_eq
  simp [withdrawOpenMetas, withdrawMetas, metaIsWritable, beq_false_of_ne (Ne.symm h1),
    beq_false_of_ne (Ne.symm h2), beq_false_of_ne (Ne.symm h3), beq_false_of_ne (Ne.symm h4)]

/-- The refreshed sibling leg satisfies every Op 7 open-leg freshness precondition. -/
private theorem refreshedL_open (L : Leg) (M : Market) (H : PortfolioHeader) (slot slot4 : UInt64)
    (sibKey : Pubkey) (h4 : slot = slot4)
    (hact : L.active ≠ 0) (hside : L.side ≠ SIDE_FLAT) (hmk : L.market = sibKey)
    (hk : L.entryK = (if L.side = SIDE_LONG then M.kLong else M.kShort))
    (hr : 0 < L.rawBasis.toNat)
    (hoi : (if L.side = SIDE_LONG then M.oiLong else M.oiShort) = 0)
    (hlk : M.minMm.toNat ≤ (lockRebal L.lockedMm M.minMm H.capital H.totalLockedMm).1.toNat) :
    let l := refreshedL L M H slot
    l.active ≠ 0 ∧ l.side ≠ SIDE_FLAT ∧ l.market = sibKey ∧ l.lastRefreshSlot = slot4 ∧
      l.bankruptMark = 0 ∧ l.cachedMm.toNat ≤ l.lockedMm.toNat ∧ l.cachedMm = M.minMm ∧
      l.cachedIm = M.minMm ∧ l.entryK = (if l.side = SIDE_LONG then M.kLong else M.kShort) ∧
      (M.lastOracleSlot ≠ slot4 ∨ l.postOracle = 1) ∧ 0 < l.rawBasis.toNat ∧
      (if l.side = SIDE_LONG then M.oiLong else M.oiShort) = 0 := by
  refine ⟨hact, hside, hmk, h4, rfl, hlk, rfl, rfl, hk, ?_, hr, hoi⟩
  by_cases h : (M.lastOracleSlot == slot) = true
  · right
    show (if (M.lastOracleSlot == slot) = true then (1 : UInt8) else 0) = 1
    simp [h]
  · left
    rw [← h4]
    exact fun e => h (by simp [e])

section Main
variable {isOffCurve : IsOffCurvePda}
  {isProgPda allowedSigners allowedInboundPdas : Pubkey → Prop} {matcherIxGuard : ByteArray → Prop}

/-- Byte-level hypotheses on the two markets and the user's two-leg portfolio (wound-down market in slot
`idx0`, stale sibling market in slot `idx1`).  Nothing here says the sibling leg is fresh at `slot`. -/
def TwoMktHyps (slot : UInt64) (mktKey sibKey : Pubkey) (mD sD fD : ByteArray)
    (idx0 idx1 : UInt64) (amount : UInt64) : Prop :=
  ((Market.readBytes mD).status = STATUS_ACTIVE) ∧
  ((Market.readBytes mD).lastOracleSlot.toNat +
        (Market.readBytes mD).maxStaleness.toNat < slot.toNat) ∧
  (idx0.toNat < 8) ∧
  (∀ j < idx0.toNat, let l := portfolioLayout.readSlotBytes fD j
                     l.active = 0 ∨ l.marketId ≠ (Market.readBytes mD).marketId) ∧
  (let l := portfolioLayout.readSlotBytes fD idx0.toNat
   l.active ≠ 0 ∧ l.marketId = (Market.readBytes mD).marketId ∧ l.market = mktKey ∧
          l.side ≠ SIDE_FLAT ∧ 0 < l.rawBasis.toNat) ∧
  (let l := portfolioLayout.readSlotBytes fD idx0.toNat
   l.entryK = (if l.side = SIDE_LONG then (Market.readBytes mD).kLong
          else (Market.readBytes mD).kShort) ∧ l.posPnl = 0) ∧
  ((Market.readBytes mD).oiLong = 0) ∧
  ((Market.readBytes mD).oiShort = 0) ∧
  ((portfolioLayout.readSlotBytes fD idx0.toNat).rawBasis =
        (if (portfolioLayout.readSlotBytes fD idx0.toNat).side = SIDE_LONG
          then (Market.readBytes mD).rawBasisLong else (Market.readBytes mD).rawBasisShort)) ∧
  ((if (portfolioLayout.readSlotBytes fD idx0.toNat).side = SIDE_LONG
          then (Market.readBytes mD).rawBasisShort else (Market.readBytes mD).rawBasisLong) = 0) ∧
  ((Market.readBytes mD).activeLegs = 1) ∧
  ((Market.readBytes mD).totalPosPnl ≠ 0) ∧
  (let l := portfolioLayout.readSlotBytes fD idx0.toNat
   let h := PortfolioHeader.readBytes fD
   (if h.totalMm ≥ l.cachedMm then h.totalMm - l.cachedMm else 0).toNat +
          (Market.readBytes mD).minMm.toNat < 2 ^ 64) ∧
  (let l := portfolioLayout.readSlotBytes fD idx0.toNat
   let h := PortfolioHeader.readBytes fD
   (if h.totalIm ≥ l.cachedIm then h.totalIm - l.cachedIm else 0).toNat +
          (Market.readBytes mD).minMm.toNat < 2 ^ 64) ∧
  ((portfolioLayout.readSlotBytes fD idx0.toNat).lockedMm.toNat ≤
        (PortfolioHeader.readBytes fD).totalLockedMm.toNat) ∧
  ((PortfolioHeader.readBytes fD).capital.toNat +
        (PortfolioHeader.readBytes fD).totalLockedMm.toNat < 2 ^ 64) ∧
  ((Market.readBytes sD).status = STATUS_ACTIVE ∨
        (Market.readBytes sD).status = STATUS_WINDDOWN) ∧
  (idx1.toNat < 8) ∧
  (idx1 ≠ idx0) ∧
  (∀ j < idx1.toNat, j ≠ idx0.toNat → let l := portfolioLayout.readSlotBytes fD j
                                      l.active = 0 ∨ l.marketId ≠ (Market.readBytes sD).marketId) ∧
  (let l := portfolioLayout.readSlotBytes fD idx1.toNat
   l.active ≠ 0 ∧ l.marketId = (Market.readBytes sD).marketId ∧ l.market = sibKey ∧
          l.side ≠ SIDE_FLAT ∧ 0 < l.rawBasis.toNat) ∧
  (let l := portfolioLayout.readSlotBytes fD idx1.toNat
   l.entryK = (if l.side = SIDE_LONG then (Market.readBytes sD).kLong
          else (Market.readBytes sD).kShort) ∧ l.posPnl = 0) ∧
  (let l := portfolioLayout.readSlotBytes fD idx1.toNat
   (if l.side = SIDE_LONG then (Market.readBytes sD).oiLong
          else (Market.readBytes sD).oiShort) = 0) ∧
  (let l := portfolioLayout.readSlotBytes fD idx1.toNat
   let h := clearedH (PortfolioHeader.readBytes fD) (portfolioLayout.readSlotBytes fD idx0.toNat)
   (if h.totalMm ≥ l.cachedMm then h.totalMm - l.cachedMm else 0).toNat +
          (Market.readBytes sD).minMm.toNat < 2 ^ 64) ∧
  (let l := portfolioLayout.readSlotBytes fD idx1.toNat
   let h := clearedH (PortfolioHeader.readBytes fD) (portfolioLayout.readSlotBytes fD idx0.toNat)
   (if h.totalIm ≥ l.cachedIm then h.totalIm - l.cachedIm else 0).toNat +
          (Market.readBytes sD).minMm.toNat < 2 ^ 64) ∧
  ((portfolioLayout.readSlotBytes fD idx1.toNat).lockedMm.toNat ≤
        (clearedH (PortfolioHeader.readBytes fD)
          (portfolioLayout.readSlotBytes fD idx0.toNat)).totalLockedMm.toNat) ∧
  ((clearedH (PortfolioHeader.readBytes fD)
          (portfolioLayout.readSlotBytes fD idx0.toNat)).capital.toNat +
        (clearedH (PortfolioHeader.readBytes fD)
          (portfolioLayout.readSlotBytes fD idx0.toNat)).totalLockedMm.toNat < 2 ^ 64) ∧
  ((Market.readBytes sD).minMm.toNat ≤
        (lockRebal (portfolioLayout.readSlotBytes fD idx1.toNat).lockedMm
          (Market.readBytes sD).minMm
          (clearedH (PortfolioHeader.readBytes fD)
            (portfolioLayout.readSlotBytes fD idx0.toNat)).capital
          (clearedH (PortfolioHeader.readBytes fD)
            (portfolioLayout.readSlotBytes fD idx0.toNat)).totalLockedMm).1.toNat) ∧
  (∀ j < 8, j ≠ idx0.toNat → j ≠ idx1.toNat →
        (portfolioLayout.readSlotBytes fD j).active = 0 ∨
        (portfolioLayout.readSlotBytes fD j).side = SIDE_FLAT) ∧
  (amount.toNat ≤ (refreshedH (clearedH (PortfolioHeader.readBytes fD)
        (portfolioLayout.readSlotBytes fD idx0.toNat)) (portfolioLayout.readSlotBytes fD idx1.toNat)
        (Market.readBytes sD).minMm).capital.toNat) ∧
  (((refreshedH (clearedH (PortfolioHeader.readBytes fD)
          (portfolioLayout.readSlotBytes fD idx0.toNat)) (portfolioLayout.readSlotBytes fD idx1.toNat)
          (Market.readBytes sD).minMm).capital.toNat - amount.toNat) +
        (refreshedH (clearedH (PortfolioHeader.readBytes fD)
          (portfolioLayout.readSlotBytes fD idx0.toNat)) (portfolioLayout.readSlotBytes fD idx1.toNat)
          (Market.readBytes sD).minMm).totalLockedMm.toNat < 2 ^ 64) ∧
  ((refreshedH (clearedH (PortfolioHeader.readBytes fD)
          (portfolioLayout.readSlotBytes fD idx0.toNat)) (portfolioLayout.readSlotBytes fD idx1.toNat)
          (Market.readBytes sD).minMm).totalIm.toNat ≤
        ((refreshedH (clearedH (PortfolioHeader.readBytes fD)
          (portfolioLayout.readSlotBytes fD idx0.toNat)) (portfolioLayout.readSlotBytes fD idx1.toNat)
          (Market.readBytes sD).minMm).capital.toNat - amount.toNat) +
        (refreshedH (clearedH (PortfolioHeader.readBytes fD)
          (portfolioLayout.readSlotBytes fD idx0.toNat)) (portfolioLayout.readSlotBytes fD idx1.toNat)
          (Market.readBytes sD).minMm).totalLockedMm.toNat)

/-- **Issue #44 Finding 1.**  The exiting user's own portfolio `f` holds an open leg in the wound-down market
`mktKey` (slot `idx0`) AND an open leg in a *different, possibly stale* sibling market `sibKey` (slot
`idx1`), violating `SingleMktPflInv`.  Nothing assumes the sibling leg is already refreshed at the current
slot.  The trace is Op 14 → Op 13 (clears the `mktKey` leg) → Op 16 (resolve `mktKey`), then the
permissionless Op 10 (no signer) refreshes the stale sibling leg, then Op 7 withdraws free capital passing
`sibKey` as the trailing account while the sibling leg is still open.  The sibling leg must be settled
(`entryK = kSide`, `posPnl = 0`) in a market with zero open interest on its side, and the freed lock must
cover `minMm` (`lockOk`); the portfolio has exactly these two open legs. -/
theorem multiMarket_withdraw_stale_sibling_ok
    (c : Chain) (pid dexKey mktKey sibKey pflKey ownerKey destKey mintKey vaultKey tokKey : Pubkey)
    (d m sb f dst mnt vlt : ChainAcct) (ix : ByteArray) (amount : UInt64)
    (hc : ChainDataBounded c)
    (distinct : [dexKey, mktKey, pflKey, ownerKey, destKey, mintKey, vaultKey, tokKey, sibKey].Nodup)
    (hd : c.accts dexKey = some d) (hm : c.accts mktKey = some m) (hsb : c.accts sibKey = some sb)
    (hf : c.accts pflKey = some f)
    (hdst : c.accts destKey = some dst) (hmnt : c.accts mintKey = some mnt)
    (hvlt : c.accts vaultKey = some vlt)
    (owner : d.owner = pid ∧ m.owner = pid ∧ f.owner = pid) (sbown : sb.owner = pid)
    (size : d.data.size = Dex.size.toNat ∧ m.data.size = Market.size.toNat ∧
      f.data.size = portfolioLayout.totalSize.toNat)
    (sbsz : sb.data.size = Market.size.toNat)
    (magic : (Dex.readBytes d.data).magic = MAGIC_DEX ∧
      (Market.readBytes m.data).magic = MAGIC_MARKET ∧
      (PortfolioHeader.readBytes f.data).magic = MAGIC_PORTFOLIO)
    (sbmagic : (Market.readBytes sb.data).magic = MAGIC_MARKET)
    (linked : (Market.readBytes m.data).dex = dexKey ∧ (PortfolioHeader.readBytes f.data).dex = dexKey)
    (sblinked : (Market.readBytes sb.data).dex = dexKey)
    (pflOwner : (PortfolioHeader.readBytes f.data).owner = ownerKey)
    -- the wound-down market `mktKey` and the user's leg in it (slot `idx0`)
    -- the sibling market `sibKey` (different market, any oracle age) and the user's leg in it (slot `idx1`)
    (idx0 idx1 : UInt64)
    (hyp : TwoMktHyps c.slot mktKey sibKey m.data sb.data f.data idx0 idx1 amount)
    -- the withdrawal (Op 7, `sibKey` passed as trailing account)
    (spl : WithdrawSplFacts pid dexKey mintKey vaultKey tokKey d dst mnt vlt ix amount)
    (hSign : allowedSigners ownerKey ∧ ¬ isOffCurve ownerKey)
    (totCapGe : amount.toNat ≤ (Dex.readBytes d.data).totalCapital.toNat)
     :
    ∃ c3 c4 t,
      AT pid isOffCurve isProgPda allowedSigners allowedInboundPdas matcherIxGuard c c3 ∧
      AT pid isOffCurve isProgPda allowedSigners allowedInboundPdas matcherIxGuard c3 c4 ∧
      c4.slot = c.slot ∧
      -- (a) the sibling leg is refreshed *by the trace* (not assumed), and is still open afterwards
      (∃ f4, c4.accts pflKey = some f4 ∧
        portfolioLayout.readSlotBytes f4.data idx1.toNat =
          refreshedL (portfolioLayout.readSlotBytes f.data idx1.toNat) (Market.readBytes sb.data)
            (clearedH (PortfolioHeader.readBytes f.data) (portfolioLayout.readSlotBytes f.data idx0.toNat))
            c.slot ∧
        (portfolioLayout.readSlotBytes f4.data idx1.toNat).lastRefreshSlot = c.slot ∧
        (portfolioLayout.readSlotBytes f4.data idx1.toNat).active ≠ 0 ∧
        (portfolioLayout.readSlotBytes f4.data idx1.toNat).side ≠ SIDE_FLAT) ∧
      -- (c) Op 7 with `sibKey` trailing succeeds on the compiled `Core.dispatch`
      Core.dispatch ACC_MEM_LO (serializeTx c4
        (withdrawOpenMetas dexKey pflKey ownerKey destKey mintKey vaultKey tokKey sibKey) [ownerKey] ix pid) =
        .ok () t ∧
      AT pid isOffCurve isProgPda allowedSigners allowedInboundPdas matcherIxGuard c
        (commitTx c4 (withdrawOpenMetas dexKey pflKey ownerKey destKey mintKey vaultKey tokKey sibKey)
          [ownerKey] t) ∧
      -- (b) the wound-down market ends `Resolved`, and the withdrawal moves exactly `amount`
      let post := commitTx c4
        (withdrawOpenMetas dexKey pflKey ownerKey destKey mintKey vaultKey tokKey sibKey) [ownerKey] t
      ∃ m' d' f' vlt' dst', post.accts mktKey = some m' ∧ post.accts dexKey = some d' ∧
        post.accts pflKey = some f' ∧ post.accts vaultKey = some vlt' ∧ post.accts destKey = some dst' ∧
        Market.readBytes m'.data = resolvedM (clearedM (windM (Market.readBytes m.data))
          (portfolioLayout.readSlotBytes f.data idx0.toNat)) ∧
        (Dex.readBytes d'.data).totalCapital = (Dex.readBytes d.data).totalCapital - amount ∧
        (PortfolioHeader.readBytes f'.data).capital =
          (refreshedH (clearedH (PortfolioHeader.readBytes f.data)
            (portfolioLayout.readSlotBytes f.data idx0.toNat)) (portfolioLayout.readSlotBytes f.data idx1.toNat)
            (Market.readBytes sb.data).minMm).capital - amount ∧
        vlt'.splAmount = vlt.splAmount - amount ∧ dst'.splAmount = dst.splAmount + amount := by
  obtain ⟨active, stale, idx0Lt, first0, target0, settled0, ol, os, rbEq, rbOther, legsOne, pnl, mmFits0,
    imFits0, lockFits0, capFits0, sbLive, idx1Lt, ne01, first1, target1, settled1, zeroOi1, mmFits1, imFits1,
    lockFits1, capFits1, lockOk, otherFlat, capGe, noOv, imOk⟩ := hyp
  have dist3' : [dexKey, sibKey, pflKey].Nodup := by
    simp only [List.nodup_cons, List.mem_cons, not_or, List.not_mem_nil, or_false, List.nodup_nil, and_true] at *
    grind
  obtain ⟨⟨hdm, hmf, hds, hms, hsf⟩, dne, mne, vne, kne⟩ : (dexKey ≠ mktKey ∧ mktKey ≠ pflKey ∧ dexKey ≠ sibKey ∧
      mktKey ≠ sibKey ∧ sibKey ≠ pflKey) ∧
      (destKey ≠ dexKey ∧ destKey ≠ mktKey ∧ destKey ≠ sibKey ∧ destKey ≠ pflKey) ∧
      (mintKey ≠ dexKey ∧ mintKey ≠ mktKey ∧ mintKey ≠ sibKey ∧ mintKey ≠ pflKey) ∧
      (vaultKey ≠ dexKey ∧ vaultKey ≠ mktKey ∧ vaultKey ≠ sibKey ∧ vaultKey ≠ pflKey) ∧
      (mktKey ≠ dexKey ∧ mktKey ≠ pflKey ∧ mktKey ≠ destKey ∧ mktKey ≠ vaultKey) := by
    simp only [List.nodup_cons, List.mem_cons, not_or, List.not_mem_nil, or_false, List.nodup_nil,
      and_true] at distinct
    grind
  -- (b) Op 14 → Op 13 → Op 16 on the wound-down market `mktKey`
  obtain ⟨c3, tr3, cdb3, sl3, fr3, d3, m3, f3, hd3, hm3, hf3, od3, om3, of3, sd3, sm3, sf3, rd3, rm3,
      rf3, rz3, ro3⟩ :=
    prefixClear (isOffCurve := isOffCurve) (isProgPda := isProgPda)
      (allowedSigners := allowedSigners) (allowedInboundPdas := allowedInboundPdas)
      (matcherIxGuard := matcherIxGuard) c pid dexKey mktKey pflKey d m f hc
      (distinct.sublist (.cons_cons _ (.cons_cons _ (.cons_cons _ (List.nil_sublist _))))) hd hm hf owner
      size magic linked active stale idx0 idx0Lt first0 target0 settled0 ol os rbEq rbOther legsOne pnl
      mmFits0 imFits0 lockFits0 capFits0
  change PortfolioHeader.readBytes f3.data = _ at rf3
  have hsb3 : c3.accts sibKey = some sb := (fr3 sibKey hds.symm hms.symm hsf).trans hsb
  have ne10 : idx1.toNat ≠ idx0.toNat := fun e => ne01 (UInt64.toNat_inj.mp e)
  have hL1 : portfolioLayout.readSlotBytes f3.data idx1.toNat =
      portfolioLayout.readSlotBytes f.data idx1.toNat := ro3 _ idx1Lt ne10
  -- (a) permissionless Op 10 refresh of the sibling leg
  have refresh : RefreshHyps dexKey sibKey sb f3 d3 idx1 := by
    unfold RefreshHyps
    rw [hL1, rf3, rd3]
    refine ⟨⟨magic.1, sbmagic, magic.2.2⟩, ⟨sblinked, linked.2⟩, sbLive, idx1Lt, fun j hj => ?_, target1, settled1,
      zeroOi1, mmFits1, imFits1, lockFits1, capFits1⟩
    by_cases hji : j = idx0.toNat
    · subst hji
      exact Or.inl (congrArg Leg.active rz3)
    · rw [ro3 j (by omega) hji]
      exact first1 j hj hji
  have bounds : AgaveTxBounds c3 (op17Metas dexKey sibKey pflKey) [] refreshIx :=
    bounds_of_cdb c3 _ refreshIx cdb3 (by simp [op17Metas]) (by decide)
  obtain ⟨refreshState, refreshRun, ⟨d4, sb4, f4, hd4, hsb4, hf4, od4, osb4, of4, sd4, ssb4, sf4, rd4, rsb4,
      rh4, rl4, ro4, _⟩, refreshFrame⟩ :=
    op10_refreshLeg_constructive c3 pid dexKey sibKey pflKey d3 sb f3 bounds dist3' hd3 hsb3 hf3 ⟨od3, sbown, of3⟩
      ⟨sd3.trans size.1, sbsz, sf3.trans size.2.2⟩ idx1 refresh
  let c4 := commitTx c3 (op17Metas dexKey sibKey pflKey) [] refreshState
  let FT := FramedAgaveTrace pid Core.dispatch isOffCurve isProgPda allowedSigners
    allowedInboundPdas matcherIxGuard fun key => key ≠ dexKey ∧ key ≠ mktKey ∧ key ≠ sibKey ∧ key ≠ pflKey
  have prefixTrace : FT c c3 := ⟨tr3, fun key h => fr3 key h.1 h.2.1 h.2.2.2⟩
  have refreshed : FT c3 c4 :=
    ⟨.single (agaveStep_of_dispatch_ok bounds refreshRun (fun _ h => by cases h)),
      fun key h => refreshFrame key h.1 h.2.2.1 h.2.2.2⟩
  have unchanged := prefixTrace.trans refreshed
  have rdd4 : Dex.readBytes d4.data = Dex.readBytes d.data := rd4.trans rd3
  have rh4' : PortfolioHeader.readBytes f4.data =
      refreshedH (clearedH (PortfolioHeader.readBytes f.data)
        (portfolioLayout.readSlotBytes f.data idx0.toNat)) (portfolioLayout.readSlotBytes f.data idx1.toNat)
        (Market.readBytes sb.data).minMm := by rw [rh4, rf3, hL1]
  have rl4' : portfolioLayout.readSlotBytes f4.data idx1.toNat =
      refreshedL (portfolioLayout.readSlotBytes f.data idx1.toNat) (Market.readBytes sb.data)
        (clearedH (PortfolioHeader.readBytes f.data) (portfolioLayout.readSlotBytes f.data idx0.toNat))
        c.slot := by
    rw [rl4, rf3, hL1, sl3]
  have rz4 := (ro4 idx0.toNat idx0Lt (fun e => ne01 (UInt64.toNat_inj.mp e).symm)).trans rz3
  obtain ⟨⟨ixOp, ixLen, ixSz, ixAmt, amtPos⟩, tokId, dexMint, dexVault, vaultBalGe, splOwn,
    splSz, mintInit, mintDec, vaultSt, destSt, vaultMint, destMint, vaultNN, destNN, vaultAuth,
    splBal, splNoOv, pda, offCurve⟩ := spl
  have hB : AgaveTxBounds c4
      (withdrawOpenMetas dexKey pflKey ownerKey destKey mintKey vaultKey tokKey sibKey) [ownerKey] ix :=
    agaveTxBounds_of_chainDataBounded c4 _ [ownerKey] ix
      (cdb_update3 cdb3 hd3 hsb3 hf3 hd4 hsb4 hf4 sd4 ssb4 sf4 refreshFrame) (show 8 ≤ MAX_TX_ACCOUNTS by decide) ixSz
  have hop := refreshedL_open _ _ _ c.slot c4.slot sibKey sl3.symm target1.1 target1.2.2.2.1 target1.2.2.1
    settled1.1 target1.2.2.2.2 zeroOi1 lockOk
  have hdr4 : (PortfolioHeader.readBytes f4.data).magic = MAGIC_PORTFOLIO ∧
      (PortfolioHeader.readBytes f4.data).dex = dexKey ∧ (PortfolioHeader.readBytes f4.data).owner = ownerKey := by
    rw [rh4']
    exact ⟨magic.2.2, linked.2, pflOwner⟩
  rw [← rdd4] at magic totCapGe
  simp only [← rdd4] at dexMint dexVault vaultBalGe mintDec pda
  rw [← rh4'] at capGe noOv imOk
  obtain ⟨t, hOk, step7, fr7, post7⟩ := op7_withdraw_open_constructive c4 pid dexKey pflKey ownerKey destKey
    mintKey vaultKey tokKey sibKey d4 f4 dst mnt vlt sb4 ix amount hB
    (distinct.sublist (.cons_cons _ (.cons _ (List.Sublist.refl _)))) hd4 hf4
    ((unchanged.lookup destKey dne).trans hdst) ((unchanged.lookup mintKey mne).trans hmnt)
    ((unchanged.lookup vaultKey vne).trans hvlt) hsb4 ixOp ixLen ixAmt amtPos ⟨od4, of4⟩ osb4 (ssb4.trans sbsz)
    (by simpa only [rsb4] using sbmagic) ⟨(sd4.trans sd3).trans size.1, (sf4.trans sf3).trans size.2.2⟩
    ⟨magic.1, hdr4.1⟩ hdr4.2 tokId dexMint dexVault idx1 idx1Lt
    (fun j hj hne => by
      have hne' : j.toNat ≠ idx1.toNat := fun e => hne (UInt64.toNat_inj.mp e)
      by_cases hj0 : j = idx0
      · subst hj0
        exact Or.inl (congrArg Leg.active rz4)
      · have hne0 : j.toNat ≠ idx0.toNat := fun e => hj0 (UInt64.toNat_inj.mp e)
        rw [ro4 j.toNat hj hne', ro3 j.toNat hj hne0]
        exact otherFlat j.toNat hj hne0 hne')
    (by
      rw [rl4', rsb4]
      exact hop)
    capGe noOv imOk totCapGe vaultBalGe splOwn splSz mintInit mintDec vaultSt destSt vaultMint destMint vaultNN
    destNN vaultAuth splBal splNoOv pda offCurve
  obtain ⟨d', f', vlt', dst', hd', hf', hv', hs', -, -, -, -, -, -, -, -, tc, -, cap, va, da⟩ := post7
  refine ⟨c3, c4, t, prefixTrace.trace, refreshed.trace, sl3, ⟨f4, hf4, rl4', ?_, ?_, ?_⟩, hOk,
    unchanged.trace.step (step7 isOffCurve isProgPda allowedSigners allowedInboundPdas matcherIxGuard hSign),
    m3, d', f', vlt', dst', (fr7 mktKey kne.1 kne.2.1 kne.2.2.1 kne.2.2.2).trans
      ((refreshFrame mktKey hdm.symm hms hmf).trans hm3), hd', hf', hv', hs', rm3, ?_, ?_, va, da⟩
  · rw [rl4']
  · rw [rl4']
    exact hop.1
  · rw [rl4']
    exact hop.2.1
  · rw [tc, rdd4]
  · rw [cap, rh4']

end Main

/-! ### Concrete two-leg witness (the multi-market hypotheses are inhabited, not vacuous) -/

/-- `n` zero bytes with the listed `(offset, byte)` cells set. -/
def sparseBytes (n : Nat) (cells : List (Nat × UInt8)) : ByteArray :=
  ⟨((List.range n).map fun k => (cells.lookup k).getD 0).toArray⟩

/-- Market `m0` (`marketId = 1`), 464 bytes: ACTIVE, `lastOracleSlot = 10`, `maxStaleness = 100`,
`dex = witKeyDex`, `oiLong = oiShort = 0`, `rawBasisLong = 5`, `kLong = 50`, `activeLegs = 1`, `totalPosPnl = 7`, `minMm
    = 3`. -/
def witM0 : ByteArray := sparseBytes 464 [(0, 77), (1, 75), (2, 84), (3, 80), (8, 1), (16, 9), (88, 10),
  (112, 100), (192, 7), (224, 5), (256, 50), (288, 1), (296, 3)]

/-- Sibling market `m1` (`marketId = 2`), 464 bytes: ACTIVE with a STALE oracle (`lastOracleSlot = 20`,
`maxStaleness = 100`), `dex = witKeyDex`, zero open interest, `rawBasisLong = 9`, `kLong = 60`, `activeLegs = 1`, `minMm
    = 4`. -/
def witM1 : ByteArray := sparseBytes 464 [(0, 77), (1, 75), (2, 84), (3, 80), (8, 2), (16, 9), (88, 20),
  (112, 100), (224, 9), (256, 60), (288, 1), (296, 4)]

/-- The user's 976-byte portfolio (`magic = MAGIC_PORTFOLIO`, `dex = witKeyDex`, `owner = witKeyOwner`,
`capital = 1000`, `totalLockedMm = 6`, `totalMm = totalIm = 3`).
Slot 0 (offset 144) = open long in `m0` (`marketId = 1`, `rawBasis = 5`, `entryK = 50`, `lockedMm = 2`,
`lastRefreshSlot = 900`); slot 1 (offset 248) = open long in the stale sibling `m1` (`marketId = 2`,
`rawBasis = 9`, `entryK = 60`, `cachedMm = cachedIm = 1`, `lockedMm = 4`, `lastRefreshSlot = 500`, i.e. NOT
fresh at slot 1000); slots 2..7 empty. -/
def witP : ByteArray := sparseBytes 976 [(0, 80), (1, 70), (2, 76), (3, 79), (16, 6), (24, 9), (56, 8),
  (88, 232), (89, 3), (96, 3), (104, 3), (144, 1), (145, 1), (152, 1), (160, 1), (192, 5), (200, 50),
  (216, 2), (224, 2), (232, 132), (233, 3), (240, 2), (248, 1), (249, 1), (256, 2), (264, 2), (296, 9),
  (304, 60), (320, 1), (328, 1), (336, 244), (337, 1), (344, 4)]

def witKeyDex : Pubkey := ⟨9, 0, 0, 0⟩
def witKeyOwner : Pubkey := ⟨8, 0, 0, 0⟩
def witKeyM0 : Pubkey := ⟨1, 0, 0, 0⟩
def witKeyM1 : Pubkey := ⟨2, 0, 0, 0⟩

/-- **Non-vacuity.**  The byte-level hypotheses `TwoMktHyps` of
`multiMarket_withdraw_stale_sibling_ok` are satisfied by a concrete portfolio holding TWO open legs in two
different markets (so `SingleMktPflInv` fails), where the sibling leg is stale (last refreshed at slot 500,
not the current slot 1000) and the sibling market's oracle is stale. -/
theorem twoMarket_witness :
    TwoMktHyps 1000 witKeyM0 witKeyM1 witM0 witM1 witP 0 1 100 ∧
    (let a := portfolioLayout.readSlotBytes witP 0
     let b := portfolioLayout.readSlotBytes witP 1
     a.active ≠ 0 ∧ a.side ≠ SIDE_FLAT ∧ b.active ≠ 0 ∧ b.side ≠ SIDE_FLAT ∧
       a.marketId ≠ b.marketId ∧ a.market ≠ b.market) ∧
    (portfolioLayout.readSlotBytes witP 1).lastRefreshSlot ≠ 1000 ∧
    (Market.readBytes witM1).lastOracleSlot.toNat + (Market.readBytes witM1).maxStaleness.toNat < 1000 ∧
    -- the same bytes meet the theorem's remaining account-level hypotheses (sizes, magics, dex/owner links)
    (witM0.size = Market.size.toNat ∧ witM1.size = Market.size.toNat ∧
      witP.size = portfolioLayout.totalSize.toNat) ∧
    ((Market.readBytes witM0).magic = MAGIC_MARKET ∧ (Market.readBytes witM1).magic = MAGIC_MARKET ∧
      (PortfolioHeader.readBytes witP).magic = MAGIC_PORTFOLIO) ∧
    ((Market.readBytes witM0).dex = witKeyDex ∧ (Market.readBytes witM1).dex = witKeyDex ∧
      (PortfolioHeader.readBytes witP).dex = witKeyDex ∧
      (PortfolioHeader.readBytes witP).owner = witKeyOwner) ∧
    [witKeyDex, witKeyM0, witKeyM1, witKeyOwner].Nodup := by
  unfold TwoMktHyps
  dsimp only
  repeat' refine And.intro ?_ ?_
  all_goals decide +kernel

end Percolator.Verify.TypedMultiMarketOutageExit
