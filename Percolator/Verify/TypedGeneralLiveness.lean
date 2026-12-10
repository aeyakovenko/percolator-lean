import Percolator.Verify.TypedOutageExit
import Percolator.Verify.TypedLiqMeta
import Percolator.Verify.TypedLiqMode1
import Percolator.Verify.TypedMultiMarketOutageExit
import LeanSVM.Verify.TxForward
import LeanSVM.Verify.StructFrameAuto
import LeanSVM.Verify.UInt64ArithAuto
import LeanSVM.Verify.ConstructiveChainAuto
import LeanSVM.Verify.TypedArrayAuto
import LeanSVM.Verify.HandlerStepAuto
import LeanSVM.Verify.TxCommitAuto

/-!
# TypedGeneralLiveness
-/

namespace Percolator.Verify.TypedGeneralLiveness

open LeanSVM hiding addU64At subU64At requireNonDup requireSigner requireWritable requireKeyEq requireKeyNe getClockSlot
open LeanSVM.Verify
open AccountView (dataPtr keyPtr ownerPtr)
open Core.Kernels (legPtrAt)
open TxForward WireAuto TxCommitFrame HandlerAuto
open LeanSVM.Verify.DoStep
open LeanSVM.Verify.MathSpecs
open LeanSVM.Verify.ChainLiveness
open LeanSVM.Input
open Percolator.Verify.TypedWindDownAndLiveness
open Percolator.Verify.TypedWindDownTrace
open Percolator.Verify.TypedOutageExit
open Percolator.Verify.TypedMultiMarketOutageExit (load_sideSel findMktInTrailLoop_first)
open Percolator.TypedAccounts
open Percolator.Core.Kernels.Specs

theorem pubkeyIsZero_eq (p : Ptr) (s : SvmState) :
    Core.Kernels.pubkeyIsZero p s = .ok (decide (readPubkey s p = Pubkey.zero)) s :=
  (fwd_pubkeyIsZero p s).run

private theorem fieldRun {α β : Type} {before record : α} {s : SvmState} {action : SolanaM β}
    (field : α → β) (h : before = record) (run : action s = .ok (field before) s := by rfl) :
    action s = .ok (field record) s := h ▸ run

/-- `sweepResolvedDust` on a resolved market whose positive PnL is fully claimed: the residual dust moves to
insurance and `insFronted` is cleared. -/
private theorem sweep_run {d m p lp : Ptr} (f : Frame d m p lp) {s : SvmState} {D : Dex} {M : Market}
    (hD : Dex.read s d = D) (hM : Market.read s m = M) (hP : M.totalPosPnl = 0) (hSt : M.status = STATUS_RESOLVED)
    (hIA : M.insuranceAuth ≠ Pubkey.zero) (hBA : M.bufferAuth ≠ Pubkey.zero)
    (hRes : M.realizedPool.toNat ≤ D.totalResidual.toNat)
    (hIns : M.insurance.toNat + M.realizedPool.toNat < 2 ^ 64)
    (hTI : D.totalInsurance.toNat + M.realizedPool.toNat < 2 ^ 64) :
    ∃ r s', Core.Kernels.sweepResolvedDust d m s = .ok r s' ∧
      Ctx s s' d m p lp
        { D with totalResidual := D.totalResidual - M.realizedPool,
                 totalInsurance := D.totalInsurance + M.realizedPool }
        { M with realizedPool := 0, insurance := M.insurance + M.realizedPool, insFronted := 0 }
        (PortfolioHeader.read s p) (Leg.read s lp) := by
  have c := (Ctx.init (s := s) (d := d) (m := m) (p := p) (lp := lp)).cc hD hM rfl rfl
  have pz {q : Ptr} {t : SvmState} (h : readPubkey t q ≠ Pubkey.zero) :
      Core.Kernels.pubkeyIsZero q t = .ok false t := by
    simpa [h] using pubkeyIsZero_eq q t
  unfold Core.Kernels.sweepResolvedDust
  refine bind_totP _ (fieldRun Market.totalPosPnl c.rm) ?_
  rw [ite_eq_left (beq_iff_eq.mpr hP)]
  refine bind_totP false (pz fun h => hIA ((congrArg Market.insuranceAuth c.rm).symm.trans h)) ?_
  refine bind_totP _ (pubkeyIsZero_eq _ _) ?_
  refine bind_totP _ (fieldRun Market.realizedPool c.rm) ?_
  by_cases hd : M.realizedPool > 0
  case' pos =>
    obtain ⟨s1, h1⟩ : ∃ t, Market.set_realizedPool m 0 s = .ok () t := ⟨_, rfl⟩
    obtain ⟨r1, w1⟩ := Market.read_after_set_realizedPool _ _ _ _ f.vm h1
    have c1 := c.wM f (by decide) (by decide) (c.rm ▸ r1) w1
    obtain ⟨r2, s2, h2⟩ := op17_sub_ok (err := Err.arithmeticOverflow) (ptr := d) (off := Dex.totalResidualOff)
      (s := s1) (delta := M.realizedPool)
      (show _ ≤ (Dex.read s1 d).totalResidual.toNat from c1.rd ▸ hRes)
    obtain ⟨rd2, -, -, -, w2⟩ := Dex.read_after_sub_totalResidual _ _ _ _ _ _ f.vd h2
    have c2 := c1.wD f (by decide) (by decide) (c1.rd ▸ rd2) w2
    obtain ⟨r3, s3, h3⟩ := op17_add_ok (err := Err.arithmeticOverflow) (ptr := m) (off := Market.insuranceOff)
      (s := s2) (delta := M.realizedPool)
      (show (Market.read s2 m).insurance.toNat + _ < _ from c2.rm ▸ hIns)
    obtain ⟨rd3, -, -, -, w3⟩ := Market.read_after_add_insurance _ _ _ _ _ f.vm h3
    have c3 := c2.wM f (by decide) (by decide) (c2.rm ▸ rd3) w3
    obtain ⟨r4, s, h4⟩ := op17_add_ok (err := Err.arithmeticOverflow) (ptr := d) (off := Dex.totalInsuranceOff)
      (s := s3) (delta := M.realizedPool)
      (show (Dex.read s3 d).totalInsurance.toNat + _ < _ from c3.rd ▸ hTI)
    obtain ⟨rd4, -, -, -, w4⟩ := Dex.read_after_add_totalInsurance _ _ _ _ _ f.vd h4
    have c := c3.wD f (by decide) (by decide) (c3.rd ▸ rd4) w4
    rw [ite_eq_left hd]
    refine bind_totP () h1 (bind_totP r2 h2 ?_)
    rw [ite_eq_left (by simp)]
    refine bind_totP r3 h3 (bind_totP r4 h4 ?_)
  case' neg =>
    have h0 := u64_eq_zero_of_not_pos hd
    rw [ite_eq_right hd]
    have c : Ctx s s d m p lp
        { D with totalResidual := D.totalResidual - M.realizedPool
                 totalInsurance := D.totalInsurance + M.realizedPool }
        { M with realizedPool := 0, insurance := M.insurance + M.realizedPool }
        (PortfolioHeader.read s p) (Leg.read s lp) :=
      c.cc (by rw [h0, UInt64.sub_zero, UInt64.add_zero]) (by
        cases M
        simp_all) rfl rfl
  all_goals
    obtain ⟨s5, h5⟩ : ∃ t, Market.set_insFronted m 0 s = .ok () t := ⟨_, rfl⟩
    obtain ⟨r5, w5⟩ := Market.read_after_set_insFronted _ _ _ _ f.vm h5
    have c5 := c.wM f (by decide) (by decide) (c.rm ▸ r5) w5
    refine bind_totP _ (fieldRun Market.status c.rm) ?_
    rw [ite_eq_left (beq_iff_eq.mpr hSt)]
    refine bind_totP () h5 ?_
    rw [ite_eq_right (by simp)]
    refine bind_totP false (pz fun h => hBA ((congrArg Market.bufferAuth c5.rm).symm.trans h)) ?_
    exact ⟨(), s5, rfl, c5⟩

/-- The strict three-account bundle behind `op17Metas`. -/
private def bnd {c : Chain} {dexKey mktKey pflKey : Pubkey} {ix : ByteArray} (pid : Pubkey)
    (bounds : AgaveTxBounds c (op17Metas dexKey mktKey pflKey) [] ix)
    (distinct : [dexKey, mktKey, pflKey].Nodup) : TxSlotBundle c (op17Metas dexKey mktKey pflKey) [] ix pid 3 :=
  AgaveConstructiveStep.ofBounds bounds distinct

open Core.Kernels in
private def withExitLeg (mkt pfl : AccountView) (next : UInt64 → UInt8 → UInt64 → SolanaM Unit) : SolanaM Unit := do
  let idx ← findLegLoop (dataPtr pfl) (← Market.get_marketId (dataPtr mkt)) 0
  SolanaM.require (idx < MAX_LEGS) PErr.legNotFound
  let lp := legPtrAt (dataPtr pfl) idx
  Leg.require_market lp (keyPtr mkt) PErr.marketMismatch
  next idx (← Leg.get_side lp) (← Leg.get_rawBasis lp)

open Core.Kernels in
/-- Pre-state reads, the handler's account checks and the commit epilogue of the strict 3-account bundle. -/
private theorem bnd_facts {c : Chain} {pid dexKey mktKey pflKey : Pubkey} {ix : ByteArray} {d m f : ChainAcct}
    (bounds : AgaveTxBounds c (op17Metas dexKey mktKey pflKey) [] ix) (distinct : [dexKey, mktKey, pflKey].Nodup)
    (hd : c.accts dexKey = some d) (hm : c.accts mktKey = some m) (hf : c.accts pflKey = some f)
    (owner : d.owner = pid ∧ m.owner = pid ∧ f.owner = pid)
    (size : d.data.size = Dex.size.toNat ∧ m.data.size = Market.size.toNat ∧
      f.data.size = portfolioLayout.totalSize.toNat)
    (magic : (Dex.readBytes d.data).magic = MAGIC_DEX ∧ (Market.readBytes m.data).magic = MAGIC_MARKET ∧
      (PortfolioHeader.readBytes f.data).magic = MAGIC_PORTFOLIO)
    (linked : (Market.readBytes m.data).dex = dexKey ∧ (PortfolioHeader.readBytes f.data).dex = dexKey)
    {idx : UInt64} (idxLt : idx.toNat < 8)
    (first : ∀ j < idx.toNat, let l := portfolioLayout.readSlotBytes f.data j
      l.active = 0 ∨ l.marketId ≠ (Market.readBytes m.data).marketId)
    (target : let l := portfolioLayout.readSlotBytes f.data idx.toNat
      l.active ≠ 0 ∧ l.marketId = (Market.readBytes m.data).marketId ∧ l.market = mktKey) :
    let b := bnd pid bounds distinct
    PFrame (b.dataPtr 0) (b.dataPtr 1) (b.dataPtr 2) ∧
    (∀ (next : SolanaM Unit) t, next b.sPre = .ok () t → (do
      TypedTradeWire1.DMPChecks (b.slotPtr 0) (b.slotPtr 1) (b.slotPtr 2) b.progIdPtr
      Market.require_dex (b.dataPtr 1) (keyPtr (b.slotPtr 0)) PErr.dexMismatch
      PortfolioHeader.require_dex (b.dataPtr 2) (keyPtr (b.slotPtr 0)) PErr.dexMismatch
      next) b.sPre = .ok () t) ∧
    (∀ s, MemStackOr b.sPre s (fun _ => False) →
      Ctx s s (b.dataPtr 0) (b.dataPtr 1) (b.dataPtr 2) (legPtrAt (b.dataPtr 2) idx)
        (Dex.readBytes d.data) (Market.readBytes m.data) (PortfolioHeader.readBytes f.data)
        (portfolioLayout.readSlotBytes f.data idx.toNat) ∧
      (∀ (next : UInt64 → UInt8 → UInt64 → SolanaM Unit) t,
        let l := portfolioLayout.readSlotBytes f.data idx.toNat
        next idx l.side l.rawBasis s = .ok () t → withExitLeg (b.slotPtr 1) (b.slotPtr 2) next s = .ok () t)) ∧
    ∀ s t, Core.dispatch ACC_MEM_LO b.sPre = .ok () t → MemStackOr b.sPre s (fun _ => False) →
      MemStackOr s t (Op17Wall (b.dataPtr 0) (b.dataPtr 1) (b.dataPtr 2) (legPtrAt (b.dataPtr 2) idx)) →
      let post := commitTx c (op17Metas dexKey mktKey pflKey) [] t
      (∃ d' m' f', post.accts dexKey = some d' ∧ post.accts mktKey = some m' ∧ post.accts pflKey = some f' ∧
        d'.owner = pid ∧ m'.owner = pid ∧ f'.owner = pid ∧
        d'.data.size = d.data.size ∧ m'.data.size = m.data.size ∧ f'.data.size = f.data.size ∧
        Dex.readBytes d'.data = Dex.read t (b.dataPtr 0) ∧ Market.readBytes m'.data = Market.read t (b.dataPtr 1) ∧
        PortfolioHeader.readBytes f'.data = PortfolioHeader.read t (b.dataPtr 2) ∧
        portfolioLayout.readSlotBytes f'.data idx.toNat = Leg.read t (legPtrAt (b.dataPtr 2) idx) ∧
        ∀ j, j < 8 → j ≠ idx.toNat →
          portfolioLayout.readSlotBytes f'.data j = portfolioLayout.readSlotBytes f.data j) ∧
      ∀ key, key ≠ dexKey → key ≠ mktKey → key ≠ pflKey → post.accts key = c.accts key := by
  intro b
  have getD : c.accts (b.key 0) = some d := hd
  have getM : c.accts (b.key 1) = some m := hm
  have getF : c.accts (b.key 2) = some f := hf
  have wr (i : Fin 3) : metaIsWritable (op17Metas dexKey mktKey pflKey) (b.key i) = true := by
    apply ChainLiveness.metaIsWritable_of_getElem (op17Metas dexKey mktKey pflKey) i.isLt
    match i with
    | 0 | 1 | 2 => rfl
  have ownD := owned_magic b (i := 0) rfl getD owner.1 size.1 (by decide) magic.1 (err := PErr.invalidMagic)
  have ownM := owned_magic b (i := 1) rfl getM owner.2.1 size.2.1 (by decide) magic.2.1 (err := PErr.invalidMagic)
  have ownF := owned_magic b (i := 2) rfl getF owner.2.2 size.2.2 (by decide) magic.2.2 (err := PErr.invalidMagic)
  obtain ⟨rfl, rfl, rfl⟩ : b.acct 0 = d ∧ b.acct 1 = m ∧ b.acct 2 = f :=
    ⟨slot_acct b getD, slot_acct b getM, slot_acct b getF⟩
  have facts (i : Fin 3) := ConstructiveChainAuto.slotFacts b i.isLt rfl
  have ds := Nat.le_of_eq size.1.symm
  have ms := Nat.le_of_eq size.2.1.symm
  have fs := Nat.le_of_eq size.2.2.symm
  have dspan := (facts 0).spanValid ds
  have mspan := (facts 1).spanValid ms
  have fspan : SpanValid (b.dataPtr 2) portfolioLayout.totalSize := (facts 2).spanValid fs
  have preD := (facts 0).readStruct (svm_codec Dex) ds
  have preM := (facts 1).readStruct (svm_codec Market) ms
  obtain ⟨preF, preLeg, _⟩ := portfolioLayout.readBytes_pre b (i := 2) rfl fs
  have pf : PFrame (b.dataPtr 0) (b.dataPtr 1) (b.dataPtr 2) :=
    ⟨dspan, mspan, fspan, b.lift_disj_data (i := 0) (j := 1) (by decide) rfl rfl ds ms,
      b.lift_disj_data (i := 0) (j := 2) (by decide) rfl rfl ds fs,
      b.lift_disj_data (i := 1) (j := 2) (by decide) rfl rfl ms fs⟩
  have dexKeyRead := (facts 0).key
  have leg {s : SvmState} (fr : MemStackOr b.sPre s (fun _ => False)) (j : UInt64) (hj : j.toNat < 8) :
      portfolioLayout.readSlot s (b.dataPtr 2) j = portfolioLayout.readSlotBytes (b.acct 2).data j.toNat := by
    refine (leg_read_of_frame fspan hj fr).trans ?_
    simpa only [UInt64.ofNat_toNat] using! (preLeg j.toNat hj).symm
  refine ⟨pf, ?_, ?_, fun s t run fr wall => ?_⟩
  · intro next t tail
    refine bind_step (a := ()) (t := b.sPre) ?_ (bind_step (a := ()) (t := b.sPre) ?_
      (bind_step (a := ()) (t := b.sPre) ?_ tail))
    · have writableAt (i : Fin 3) := writable b (i := i) rfl (wr i)
      exact bind_step (writableAt 0) (bind_step (writableAt 1) (bind_step (writableAt 2)
        (bind_step ownD (bind_step ownM ownF))))
    · exact (Market.require_dex_ok_iff ..).mpr ⟨(congrArg Market.dex preM).trans
        (linked.1.trans dexKeyRead.symm), rfl⟩
    · exact (PortfolioHeader.require_dex_ok_iff ..).mpr ⟨(congrArg PortfolioHeader.dex preF).symm.trans
        (linked.2.trans dexKeyRead.symm), rfl⟩
  · intro s fr
    have mkey : readPubkey s (keyPtr (b.slotPtr 1)) = mktKey := by
      have eq := fr.readPubkey_outside (facts 1).keySpan (off := 0) (by decide) (by simp)
      rw [u64_add_0] at eq
      exact eq.trans (facts 1).key
    have rm := (Market.read_eq_of_memStackOr mspan fr (by simp)).trans preM
    have rl := leg fr idx idxLt
    refine ⟨⟨(Dex.read_eq_of_memStackOr dspan fr (by simp)).trans preD, rm,
      (PortfolioHeader.read_eq_of_memStackOr (portfolioLayout.frame_of_spanValid fspan).hdr_spanValid fr
        (by simp)).trans preF.symm, rl, MemStackOr.refl _ _⟩, fun next t tail => ?_⟩
    unfold withExitLeg
    refine bind_step (fieldRun Market.marketId rm) (bind_step (find_leg_from_slots idxLt (leg fr) first
      ⟨target.1, target.2.1⟩) (bind_step (guard (decide_eq_true (UInt64.lt_iff_toNat_lt.mpr idxLt))) ?_))
    refine bind_step ((Leg.require_market_ok_iff ..).mpr ⟨?_, rfl⟩)
      (bind_step (fieldRun Leg.side rl) (bind_step (fieldRun Leg.rawBasis rl) tail))
    exact (congrArg Leg.market rl).trans (target.2.2.trans mkey.symm)
  have writes : MemStackOr b.sPre t (b.inDirtyDataSlots [0, 1, 2]) :=
    WireAuto.MemStackOr.stack_then fr (wall.weaken fun _ => op17_wall_slots b rfl rfl rfl ds ms fs idxLt fspan)
  let post := commitTx c (op17Metas dexKey mktKey pflKey) [] t
  let wire : TxCommitAuto.ChainWireEnv c pid Core.dispatch _ [] ix 3 post := ⟨b, t, run, rfl⟩
  have nd (i : Fin 3) : wire.slots.nonDup i = true := rfl
  have read (i : Fin 3) := TxCommitAuto.commit_mem_to_acct wire ⟨writes⟩ (nd i) (.inl (wr i))
  have lookup (i : Fin 3) := TxCommitAuto.commit_lookup wire (nd i) (wr i)
  have fSlots (j : Nat) (hj : j < 8) :
      portfolioLayout.readSlotBytes (post.acctOrEmpty (wire.slots.key 2)).data j =
        Leg.read t (legPtrAt (b.dataPtr 2) (UInt64.ofNat j)) :=
    (TypedArrayAuto.StructArrayLens.commitReadback_codec (L := legLayout) portfolioLayout.elem (read 2) fs
      (by decide) hj).symm
  refine ⟨⟨_, _, _, lookup 0, lookup 1, lookup 2, (read 0).owner_eq.trans owner.1, (read 1).owner_eq.trans owner.2.1,
    (read 2).owner_eq.trans owner.2.2, (read 0).data_size_eq, (read 1).data_size_eq, (read 2).data_size_eq,
    (read 0).struct (svm_codec Dex) ds, (read 1).struct (svm_codec Market) ms,
    (read 2).struct portfolioLayout.hdr (Nat.le_trans (by decide) fs), ?_, fun j hj hne => ?_⟩,
    fun key h1 h2 h3 => TxCommitAuto.commit_unchanged_readOnly wire ?_⟩
  · rw [fSlots idx.toNat idxLt, UInt64.ofNat_toNat]
  · have hjn : (UInt64.ofNat j).toNat = j := by
      rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
    have hjne : UInt64.ofNat j ≠ idx := fun e => hne (hjn.symm.trans (congrArg UInt64.toNat e))
    rw [fSlots j hj]
    change Leg.read t (legPtrAt (b.dataPtr 2) (UInt64.ofNat j)) = _
    rw [op17_other_leg pf idxLt (by omega) hjne wall]
    change portfolioLayout.readSlot s (b.dataPtr 2) (UInt64.ofNat j) = _
    simpa only [hjn] using leg fr (UInt64.ofNat j) (by omega)
  · simp [op17Metas, metaIsWritable, beq_false_of_ne (Ne.symm h1), beq_false_of_ne (Ne.symm h2),
      beq_false_of_ne (Ne.symm h3)]

local notation "oiOf" l:arg m:arg => ite (Leg.side l = SIDE_LONG) (Market.oiLong m) (Market.oiShort m)
local notation "basisOf" l:arg m:arg => ite (Leg.side l = SIDE_LONG) (Market.rawBasisLong m) (Market.rawBasisShort m)
local notation "dustOf" l:arg m:arg => adlDustNat (effNat l m) (UInt64.toNat (oiOf l m)) (UInt64.toNat (basisOf l m))
local notation "reqOf" l:arg m:arg b:arg =>
  marginReqNat (effNat l m) (UInt64.toNat (Market.markPrice m)) (UInt64.toNat b)
local notation "notionalOf" l:arg m:arg => ((effNat l m * UInt64.toNat (Market.markPrice m) + 1000000 - 1) / 1000000)

/-- The margin-arithmetic side conditions of a leg refresh (no wrap in `newMargin`, lock rebalance). -/
def SyncFits (L : Leg) (M : Market) (H : PortfolioHeader) : Prop :=
  notionalOf L M < 2 ^ 64 ∧
  reqOf L M M.mmBps < 2 ^ 64 ∧
  reqOf L M M.mmBps + dustOf L M < 2 ^ 64 ∧
  reqOf L M M.imBps < 2 ^ 64 ∧
  reqOf L M M.imBps + dustOf L M < 2 ^ 64 ∧
  (if H.totalMm ≥ L.cachedMm then H.totalMm - L.cachedMm else 0).toNat + newMarginNat L M M.mmBps < 2 ^ 64 ∧
  (if H.totalIm ≥ L.cachedIm then H.totalIm - L.cachedIm else 0).toNat + newMarginNat L M M.imBps < 2 ^ 64 ∧
  L.lockedMm.toNat ≤ H.totalLockedMm.toNat ∧ H.capital.toNat + H.totalLockedMm.toNat < 2 ^ 64

private theorem ceilAlloc {a b d r : UInt64} {s t : SvmState}
    (run : LeanSVM.Math.mulDiv64Ceil a b d s = .ok r t) : t.txDataAllocated = s.txDataAllocated := by
  unfold LeanSVM.Math.mulDiv64Ceil at run
  obtain ⟨_, _, guard, afterGuard⟩ := (bind_ok_iff ..).mp run
  obtain rfl := ((require_ok_iff ..).mp guard).2
  split at afterGuard
  · exact congrArg SvmState.txDataAllocated ((pure_ok_iff ..).mp afterGuard).2
  obtain ⟨q, u, floor, tail⟩ := (bind_ok_iff ..).mp afterGuard
  obtain rfl := SvmPeel.PureOp.pureM _ _ _ tail
  rcases mulDiv64_state_eq _ _ _ _ _ _ floor with rfl | rfl <;> rfl

open Core.Kernels in
/-- `computeMarginWithAdlFloor` succeeds when its rounded requirement and ADL dust fit in `u64`. -/
private theorem cmaf_ok (eff oi raw mark bps floor : UInt64) {s : SvmState} (hSp : MathSpecs.StackRoom s 16)
    (h1 : (eff.toNat * mark.toNat + 1000000 - 1) / 1000000 < 2 ^ 64)
    (h3 : marginReqNat eff.toNat mark.toNat bps.toNat + adlDustNat eff.toNat oi.toNat raw.toNat < 2 ^ 64) :
    ∃ r t, computeMarginWithAdlFloor eff oi raw mark bps floor s = .ok r t ∧ t.txDataAllocated = s.txDataAllocated := by
  unfold computeMarginWithAdlFloor
  by_cases he : (eff == 0) = true
  · exact ⟨0, s, by simp [he], rfl⟩
  rw [ite_eq_right he]
  obtain ⟨q1, s1, r1, hq1, -, hs1, -⟩ := mulDiv64Ceil_succeeds_full eff mark POS_SCALE s (by decide) h1
    (hSp.mono (by omega))
  have hne : eff.toNat ≠ 0 := fun e => he (beq_iff_eq.mpr (UInt64.toNat_inj.mp e))
  have hmr : marginReqNat eff.toNat mark.toNat bps.toNat = (q1.toNat * bps.toNat + 10000 - 1) / 10000 := by
    rw [marginReqNat, ite_eq_right hne, hq1]
    rfl
  have h2' : (q1.toNat * bps.toNat + 10000 - 1) / 10000 < 2 ^ 64 := hmr ▸ Nat.lt_of_le_of_lt (Nat.le_add_right _ _) h3
  obtain ⟨q2, s2, r2, -⟩ := mulDiv64Ceil_succeeds_full q1 bps BPS_DEN s1 (by decide) h2'
    (StackStep.room_after (need := 8) (k := 8) hSp hs1)
  have hReq : computeMarginReq eff mark bps s = .ok q2 s2 := by
    rw [computeMarginReq, ite_eq_right he]
    exact bind_step r1 r2
  have hq2 := (computeMarginReq_spec hSp hReq).1
  exact ⟨_, s2, bind_step hReq (bind_step (checkedAdd64_succeeds _ _ s2 (by
    rw [adlDustMargin_toNat, hq2]
    exact h3)) rfl), (ceilAlloc r2).trans (ceilAlloc r1)⟩

/-- `effQtyCeil` always succeeds (its ceiling quotient is at most `rawB`). -/
private theorem effQtyCeil_ok (rawB oi raw : UInt64) {s : SvmState} (hSp : MathSpecs.StackRoom s 8) :
    ∃ r s', Core.Kernels.effQtyCeil rawB oi raw s = .ok r s' ∧ s'.txDataAllocated = s.txDataAllocated := by
  unfold Core.Kernels.effQtyCeil
  by_cases h0 : (raw == 0) = true
  · exact ⟨0, s, by simp [h0], rfl⟩
  rw [ite_eq_right h0]
  by_cases hge : oi ≥ raw
  · exact ⟨rawB, s, by simp [hge], rfl⟩
  rw [ite_eq_right hge]
  have le := UInt64ArithAuto.mulDivCeil_le_left (a := rawB.toNat)
    (Nat.le_of_lt (UInt64.lt_iff_toNat_lt.mp (UInt64.not_le.mp hge)))
  obtain ⟨q, s', h, -⟩ := mulDiv64Ceil_succeeds_full rawB oi raw s (by simpa using h0)
    (Nat.lt_of_le_of_lt le rawB.toNat_lt) hSp
  exact ⟨q, s', h, ceilAlloc h⟩

open Core.Kernels in
/-- Run the same three arithmetic calls used by an active margin sync and its later freshness check. -/
private theorem openMargins {s : SvmState} {L : Leg} {M : Market} (hs : L.side ≠ SIDE_FLAT)
    (hr : 0 < L.rawBasis.toNat) (room : MathSpecs.StackRoom s 40) (notional : notionalOf L M < 2 ^ 64)
    (mm : reqOf L M M.mmBps + dustOf L M < 2 ^ 64) (im : reqOf L M M.imBps + dustOf L M < 2 ^ 64) :
    ∃ eff a nM b nI t,
      effQtyCeil L.rawBasis (oiOf L M) (basisOf L M) s = .ok eff a ∧
      computeMarginWithAdlFloor eff (oiOf L M) (basisOf L M) M.markPrice M.mmBps M.minMm a = .ok nM b ∧
      computeMarginWithAdlFloor eff (oiOf L M) (basisOf L M) M.markPrice M.imBps M.minMm b = .ok nI t ∧
      StepOK s a 8 ∧ StepOK a b 16 ∧ StepOK b t 16 ∧ t.txDataAllocated = s.txDataAllocated ∧
      (∀ n, (if L.side != SIDE_FLAT && L.rawBasis > 0 && nM < M.minMm then M.minMm else nM) = n →
        n.toNat = newMarginNat L M M.mmBps) ∧
      (∀ n, (if L.side != SIDE_FLAT && L.rawBasis > 0 && nI < M.minMm then M.minMm else nI) = n →
        n.toNat = newMarginNat L M M.imBps) := by
  obtain ⟨eff, a, run, alloc⟩ := effQtyCeil_ok L.rawBasis (oiOf L M) (basisOf L M) (room.mono (by omega))
  obtain ⟨eq, step⟩ := effQtyCeil_spec (room.mono (by omega)) run
  have live : ¬ (L.side = SIDE_FLAT ∨ L.rawBasis = 0) := fun h => h.elim hs (fun e => by simp [e] at hr)
  have value : eff.toNat = effNat L M := by rw [eq, effNat, ite_eq_right live]
  have margin (bps) (fit : reqOf L M bps + dustOf L M < 2 ^ 64) {st} (r : MathSpecs.StackRoom st 16) := by
    exact cmaf_ok eff (oiOf L M) (basisOf L M) M.markPrice bps M.minMm r (value ▸ notional) (value ▸ fit)
  have roomA := StackStep.room_after (need := 16) (k := 8) (room.mono (by omega)) step.1
  obtain ⟨nM, b, runM, allocM⟩ := margin M.mmBps mm roomA
  obtain ⟨mVal, stepM⟩ := computeMarginWithAdlFloor_spec roomA runM
  have roomB := StackStep.room_after (need := 16) (k := 24) room (step.trans stepM).1
  obtain ⟨nI, t, runI, allocI⟩ := margin M.imBps im roomB
  obtain ⟨iVal, stepI⟩ := computeMarginWithAdlFloor_spec roomB runI
  exact ⟨eff, a, nM, b, nI, t, run, runM, runI, step, stepM, stepI, allocI.trans (allocM.trans alloc),
    fun _ => newMargin_toNat value mVal, fun _ => newMargin_toNat value iVal⟩

open Core.Kernels in
/-- `syncLegMargins` on an open leg runs to completion when the margin arithmetic fits. -/
private theorem sync_act {d m p : Ptr} (pf : PFrame d m p) {i : UInt64} (hi : i.toNat < 8) (curSlot : UInt64)
    {s0 s : SvmState} {D : Dex} {M : Market} {H : PortfolioHeader} {L : Leg}
    (c : Ctx s0 s d m p (legPtrAt p i) D M H L) (hSp : MathSpecs.StackRoom s 40)
    (hs : L.side ≠ SIDE_FLAT) (hr : 0 < L.rawBasis.toNat) (hF : SyncFits L M H) :
    ∃ b s', syncLegMargins m p i curSlot s = .ok b s' ∧ True := by
  obtain ⟨hE1, _, hDm, _, hDi, hMm, hIm, hlock, hcap⟩ := hF
  have f := pf.leg hi
  unfold syncLegMargins
  refine bind_totP _ (fieldRun Leg.cachedMm c.rl)
    (bind_totP _ (fieldRun Leg.cachedIm c.rl) ?_)
  refine bind_totP _ (fieldRun Leg.side c.rl)
    (bind_totP _ (fieldRun Leg.rawBasis c.rl) ?_)
  refine bind_totP _ (load_sideSel s m L.side Market.oiLongOff Market.oiShortOff M.oiLong M.oiShort
    (congrArg Market.oiLong c.rm) (congrArg Market.oiShort c.rm)) ?_
  refine bind_totP _ (load_sideSel s m L.side Market.rawBasisLongOff Market.rawBasisShortOff
    M.rawBasisLong M.rawBasisShort (congrArg Market.rawBasisLong c.rm) (congrArg Market.rawBasisShort c.rm)) ?_
  have hact : (L.side != SIDE_FLAT && decide (L.rawBasis > 0)) = true := by
    simpa [UInt64.lt_iff_toNat_lt] using And.intro hs hr
  obtain ⟨eff, sA, n0, sB, n1, sC, hEffRun, hCm1, hCm2, hEffStep, hCm1S, hCm2S, _, mm, im⟩ :=
    openMargins hs hr hSp hE1 hDm hDi
  refine bind_totP eff ((congrFun (ite_eq_left hact) s).trans hEffRun) ?_
  have c := c.stackOnly f hEffStep.2.1
  refine bind_totP _ (fieldRun Market.markPrice c.rm)
    (bind_totP _ (fieldRun Market.minMm c.rm)
      (bind_totP _ (fieldRun Market.mmBps c.rm) ?_))
  refine bind_totP n0 hCm1 ?_
  have c := c.stackOnly f hCm1S.2.1
  refine bind_totP _ (fieldRun Market.imBps c.rm) ?_
  refine bind_totP n1 hCm2 ?_
  have c := c.stackOnly f hCm2S.2.1
  refine bind_totP _ (fieldRun PortfolioHeader.totalMm c.rh)
    (bind_totP _ (fieldRun PortfolioHeader.totalIm c.rh) ?_)
  generalize hNM : (if (L.side != SIDE_FLAT && decide (L.rawBasis > 0) && decide (n0 < M.minMm)) = true
    then M.minMm else n0) = nM
  generalize hNI : (if (L.side != SIDE_FLAT && decide (L.rawBasis > 0) && decide (n1 < M.minMm)) = true
    then M.minMm else n1) = nI
  have hnMv := mm _ hNM
  have hnIv := im _ hNI
  refine bind_totP _ (checkedAdd64_succeeds _ _ sC (by omega)) ?_
  refine bind_totP _ (checkedAdd64_succeeds _ _ sC (by omega)) ?_
  obtain ⟨s1, h1, -, c⟩ := ctx_set_PortfolioHeader_totalMm f c _
  obtain ⟨s2, h2, -, c⟩ := ctx_set_PortfolioHeader_totalIm f c _
  obtain ⟨s3, h3, -, c⟩ := ctx_set_Leg_cachedMm f c nM
  obtain ⟨s4, h4, -, c⟩ := ctx_set_Leg_cachedIm f c nI
  obtain ⟨s5, h5, -, c⟩ := ctx_set_Leg_lastRefreshSlot f c curSlot
  obtain ⟨s6, h6, -, c⟩ := ctx_set_Leg_bankruptMark f c 0
  refine bind_totP () h1 (bind_totP () h2 (bind_totP () h3 (bind_totP () h4 (bind_totP () h5 (bind_totP () h6 ?_)))))
  refine bind_totP _ (fieldRun Market.lastOracleSlot c.rm) ?_
  obtain ⟨s7, h7, -, c⟩ := ctx_set_Leg_postOracle f c (if (M.lastOracleSlot == curSlot) = true then 1 else 0)
  refine bind_totP () h7 ?_
  refine bind_totP _ (fieldRun Leg.lockedMm c.rl) ?_
  by_cases hA : L.lockedMm > nM
  · rw [ite_eq_left hA]
    have hsub := UInt64.toNat_sub_of_le _ _ (UInt64.le_of_lt hA)
    obtain ⟨s8, h8, -, c⟩ := ctx_set_Leg_lockedMm f c nM
    obtain ⟨r1, s9, h9, -, c⟩ := ctx_sub_PortfolioHeader_totalLockedMm f c (L.lockedMm - nM) (by
      show _ ≤ H.totalLockedMm.toNat
      omega)
    obtain ⟨r2, s10, h10, -, -⟩ := ctx_add_PortfolioHeader_capital f c (L.lockedMm - nM) (by
      show H.capital.toNat + _ < 2 ^ 64
      omega)
    exact bind_totP () h8 (bind_totP r1 h9 (bind_totP r2 h10 ⟨(), s10, rfl, trivial⟩))
  rw [ite_eq_right hA]
  by_cases hB : nM > L.lockedMm
  · rw [ite_eq_left hB]
    refine bind_totP _ (fieldRun PortfolioHeader.capital c.rh) ?_
    generalize hTU : (if nM - L.lockedMm < H.capital then nM - L.lockedMm else H.capital) = tu
    have htu : tu.toNat ≤ H.capital.toNat := hTU ▸ ld_le _ _
    by_cases hT : tu > 0
    · rw [ite_eq_left hT]
      obtain ⟨s8, h8, -, c⟩ := ctx_set_PortfolioHeader_capital f c (H.capital - tu)
      obtain ⟨r1, s9, h9, -, c⟩ := ctx_add_PortfolioHeader_totalLockedMm f c tu (by
        show H.totalLockedMm.toNat + _ < 2 ^ 64
        omega)
      obtain ⟨s10, h10, -, -⟩ := ctx_set_Leg_lockedMm f c (L.lockedMm + tu)
      exact bind_totP () h8 (bind_totP r1 h9 ⟨(), s10, h10, trivial⟩)
    · rw [ite_eq_right hT]
      exact ⟨(), s7, rfl, trivial⟩
  · rw [ite_eq_right hB]
    exact ⟨(), s7, rfl, trivial⟩

/-- Wind-down OI reduction of `closeSingleLegSide` (`⌊rawB·oi/r⌋`, snapping to `oi` when `rawB = r`). -/
def wdOiRed (oi r rawB : UInt64) : UInt64 :=
  if oi = 0 ∨ r = 0 then 0 else if rawB = r then oi
  else UInt64.ofNat (rawB.toNat * oi.toNat / r.toNat)

/-- `deriveAdlU64` value. -/
def wdAdl (oi r : UInt64) : UInt64 :=
  if r = 0 ∨ oi ≥ r then ADL_ONE else UInt64.ofNat (ADL_ONE.toNat * oi.toNat / r.toNat)

private theorem floor_run {a b d : UInt64} {s : SvmState} (room : MathSpecs.StackRoom s 8) (hd : d ≠ 0)
    (fit : a.toNat * b.toNat / d.toNat < 2 ^ 64) :
    ∃ t, LeanSVM.Math.mulDiv64 a b d s = .ok (UInt64.ofNat (a.toNat * b.toNat / d.toNat)) t ∧
      MemStackOr s t (fun _ => False) ∧ StackStep s t 8 := by
  obtain ⟨q, t, run, eq, _, stack, mem, _⟩ := mulDiv64_succeeds_full a b d s hd fit room
  have value : q = UInt64.ofNat _ := (UInt64.ofNat_toNat (x := q)).symm.trans (congrArg UInt64.ofNat eq)
  exact ⟨t, value ▸ run, memStackOr_false_of_stack mem, stack⟩

private theorem deriveAdl_run (oi r : UInt64) {s : SvmState} (room : MathSpecs.StackRoom s 8) :
    ∃ t, Core.Kernels.deriveAdlU64 oi r s = .ok (wdAdl oi r) t ∧ MemStackOr s t (fun _ => False) := by
  by_cases stop : r = 0 ∨ oi ≥ r
  · simp only [Core.Kernels.deriveAdlU64, wdAdl, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq, stop, ↓reduceIte]
    exact ⟨s, rfl, MemStackOr.refl _ _⟩
  have le := Nat.le_of_lt (Nat.lt_of_not_le (mt UInt64.le_iff_toNat_le.mpr (fun h => stop (Or.inr h))))
  have product := Nat.mul_le_mul_right ADL_ONE.toNat le
  rw [Nat.mul_comm oi.toNat ADL_ONE.toNat] at product
  obtain ⟨t, run, mem, _⟩ := floor_run room (fun h => stop (Or.inl h))
    (Nat.lt_of_le_of_lt (Nat.div_le_of_le_mul product) ADL_ONE.toNat_lt)
  exact ⟨t, by simpa [Core.Kernels.deriveAdlU64, wdAdl, stop] using run, mem⟩

private theorem oiRed_run (oi r rawB : UInt64) {s : SvmState} (room : MathSpecs.StackRoom s 8)
    (hr : rawB.toNat ≤ r.toNat) :
    ∃ t, (if oi == 0 || r == 0 then pure 0 else if rawB == r then pure oi
          else LeanSVM.Math.mulDiv64 rawB oi r) s = .ok (wdOiRed oi r rawB) t ∧
      MemStackOr s t (fun _ => False) ∧ StackStep s t 8 ∧ (wdOiRed oi r rawB).toNat ≤ oi.toNat := by
  simp only [wdOiRed, Bool.or_eq_true, beq_iff_eq]
  split
  · exact ⟨s, rfl, MemStackOr.refl _ _, StackStep.refl _ _, Nat.zero_le _⟩
  split
  · exact ⟨s, rfl, MemStackOr.refl _ _, StackStep.refl _ _, Nat.le_refl _⟩
  have bound := Nat.div_le_of_le_mul (Nat.mul_le_mul_right oi.toNat hr)
  have fit := Nat.lt_of_le_of_lt bound oi.toNat_lt
  obtain ⟨t, run, mem, stack⟩ := floor_run room (fun e => ‹¬ (oi = 0 ∨ r = 0)› (Or.inr e)) fit
  exact ⟨t, run, mem, stack, by simpa only [UInt64.toNat_ofNat', Nat.mod_eq_of_lt fit] using bound⟩

private abbrev MarketSetter (d m p lp off : Ptr) (update : Market → UInt64 → Market) :=
  ∀ {s0 s D M H L}, Ctx s0 s d m p lp D M H L → ∀ v, ∃ t, storeU64 m off v s = .ok () t ∧
    t.stackSp = s.stackSp ∧ Ctx s0 t d m p lp D (update M v) H L

/-- Wind-down `closeSingleLegSide` on one side, given that side's `Ctx`-preserving setters. -/
private theorem close_gen {d m p lp : Ptr} (f : Frame d m p lp) {s0 s : SvmState} {D : Dex} {M : Market}
    {H : PortfolioHeader} {L : Leg} {oiOff rawOff adlOff oi r : UInt64} {uOi uRaw uAdl : Market → UInt64 → Market}
    (c : Ctx s0 s d m p lp D M H L) (rawB : UInt64) (rOi : s.readU64 (m + oiOff) = oi)
    (rRaw : s.readU64 (m + rawOff) = r)
    (sOi : MarketSetter d m p lp oiOff uOi) (sRaw : MarketSetter d m p lp rawOff uRaw)
    (sAdl : MarketSetter d m p lp adlOff uAdl)
    (hSp : MathSpecs.StackRoom s 16) (hr : rawB.toNat ≤ r.toNat) :
    ∃ s', Core.Kernels.closeSingleLegSide m oiOff rawOff adlOff rawB true s = .ok () s' ∧
      Ctx s0 s' d m p lp D (uAdl (uRaw (uOi M (oi - wdOiRed oi r rawB)) (r - rawB))
        (wdAdl (oi - wdOiRed oi r rawB) (r - rawB))) H L := by
  obtain ⟨sA, hA, frA, stA, hle⟩ := oiRed_run oi r rawB (hSp.mono (by omega)) hr
  obtain ⟨s1, h1, sp1, c1⟩ := sOi (c.stackOnly f frA) (oi - wdOiRed oi r rawB)
  obtain ⟨s2, h2, sp2, c2⟩ := sRaw c1 (r - rawB)
  have hSp2 := (StackStep.room_after (need := 8) (k := 8) hSp stA).of_sp_eq (sp2.trans sp1)
  obtain ⟨sB, hB, frB⟩ := deriveAdl_run (oi - wdOiRed oi r rawB) (r - rawB) hSp2
  obtain ⟨s3, h3, -, c3⟩ := sAdl (c2.stackOnly f frB) _
  refine ⟨s3, ?_, c3⟩
  unfold Core.Kernels.closeSingleLegSide
  refine bind_step ((loadU64_ok_iff ..).mpr ⟨rOi.symm, rfl⟩) (bind_step ((loadU64_ok_iff ..).mpr ⟨rRaw.symm, rfl⟩) ?_)
  rw [ite_eq_right (by decide)]
  refine bind_step (checkedSub64_succeeds _ _ _ s hr) ?_
  by_cases flat : (oi == 0 || r == 0) = true
  all_goals simp only [flat, ↓reduceIte] at hA ⊢
  all_goals try apply HandlerStepAuto.step_if_bind
  all_goals exact bind_step hA (bind_step (checkedSub64_succeeds _ _ _ sA hle)
    (bind_step h1 (bind_step h2 (bind_step hB h3))))

/-- Market record after a wind-down `closeSingleLegSide` of `rawB` on `side`. -/
def closeWdM (M : Market) (side : UInt8) (rawB : UInt64) : Market :=
  if side = SIDE_LONG then
    { M with oiLong := M.oiLong - wdOiRed M.oiLong M.rawBasisLong rawB,
             rawBasisLong := M.rawBasisLong - rawB,
             adlLong := wdAdl (M.oiLong - wdOiRed M.oiLong M.rawBasisLong rawB)
               (M.rawBasisLong - rawB) }
  else
    { M with oiShort := M.oiShort - wdOiRed M.oiShort M.rawBasisShort rawB,
             rawBasisShort := M.rawBasisShort - rawB,
             adlShort := wdAdl (M.oiShort - wdOiRed M.oiShort M.rawBasisShort rawB)
               (M.rawBasisShort - rawB) }

private theorem close_wd_run {d m p lp : Ptr} (f : Frame d m p lp) {s0 s : SvmState}
    {D : Dex} {M : Market} {H : PortfolioHeader} {L : Leg}
    (c : Ctx s0 s d m p lp D M H L) (side : UInt8) (rawB : UInt64)
    (hSp : MathSpecs.StackRoom s 16)
    (hr : rawB.toNat ≤ (if side = SIDE_LONG then M.rawBasisLong else M.rawBasisShort).toNat) :
    ∃ s', (if side == SIDE_LONG then
        Core.Kernels.closeSingleLegSide m Market.oiLongOff Market.rawBasisLongOff Market.adlLongOff rawB true
      else
        Core.Kernels.closeSingleLegSide m Market.oiShortOff Market.rawBasisShortOff Market.adlShortOff rawB true) s
        = .ok () s' ∧ StackStep s s' 16 ∧ Ctx s0 s' d m p lp D (closeWdM M side rawB) H L := by
  by_cases hl : side = SIDE_LONG
  all_goals simp only [closeWdM, beq_iff_eq, hl, ↓reduceIte] at hr ⊢
  · obtain ⟨t, run, post⟩ := close_gen f c rawB (congrArg Market.oiLong c.rm) (congrArg Market.rawBasisLong c.rm)
      (ctx_set_Market_oiLong f) (ctx_set_Market_rawBasisLong f) (ctx_set_Market_adlLong f) hSp hr
    exact ⟨t, run, TypedLiqPhases.closeSingleLegSide_stack _ _ _ _ _ _ hSp run, post⟩
  · obtain ⟨t, run, post⟩ := close_gen f c rawB (congrArg Market.oiShort c.rm) (congrArg Market.rawBasisShort c.rm)
      (ctx_set_Market_oiShort f) (ctx_set_Market_rawBasisShort f) (ctx_set_Market_adlShort f) hSp hr
    exact ⟨t, run, TypedLiqPhases.closeSingleLegSide_stack _ _ _ _ _ _ hSp run, post⟩

private theorem realizeWinner_winddown (d m p : Ptr) (pp : UInt64) (s : SvmState) {M : Market}
    (hM : Market.read s m = M) (hSt : M.status = STATUS_WINDDOWN) :
    Core.Kernels.realizeWinnerPnl d m p pp s = .ok pp s := by
  have hst : (s.readU8 (m + Market.statusOff) != STATUS_ACTIVE) = true := by
    rw [show s.readU8 (m + Market.statusOff) = _ from (congrArg Market.status hM).trans hSt]
    decide
  unfold Core.Kernels.realizeWinnerPnl
  by_cases hp : pp = 0
  · subst hp
    rfl
  have hp' : ¬ (pp == 0) = true := by simpa using hp
  svm_fwd

/-- Portfolio header after `syncLegMargins` refreshes leg `L` to margins `nM`/`nI`. -/
@[reducible] private def syncH (H : PortfolioHeader) (L : Leg) (nM nI : UInt64) : PortfolioHeader :=
  { H with totalMm := (if H.totalMm ≥ L.cachedMm then H.totalMm - L.cachedMm else 0) + nM
           totalIm := (if H.totalIm ≥ L.cachedIm then H.totalIm - L.cachedIm else 0) + nI
           capital := (lockRebal L.lockedMm nM H.capital H.totalLockedMm).2.1
           totalLockedMm := (lockRebal L.lockedMm nM H.capital H.totalLockedMm).2.2 }

/-- Leg after `syncLegMargins` refreshes it to margins `nM`/`nI` at `curSlot`. -/
@[reducible] private def syncL (L : Leg) (los : UInt64) (H : PortfolioHeader) (curSlot nM nI : UInt64) : Leg :=
  { L with cachedMm := nM, cachedIm := nI, lastRefreshSlot := curSlot, bankruptMark := 0
           postOracle := (if (los == curSlot) = true then 1 else 0)
           lockedMm := (lockRebal L.lockedMm nM H.capital H.totalLockedMm).1 }

open Core.Kernels in
/-- The settle tail `finK` (stamp `entryK`, wind-down winner realization, store `posPnl`, margin sync). -/
private theorem finK_win {d m p : Ptr} (pf : PFrame d m p) {i : UInt64} (hi : i.toNat < 8) (curSlot kS pp : UInt64)
    {s0 s : SvmState} {D : Dex} {M : Market} {H : PortfolioHeader} {L : Leg}
    (c : Ctx s0 s d m p (legPtrAt p i) D M H L) (hSp : MathSpecs.StackRoom s 40) (hSt : M.status = STATUS_WINDDOWN)
    (hs : L.side ≠ SIDE_FLAT) (hr : 0 < L.rawBasis.toNat) (hF : SyncFits L M H) :
    ∃ (s' : SvmState) (nM nI : UInt64), finK d m p i curSlot kS pp 0 s = .ok 0 s' ∧
      nM.toNat = newMarginNat L M M.mmBps ∧ nI.toNat = newMarginNat L M M.imBps ∧
      Ctx s0 s' d m p (legPtrAt p i) D M (syncH H L nM nI)
        (syncL { { L with entryK := kS } with posPnl := pp } M.lastOracleSlot H curSlot nM nI) ∧
      LockFacts L.lockedMm nM H.capital H.totalLockedMm := by
  have f := pf.leg hi
  obtain ⟨s1, h1, sp1, c1⟩ := ctx_set_Leg_entryK f c kS
  obtain ⟨s2, h2, sp2, c2⟩ := ctx_set_Leg_posPnl f c1 pp
  have room := hSp.of_sp_eq (sp2.trans sp1)
  obtain ⟨_, s', hrun, -⟩ := sync_act pf hi curSlot c2 room hs hr hF
  obtain ⟨nM, nI, a1, a2, cs, hLF, _⟩ := syncLegMargins_spec pf hi curSlot s2 s' c2.rd c2.rm c2.rh c2.rl room hrun
  exact ⟨s', nM, nI, bind_step h1 (bind_step (realizeWinner_winddown d m p pp s1 c1.rm hSt)
    (bind_step h2 (bind_step hrun rfl))), a1, a2, c2.trans cs, hLF⟩

private theorem mulDiv64Sat_ok (a b d : UInt64) (s : SvmState) (hd : d ≠ 0) (hSp : MathSpecs.StackRoom s 8) :
    ∃ q s', Core.Kernels.mulDiv64Sat a b d s = .ok q s' := by
  unfold Core.Kernels.mulDiv64Sat
  by_cases hc : Core.Kernels.mulHi64 a b ≥ d
  · exact ⟨_, s, (congrFun (ite_eq_left hc) s).trans rfl⟩
  obtain ⟨q, s', h, -⟩ := mulDiv64_succeeds_full a b d s hd
    (Core.Kernels.Specs.mulHi_lt (by simpa using hc)) hSp
  exact ⟨q, s', (congrFun (ite_eq_right hc) s).trans h⟩

/-- The side's `kSide` seen by a leg. -/
def kSideOf (L : Leg) (M : Market) : UInt64 := if L.side = SIDE_LONG then M.kLong else M.kShort

/-- Raw (saturating) gain `⌊rawBasis · (kSide - entryK) / (POS_SCALE·K_SCALE)⌋` of a winning leg. -/
def winRawGain (L : Leg) (M : Market) : UInt64 :=
  UInt64.ofNat (min (2 ^ 64 - 1) (L.rawBasis.toNat * (kSideOf L M - L.entryK).toNat /
    (POS_SCALE * K_SCALE).toNat))

/-- Saturated gain credited to `posPnl` and `totalPosPnl` (`0` when `entryK = kSide`). -/
def winGain (L : Leg) (M : Market) : UInt64 :=
  if kSideOf L M > L.entryK then Core.Kernels.satAddGain (winRawGain L M) L.posPnl M.totalPosPnl else 0

private theorem SyncFits.totPnl {L : Leg} {M : Market} {H : PortfolioHeader} (h : SyncFits L M H) (v : UInt64) :
    SyncFits L { M with totalPosPnl := v } H := h

private theorem newMarginNat_totPnl (L : Leg) (M : Market) (v bps : UInt64) :
    newMarginNat L { M with totalPosPnl := v } bps = newMarginNat L M bps := rfl

open Core.Kernels in
/-- `settleAndRefreshLeg` (wind-down) on a non-losing open leg credits `winGain`, then refreshes its margins. -/
private theorem settle_win {d m p : Ptr} (pf : PFrame d m p) {i : UInt64} (hi : i.toNat < 8) (curSlot : UInt64)
    {s0 s : SvmState} {D : Dex} {M : Market} {H : PortfolioHeader} {L : Leg}
    (c : Ctx s0 s d m p (legPtrAt p i) D M H L) (hSp : MathSpecs.StackRoom s 48) (hSt : M.status = STATUS_WINDDOWN)
    (hs : L.side ≠ SIDE_FLAT) (hr : 0 < L.rawBasis.toNat) (hk : L.entryK ≤ kSideOf L M) (hF : SyncFits L M H) :
    ∃ (b : UInt64) (s' : SvmState), settleAndRefreshLeg d m p i curSlot true s = .ok b s' ∧ b = 0 ∧
      ∃ nM nI : UInt64, nM.toNat = newMarginNat L M M.mmBps ∧ nI.toNat = newMarginNat L M M.imBps ∧
      Ctx s0 s' d m p (legPtrAt p i) D { M with totalPosPnl := M.totalPosPnl + winGain L M } (syncH H L nM nI)
        (syncL { { L with entryK := kSideOf L M } with posPnl := L.posPnl + winGain L M } M.lastOracleSlot H curSlot
          nM nI) ∧
      LockFacts L.lockedMm nM H.capital H.totalLockedMm := by
  have f := pf.leg hi
  unfold settleAndRefreshLeg
  refine bind_totQ _ (fieldRun Leg.side c.rl)
    (bind_totQ _ (fieldRun Leg.rawBasis c.rl)
      (bind_totQ _ (fieldRun Leg.posPnl c.rl) ?_))
  rw [ite_eq_left (by simpa [UInt64.lt_iff_toNat_lt] using And.intro hs hr)]
  refine bind_totQ (kSideOf L M) (load_sideSel s m L.side Market.kLongOff Market.kShortOff M.kLong M.kShort
    (congrArg Market.kLong c.rm) (congrArg Market.kShort c.rm)) ?_
  refine bind_totQ _ (fieldRun Leg.entryK c.rl) ?_
  by_cases hg : kSideOf L M > L.entryK
  · rw [ite_eq_left hg]
    obtain ⟨rg, sA, hrg⟩ := mulDiv64Sat_ok L.rawBasis (kSideOf L M - L.entryK) (POS_SCALE * K_SCALE) s
      (by decide) (hSp.mono (by omega))
    obtain ⟨hrgv, hrgS⟩ := mulDiv64Sat_spec (by decide) (hSp.mono (by omega)) hrg
    have cA := c.stackOnly f hrgS.2.1
    obtain ⟨pn, sB, hcs⟩ : ∃ r t, creditSatGain m L.posPnl rg sA = .ok r t := ⟨_, _, rfl⟩
    obtain ⟨rfl, spB, -, cB⟩ := creditSatGain_spec f _ _ _ _ _ cA.rd cA.rm cA.rh cA.rl hcs
    have hwin : winGain L M = satAddGain rg L.posPnl M.totalPosPnl := by
      rw [winGain, ite_eq_left hg, winRawGain, ← hrgv, UInt64.ofNat_toNat]
    rw [hwin]
    refine bind_totQ rg hrg (bind_totQ _ hcs ?_)
    have hSpB := (StackStep.room_after (need := 40) (k := 8) (hSp.mono (by omega)) hrgS.1).of_sp_eq spB
    obtain ⟨s', nM, nI, hfin, a1, a2, cs, hLF⟩ := finK_win pf hi curSlot (kSideOf L M) _ (cA.trans cB) hSpB hSt
      hs hr (hF.totPnl _)
    exact ⟨0, s', hfin, rfl, nM, nI, a1.trans (newMarginNat_totPnl ..), a2.trans (newMarginNat_totPnl ..), cs, hLF⟩
  · rw [ite_eq_right hg, ite_eq_right (UInt64.not_lt.mpr hk)]
    obtain ⟨s', nM, nI, hfin, a1, a2, cs, hLF⟩ := finK_win pf hi curSlot (kSideOf L M) L.posPnl c
      (hSp.mono (by omega)) hSt hs hr hF
    have hw0 : winGain L M = 0 := by rw [winGain, ite_eq_right hg]
    rw [hw0, UInt64.add_zero, UInt64.add_zero]
    exact ⟨0, s', hfin, rfl, nM, nI, a1, a2, cs, hLF⟩

/-- The leg record after `ClearDeadLeg` flattens it and the flat margin sync runs (`lk` = its `lockedMm`). -/
def flatLeg (L : Leg) (curSlot : UInt64) (M : Market) (lk : UInt64) : Leg :=
  { { { L with side := SIDE_FLAT } with rawBasis := 0 } with
    cachedMm := 0, cachedIm := 0, lastRefreshSlot := curSlot, bankruptMark := 0
    postOracle := (if (M.lastOracleSlot == curSlot) = true then 1 else 0)
    lockedMm := lk }

private theorem closeWdM_fields (M : Market) (side : UInt8) (rawB : UInt64) :
    let after := closeWdM M side rawB
    after.minMm = M.minMm ∧ after.lastOracleSlot = M.lastOracleSlot ∧ after.activeLegs = M.activeLegs := by
  unfold closeWdM
  split <;> exact ⟨rfl, rfl, rfl⟩

private theorem newMarginNat_ge_minMm (L : Leg) (M : Market) (bps : UInt64) (hs : L.side ≠ SIDE_FLAT)
    (hr : 0 < L.rawBasis.toNat) : M.minMm.toNat ≤ newMarginNat L M bps := by
  unfold newMarginNat
  dsimp only
  generalize marginAdlFloorNat _ _ _ _ _ _ = margin
  split
  · exact Nat.le_refl _
  · rename_i below
    exact Nat.le_of_not_lt fun lt => below ⟨⟨hs, hr⟩, lt⟩

/-- The header after the settle refresh (`nM`/`nI`) and the flat refresh (`0`/`0`) of the same leg. -/
private theorem hdr_final' (H : PortfolioHeader) (L : Leg) (los slot nM nI : UInt64)
    (hMm : (if H.totalMm ≥ L.cachedMm then H.totalMm - L.cachedMm else 0).toNat + nM.toNat < 2 ^ 64)
    (hIm : (if H.totalIm ≥ L.cachedIm then H.totalIm - L.cachedIm else 0).toNat + nI.toNat < 2 ^ 64)
    (hlock : L.lockedMm.toNat ≤ H.totalLockedMm.toNat) (hcap : H.capital.toNat + H.totalLockedMm.toNat < 2 ^ 64)
    (hLF1 : LockFacts L.lockedMm nM H.capital H.totalLockedMm)
    (hLF2 : LockFacts (syncL L los H slot nM nI).lockedMm 0 (syncH H L nM nI).capital
      (syncH H L nM nI).totalLockedMm) :
    syncH (syncH H L nM nI) (syncL L los H slot nM nI) 0 0 =
    { H with totalMm := if H.totalMm ≥ L.cachedMm then H.totalMm - L.cachedMm else 0
             totalIm := if H.totalIm ≥ L.cachedIm then H.totalIm - L.cachedIm else 0
             capital := H.capital + L.lockedMm
             totalLockedMm := H.totalLockedMm - L.lockedMm } := by
  unfold LockFacts at hLF1 hLF2
  unfold syncH syncL at hLF2 ⊢
  dsimp only at hLF2 ⊢
  generalize lockRebal L.lockedMm nM H.capital H.totalLockedMm = R at hLF1 hLF2 ⊢
  obtain ⟨f1, f2⟩ := hLF1
  obtain ⟨g1, g2⟩ := hLF2
  simp only [lockRebal_zero_fst, UInt64.toNat_zero] at g2
  have := u64_add_toNat_noWrap (a := H.capital) (b := L.lockedMm) (by omega)
  have := u64_sub_toNat (x := H.totalLockedMm) (y := L.lockedMm) (by omega)
  have eCap : (lockRebal R.1 0 R.2.1 R.2.2).2.1 = H.capital + L.lockedMm := UInt64.toNat_inj.mp (by omega)
  have eTlm : (lockRebal R.1 0 R.2.1 R.2.2).2.2 = H.totalLockedMm - L.lockedMm := UInt64.toNat_inj.mp (by omega)
  simp only [tot_back _ nM (by omega), tot_back _ nI (by omega), UInt64.add_zero, eCap, eTlm]

section Transactions

variable (c : Chain) (pid dexKey mktKey pflKey : Pubkey) (d m f : ChainAcct)

local notation "dexBefore" => Dex.readBytes d.data
local notation "marketBefore" => Market.readBytes m.data
local notation "headerBefore" => PortfolioHeader.readBytes f.data
local notation "slotBefore" => portfolioLayout.readSlotBytes f.data

local notation "exitMetas" => op17Metas dexKey mktKey pflKey
local notation "serialized" ix:arg => serializeTx c exitMetas [] ix pid

local notation "payout" i:arg =>
  UInt64.toNat (Leg.posPnl (slotBefore (UInt64.toNat i))) * UInt64.toNat (Market.resolvedNum marketBefore) /
    UInt64.toNat (Market.resolvedDen marketBefore)

local notation "remainingPool" paid:arg => Market.realizedPool marketBefore - paid

theorem op17_claimResolved_final_sweep
    (bounds : AgaveTxBounds c exitMetas [] op17Ix)
    (distinct : [dexKey, mktKey, pflKey].Nodup)
    (hd : c.accts dexKey = some d) (hm : c.accts mktKey = some m)
    (hf : c.accts pflKey = some f)
    (owner : d.owner = pid ∧ m.owner = pid ∧ f.owner = pid)
    (size : d.data.size = Dex.size.toNat ∧ m.data.size = Market.size.toNat ∧
      f.data.size = portfolioLayout.totalSize.toNat)
    (magic : (dexBefore).magic = MAGIC_DEX ∧ (marketBefore).magic = MAGIC_MARKET ∧
      (headerBefore).magic = MAGIC_PORTFOLIO)
    (linked : (marketBefore).dex = dexKey ∧ (headerBefore).dex = dexKey)
    (resolved : (marketBefore).status = STATUS_RESOLVED)
    (idx : UInt64) (idxLt : idx.toNat < 8)
    (first : ∀ j < idx.toNat, let l := slotBefore j
      l.active = 0 ∨ l.marketId ≠ (marketBefore).marketId)
    (target : let l := (slotBefore idx.toNat)
      l.active ≠ 0 ∧ l.marketId = (marketBefore).marketId ∧ l.market = mktKey ∧
        l.side = SIDE_FLAT ∧ l.rawBasis = 0 ∧ 0 < l.posPnl.toNat)
    (den : (marketBefore).resolvedDen ≠ 0)
    (payFits : (payout idx) < 2 ^ 64)
    (payPool : (payout idx) ≤ (marketBefore).realizedPool.toNat)
    (payResidual : (payout idx) ≤ (dexBefore).totalResidual.toNat)
    (capFits : (headerBefore).capital.toNat + (payout idx) < 2 ^ 64)
    (totalCapFits : (dexBefore).totalCapital.toNat + (payout idx) < 2 ^ 64)
    (final : (slotBefore idx.toNat).posPnl = (marketBefore).totalPosPnl)
    (poolBacked : (marketBefore).realizedPool.toNat ≤ (dexBefore).totalResidual.toNat)
    (insAuth : (marketBefore).insuranceAuth ≠ Pubkey.zero)
    (bufAuth : (marketBefore).bufferAuth ≠ Pubkey.zero)
    (insFits : (marketBefore).insurance.toNat + (remainingPool (UInt64.ofNat (payout idx))).toNat < 2 ^ 64)
    (totInsFits : (dexBefore).totalInsurance.toNat + (remainingPool (UInt64.ofNat (payout idx))).toNat < 2 ^ 64) :
    ∃ t,
      Core.TradeAndLiqOps.handleClaimResolved ACC_MEM_LO (serialized op17Ix) = .ok () t ∧
      Core.dispatch ACC_MEM_LO (serialized op17Ix) = .ok () t ∧
      let post := commitTx c exitMetas [] t
      let pay : UInt64 := UInt64.ofNat (payout idx)
      (∃ d' m' f', post.accts dexKey = some d' ∧ post.accts mktKey = some m' ∧
        post.accts pflKey = some f' ∧
        d'.owner = pid ∧ m'.owner = pid ∧ f'.owner = pid ∧
        d'.data.size = d.data.size ∧ m'.data.size = m.data.size ∧ f'.data.size = f.data.size ∧
        Dex.readBytes d'.data = { dexBefore with
          totalResidual := ((dexBefore).totalResidual - pay) - (remainingPool pay)
          totalCapital := (dexBefore).totalCapital + pay
          totalInsurance := (dexBefore).totalInsurance + (remainingPool pay) } ∧
        Market.readBytes m'.data = { marketBefore with
          realizedPool := 0, totalPosPnl := 0
          insurance := (marketBefore).insurance + (remainingPool pay)
          insFronted := 0 } ∧
        PortfolioHeader.readBytes f'.data = { headerBefore with
          capital := (headerBefore).capital + pay } ∧
        portfolioLayout.readSlotBytes f'.data idx.toNat =
          (if (slotBefore idx.toNat).lockedMm = 0
            then Core.Kernels.Specs.zeroLeg
            else { (slotBefore idx.toNat) with posPnl := 0 }) ∧
        (∀ j, j < 8 → j ≠ idx.toNat →
          portfolioLayout.readSlotBytes f'.data j = slotBefore j)) ∧
      ∀ key, key ≠ dexKey → key ≠ mktKey → key ≠ pflKey → post.accts key = c.accts key := by
  obtain ⟨pf, checks, rd, epi⟩ := bnd_facts (pid := pid) bounds distinct hd hm hf owner size magic linked
    idxLt first ⟨target.1, target.2.1, target.2.2.1⟩
  have room : MathSpecs.StackRoom (bnd pid bounds distinct).sPre 8 :=
    show 8 ≤ STACK_MEM_HI.toNat ∧ STACK_MEM_HI.toNat ≤ STACK_MEM_HI.toNat by decide
  obtain ⟨s1, runQ, fr1, _⟩ := floor_run room den payFits
  have hq : (UInt64.ofNat (payout idx)).toNat = payout idx := Nat.mod_eq_of_lt payFits
  obtain ⟨⟨rD, rM, rH, rL1, _⟩, _⟩ := rd s1 fr1
  obtain ⟨pre, scan⟩ := rd _ (MemStackOr.refl _ _)
  have hcond : ¬ (((marketBefore).resolvedDen == 0 || (slotBefore idx.toNat).posPnl == 0) = true) := by
    simpa only [Bool.or_eq_true, beq_iff_eq, den, false_or] using
      (UInt64.pos_iff_ne_zero.mp (show (slotBefore idx.toNat).posPnl > 0 from target.2.2.2.2.2))
  generalize Dex.readBytes d.data = D0 at *
  generalize Market.readBytes m.data = M0 at *
  generalize PortfolioHeader.readBytes f.data = H0 at *
  generalize portfolioLayout.readSlotBytes f.data idx.toNat = L0 at *
  subst rD rM rH rL1
  obtain ⟨s7, run, hD7, hM7, hH7, hL7, -, wall7⟩ := op17_before_sweep pf idxLt _ _ target.2.2.2.2.2
    (hq.symm ▸ payPool) (hq.symm ▸ payResidual) (hq.symm ▸ capFits) (hq.symm ▸ totalCapFits)
    (Nat.le_of_eq (congrArg UInt64.toNat final)) target.1 target.2.2.2.1 target.2.2.2.2.1
  have hsubR := UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (hq.symm ▸ payPool))
  have hsubRes := UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (hq.symm ▸ payResidual))
  obtain ⟨_, t, hsw, c8⟩ := sweep_run (pf.leg idxLt) hD7 hM7 (final ▸ UInt64.sub_self _) resolved insAuth bufAuth (by
    dsimp only
    omega) insFits totInsFits
  have hrun : Core.TradeAndLiqOps.handleClaimResolved ACC_MEM_LO (bnd pid bounds distinct).sPre = .ok () t := by
    unfold Core.TradeAndLiqOps.handleClaimResolved
    refine bind_step (dexMarketPortfolio_unpack _ rfl rfl rfl) ?_
    refine checks _ _ ?_
    refine bind_step (fieldRun Market.status pre.rm)
      (bind_step (guard (beq_iff_eq.mpr resolved)) ?_)
    refine scan _ _ ?_
    refine bind_step (guard ((Bool.and_eq_true _ _).mpr ⟨beq_iff_eq.mpr target.2.2.2.1,
      beq_iff_eq.mpr target.2.2.2.2.1⟩)) ?_
    refine bind_step (fieldRun Leg.posPnl pre.rl) ?_
    refine bind_step (fieldRun Market.resolvedNum pre.rm) ?_
    refine bind_step (fieldRun Market.resolvedDen pre.rm) ?_
    rw [ite_eq_right hcond]
    exact bind_step runQ (run _ hsw)
  have dispatch := (route_serialized bounds (by decide)).trans hrun
  refine ⟨t, hrun, dispatch, ?_⟩
  obtain ⟨⟨d', m', f', hd', hm', hf', o1, o2, o3, z1, z2, z3, eD, eM, eH, eL, eO⟩, keys⟩ :=
    epi s1 t dispatch fr1 (wall7.trans_same (op17_wall_of_ctx (pf.leg idxLt) c8))
  refine ⟨⟨d', m', f', hd', hm', hf', o1, o2, o3, z1, z2, z3, eD.trans c8.rd, ?_, eH.trans (c8.rh.trans hH7),
    eL.trans (c8.rl.trans hL7), eO⟩, keys⟩
  rw [eM, c8.rm, final, UInt64.sub_self]

theorem op13_clearDeadLeg_winddown_nonzero_oi
    (bounds : AgaveTxBounds c exitMetas [] clearDeadIx)
    (distinct : [dexKey, mktKey, pflKey].Nodup)
    (hd : c.accts dexKey = some d) (hm : c.accts mktKey = some m)
    (hf : c.accts pflKey = some f)
    (owner : d.owner = pid ∧ m.owner = pid ∧ f.owner = pid)
    (size : d.data.size = Dex.size.toNat ∧ m.data.size = Market.size.toNat ∧
      f.data.size = portfolioLayout.totalSize.toNat)
    (magic : (dexBefore).magic = MAGIC_DEX ∧ (marketBefore).magic = MAGIC_MARKET ∧
      (headerBefore).magic = MAGIC_PORTFOLIO)
    (linked : (marketBefore).dex = dexKey ∧ (headerBefore).dex = dexKey)
    (winddown : (marketBefore).status = STATUS_WINDDOWN)
    (_stale : (marketBefore).lastOracleSlot.toNat + (marketBefore).maxStaleness.toNat < c.slot.toNat)
    (idx : UInt64) (idxLt : idx.toNat < 8)
    (first : ∀ j < idx.toNat, let l := slotBefore j
      l.active = 0 ∨ l.marketId ≠ (marketBefore).marketId)
    (target : let l := slotBefore idx.toNat
      l.active ≠ 0 ∧ l.marketId = (marketBefore).marketId ∧ l.market = mktKey ∧
        l.side ≠ SIDE_FLAT ∧ 0 < l.rawBasis.toNat)
    (_liveOi : let l := slotBefore idx.toNat
      0 < (if l.side = SIDE_LONG then (marketBefore).oiLong
        else (marketBefore).oiShort).toNat)
    (notLosing : let l := slotBefore idx.toNat
      l.entryK ≤ kSideOf l marketBefore)
    (rawFits : let l := slotBefore idx.toNat
      l.rawBasis.toNat ≤ (if l.side = SIDE_LONG then (marketBefore).rawBasisLong
        else (marketBefore).rawBasisShort).toNat)
    (legsLeft : 0 < (marketBefore).activeLegs.toNat)
    (marginFits : let l := slotBefore idx.toNat
      let M := marketBefore
      let h := headerBefore
      notionalOf l M < 2 ^ 64 ∧
      reqOf l M M.mmBps < 2 ^ 64 ∧
      reqOf l M M.mmBps + dustOf l M < 2 ^ 64 ∧
      reqOf l M M.imBps < 2 ^ 64 ∧
      reqOf l M M.imBps + dustOf l M < 2 ^ 64 ∧
      (if h.totalMm ≥ l.cachedMm then h.totalMm - l.cachedMm else 0).toNat +
        newMarginNat l M M.mmBps < 2 ^ 64 ∧
      (if h.totalIm ≥ l.cachedIm then h.totalIm - l.cachedIm else 0).toNat +
        newMarginNat l M M.imBps < 2 ^ 64)
    (lockFits : (slotBefore idx.toNat).lockedMm.toNat ≤ (headerBefore).totalLockedMm.toNat)
    (capFits : (headerBefore).capital.toNat + (headerBefore).totalLockedMm.toNat < 2 ^ 64) :
    ∃ t,
      Core.TradeAndLiqOps.handleClearDeadLeg ACC_MEM_LO (serialized clearDeadIx) = .ok () t ∧
      Core.dispatch ACC_MEM_LO (serialized clearDeadIx) = .ok () t ∧
      let post := commitTx c exitMetas [] t
      let l := slotBefore idx.toNat
      let h := headerBefore
      (∃ d' m' f', post.accts dexKey = some d' ∧ post.accts mktKey = some m' ∧
        post.accts pflKey = some f' ∧
        d'.owner = pid ∧ m'.owner = pid ∧ f'.owner = pid ∧
        d'.data.size = d.data.size ∧ m'.data.size = m.data.size ∧ f'.data.size = f.data.size ∧
        Dex.readBytes d'.data = dexBefore ∧
        Market.readBytes m'.data =
          { closeWdM { marketBefore with
              totalPosPnl := (marketBefore).totalPosPnl + winGain l marketBefore }
              l.side l.rawBasis with
            activeLegs := (marketBefore).activeLegs - 1 } ∧
        PortfolioHeader.readBytes f'.data =
          { h with totalMm := if h.totalMm ≥ l.cachedMm then h.totalMm - l.cachedMm else 0
                   totalIm := if h.totalIm ≥ l.cachedIm then h.totalIm - l.cachedIm else 0
                   capital := h.capital + l.lockedMm
                   totalLockedMm := h.totalLockedMm - l.lockedMm } ∧
        (l.posPnl + winGain l marketBefore = 0 →
          portfolioLayout.readSlotBytes f'.data idx.toNat = Core.Kernels.Specs.zeroLeg) ∧
        (l.posPnl + winGain l marketBefore ≠ 0 →
          portfolioLayout.readSlotBytes f'.data idx.toNat =
            flatLeg { { l with entryK := kSideOf l marketBefore } with
              posPnl := l.posPnl + winGain l marketBefore } c.slot
              marketBefore 0) ∧
        (∀ j, j < 8 → j ≠ idx.toNat →
          portfolioLayout.readSlotBytes f'.data j = slotBefore j)) ∧
      ∀ key, key ≠ dexKey → key ≠ mktKey → key ≠ pflKey → post.accts key = c.accts key := by
  obtain ⟨pf, checks, rd, epi⟩ := bnd_facts (pid := pid) bounds distinct hd hm hf owner size magic linked
    idxLt first ⟨target.1, target.2.1, target.2.2.1⟩
  obtain ⟨clk, clock, clockFrame, hspv⟩ := clock_sample (bnd pid bounds distinct)
  obtain ⟨pre, _⟩ := rd _ (MemStackOr.refl _ _)
  obtain ⟨c0, scan⟩ := rd clk clockFrame
  have room : MathSpecs.StackRoom clk 112 := by
    unfold MathSpecs.StackRoom
    rw [hspv]
    decide
  have f0 := pf.leg idxLt
  generalize hL0 : portfolioLayout.readSlotBytes f.data idx.toNat = L0 at *
  generalize hM0 : Market.readBytes m.data = M0 at *
  generalize hH0 : PortfolioHeader.readBytes f.data = H0 at *
  generalize hD0 : Dex.readBytes d.data = D0 at *
  obtain ⟨hE1, hQm, hDm, hQi, hDi, hMmN, hImN⟩ := marginFits
  obtain ⟨_, sa, hsettle, rfl, nM, nI, a1, a2, cs, lf1⟩ := settle_win pf idxLt c.slot c0 (room.mono (by omega))
    winddown target.2.2.2.1 target.2.2.2.2 notLosing ⟨hE1, hQm, hDm, hQi, hDi, hMmN, hImN, lockFits, capFits⟩
  have hSpA := StackStep.room_after (need := 56) (k := 8 + (8 + 40)) room
    (Percolator.Verify.TypedLiqMode1.settle_keeps pf idxLt c.slot true (room.mono (by omega)) hsettle).2
  have c1 := (Ctx.init (s := sa)).cc cs.rd cs.rm cs.rh cs.rl
  have hmin1 := newMarginNat_ge_minMm L0 M0 M0.mmBps target.2.2.2.1 target.2.2.2.2
  have hmin2 := newMarginNat_ge_minMm L0 M0 M0.imBps target.2.2.2.1 target.2.2.2.2
  have hb1 := tot_back (if H0.totalMm ≥ L0.cachedMm then H0.totalMm - L0.cachedMm else 0) nM (by omega)
  have hb2 := tot_back (if H0.totalIm ≥ L0.cachedIm then H0.totalIm - L0.cachedIm else 0) nI (by omega)
  obtain ⟨locked, capital⟩ := lf1
  have ⟨sameMin, sameSlot, sameCount⟩ := closeWdM_fields
    { M0 with totalPosPnl := M0.totalPosPnl + winGain L0 M0 } L0.side L0.rawBasis
  obtain ⟨s1, h1, sp1, c2⟩ := close_wd_run f0 c1 L0.side L0.rawBasis (hSpA.mono (by omega)) rawFits
  obtain ⟨s2, h2, sp2, c2⟩ := ctx_set_Leg_side f0 c2 SIDE_FLAT
  obtain ⟨s3, h3, sp3, c2⟩ := ctx_set_Leg_rawBasis f0 c2 0
  obtain ⟨_, s4, h4, sp4, c2⟩ := ctx_sub_Market_activeLegs f0 c2 1 (sameCount.symm ▸ legsLeft)
  have hSp5 := (StackStep.room_after (need := 40) (k := 16) hSpA sp1).of_sp_eq (sp4.trans (sp3.trans sp2))
  obtain ⟨s5, _, _, hrun5, _, _, _, hflat, cs5, hLF2⟩ := by
    apply sync_run pf idxLt c.slot c2 hSp5 (Or.inl rfl)
    all_goals simp only [sameMin, hb1, hb2]
    all_goals omega
  obtain ⟨rfl, rfl⟩ := hflat rfl
  obtain ⟨s6, h6⟩ := op17_freeLeg_total _ idx s5
  obtain ⟨w7, z7, nz7, -, hh7, dd7, mm7⟩ := freeLegIfEmpty_spec pf idx idxLt _ s6 h6
  let b := bnd pid bounds distinct
  have full7 : MemStackOr s5 s6 (Op17Wall (b.dataPtr 0) (b.dataPtr 1) (b.dataPtr 2) (legPtrAt (b.dataPtr 2) idx)) :=
    MemStackOr.weaken (fun _ ⟨g, hg, hx⟩ => by
      cases List.mem_singleton.mp hg
      exact Or.inr (Or.inr (Or.inr (by simpa only [inFieldSpan, u64_add_0] using hx)))) w7
  have hrun : Core.TradeAndLiqOps.handleClearDeadLeg ACC_MEM_LO (bnd pid bounds distinct).sPre = .ok () s6 := by
    unfold Core.TradeAndLiqOps.handleClearDeadLeg
    refine bind_step (dexMarketPortfolio_unpack _ rfl rfl rfl) ?_
    refine checks _ _ ?_
    refine bind_step (fieldRun Market.status pre.rm) ?_
    refine bind_step (guard ((Bool.or_eq_true _ _).mpr (Or.inr (beq_iff_eq.mpr winddown)))) (bind_step clock ?_)
    refine scan _ _ ?_
    refine bind_step (guard ((Bool.and_eq_true _ _).mpr ⟨bne_iff_ne.mpr target.2.2.2.1,
      decide_eq_true (UInt64.lt_iff_toNat_lt.mpr target.2.2.2.2)⟩)) ?_
    refine bind_step hsettle ?_
    rw [ite_eq_right (show ¬ ((0 : UInt64) > 0) by decide), beq_iff_eq.mpr winddown]
    apply HandlerStepAuto.step_if_bind
    exact bind_step h1 (bind_step h2 (bind_step h3 (bind_step h4 (bind_step hrun5 h6))))
  have dispatch := (route_serialized bounds (by decide)).trans hrun
  refine ⟨s6, hrun, dispatch, ?_⟩
  obtain ⟨⟨d', m', f', hd', hm', hf', o1, o2, o3, z1, z2, z3, eD, eM, eH, eL, eO⟩, keys⟩ :=
    epi clk s6 dispatch clockFrame (((op17_wall_of_ctx f0 cs).trans_same (op17_wall_of_ctx f0 cs5)).trans_same full7)
  refine ⟨⟨d', m', f', hd', hm', hf', o1, o2, o3, z1, z2, z3, eD.trans (dd7.trans cs5.rd), ?_, ?_, fun hp => ?_,
    fun hp => ?_, eO⟩, keys⟩
  · rw [eM, mm7, cs5.rm, sameCount]
  · rw [eH, hh7, cs5.rh]
    exact hdr_final' H0 L0 M0.lastOracleSlot c.slot nM nI (by omega) (by omega) lockFits capFits ⟨locked, capital⟩ hLF2
  · rw [eL, z7 (cs5.rl ▸ ⟨target.1, rfl, rfl, hp, lockRebal_zero_fst _ _ _⟩)]
  · rw [eL, nz7 (fun h => hp (by
      rw [cs5.rl] at h
      exact h.2.2.2.1)), cs5.rl, lockRebal_zero_fst]
    simp only [flatLeg, sameSlot]

end Transactions

/-- The exact margin of an open leg dominates its rounded requirement plus ADL dust, so a `u64`-sized cached
margin (`cachedIm`) bounds both intermediate sums of its `computeMarginWithAdlFloor` recomputation. -/
theorem marginReq_dust_le_newMargin (L : Leg) (M : Market) (bps : UInt64) :
    reqOf L M bps + dustOf L M ≤ newMarginNat L M bps := by
  by_cases he : effNat L M = 0
  · simp [he, marginReqNat, adlDustNat]
  · unfold newMarginNat marginAdlFloorNat
    simp only [he, ↓reduceIte]
    repeat' split
    all_goals omega

theorem vlfam_total (pflData lp mkt progId curSlot : UInt64) {s : SvmState} {L : Leg} {M : Market}
    (hvL : SpanValid lp Leg.size)
    (hL : Leg.read s lp = L) (hM : Market.read s (dataPtr mkt) = M)
    (hOwn : readPubkey s (ownerPtr mkt) = readPubkey s progId)
    (hLen : s.readU64 (mkt + ABI.accDataLenOffset) = Market.size)
    (hMagic : M.magic = MAGIC_MARKET) (hs : L.side ≠ SIDE_FLAT) (hr : 0 < L.rawBasis.toNat)
    (hbk : L.bankruptMark = 0) (hK : L.entryK = kSideOf L M) (hStale : M.lastOracleSlot ≠ curSlot)
    (hCm : L.cachedMm.toNat = newMarginNat L M M.mmBps) (hCi : L.cachedIm.toNat = newMarginNat L M M.imBps)
    (hSp : MathSpecs.StackRoom s 40)
    (hE1 : notionalOf L M < 2 ^ 64)
    (hQm : reqOf L M M.mmBps < 2 ^ 64)
    (hDm : reqOf L M M.mmBps + dustOf L M < 2 ^ 64) :
    ∃ s', Core.Kernels.verifyLegFreshAgainstMkt pflData lp mkt progId curSlot true s = .ok () s' ∧
      StepOK s s' 40 ∧ s'.txDataAllocated = s.txDataAllocated := by
  have di := marginReq_dust_le_newMargin L M M.imBps
  have fit : reqOf L M M.imBps + dustOf L M < 2 ^ 64 := Nat.lt_of_le_of_lt di (hCi ▸ L.cachedIm.toNat_lt)
  obtain ⟨eff, sA, n0, sB, i0, sC, hEffRun, hCmRun, hCiRun, hEffStep, hCmStep, hCiStep, alloc, mm, im⟩ :=
    openMargins hs hr hSp hE1 hDm fit
  refine ⟨sC, ?_, ((hEffStep.trans hCmStep).trans hCiStep).mono (by omega), alloc⟩
  have hnMv := mm _ rfl
  have hnIv := im _ rfl
  simp only [bne_iff_ne.mpr hs, Bool.true_and] at hnMv hnIv
  have hLB : Leg.read sB lp = L := by
    rw [Leg.read_eq_of_memStackOr hvL (MemStackOr.trans_same hEffStep.2.1 hCmStep.2.1) (fun _ _ h => h), hL]
  have hLC : Leg.read sC lp = L := by
    rw [Leg.read_eq_of_memStackOr hvL hCiStep.2.1 (fun _ _ h => h), hLB]
  subst hL hM
  unfold Core.Kernels.verifyLegFreshAgainstMkt
  refine bind_step ((requireKeyEq_ok_iff ..).mpr ⟨hOwn, rfl⟩) ?_
  refine bind_step (t := s) rfl (bind_step (guard (beq_iff_eq.mpr hLen)) ?_)
  refine bind_step (t := s) rfl (bind_step (guard (beq_iff_eq.mpr hMagic)) ?_)
  refine bind_step (t := s) rfl (bind_step (load_sideSel s _ _ Market.kLongOff Market.kShortOff _ _ rfl rfl) ?_)
  iterate 2 refine bind_step (t := s) rfl ?_
  rw [ite_eq_left (by simp)]
  refine bind_step (guard (beq_iff_eq.mpr hbk)) (bind_step (guard (beq_iff_eq.mpr hK)) ?_)
  iterate 2 refine bind_step (t := s) rfl ?_
  refine bind_step (guard ((Bool.or_eq_true _ _).mpr (Or.inl (bne_iff_ne.mpr hStale)))) ?_
  refine bind_step (t := s) rfl (bind_step (load_sideSel s _ _ Market.oiLongOff Market.oiShortOff _ _ rfl rfl)
    (bind_step (load_sideSel s _ _ Market.rawBasisLongOff Market.rawBasisShortOff _ _ rfl rfl) ?_))
  iterate 4 refine bind_step (t := s) rfl ?_
  refine bind_step hEffRun (bind_step hCmRun (bind_step (fieldRun Leg.cachedMm hLB)
    (bind_step (guard (beq_iff_eq.mpr (UInt64.toNat_inj.mp (hCm.trans hnMv.symm)))) ?_)))
  rw [ite_eq_left rfl]
  exact bind_step hCiRun (bind_step (fieldRun Leg.cachedIm hLC)
    (guard (beq_iff_eq.mpr (UInt64.toNat_inj.mp (hCi.trans hnIv.symm)))))

/-- `verifyLegMktFresh` through a one-market trail reduces to the market's own freshness check. -/
private theorem vlmf_run {pflData lp fc curSlot P T : UInt64} {s sV : SvmState}
    (c0 : s.readU64 (fc + 0) = P) (c16 : s.readU64 (fc + 16) = 0)
    (c24 : s.readU64 (fc + 24) = T) (c32 : s.readU64 (fc + 32) = 1) (hTne : T ≠ 0)
    (hND : s.mem T = ABI.nonDupMarker) (hKey : readPubkey s (keyPtr T) = readPubkey s (lp + Leg.marketOff))
    (hv : Core.Kernels.verifyLegFreshAgainstMkt pflData lp T P curSlot true s = .ok () sV) :
    Core.Kernels.verifyLegMktFresh pflData lp fc curSlot true s = .ok () sV := by
  subst P T
  have trail := findMktInTrailLoop_first _ _ s hND hKey
  change s.readU64 (fc + Core.Kernels.FreshCtx.nArrOff) = 0 at c16
  change s.readU64 (fc + Core.Kernels.FreshCtx.trailCntOff) = 1 at c32
  unfold Core.Kernels.verifyLegMktFresh
  repeat' refine bind_step (a := s.readU64 _) (t := s) rfl ?_
  simp only [c16, c32, UInt64.lt_irrefl, ↓reduceIte]
  refine bind_step (a := (0 : UInt64)) (t := s) rfl ?_
  rw [ite_eq_right (show ¬ ((0 : UInt64) != 0) = true by decide), ite_eq_left (show (1 : UInt64) > 0 by decide)]
  exact bind_step trail (bind_step (guard (bne_iff_ne.mpr hTne)) hv)

open Core.Kernels in
/-- The Op 7 freshness loop over a portfolio whose only open leg (slot `jA`) passes its stale-oracle check. -/
private theorem freshLoop_open (p fc slot jA : UInt64) (hjA : jA.toNat < 8) (s0 : SvmState)
    (hSpan : ∀ j : UInt64, j.toNat < 8 → SpanValid (legPtrAt p j) Leg.size)
    (hSkip : ∀ j : UInt64, j.toNat < 8 → j ≠ jA →
      (Leg.read s0 (legPtrAt p j)).active = 0 ∨ (Leg.read s0 (legPtrAt p j)).side = SIDE_FLAT)
    (hAct : (Leg.read s0 (legPtrAt p jA)).active ≠ 0) (hSide : (Leg.read s0 (legPtrAt p jA)).side ≠ SIDE_FLAT)
    (hRef : (Leg.read s0 (legPtrAt p jA)).lastRefreshSlot = slot)
    (hBk : (Leg.read s0 (legPtrAt p jA)).bankruptMark = 0)
    (hLock : (Leg.read s0 (legPtrAt p jA)).cachedMm ≤ (Leg.read s0 (legPtrAt p jA)).lockedMm)
    (hFc : fc ≠ 0) {sV : SvmState} (hV : verifyLegMktFresh p (legPtrAt p jA) fc slot true s0 = .ok () sV)
    (hVS : MemStackOr s0 sV (fun _ => False)) : checkAllLegsFreshLoop p fc slot 0 true s0 = .ok () sV := by
  let start (i : UInt64) := if i.toNat ≤ jA.toNat then s0 else sV
  suffices run : ∀ i, checkAllLegsFreshLoop p fc slot i true (start i) = .ok () sV from
    run 0
  intro i
  induction i using checkAllLegsFreshLoop.induct p with
  | case1 i done =>
    have past := ge8_of_ge done
    rw [checkAllLegsFreshLoop, dite_eq_left done, show start i = sV from ite_eq_right (by omega)]
    rfl
  | case2 i more next =>
    have hi := lt8_of_not_ge more
    have succ := succ_toNat hi
    rw [checkAllLegsFreshLoop, dite_eq_right more]
    by_cases hit : i = jA
    · subst jA
      rw [show start i = s0 from ite_eq_left (Nat.le_refl _)]
      rw [show start (i + 1) = sV from ite_eq_right (by omega)] at next
      have active : (s0.readU8 (legPtrAt p i + Leg.activeOff) != 0) = true := bne_iff_ne.mpr hAct
      have side : (s0.readU8 (legPtrAt p i + Leg.sideOff) != SIDE_FLAT) = true := bne_iff_ne.mpr hSide
      have stamp : (s0.readU64 (legPtrAt p i + Leg.lastRefreshSlotOff) == slot) = true := beq_iff_eq.mpr hRef
      have safe : (s0.readU8 (legPtrAt p i + Leg.bankruptMarkOff) == 0 &&
          decide (s0.readU64 (legPtrAt p i + Leg.cachedMmOff) ≤ s0.readU64 (legPtrAt p i + Leg.lockedMmOff))) =
          true := (Bool.and_eq_true _ _).mpr ⟨beq_iff_eq.mpr hBk, decide_eq_true hLock⟩
      have ctxOpen : (fc != 0) = true := bne_iff_ne.mpr hFc
      svm_fwd using [hV, next]
    have ne : i.toNat ≠ jA.toNat := mt UInt64.toNat_inj.mp hit
    have bound : (i + 1).toNat ≤ jA.toNat ↔ i.toNat ≤ jA.toNat := by omega
    have same : start (i + 1) = start i := by simp only [start, bound]
    rw [same] at next
    have frame : MemStackOr s0 (start i) (fun _ => False) := by
      unfold start
      split <;> first | assumption | exact MemStackOr.refl _ _
    have read := Leg.read_eq_of_memStackOr (hSpan i hi) frame (by simp)
    rcases read.symm ▸ hSkip i hi hit with inactive | flatSide
    · have stopped : ¬ ((start i).readU8 (legPtrAt p i + Leg.activeOff) != 0) = true :=
        fun h => (bne_iff_ne.mp h) inactive
      svm_fwd using [next]
    · have flat' : ¬ ((start i).readU8 (legPtrAt p i + Leg.sideOff) != SIDE_FLAT) = true :=
        fun h => (bne_iff_ne.mp h) flatSide
      by_cases active : ((start i).readU8 (legPtrAt p i + Leg.activeOff) != 0) = true
      all_goals svm_fwd using [next]

section Op7Open

variable
    {input : Ptr} {dex pfl owner destTok mint vaultPda tokProg : AccountView}
    {ix : LeanSVM.ByteSlice} {progId : Ptr} {amount : UInt64}
    {trailStart : Ptr} {s : SvmState}
local notation "legAt" j:arg => Leg.read s (legPtrAt (dataPtr pfl) j)
local notation "trailMarket" => Market.read s (dataPtr trailStart)
local notation "capitalAt" st:arg => SvmState.readU64 st (dataPtr pfl + PflOff.capital)

local notation "lockedCapital" => UInt64.toNat (SvmState.readU64 s (dataPtr pfl + PflOff.totalLockedMm))
local notation "accountLen" a:arg => SvmState.readU64 s (a + ABI.accDataLenOffset)

theorem op7_withdraw_open_leg_stale_oracle
    (hParse : parseStrict7Trail input PErr.aliasedAccounts s =
      .ok (dex, pfl, owner, destTok, mint, vaultPda, tokProg, trailStart, 1, ix, progId) s)
    (hCpi : s.cpiHandler = defaultCpiHandler)
    (hSpLo : 1024 ≤ s.stackSp.toNat) (hSpHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (hTxAlloc : s.txDataAllocated ≤ MAX_TX_DATA_ALLOC) (hCallerL : s.callerProgramId.length = 32)
    (hDexHi : STACK_MEM_HI.toNat ≤ dex.toNat) (hDexNW : dex.toNat + 88 + DexOff.size.toNat ≤ 2 ^ 64)
    (hPflHi : STACK_MEM_HI.toNat ≤ pfl.toNat) (hPflNW : pfl.toNat + 88 + PflOff.size.toNat ≤ 2 ^ 64)
    (hTokHi : STACK_MEM_HI.toNat ≤ tokProg.toNat) (hTokNW : tokProg.toNat + 88 < 2 ^ 64)
    (hVaultHi : STACK_MEM_HI.toNat ≤ vaultPda.toNat) (hVaultNW : vaultPda.toNat + 88 + 165 < 2 ^ 64)
    (hMintHi : STACK_MEM_HI.toNat ≤ mint.toNat) (hMintNW : mint.toNat + 88 + 82 < 2 ^ 64)
    (hDestHi : STACK_MEM_HI.toNat ≤ destTok.toNat) (hDestNW : destTok.toNat + 88 + 165 < 2 ^ 64)
    (hDisjDP : spansDisjoint dex (88 + DexOff.size) pfl (88 + PflOff.size))
    (hDisjDV : spansDisjoint dex (88 + DexOff.size) vaultPda (88 + 165))
    (hDisjDM : spansDisjoint dex (88 + DexOff.size) mint (88 + 82))
    (hDisjDD : spansDisjoint dex (88 + DexOff.size) destTok (88 + 165))
    (hDisjDT : spansDisjoint dex (88 + DexOff.size) tokProg 88)
    (hDisjPV : spansDisjoint pfl (88 + PflOff.size) vaultPda (88 + 165))
    (hDisjPM : spansDisjoint pfl (88 + PflOff.size) mint (88 + 82))
    (hDisjPD : spansDisjoint pfl (88 + PflOff.size) destTok (88 + 165))
    (hDisjPT : spansDisjoint pfl (88 + PflOff.size) tokProg 88)
    (hDisjVD : spansDisjoint (dataPtr vaultPda + 64) 8 (dataPtr destTok + 64) 8)
    (hIxLen : ix.len ≥ 9) (hAmtLoad : s.readU64 (ix.ptr + 1) = amount) (hAmtPos : amount > 0)
    (hOwnerSig : s.mem (owner + ABI.accIsSignerOffset) ≠ 0)
    (hDexWr : s.mem (dex + ABI.accIsWritableOffset) ≠ 0) (hPflWr : s.mem (pfl + ABI.accIsWritableOffset) ≠ 0)
    (hVaultWr : s.mem (vaultPda + ABI.accIsWritableOffset) ≠ 0)
    (hDestWr : s.mem (destTok + ABI.accIsWritableOffset) ≠ 0)
    (hDexOwn : accOwner s dex = readPubkey s progId) (hDexLen : accountLen dex = DexOff.size)
    (hDexMagic : s.readU32 (dataPtr dex + DexOff.magic) = MAGIC_DEX)
    (hPflOwn : accOwner s pfl = readPubkey s progId) (hPflLen : accountLen pfl = PflOff.size)
    (hPflMagic : s.readU32 (dataPtr pfl + PflOff.magic) = MAGIC_PORTFOLIO)
    (hPflDex : accKey s dex = readPubkey s (dataPtr pfl + PflOff.dex))
    (hPflOwner : accKey s owner = readPubkey s (dataPtr pfl + PflOff.owner))
    (hTokND : s.mem tokProg = ABI.nonDupMarker) (hMintND : s.mem mint = ABI.nonDupMarker)
    (hVaultND : s.mem vaultPda = ABI.nonDupMarker)
    (hTokId : accKey s tokProg = splTokenProgId)
    (hDexMint : accKey s mint = readPubkey s (dataPtr dex + DexOff.quoteMint))
    (hDexVault : accKey s vaultPda = readPubkey s (dataPtr dex + DexOff.vaultPda))
    (hDestNeV : accKey s destTok ≠ accKey s vaultPda) (hMintNeD : accKey s mint ≠ accKey s destTok)
    (hSpAlign : s.stackSp.toNat % 8 = 0)
    (jA : UInt64) (hjA : jA.toNat < 8)
    (hProgHi : STACK_MEM_HI.toNat ≤ progId.toNat) (hProgNW : progId.toNat + 32 ≤ 2 ^ 64)
    (hTrHi : STACK_MEM_HI.toNat ≤ trailStart.toNat) (hTrNW : trailStart.toNat + 88 + Market.size.toNat < 2 ^ 64)
    (hLegSpan : ∀ j : UInt64, j.toNat < 8 → SpanValid (legPtrAt (dataPtr pfl) j) Leg.size)
    (hSkip : ∀ j : UInt64, j.toNat < 8 → j ≠ jA → (legAt j).active = 0 ∨ (legAt j).side = SIDE_FLAT)
    (hActive : (legAt jA).active ≠ 0)
    (hOpen : (legAt jA).side ≠ SIDE_FLAT)
    (hRawPos : 0 < (legAt jA).rawBasis.toNat)
    (hRefreshed : (legAt jA).lastRefreshSlot = s.slot)
    (hBkZero : (legAt jA).bankruptMark = 0)
    (hLocked : (legAt jA).cachedMm ≤ (legAt jA).lockedMm)
    (hTrND : s.mem trailStart = ABI.nonDupMarker)
    (hTrKey : accKey s trailStart = readPubkey s (legPtrAt (dataPtr pfl) jA + Leg.marketOff))
    (hTrOwn : accOwner s trailStart = readPubkey s progId)
    (hTrLen : accountLen trailStart = Market.size)
    (hTrMagic : (trailMarket).magic = MAGIC_MARKET)
    (hStale : (trailMarket).lastOracleSlot.toNat + (trailMarket).maxStaleness.toNat < s.slot.toNat)
    (hEntryK : (legAt jA).entryK = kSideOf (legAt jA) trailMarket)
    (hCachedMm : (legAt jA).cachedMm.toNat = newMarginNat (legAt jA) trailMarket (trailMarket).mmBps)
    (hCachedIm : (legAt jA).cachedIm.toNat = newMarginNat (legAt jA) trailMarket (trailMarket).imBps)
    (hE1 : notionalOf (legAt jA) trailMarket < 2 ^ 64)
    (hQm : reqOf (legAt jA) trailMarket (trailMarket).mmBps < 2 ^ 64)
    (hDm : reqOf (legAt jA) trailMarket (trailMarket).mmBps + dustOf (legAt jA) trailMarket < 2 ^ 64)
    (hCapGe : amount.toNat ≤ (capitalAt s).toNat)
    (hNoOvTot : ((capitalAt s).toNat - amount.toNat) + lockedCapital < 2 ^ 64)
    (hImOk : (s.readU64 (dataPtr pfl + PflOff.totalIm)).toNat ≤ ((capitalAt s).toNat - amount.toNat) + lockedCapital)
    (hTotCapGe : amount.toNat ≤ (s.readU64 (dataPtr dex + DexOff.totalCapital)).toNat)
    (hVaultBalGe : amount.toNat ≤ (s.readU64 (dataPtr dex + DexOff.vaultBalance)).toNat)
    (hVaultOwn : accOwner s vaultPda = splTokenProgId) (hMintOwn : accOwner s mint = splTokenProgId)
    (hDestOwn : accOwner s destTok = splTokenProgId)
    (hVaultSz : accountLen vaultPda = 165) (hMintSz : accountLen mint = 82)
    (hDestSz : accountLen destTok = 165)
    (hMintInit : s.mem (dataPtr mint + 45) = 1)
    (hMintDec : s.mem (dataPtr mint + 44) = s.mem (dataPtr dex + DexOff.decimals))
    (hVaultSt : s.mem (dataPtr vaultPda + 108) = 1) (hDestSt : s.mem (dataPtr destTok + 108) = 1)
    (hVaultMint : readPubkey s (dataPtr vaultPda) = accKey s mint)
    (hDestMint : readPubkey s (dataPtr destTok) = accKey s mint)
    (hVaultNN : s.readU32 (dataPtr vaultPda + 109) = 0) (hDestNN : s.readU32 (dataPtr destTok + 109) = 0)
    (hVaultAuth : readPubkey s (dataPtr vaultPda + 32) = accKey s vaultPda)
    (hSplBal : amount.toNat ≤ (splBalance s vaultPda).toNat)
    (hSplNoOv : (splBalance s destTok).toNat + amount.toNat < 2 ^ 64)
    (hPda : pdaDerive (pda3SeedsBytes TAG_DEX_VAULT (accKey s dex) (s.mem (dataPtr dex + DexOff.vaultBump)))
      s.callerProgramId = pubkeyToBytes (accKey s vaultPda))
    (hPdaOffCurve : ConcreteIsOffCurvePda (accKey s vaultPda)) :
    ∃ s',
      Core.VaultOps.handleWithdrawCollateral input s = .ok () s' ∧
      capitalAt s' = capitalAt s - amount ∧
      s'.readU64 (dataPtr dex + DexOff.totalCapital) = s.readU64 (dataPtr dex + DexOff.totalCapital) - amount ∧
      s'.readU64 (dataPtr dex + DexOff.vaultBalance) = s.readU64 (dataPtr dex + DexOff.vaultBalance) - amount ∧
      splBalance s' vaultPda = splBalance s vaultPda - amount ∧
      splBalance s' destTok = splBalance s destTok + amount ∧
      (∀ x : UInt64, STACK_MEM_HI.toNat ≤ x.toNat →
        ¬ inSpan (dataPtr pfl + PflOff.capital) 8 x →
        ¬ inSpan (dataPtr dex + DexOff.totalCapital) 8 x →
        ¬ inSpan (dataPtr dex + DexOff.vaultBalance) 8 x →
        ¬ inSpan (dataPtr vaultPda + 64) 8 x →
        ¬ inSpan (dataPtr destTok + 64) 8 x → s'.mem x = s.mem x) := by
  apply TypedMultiMarketOutageExit.op7_core_withdraw_open hParse
  all_goals try with_reducible assumption
  intro freshCtx sFc5 hFcNat hFcHiEq hR0 hR8 hR16 hR24 hR32 hFc5Sp _ _ _
  have frame := memStackOr_false_of_stack fun x hx => hFcHiEq x (Nat.le_of_not_lt hx)
  have trail : SpanValid trailStart (88 + Market.size) := ⟨hTrHi, by
    change trailStart.toNat + (88 + Market.size.toNat) < _
    rwa [← Nat.add_assoc]⟩
  have hLegEq (j) (hj : j.toNat < 8) := Leg.read_eq_of_memStackOr (hLegSpan j hj) frame (by simp)
  have hMktEq := Market.read_eq_of_memStackOr (trail.subspan (off := 88) (by decide)) frame (by simp)
  have hFcN := congrArg UInt64.toNat hFc5Sp
  have hSpFc5 : MathSpecs.StackRoom sFc5 320 := ⟨by omega, by omega⟩
  have owner := frame.readPubkey_outside trail (off := ABI.accOwnerOffset) (by decide) (by simp)
  have len := frame.readU64_outside trail (off := ABI.accDataLenOffset) (by decide) (by simp)
  have key := frame.readPubkey_outside trail (off := ABI.accKeyOffset) (by decide) (by simp)
  have legKey := frame.readPubkey_outside (hLegSpan jA hjA) (off := Leg.marketOff) (by decide) (by simp)
  have hStaleNe : (Market.read s (dataPtr trailStart)).lastOracleSlot ≠ s.slot := fun h => by
    have := congrArg UInt64.toNat h
    omega
  obtain ⟨sV, hv, hstepV, htxV⟩ := vlfam_total (dataPtr pfl)
    (legPtrAt (dataPtr pfl) jA) trailStart progId s.slot (hLegSpan jA hjA) (hLegEq jA hjA)
    hMktEq (owner.trans (hTrOwn.trans (op7_readPubkey_of_eqHi hFcHiEq hProgHi hProgNW).symm)) (len.trans hTrLen)
    hTrMagic hOpen hRawPos hBkZero hEntryK hStaleNe hCachedMm hCachedIm (hSpFc5.mono (by omega)) hE1 hQm hDm
  have hND := (hFcHiEq _ hTrHi).trans hTrND
  have hKey := key.trans (hTrKey.trans legKey.symm)
  have hVer := vlmf_run hR0 hR16 hR24 hR32 (fun h => absurd (h ▸ hTrHi) (by decide)) hND hKey hv
  have hFcNe : freshCtx ≠ 0 := fun h => by
    simp only [h, UInt64.toNat_zero] at hFcNat
    omega
  rw [← hLegEq jA hjA] at hActive hOpen hRefreshed hBkZero hLocked
  have hLoop := freshLoop_open (dataPtr pfl) freshCtx s.slot jA hjA sFc5 hLegSpan
    (fun j hj hne => hLegEq j hj ▸ hSkip j hj hne) hActive hOpen hRefreshed hBkZero hLocked hFcNe hVer hstepV.2.1
  have kept := TypedLiqMeta.mp_cafl (dataPtr pfl) freshCtx s.slot true 8 0 (by decide)
  obtain ⟨lo, hi⟩ := hstepV.1
  rw [hFc5Sp] at lo hi
  exact ⟨sV, hLoop, by omega, hi, fun x hx => hstepV.2.1 x (not_or.mpr ⟨Nat.not_lt_of_ge hx, id⟩),
    kept.cpiHandler hLoop, kept.callerProgramId hLoop, htxV⟩

end Op7Open

end Percolator.Verify.TypedGeneralLiveness

#print axioms Percolator.Verify.TypedGeneralLiveness.op17_claimResolved_final_sweep
#print axioms Percolator.Verify.TypedGeneralLiveness.op13_clearDeadLeg_winddown_nonzero_oi
#print axioms Percolator.Verify.TypedGeneralLiveness.op7_withdraw_open_leg_stale_oracle
