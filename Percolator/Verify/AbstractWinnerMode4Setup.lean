import Percolator.Verify.AbstractWinnerDeferredSuffix
import Percolator.Verify.TypedOp23LpGrowTwoTxLink
import LeanSVM.Verify.Hygiene

/-!
Account-meta setup, `Op23Mode4CalleeLinkedStep`, `Mode4Op23Pre`, metadata preservation
(`hoPost_meta_eq`), and CPI/memory frame helpers for `mode = 4` LP-growing Op 23 chains (Issue #173).
-/

set_option autoImplicit false

namespace Percolator.Verify.AbstractWinnerMode4Setup

open LeanSVM LeanSVM.Input LeanSVM.Verify LeanSVM.Verify.MathSpecs LeanSVM.Verify.DoStep
open LeanSVM.Verify.HandlerAuto LeanSVM.Verify.WireAuto LeanSVM.Verify.ChainLiveness
open LeanSVM.Verify.TxCommitFrame LeanSVM.Verify.TypedArrayAuto
open Percolator Percolator.OracleAmmMatcher Percolator.Core Percolator.Core.Kernels
open Percolator.Core.Kernels.Specs Percolator.Core.TradeAndLiqOps
open Percolator.Verify.TypedReduceOnlyMultiLegDispatch Percolator.Verify.TypedMatcherBatchLoop
open Percolator.Verify.TypedOp23SettledMath Percolator.Verify.TypedOp23LpGrowModel
open Percolator.Verify.TypedOp23LpGrowHyps Percolator.Verify.TypedOp23LpGrowPreHyps
open Percolator.Verify.TypedOp23LpGrowMatcher
open Percolator.Verify.TypedVaultLpOracleAmmFront
open Percolator.Verify.AbstractWinnerFrontedOp23Core Percolator.Verify.AbstractWinnerFrontedSetup

/-- Mode-4 Op 23 account metas: 8 base AMM metas plus read-only trailing sibling market accounts. -/
def op23Mode4Metas (K : WinnerFrontedKeys) (trailKeys : List Pubkey) : List TxAccMeta :=
  op23AmmMetas K.dexKey K.pflWKey K.ownerWKey K.lpPflKey K.matcherProgKey K.matcherCtxKey
    K.mktKey K.feedKey ++ trailKeys.map (fun k => ⟨k, false⟩)

/-- Dirty slot indices written by mode-4 Op 23 (`dex`, `takerPfl`, `lpPfl`, `matcherCtx`, `mkt`). -/
def op23DirtyN (m : Nat) : List (Fin (8 + m)) :=
  [⟨0, by omega⟩, ⟨1, by omega⟩, ⟨3, by omega⟩, ⟨5, by omega⟩, ⟨6, by omega⟩]

/-- Callee-linked Tx 1 step for `mode = 4` Op 23 executing compiled `OracleAmmMatcher.entrypoint`. -/
def Op23Mode4CalleeLinkedStep (K : WinnerFrontedKeys) (trailKeys : List Pubkey)
    (ix23 : ByteArray) (c0 cClose : Chain) : Prop :=
  let metas23 := op23Mode4Metas K trailKeys
  let hCpi := oracleAmmCpiHandler K.matcherProgKey c0.slot
  let s0 := serializeTxWithCpi c0 metas23 [K.ownerWKey] ix23 K.pid hCpi
  ∃ f sM sC cs cs' t1,
    matcherFront ACC_MEM_LO s0 = .ok f sM ∧
    let inv := decodeCpiInvocation sM.mem f.wire.1 f.wire.2.1 f.wire.2.2 0 0
      sM.callerProgramId sM.txDataAllocated sM.callerSlotPrivileges
      sM.slot sM.epochStartTimestamp sM.epoch sM.leaderScheduleEpoch
      sM.unixTimestamp sM.rent sM.callerSlotOrigDataLens
    isProgInv K.matcherProgKey sM.mem inv ∧ marshalCpiCalleeState K.matcherProgKey sM.mem inv = some cs ∧
    OracleAmmMatcher.entrypoint ACC_MEM_LO { cs with slot := c0.slot } = (0, cs') ∧
    sysInvokeSignedC f.wire.1 f.wire.2.1 f.wire.2.2 0 0 sM = .ok 0 sC ∧
    Core.dispatch ACC_MEM_LO s0 = .ok () t1 ∧ Core.entrypoint ACC_MEM_LO s0 = (0, t1) ∧
    cClose = commitTx c0 metas23 [K.ownerWKey] t1

/-- Complete Op 23 pre-state bundle for `mode = 4` LP-growing fills (`kind : LpStartKind`,
    both `side = 0` close-Long and `side ≠ 0` close-Short). -/
structure Mode4Op23Pre (K : WinnerFrontedKeys) (c0 : Chain)
    (d0 m0 fW0 fLp0 : ChainAcct) (trailKeys : List Pubkey) (ix23 : ByteArray)
    (px fq : UInt64) (kind : LpStartKind) (side : UInt8) where
  (sM sC : SvmState) (f : MatcherFront) (ammInput ammCtx : Ptr) (sAmm0 tAmm : SvmState)
  b : TxSlotBundle c0 (op23Mode4Metas K trailKeys) [K.ownerWKey] ix23 K.pid (8 + trailKeys.length)
  hNd : ∀ i : Fin (8 + trailKeys.length), b.nonDup i = true
  hDistinct : [K.dexKey, K.mktKey, K.pflWKey, K.ownerWKey, K.lpPflKey, K.matcherProgKey,
    K.matcherCtxKey, K.feedKey, K.tokWKey, K.mintKey, K.vaultKey, K.tokProgKey].Nodup
  hTrailNd : trailKeys.Nodup
  hTrailDisj : ∀ k ∈ trailKeys, k ∉ [K.dexKey, K.mktKey, K.pflWKey, K.ownerWKey, K.lpPflKey,
    K.matcherProgKey, K.matcherCtxKey, K.feedKey, K.tokWKey, K.mintKey, K.vaultKey, K.tokProgKey]
  hc0 : ChainDataBounded c0
  hIxSz : ix23.size ≤ PACKET_DATA_SIZE
  (hd0 : c0.accts K.dexKey = some d0) (hm0 : c0.accts K.mktKey = some m0)
  (hfW0 : c0.accts K.pflWKey = some fW0) (hfLp0 : c0.accts K.lpPflKey = some fLp0)
  hOwn : d0.owner = K.pid ∧ m0.owner = K.pid ∧ fW0.owner = K.pid
  hSz : d0.data.size = Dex.size.toNat ∧ fW0.data.size = portfolioLayout.totalSize.toNat ∧
    fLp0.data.size = portfolioLayout.totalSize.toNat ∧ m0.data.size = Market.size.toNat
  hMcSz : AmmOff.size.toNat ≤ (b.acct ⟨5, by omega⟩).data.size
  (hLen : 1 ≤ ix23.size) (hOp : byteArrayRead ix23 0 = IxOp.tradeWithMatcher)
  front : matcherFront ACC_MEM_LO (b.sPreCpi (oracleAmmCpiHandler K.matcherProgKey c0.slot)) = .ok f sM
  ammEntry : OracleAmmMatcher.entrypoint ammInput sAmm0 = (0, tAmm)
  syscall : sysInvokeSignedC f.wire.1 f.wire.2.1 f.wire.2.2 0 0 sM = .ok 0 sC
  hCpiFrame : MemStackOr sM sC (dirtyData b [⟨5, by omega⟩])
  retAgree : sC.readU32 (f.mcData + AmmOff.magic) = tAmm.readU32 (ammCtx + AmmOff.magic) ∧
    sC.readU32 (f.mcData + AmmOff.status) = tAmm.readU32 (ammCtx + AmmOff.status) ∧
    sC.readU64 (f.mcData + AmmOff.seq) = tAmm.readU64 (ammCtx + AmmOff.seq) ∧
    sC.readU64 (f.mcData + AmmOff.quotesBase) = px ∧ sC.readU64 (f.mcData + (AmmOff.quotesBase + 8)) = fq
  ammHdr : tAmm.readU32 (ammCtx + AmmOff.magic) = MAGIC_MRET ∧
    tAmm.readU32 (ammCtx + AmmOff.status) = 0 ∧ tAmm.readU64 (ammCtx + AmmOff.seq) = f.reqSeq ∧
    tAmm.readU64 (ammCtx + AmmOff.quotesBase) = px ∧ tAmm.readU64 (ammCtx + (AmmOff.quotesBase + 8)) = fq
  tail : LpGrowTailReady 1040 f sC px fq
  (hSide : tail.offer.takerIsLong = side) (hMkt : AccountView.dataPtr tail.offer.mkt = b.dataPtr 6)
  hQuoteOk : 0 < px.toNat ∧ px.toNat ≤ MAX_PRICE.toNat ∧ 0 < fq.toNat ∧
    fq.toNat ≤ tail.offer.maxQty.toNat ∧ offerLimitOk px tail.offer.limitPrice 4 side
  H : LpGrowCoreHyps 1040 kind (lpGrowHoMode side) f.dData (b.dataPtr 6) f.takerData f.lpData
    tail.offer.argsBuf tail.sCore
  hLegMkt : H.LSell.market = K.mktKey
  hD0Meta : H.D.magic = MAGIC_DEX ∧ H.D.quoteMint = K.mintKey ∧ H.D.vaultPda = K.vaultKey ∧
    H.D.decimals = (Dex.readBytes d0.data).decimals ∧ H.D.vaultBump = (Dex.readBytes d0.data).vaultBump
  hM0Meta : H.M.magic = MAGIC_MARKET ∧ H.M.dex = K.dexKey ∧ H.M.status = STATUS_ACTIVE
  hH0Meta : H.HSell.magic = MAGIC_PORTFOLIO ∧ H.HSell.dex = K.dexKey ∧ H.HSell.owner = K.ownerWKey

private def dexMeta (D : Dex) := (D.magic, D.quoteMint, D.vaultPda, D.decimals, D.vaultBump)
private def mktMeta (M : Market) := (M.magic, M.dex, M.status, M.marketId)
private def hdrMeta (H : PortfolioHeader) := (H.magic, H.dex, H.owner)

/-- `hoPostDex`, `hoPostMkt`, and `hoPostHdrSell` preserve Dex, Market, and PortfolioHeader metadata. -/
theorem hoPost_meta_eq (kind : LpStartKind) (D : Dex) (M : Market) (HSell HBuy : PortfolioHeader)
    (LSell LBuy : Leg) (mktKey : Pubkey) (mode : UInt8) (qty execPrice curSlot : UInt64) :
    let D1 := hoPostDex kind D M HSell HBuy LSell LBuy mktKey qty
    let M1 := hoPostMkt kind M HSell HBuy LSell LBuy mktKey mode qty execPrice
    let H1 := hoPostHdrSell kind M HSell HBuy LSell LBuy mktKey mode qty execPrice curSlot
    D1.magic = D.magic ∧ D1.quoteMint = D.quoteMint ∧ D1.vaultPda = D.vaultPda ∧
    D1.decimals = D.decimals ∧ D1.vaultBump = D.vaultBump ∧
    M1.magic = M.magic ∧ M1.dex = M.dex ∧ M1.status = M.status ∧ M1.marketId = M.marketId ∧
    H1.magic = HSell.magic ∧ H1.dex = HSell.dex ∧ H1.owner = HSell.owner := by
  have hSD (D' : Dex) (M' : Market) (H' : PortfolioHeader) (L' : Leg) :
      dexMeta (settleFullD D' M' H' L') = dexMeta D' := by
    unfold dexMeta settleFullD TypedOp23SettledMath.realizeD settleMidD
      TypedWindDownLosingLeg.waterfallD TypedWindDownLosingLeg.creditedD
    repeat (first | rfl | split)
  have hRD (D' : Dex) (M' : Market) (pp : UInt64) :
      dexMeta (TypedOp23SettledMath.realizeD D' M' pp) = dexMeta D' := by
    unfold dexMeta TypedOp23SettledMath.realizeD
    repeat (first | rfl | split)
  have hFD (D' : Dex) (f : UInt64) : dexMeta (hoFeeDex D' f) = dexMeta D' := by
    unfold dexMeta hoFeeDex
    repeat (first | rfl | split)
  have hSM (M' : Market) (H' : PortfolioHeader) (L' : Leg) :
      mktMeta (settleFullM M' H' L') = mktMeta M' := by
    unfold mktMeta settleFullM TypedOp23SettledMath.realizeM settleMidM
      TypedWindDownLosingLeg.waterfallM TypedWindDownLosingLeg.creditedM
    repeat (first | rfl | split)
  have hRM (M' : Market) (pp : UInt64) :
      mktMeta (TypedOp23SettledMath.realizeM M' pp) = mktMeta M' := by
    unfold mktMeta TypedOp23SettledMath.realizeM
    repeat (first | rfl | split)
  have hDM (M' : Market) (L' : Leg) (r : UInt64) :
      mktMeta (TypedReduceOnlyOffMark.debitedMkt M' L' r) = mktMeta M' := by
    unfold mktMeta TypedReduceOnlyOffMark.debitedMkt
    repeat (first | rfl | split)
  have hFM (M' : Market) (f q ep mp oi : UInt64) : mktMeta (hoFeeMkt M' f q ep mp oi) = mktMeta M' := by
    unfold mktMeta hoFeeMkt hoUpdateEwmaM
    repeat (first | rfl | split)
  have hCM (M' : Market) : mktMeta (hoCreditedMkt kind M') = mktMeta M' := by
    unfold mktMeta hoCreditedMkt
    cases kind
    all_goals rfl
  have hSH (H' : PortfolioHeader) (M' : Market) (L' : Leg) :
      hdrMeta (settleFullH M' H' L') = hdrMeta H' := by
    unfold hdrMeta settleFullH TypedOp23SettledMath.realizeH
    repeat (first | rfl | split)
  have hD : dexMeta (hoPostDex kind D M HSell HBuy LSell LBuy mktKey qty) = dexMeta D := by
    unfold hoPostDex lpSettleD flatSettleD
    cases kind
    · exact (hFD _ _).trans ((hRD _ _ _).trans (hSD _ _ _ _))
    · exact (hFD _ _).trans ((hRD _ _ _).trans (hSD _ _ _ _))
    · exact (hFD _ _).trans ((hSD _ _ _ _).trans (hSD _ _ _ _))
  have hM : mktMeta (hoPostMkt kind M HSell HBuy LSell LBuy mktKey mode qty execPrice) = mktMeta M := by
    unfold hoPostMkt hoPostMktPreCred hoPostMktMid lpSettleM flatSettleM
    cases kind
    · exact (hCM _).trans ((hFM _ _ _ _ _ _).trans ((hDM _ _ _).trans ((hRM _ _).trans (hSM _ _ _))))
    · exact (hCM _).trans ((hFM _ _ _ _ _ _).trans ((hDM _ _ _).trans ((hRM _ _).trans (hSM _ _ _))))
    · exact (hCM _).trans ((hFM _ _ _ _ _ _).trans ((hDM _ _ _).trans ((hSM _ _ _).trans (hSM _ _ _))))
  have hH : hdrMeta (hoPostHdrSell kind M HSell HBuy LSell LBuy mktKey mode qty execPrice curSlot) =
      hdrMeta HSell := by
    unfold hdrMeta hoPostHdrSell hoSpreadSellH applySpreadToLongHdr applySpreadToShortHdr
      TypedAdlReduceMath.reducedHdrAdl
    have h0 := hSH HSell M LSell
    unfold hdrMeta at h0
    simp only [Prod.mk.injEq] at h0
    repeat (first | split | simp only [h0])
  simp only [dexMeta, mktMeta, hdrMeta, Prod.mk.injEq] at hD hM hH
  exact ⟨hD.1, hD.2.1, hD.2.2.1, hD.2.2.2.1, hD.2.2.2.2, hM.1, hM.2.1, hM.2.2.1, hM.2.2.2,
    hH.1, hH.2.1, hH.2.2⟩

theorem leg_mcFrameN {c : Chain} {metas : List TxAccMeta} {signers : List Pubkey}
    {ix : ByteArray} {pid : Pubkey} {m : Nat} {sPre sCore : SvmState}
    (b : TxSlotBundle c metas signers ix pid (8 + m))
    (hNd1 : b.nonDup ⟨1, by omega⟩ = true) (hNd5 : b.nonDup ⟨5, by omega⟩ = true)
    (hPre : sPre.mem = b.sPre.mem) (hSz1 : (b.acct ⟨1, by omega⟩).data.size = 976)
    (hMc : MemStackOr sPre sCore (dirtyData b [⟨5, by omega⟩])) {j : Nat} (hj : j < 8) :
    Leg.read sCore (legPtrAt (b.dataPtr 1) (UInt64.ofNat j)) =
      Leg.read b.sPre (legPtrAt (b.dataPtr 1) (UInt64.ofNat j)) := by
  have hDisj := slotDisjoint (b := b) (i := ⟨1, by omega⟩) (j := ⟨5, by omega⟩)
    (Fin.ne_of_val_ne (by simp)) hNd1 hNd5
  unfold SlotDisjoint at hDisj
  have hSpan1 := (b.slot_spanValid hNd1).1
  dsimp only at hSpan1 hDisj
  rw [hSz1] at hSpan1 hDisj
  have hJ : (UInt64.ofNat j).toNat = j := UInt64.toNat_ofNat_of_lt (Nat.lt_trans hj (by decide))
  have hMul : (UInt64.ofNat j * Leg.size).toNat = j * 104 := by
    rw [UInt64.toNat_mul, hJ, show Leg.size.toNat = 104 from rfl]
    exact Nat.mod_eq_of_lt (by omega)
  have hEnd : (b.dataPtr 1).toNat + 976 < 2 ^ 64 := hSpan1.2
  have hSpanLo := hSpan1.1
  have hA : (b.dataPtr 1 + PortfolioHeader.size).toNat = (b.dataPtr 1).toNat + 144 := by
    refine u64_add_toNat_noWrap ?_
    change (b.dataPtr 1).toNat + 144 < 2 ^ 64
    omega
  have hLegBase : (legPtrAt (b.dataPtr 1) (UInt64.ofNat j)).toNat = (b.dataPtr 1).toNat + 144 + j * 104 := by
    unfold legPtrAt slotAddr
    rw [u64_add_toNat_noWrap (by rw [hA, hMul]
                                 omega), hA, hMul]
  have hLgSz : portfolioLayout.elem.size.toNat = 104 := rfl
  refine portfolioLayout.elem.read_local ⟨by omega, by omega⟩ (fun x hx => ?_)
  refine ((hMc x ?_).trans (congrFun hPre x)).symm
  intro hBad
  rcases hBad with hStk | ⟨k, hk, _, hIn⟩
  · unfold inSpan at hx
    omega
  · simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hk
    have hk' : k = ⟨5, by omega⟩ := Fin.ext hk
    rw [hk'] at hIn
    dsimp only at hIn
    unfold inSpan at hx
    unfold inSpanNat at hIn
    have hOff88 : ABI.accDataOffset.toNat = 88 := rfl
    have hI1 := (b.slot_info hNd1).2.1
    have hI5 := (b.slot_info hNd5).2.1
    dsimp only at hI1 hI5
    have hDp1 : (b.dataPtr 1).toNat = (b.slotPtr 1).toNat + 88 := u64_add_toNat_noWrap (by omega)
    have hDp5 : (b.dataPtr 5).toNat = (b.slotPtr 5).toNat + 88 := u64_add_toNat_noWrap (by omega)
    omega

theorem op23Mode4_absent {c : Chain} {K : WinnerFrontedKeys} {trailKeys : List Pubkey}
    {ix : ByteArray} (b : TxSlotBundle c (op23Mode4Metas K trailKeys) [K.ownerWKey] ix K.pid
      (8 + trailKeys.length)) : CoversAbsentWritable b (op23DirtyN trailKeys.length) := by
  intro key hClean _
  simp only [dirtyKeys, op23DirtyN, List.map_cons, List.map_nil, List.mem_cons,
    List.not_mem_nil, or_false, not_or] at hClean
  obtain ⟨h0, h1, h3, h5, h6⟩ := hClean
  have hNe : K.dexKey ≠ key ∧ K.pflWKey ≠ key ∧ K.lpPflKey ≠ key ∧ K.matcherCtxKey ≠ key ∧
      K.mktKey ≠ key := ⟨Ne.symm h0, Ne.symm h1, Ne.symm h3, Ne.symm h5, Ne.symm h6⟩
  unfold op23Mode4Metas metaIsWritable
  rw [List.any_append]
  have hL : (op23AmmMetas K.dexKey K.pflWKey K.ownerWKey K.lpPflKey K.matcherProgKey
      K.matcherCtxKey K.mktKey K.feedKey).any (fun m => m.key == key && m.isWritable) = false := by
    simp only [op23AmmMetas, List.any_cons, List.any_nil, Bool.or_false, Bool.and_false,
      Bool.and_true, beq_eq_false_iff_ne.mpr hNe.1, beq_eq_false_iff_ne.mpr hNe.2.1,
      beq_eq_false_iff_ne.mpr hNe.2.2.1, beq_eq_false_iff_ne.mpr hNe.2.2.2.1,
      beq_eq_false_iff_ne.mpr hNe.2.2.2.2]
  have hR : (trailKeys.map fun k => (⟨k, false⟩ : TxAccMeta)).any
      (fun m => m.key == key && m.isWritable) = false := by
    rw [List.any_eq_false]
    intro m hm
    obtain ⟨_, _, rfl⟩ := List.mem_map.mp hm
    simp
  rw [hL, hR]
  rfl

#print axioms hoPost_meta_eq
#print axioms leg_mcFrameN
#print axioms op23Mode4_absent
#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractWinnerMode4Setup."

end Percolator.Verify.AbstractWinnerMode4Setup
