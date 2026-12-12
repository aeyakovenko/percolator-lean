import Percolator.Verify.TypedMarketSumsTransport
namespace Percolator.Verify.TypedMarketSumsT1
open LeanSVM LeanSVM.Verify LeanSVM.Verify.ChainLegSum Percolator TypedChainComposition TypedChainSums
open TypedTradeWire1 AgaveAuto TxCommitFrame TypedMarketSumsTransport
open Percolator.Core.Kernels Percolator.Core.Kernels.Specs LeanSVM.Verify.MathSpecs Classical
local instance (base other err : Ptr) : SvmPeel.PureOp (Leg.require_market base other err) := ⟨PureM.requireKeyEq _ _ _⟩
variable {w : TypedWorld} {c : AccountDb} {metas : List TxAccMeta} {signers : List Pubkey}
  {ix : ByteArray} {sPost : SvmState}
def MktDelta (s t : SvmState) (d m : Ptr) : Prop := dexMarketCredit (Dex.read t d) + mc (Market.read s m) =
    dexMarketCredit (Dex.read s d) + mc (Market.read t m)
theorem MktDelta.trans {s u t : SvmState} {d m : Ptr}
    (a : MktDelta s u d m) (b : MktDelta u t d m) : MktDelta s t d m := by
  unfold MktDelta at *
  omega
theorem loser_mktDelta {d m p lp : Ptr} (f : Frame d m p lp) {s t : SvmState} (cap : UInt64) {ret : Unit}
    (h : creditMarketFromLoser d m cap s = .ok ret t) : MktDelta s t d m := by
  have c := (Ctx.init : Ctx s s d m p lp _ _ _ _)
  unfold creditMarketFromLoser  at h
  repeat' (first | ctx_peel_step h | unlet_run h | svm_peel_step h | split at h)
  all_goals
    fin
    unfold MktDelta
    rw [c.rd, c.rm]
    all_goals simp only [dexMarketCredit, mc]
    all_goals u64_arith
theorem writeOff_mktDelta {d m p lp : Ptr} (f : Frame d m p lp) {s t : SvmState}
    (sf : UInt64) (ab : Bool) {ret : UInt64} (h : writeOffShortfall d m sf ab s = .ok ret t) : MktDelta s t d m := by
  have c := (Ctx.init : Ctx s s d m p lp _ _ _ _)
  unfold writeOffShortfall at h
  split at h
  · fin
    rfl
  · cases ab
    · simp only [Bool.not_false, ↓reduceIte] at h
      svm_peel_step h
      rename_i failed
      cases failed
    · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
      ctx_peel h
      generalize (if sf < (Market.read s m).buffer then sf else (Market.read s m).buffer) = charge at h
      split at h
      · ctx_peel h
        bdn v mid hl
        have next := loser_mktDelta f _ hl
        fin
        unfold MktDelta at next ⊢
        rw [c.rd, c.rm] at next
        simp only [dexMarketCredit, mc] at next ⊢
        u64_arith
      · fin
        rfl
theorem realizeFrontedPnl_mktDelta {d m p lp : Ptr} (f : Frame d m p lp) {pp rp tp ai ret : UInt64} {s t : SvmState}
    (h : realizeFrontedPnl d m p pp rp tp ai s = .ok ret t) : MktDelta s t d m := by
  have c : Ctx s s d m p lp _ _ _ _ := Ctx.init
  unfold realizeFrontedPnl at h
  ctx_peel h
  generalize (if pp < rp then pp else rp) = fromR at h
  dsimp only at h
  generalize pp - fromR = fromIns at h
  by_cases active : (decide (rp + ai ≥ tp) && decide (pp ≤ tp)) = true
  · simp only [active, ↓reduceIte] at h
    by_cases rpos : fromR > 0
    all_goals
      by_cases ipos : fromIns > 0
      all_goals
        simp only [rpos, ipos, ↓reduceIte] at h
        ctx_peel h
        fin
        unfold MktDelta
        rw [c.rd, c.rm]
        dsimp only [dexMarketCredit, mc] at *
        all_goals simp (discharger := omega) only [MathAuto.toNat_sub_eq]
        all_goals omega
  · simp only [active] at h
    fin
    rfl
theorem winner_mktDelta {d m p lp : Ptr} (f : Frame d m p lp) {pp ret : UInt64} {s t : SvmState} (room : StackRoom s 8)
    (h : realizeWinnerPnl d m p pp s = .ok ret t) : MktDelta s t d m := by
  have c : Ctx s s d m p lp _ _ _ _ := Ctx.init
  unfold realizeWinnerPnl at h
  split at h
  · fin
    rfl
  ctx_peel h
  split at h
  · fin
    rfl
  split at h
  · ctx_peel h
    fin
    unfold MktDelta
    rw [c.rd, c.rm]
    dsimp only [dexMarketCredit, mc]
    u64_arith
  ctx_peel h
  split at h
  · ctx_peel h
    split at h
    · ctx_peel h
      exact realizeFrontedPnl_mktDelta f h
    · bdn capIns u mathRun
      have step := (mulDiv64_step room mathRun).2.2
      have c := c.stackOnly f step.2.1
      have credit := realizeFrontedPnl_mktDelta f h
      simpa only [MktDelta, c.rd, c.rm] using credit
  · fin
    rfl
theorem cap_mktDelta {d m p lp : Ptr} (f : Frame d m p lp) {s t : SvmState}
    (cap : UInt64) (h : capStep d m cap s = .ok () t) : MktDelta s t d m := by
  have c := (Ctx.init : Ctx s s d m p lp _ _ _ _)
  unfold capStep at h
  split at h
  · ctx_peel h
    have next := loser_mktDelta f cap h
    simpa only [MktDelta, c.rd, c.rm, dexMarketCredit] using next
  · fin
    rfl
theorem settleFirewallLoss_mktDelta {d m p lp : Ptr} (f : Frame d m p lp)
    {pp loss : UInt64} {ab : Bool} {ret : UInt64 × UInt64} {s t : SvmState}
    (h : settleFirewallLoss d m p lp pp loss ab s = .ok ret t) : MktDelta s t d m := by
  let pb := minU loss pp
  let fd := minU (loss - pb) (PortfolioHeader.read s p).capital
  let ld := minU (loss - pb - fd) (Leg.read s lp).lockedMm
  have c : Ctx s s d m p lp _ _ _ _ := Ctx.init
  rw [sfl_eq_model] at h
  unfold sflModel at h
  simp only [show (if loss < pp then loss else pp) = pb from rfl] at h
  bd
  obtain ⟨M1, c, hM1, _⟩ := burnStep_spec f pb c hk
  ctx_peel h
  simp only [show (if loss - pb < (PortfolioHeader.read s p).capital then loss - pb
    else (PortfolioHeader.read s p).capital) = fd from rfl] at h
  bd
  obtain ⟨H2, c, hH2⟩ := freeStep_spec f _ fd c rfl hk
  ctx_peel h
  simp only [show (if loss - pb - fd < (Leg.read s lp).lockedMm then loss - pb - fd
    else (Leg.read s lp).lockedMm) = ld from rfl] at h
  bd
  obtain ⟨H3, L3, c, hH3, _, lockBound⟩ := lockStep_spec f _ ld c rfl hk
  bd
  have b1 := writeOff_mktDelta f _ ab hk
  unfold MktDelta at b1
  rw [c.rd, c.rm] at b1
  obtain ⟨_, _, D2, M2, c, hD2, _, _, _, _⟩ := writeOff_unified f _ _ ab c hk
  rw [c.rd, c.rm] at b1
  bd
  have b2 := cap_mktDelta f (fd + ld) hk
  unfold MktDelta at b2
  rw [c.rd, c.rm] at b2
  obtain ⟨D3, M3, c, _, _, _, _, _, _⟩ := capStep_spec f (fd + ld) c hk
  obtain ⟨_, rfl⟩ := (pure_ok_iff ..).mp h
  rw [c.rd, c.rm] at b2
  simp only [MktDelta, c.rd, c.rm]
  simp only [hM1, mc] at b1 b2 ⊢
  omega
theorem sync_mktDelta {d m p i : Ptr} (pf : PFrame d m p) (hi : i.toNat < 8)
    {slot : UInt64} {s t : SvmState} (room : StackRoom s 40)
    (h : syncLegMargins m p i slot s = .ok () t) : MktDelta s t d m := by
  obtain ⟨_, _, _, _, out, _⟩ := syncLegMargins_spec pf hi slot s t rfl rfl rfl rfl room h
  simp only [MktDelta, out.rd, out.rm]
theorem tail_mktDelta {d m p i : Ptr} (pf : PFrame d m p) (hi : i.toNat < 8) {s t : SvmState} (slot pp r0 rr : UInt64)
    (h : tailK d m p i slot pp r0 s = .ok rr t) (room : StackRoom s 48) : MktDelta s t d m := by
  have f := pf.leg hi
  have c := (Ctx.init : Ctx s s d m p (legPtrAt p i) _ _ _ _)
  unfold tailK at h
  bdn v mid hw
  have balance := winner_mktDelta f (room.mono (by decide)) hw
  obtain ⟨D, M, H, c1, _, _, _, _⟩ := winner_norm
    (realizeWinnerPnl_spec f pp v s mid c.rd c.rm c.rh c.rl (room.mono (by decide)) hw)
  have c := c.trans c1
  have step := (TypedCommitAndSplBridge.settleAndRefreshLeg_hSF_hRW_discharge d m p i true).2
    pp s mid v (room.mono (by decide)) hw
  setL Leg.read_after_set_posPnl
  bdn v2 last hs
  have next := sync_mktDelta pf hi (StackStep.room_after room (StackStep.of_sp step (storeU64_sp hk))) hs
  fin
  unfold MktDelta at next balance ⊢
  rw [c.rd, c.rm] at next
  rw [c1.rd, c1.rm] at balance
  omega
theorem fin_mktDelta {d m p i : Ptr} (pf : PFrame d m p) (hi : i.toNat < 8) {s t : SvmState} (slot k pp r0 rr : UInt64)
    (h : finK d m p i slot k pp r0 s = .ok rr t) (room : StackRoom s 48) : MktDelta s t d m := by
  have f := pf.leg hi
  have c := (Ctx.init : Ctx s s d m p (legPtrAt p i) _ _ _ _)
  unfold finK at h
  setL Leg.read_after_set_entryK
  have next := tail_mktDelta pf hi slot pp r0 rr h (StackRoom.of_sp_eq room (storeU64_sp hk))
  unfold MktDelta at next ⊢
  rwa [c.rd, c.rm] at next
theorem gain_mktDelta {d m p i : Ptr} (pf : PFrame d m p) (hi : i.toNat < 8)
    {s t : SvmState} (slot k pp gain rr : UInt64) (room : StackRoom s 48)
    (h : (creditSatGain m pp gain >>= fun pn => finK d m p i slot k pn 0) s = .ok rr t) : MktDelta s t d m := by
  have f := pf.leg hi
  have c := (Ctx.init : Ctx s s d m p (legPtrAt p i) _ _ _ _)
  bdn pn mid hg
  obtain ⟨_, spEq, _, cg⟩ := creditSatGain_spec f pp gain pn s mid c.rd c.rm c.rh c.rl hg
  have next := fin_mktDelta pf hi slot k pn 0 rr h (StackRoom.of_sp_eq room spEq)
  simpa only [MktDelta, cg.rd, cg.rm, mc] using next
theorem loss_mktDelta {d m p i : Ptr} (pf : PFrame d m p) (hi : i.toNat < 8)
    {s t : SvmState} (slot k pp loss rr : UInt64) (ab : Bool) (room : StackRoom s 48)
    (h : (settleFirewallLoss d m p (legPtrAt p i) pp loss ab >>= lossTail d m p i slot k) s =
      .ok rr t) : MktDelta s t d m := by
  have f := pf.leg hi
  have c := (Ctx.init : Ctx s s d m p (legPtrAt p i) _ _ _ _)
  bdn ret mid hl
  have balance := settleFirewallLoss_mktDelta f hl
  obtain ⟨_, _, _, _, D, M, H, L, cl, _, _, _, _, _, _, _, _, _, _⟩ :=
    settleFirewallLoss_spec f pp loss ab s mid ret c.rd c.rm c.rh c.rl hl
  unfold MktDelta at balance
  rw [cl.rd, cl.rm] at balance
  have c := c.trans cl
  have sr : StackRoom mid 48 := StackRoom.of_sp_eq room
    ((TypedCommitAndSplBridge.settleAndRefreshLeg_hSF_hRW_discharge d m p i ab).1 _ _ _ _ _ hl)
  unfold lossTail at h
  repeat' (first | ctx_peel_step h | unlet_run h | svm_peel_step h | split at h)
  all_goals
    have next := fin_mktDelta pf hi slot k ret.1 ret.2 rr h (by
      first | exact sr | exact StackRoom.of_sp_eq sr (storeU8_sp hk))
    unfold MktDelta at next ⊢
    rw [c.rd, c.rm] at next
    simp only [mc] at next balance ⊢
    omega
theorem settleAndRefreshLeg_mktDelta {d m p i : Ptr} (pf : PFrame d m p) (hi : i.toNat < 8)
    {s t : SvmState} {slot rr : UInt64} {ab : Bool} (room : StackRoom s 56)
    (h : settleAndRefreshLeg d m p i slot ab s = .ok rr t) : MktDelta s t d m := by
  have f := pf.leg hi
  have c := (Ctx.init : Ctx s s d m p (legPtrAt p i) _ _ _ _)
  unfold settleAndRefreshLeg at h
  ctx_peel h
  split at h
  · ctx_peel h
    generalize kEq : s.readU64 (m + if (Leg.read s (legPtrAt p i)).side == SIDE_LONG then
      Market.kLongOff else Market.kShortOff) = k at h
    split at h
    · bdn gain mid hm
      have step := (mulDiv64Sat_spec (by decide) (room.mono (by decide)) hm).2
      have c := c.stackOnly f step.2.1
      have next := gain_mktDelta pf hi slot k _ gain rr (StackStep.room_after room step.1) h
      unfold MktDelta at next ⊢
      rwa [c.rd, c.rm] at next
    · split at h
      · bdn loss mid hm
        have step := (mulDiv64CeilSat_spec (by decide) (room.mono (by decide)) hm).2
        have c := c.stackOnly f step.2.1
        have next := loss_mktDelta pf hi slot k _ loss rr ab (StackStep.room_after room step.1)
          h
        unfold MktDelta at next ⊢
        rwa [c.rd, c.rm] at next
      · exact fin_mktDelta pf hi slot k _ 0 rr h (room.mono (by decide))
  · exact tail_mktDelta pf hi slot _ 0 rr h (room.mono (by decide))
theorem MktDelta.of_reads {s t : SvmState} {d m : Ptr}
    (hd : Dex.read t d = Dex.read s d) (hm : Market.read t m = Market.read s m) :
    MktDelta s t d m := by simp only [MktDelta, hd, hm]
theorem stack_mktDelta {d m p : Ptr} (pf : PFrame d m p) {s t : SvmState}
    (mem : MemStackOr s t (fun _ => False)) : MktDelta s t d m :=
  .of_reads (Dex.read_eq_of_memStackOr pf.vd mem (fun _ _ => id))
    (Market.read_eq_of_memStackOr pf.vm mem (fun _ _ => id))
theorem free_mktDelta {d m p i : Ptr} (pf : PFrame d m p) (hi : i.toNat < 8)
    {s t : SvmState} (h : freeLegIfEmpty p i s = .ok () t) : MktDelta s t d m := by
  obtain ⟨_, _, _, _, _, hd, hm⟩ := freeLegIfEmpty_spec pf i hi s t h
  exact .of_reads hd hm
theorem dmp_marketSums (u : DMPCtx c metas signers ix w.progId) (inv : w.Inv c) (sums : MarketSums w.progId c w.dexKey)
    (mem : MemStackOr u.b.sPre sPost (TypedKernelInvPfl.PflFoot (u.b.dataPtr 0) (u.b.dataPtr 1) (u.b.dataPtr 2)))
    (ident : DMId u.b.sPre sPost (u.b.dataPtr 0) (u.b.dataPtr 1) (u.b.dataPtr 2))
    (delta : w.dexKey = u.b.key 0 → MktDelta u.b.sPre sPost (u.b.dataPtr 0) (u.b.dataPtr 1)) :
    MarketSums w.progId (commitTx c metas signers sPost) w.dexKey := by
  have frame := mem.weaken (fun _ => dmp_foot_dirty u)
  have read (i : Fin 3) (wr : metaIsWritable metas (u.b.key i) = true) := (readback_of_header (b := u.b) ⟨u.hnd i, wr⟩
      (u.b.hdr_unchanged_of_inDirtyDataSlots frame (u.hnd i))).1
  have d := read 0 u.wD
  have m := read 1 u.wM
  have p := read 2 u.wP
  have oldD := dmp_acct_eq u.b u.hD
  have oldM := dmp_acct_eq u.b u.hM
  have oldP := dmp_acct_eq u.b u.hP
  have dp := d.readStruct (svm_codec Dex) (by
    rw [oldD, u.szD]
    exact Nat.le_refl _)
  change dexOf _ = Dex.read sPost (u.b.dataPtr 0) at dp
  have mp := m.readStruct (svm_codec Market) (by
    rw [oldM, u.szM]
    exact Nat.le_refl _)
  change mktOf _ = Market.read sPost (u.b.dataPtr 1) at mp
  have fr := TypedMarketSumsTransport.avoid_frame u.b.hB frame
    (SlotsAvoid.of_dirtyDataSlots (b := u.b) (slots := [0, 1, 2])
      (dirty := fun k => k = u.b.key 0 ∨ k = u.b.key 1 ∨ k = u.b.key 2) fun i hi => by
        rcases List.mem_cons.mp hi with h | h
        · exact Or.inl (congrArg u.b.key (Fin.ext h))
        rcases List.mem_cons.mp h with h | h
        · exact Or.inr (Or.inl (congrArg u.b.key (Fin.ext h)))
        · exact Or.inr (Or.inr (congrArg u.b.key (Fin.ext (List.mem_singleton.mp h)))))
  have other (k : Pubkey) (ne : k ≠ u.b.key 1) :
      TypedMarketSumsTransport.KeyPres w.progId w.dexKey c (commitTx c metas signers sPost) k := by
    by_cases hd : k = u.b.key 0
    · subst k
      exact TypedMarketSumsTransport.sized u.hD d.lookup u.szD (d.data_size_eq.trans (oldD ▸ u.szD)) (by decide)
    by_cases hp : k = u.b.key 2
    · subst k
      exact TypedMarketSumsTransport.sized u.hP p.lookup u.szP (p.data_size_eq.trans (oldP ▸ u.szP)) (by decide)
    exact TypedMarketSumsTransport.framed fr (not_or.mpr ⟨hd, not_or.mpr ⟨ne, hp⟩⟩)
  apply sums.of_single_update (key := u.b.key 1)
  · intro k a live
    by_cases eq : k = u.b.key 1
    · exact Or.inl eq
    · exact Or.inr ((other k eq).2 a live)
  · exact fun k ne => (other k ne).1
  · have pre : IsMktAcct w.progId u.oM := ⟨u.ownM, u.szM, u.magM⟩
    have post : IsMktAcct w.progId ((commitTx c metas signers sPost).acctOrEmpty (u.b.key 1)) := by
      refine ⟨m.owner_eq.trans (oldM ▸ u.ownM), ?_, ?_⟩
      · exact m.data_size_eq.trans (oldM ▸ pre.2.1)
      · change (mktOf _).magic = _
        rw [mp, ident.2.1, ← u.rdM]
        exact u.magM
    have link : (mktOf u.oM).dex = u.b.key 0 := (congrArg Market.dex u.rdM).trans u.mktDex
    rw [TypedMarketSumsTransport.credit_lookup u.hM, TypedMarketSumsTransport.credit_lookup m.lookup]
    have linkPost : (mktOf ((commitTx c metas signers sPost).acctOrEmpty (u.b.key 1))).dex = u.b.key 0 :=
      (congrArg Market.dex mp).trans (ident.2.2.1.trans u.mktDex)
    simp only [pre, post, true_and, linkPost, link]
    by_cases eq : w.dexKey = u.b.key 0
    · have balance := delta eq
      simp only [MktDelta, ← u.rdD, ← u.rdM] at balance
      simp only [eq, ite_true]
      rw [dp]
      rw [show c.acctOrEmpty (u.b.key 0) = u.oD from dmp_acctOrEmpty u.hD]
      simp only [marketCredit, mp]
      change _ = dexMarketCredit (dexOf u.oD) + _
      change _ = _ at balance
      simp only [mktOf, dexOf, mc, dexMarketCredit] at *
      omega
    · have neM := TypedChainSums.Transport.key_ne_dex u.b 1 inv u.hM (u.szM ▸ sz_dm.symm)
      have neP := TypedChainSums.Transport.key_ne_dex u.b 2 inv u.hP (u.szP ▸ by decide)
      obtain ⟨dex, _, hdex, _⟩ := inv
      obtain ⟨a, ha, _, bytes⟩ := fr.present _ _ (not_or.mpr ⟨eq, not_or.mpr ⟨neM, neP⟩⟩)
        hdex
      simp only [Ne.symm eq, ite_false, Nat.add_zero, Chain.acctOrEmpty, ha, hdex, dexOf, bytes]
theorem claim_tail_mktDelta {d m p i : Ptr} (pf : PFrame d m p) (hi : i.toNat < 8) {s t : SvmState} (pay pp : UInt64)
    (h : (do
      if pay > 0 then
        let _ ← Market.sub_realizedPool m pay
        let _ ← Dex.sub_totalResidual d pay
        let _ ← PortfolioHeader.add_capital p pay
        let _ ← Dex.add_totalCapital d pay
      if pp > 0 then
        let _ ← Market.sub_totalPosPnl m pp
      Leg.set_posPnl (legPtrAt p i) 0
      freeLegIfEmpty p i
      sweepResolvedDust d m : SolanaM Unit) s = .ok () t) : MktDelta s t d m := by
  have f := pf.leg hi
  have c := (Ctx.init : Ctx s s d m p (legPtrAt p i) _ _ _ _)
  repeat' (first | ctx_peel_step h | unlet_run h | split at h)
  all_goals
    bdn result mid hf
    obtain ⟨_, _, _, _, _, hd, hm⟩ := freeLegIfEmpty_spec pf i hi _ _ hf
    have next := sweep_delta pf h
    unfold MktDelta
    rw [hd, hm, c.rd, c.rm] at next
    exact next
theorem probe_mktDelta {d m p i : Ptr} (pf : PFrame d m p) (hi : i.toNat < 8)
    {s sM s5 t : SvmState} (slot : UInt64) (mem : MemStackOr s sM (fun _ => False))
    (h1 : Leg.set_bankruptMark (legPtrAt p i) 1 sM = .ok () s5)
    (h2 : Leg.set_lastRefreshSlot (legPtrAt p i) slot s5 = .ok () t) : MktDelta s t d m := by
  have f := pf.leg hi
  have c := (Ctx.init : Ctx s s d m p (legPtrAt p i) _ _ _ _).stackOnly f mem
  obtain ⟨r1, w1⟩ := Leg.read_after_set_bankruptMark _ _ _ _ f.vl h1
  have c := c.wL f (by decide) (by decide) (c.rl ▸ r1) w1
  obtain ⟨r2, w2⟩ := Leg.read_after_set_lastRefreshSlot _ _ _ _ f.vl h2
  have c := c.wL f (by decide) (by decide) (c.rl ▸ r2) w2
  unfold MktDelta
  rw [c.rd, c.rm]
theorem close_mktDelta {d m p : Ptr} (pf : PFrame d m p) {s t : SvmState}
    (long : Bool) (raw : UInt64) (wd : Bool) (room : StackRoom s 16)
    (h : (if long then closeSingleLegSide m Market.oiLongOff Market.rawBasisLongOff Market.adlLongOff raw wd
      else closeSingleLegSide m Market.oiShortOff Market.rawBasisShortOff Market.adlShortOff raw wd) s =
      .ok () t) : MktDelta s t d m := by
  have run : closeSingleLegSide m (InvMkt.sOi long) (InvMkt.sRaw long) (InvMkt.sAdl long) raw wd s =
      .ok () t := by
    cases long
    all_goals exact h
  obtain ⟨_, _, _, read, writes, _⟩ := InvMkt.closeSide_effect long pf.vm room run
  have hd := Dex.read_eq_of_structMemWrites pf.vd pf.vm Market.fieldSpans_fit pf.dm writes
  simp only [MktDelta, hd, read, mc, InvMkt.closedSide]
  split
  all_goals rfl
theorem clear_tail_mktDelta {d m p i : Ptr} (pf : PFrame d m p) (hi : i.toNat < 8)
    {s t : SvmState} (slot : UInt64) (room : StackRoom s 40) (h : (do
      Leg.set_side (legPtrAt p i) SIDE_FLAT
      Leg.set_rawBasis (legPtrAt p i) 0
      let _ ← Market.sub_activeLegs m 1
      syncLegMargins m p i slot
      freeLegIfEmpty p i : SolanaM Unit) s = .ok () t) : MktDelta s t d m := by
  have f := pf.leg hi
  have c := (Ctx.init : Ctx s s d m p (legPtrAt p i) _ _ _ _)
  stL8 (Leg.read_after_set_side _ _ _ _ f.vl hk) as s1 from s sp sp1
  stL (Leg.read_after_set_rawBasis _ _ _ _ f.vl hk) as s2 from s1 sp sp2
  sM (Market.read_after_sub_activeLegs _ _ _ _ _ _ f.vm hk) as s3 from s2 sp sp3
  bdn result mid hs
  have sr : StackRoom s3 40 := by rwa [StackRoom, sp3, sp2, sp1]
  have next := (sync_mktDelta pf hi sr hs).trans (free_mktDelta pf hi h)
  unfold MktDelta at next ⊢
  simpa only [c.rd, c.rm, mc] using next
theorem clear_rest_mktDelta {d m p i : Ptr} (pf : PFrame d m p) (hi : i.toNat < 8)
    {s t : SvmState} (slot raw : UInt64) (side : UInt8) (wd : Bool) (room : StackRoom s 56)
    (h : o13Rest m p i slot raw side wd s = .ok () t) : MktDelta s t d m := by
  unfold o13Rest at h
  rcases dmp_ifRun h with ⟨long, h⟩ | ⟨long, h⟩
  all_goals
    obtain ⟨⟨⟩, mid, close, tail⟩ := (bind_ok_iff ..).mp h
    have run := (by simpa only [long, Bool.false_eq_true, ↓reduceIte] using close :
      (if side == SIDE_LONG then closeSingleLegSide m Market.oiLongOff Market.rawBasisLongOff
        Market.adlLongOff raw wd else closeSingleLegSide m Market.oiShortOff Market.rawBasisShortOff
        Market.adlShortOff raw wd) s = .ok () mid)
    exact (close_mktDelta pf (side == SIDE_LONG) raw wd (room.mono (by decide)) run).trans
      (clear_tail_mktDelta pf hi slot (StackStep.room_after room (closeSingleLegSide_frame pf (side == SIDE_LONG) raw wd
          (room.mono (by decide)) run).2) tail)
set_option hygiene false in
local macro "market_prefix " H:ident : tactic => `(tactic| (
  change $H ACC_MEM_LO (serializeTxWithCpi c metas signers ix w.progId hCpi) = .ok () sPost at run
  unfold $H at run
  obtain ⟨⟨dex, mkt, pfl, slice, pid⟩, sP, hParse, h⟩ := (bind_ok_iff ..).mp run
  dsimp only at h
  obtain ⟨_, s1, hChk, h⟩ := (bind_ok_iff ..).mp h
  obtain ⟨_, s2, hR1, h⟩ := (bind_ok_iff ..).mp h
  obtain ⟨_, s3, hR2, h⟩ := (bind_ok_iff ..).mp h
  obtain ⟨u, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := dmp_prefix hCpi bounds hParse hChk hR1 hR2
  have pf := u.pf))
def Trade1MktDelta (w : TypedWorld) (o : LiveOp) : Prop :=
  ∀ {c metas signers ix hCpi sPost}, AgaveTxBounds c metas signers ix → w.Inv c →
    MarketSums w.progId c w.dexKey →
    o.handler ACC_MEM_LO (serializeTxWithCpi c metas signers ix w.progId hCpi) = .ok () sPost →
    ∀ u0 : DMPCtx c metas signers ix w.progId, w.dexKey = u0.b.key 0 →
      MktDelta (u0.b.sPreCpi hCpi) sPost (u0.b.dataPtr 0) (u0.b.dataPtr 1)
theorem claimResolved_mktDelta : Trade1MktDelta w .claimResolved := by
  intro c metas signers ix hCpi sPost bounds inv sums run u0 eq
  market_prefix Core.TradeAndLiqOps.handleClaimResolved
  generalize hs0 : serializeTxWithCpi c metas signers ix w.progId hCpi = s0 at h
  svm_peel_all h
  obtain ⟨idx, sF, find, h⟩ := (bind_ok_iff ..).mp h
  obtain ⟨same, _⟩ := TypedKernelInvPfl.findLegLoop_pure _ _ _ _ _ _ _ rfl find
  subst sF
  svm_peel_step h
  have hi : idx.toNat < 8 := UInt64.lt_iff_toNat_lt.mp hg
  svm_peel_all h
  subst hs0
  rcases dmp_ifRun h with ⟨_, h⟩ | ⟨_, h⟩
  · svm_peel_step h
    exact claim_tail_mktDelta pf hi _ _ h
  · obtain ⟨pay, mid, hp, h⟩ := (bind_ok_iff ..).mp h
    have room := TypedCommitAndSplBridge.serializeTxWithCpi_stackRoom c metas signers ix w.progId hCpi
      (k := 8) (by decide)
    exact (stack_mktDelta pf (mulDiv64_step room hp).2.2.2.1).trans (claim_tail_mktDelta pf hi _ _ h)
theorem refreshLeg_mktDelta : Trade1MktDelta w .refreshLeg := by
  intro c metas signers ix hCpi sPost bounds inv sums run u0 eq
  market_prefix Core.TradeAndLiqOps.handleRefreshLeg
  svm_peel_step h
  obtain ⟨slot, sC, clock, h⟩ := (bind_ok_iff ..).mp h
  have room := TypedCommitAndSplBridge.serializeTxWithCpi_stackRoom c metas signers ix w.progId hCpi
    (k := 96) (by decide)
  have step := o13_clock (room.mono (by decide)) clock
  have sr : StackRoom sC 56 := StackStep.room_after room step.2
  have c := (Ctx.init : Ctx _ _ _ _ _ (legPtrAt (u.b.dataPtr 2) 0) _ _ _ _).stackOnly
    (pf.leg (i := 0) (by decide)) step.1
  apply (stack_mktDelta pf step.1).trans
  svm_peel_all h
  obtain ⟨idx, sF, find, h⟩ := (bind_ok_iff ..).mp h
  obtain ⟨same, hFirst⟩ := findLegLoop_spec (h := find)
  subst sF
  svm_peel_step h
  have hi : idx.toNat < 8 := UInt64.lt_iff_toNat_lt.mp hg
  svm_peel_step h
  rcases dmp_ifRun h with ⟨_, h⟩ | ⟨_, h⟩
  all_goals
    svm_peel_step h
    rcases dmp_ifRun h with ⟨_, h⟩ | ⟨_, h⟩
    · svm_peel_step h
      rcases dmp_ifRun h with ⟨_, h⟩ | ⟨_, h⟩
      all_goals
        svm_peel_step h
        obtain ⟨_, _, hm, h⟩ := (bind_ok_iff ..).mp h
        obtain ⟨_, stepM⟩ := mulDiv64CeilSat_spec (by decide) (sr.mono (by decide)) hm
        svm_peel_all h
        exact probe_mktDelta pf hi _ stepM.2.1 ((storeU8_ok_iff ..).mpr rfl) h
    · svm_peel_step h
      obtain ⟨rr, mid, settle, free⟩ := (bind_ok_iff ..).mp h
      exact (settleAndRefreshLeg_mktDelta pf hi sr settle).trans (free_mktDelta pf hi free)
theorem clearDeadLeg_mktDelta : Trade1MktDelta w .clearDeadLeg := by
  intro c metas signers ix hCpi sPost bounds inv sums run u0 eq
  market_prefix Core.TradeAndLiqOps.handleClearDeadLeg
  have room := TypedCommitAndSplBridge.serializeTxWithCpi_stackRoom c metas signers ix w.progId hCpi
    (k := 2048) (by decide)
  svm_peel_step h
  bdn slot sC clock
  obtain ⟨clockMem, clockStep⟩ := o13_clock (room.mono (by decide)) clock
  svm_peel_step h
  bdn idx sF find
  obtain ⟨rfl, hFirst⟩ := findLegLoop_spec (h := find)
  svm_peel_step h
  have hi : idx.toNat < 8 := UInt64.lt_iff_toNat_lt.mp hg
  iterate 2 svm_peel_step h
  bdn sf mid settle
  have active := o10_first hFirst hi
  have sr := o13_room room clockStep (show 56 + 40 ≤ 2048 from by decide)
  have c := (Ctx.init : Ctx _ _ _ _ _ (legPtrAt (u.b.dataPtr 2) idx) _ _ _ _).stackOnly (pf.leg hi) clockMem
  have balance := settleAndRefreshLeg_mktDelta pf hi sr settle
  obtain ⟨_, stack, _⟩ := o13_settle_cert pf hi sr active settle
  obtain ⟨s3, freshMem, freshStep, rest⟩ := o13_fresh_branch pf (input := ACC_MEM_LO)
    (mkt := u.b.slotPtr 1) (pfl := u.b.slotPtr 2) (progId := u.b.progIdPtr)
    (fData := AccountView.dataPtr (u.b.slotPtr 2)) (curSlot := slot)
    (o13_room room (clockStep.trans stack) (by decide)) h
  exact (stack_mktDelta pf clockMem).trans (balance.trans ((stack_mktDelta pf freshMem).trans
    (clear_rest_mktDelta pf hi slot _ _ _ (o13_room room ((clockStep.trans stack).trans freshStep) (by decide)) rest)))
theorem trade1_preserves_marketSums {o : LiveOp} {hCpi : VerifyCpiHandler}
    (scope : o ∈ [.refreshLeg, .clearDeadLeg, .claimResolved]) (inv : w.Inv c) (sums : MarketSums w.progId c w.dexKey)
    (bounds : AgaveTxBounds c metas signers ix) (_policy : CpiPolicyAgave w.progId hCpi)
    (run : o.handler ACC_MEM_LO (serializeTxWithCpi c metas signers ix w.progId hCpi) = .ok () sPost) :
    MarketSums w.progId (commitTx c metas signers sPost) w.dexKey := by
  have certificate : ∃ u : DMPCtx c metas signers ix w.progId,
      TxCert (u.b.sPreCpi hCpi) sPost (u.b.dataPtr 0) (u.b.dataPtr 1) (u.b.dataPtr 2) := by
    cases o
    all_goals simp at scope
    case refreshLeg => exact handleRefreshLeg_cert w bounds run
    case claimResolved => exact handleClaimResolved_cert w bounds run
    case clearDeadLeg =>
      obtain ⟨u, _, _, _, _, cert⟩ := handleClearDeadLeg_core_spec w bounds run
      exact ⟨u, cert⟩
  obtain ⟨u0, cert⟩ := certificate
  have hs := serializeTxWithCpi_mem c metas signers ix w.progId hCpi
  apply dmp_marketSums u0 inv sums (fun x hx => (cert.1 x hx).trans (congrFun hs x))
  · have initial : DMId u0.b.sPre (u0.b.sPreCpi hCpi)
        (u0.b.dataPtr 0) (u0.b.dataPtr 1) (u0.b.dataPtr 2) :=
      ⟨congrArg Dex.magic (dmp_dex_mem hs _), congrArg Market.magic (dmp_mkt_mem hs _),
        congrArg Market.dex (dmp_mkt_mem hs _), congrArg PortfolioHeader.magic (dmp_hdr_mem hs _),
        congrArg PortfolioHeader.dex (dmp_hdr_mem hs _)⟩
    exact initial.trans cert.2.1
  · intro eq
    suffices delta : MktDelta (u0.b.sPreCpi hCpi) sPost (u0.b.dataPtr 0) (u0.b.dataPtr 1) by
      exact (MktDelta.of_reads (dmp_dex_mem hs _) (dmp_mkt_mem hs _)).trans delta
    cases o
    all_goals simp at scope
    case claimResolved => exact claimResolved_mktDelta bounds inv sums run u0 eq
    case refreshLeg => exact refreshLeg_mktDelta bounds inv sums run u0 eq
    case clearDeadLeg => exact clearDeadLeg_mktDelta bounds inv sums run u0 eq
end Percolator.Verify.TypedMarketSumsT1
open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedMarketSumsT1."
