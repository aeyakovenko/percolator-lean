/-
  Percolator.Verify.TypedWindDownMulti -- wind-down Part 2 over the compiled permissionless `Core.dispatch`:
  (1) final-claimant `ClaimResolved` sweep and all-claimants exit (`Σ claim ≤ totalPosPnl`),
  (2) `RefreshLeg` `probeBankrupt` (`optFlag = 2`, opcode `IxOp.refreshLeg = 10`) marks a bankrupt leg and a `k`-step
  sequence marks every bankrupt leg of a portfolio, so multi-bankrupt portfolios cannot deadlock during the
  permissionless probe sequence.
-/
import Percolator.Verify.TypedWindDownComplete
import Percolator.Verify.TypedGeneralLiveness
import Percolator.Verify.TypedSequentialShortfall
namespace Percolator.Verify.TypedWindDownMulti
open LeanSVM hiding addU64At subU64At requireNonDup requireSigner requireWritable requireKeyEq requireKeyNe getClockSlot
open LeanSVM.Verify HandlerAuto ExecAuto SymExec TxBuilderAuto WireAuto WireAuto.CpiBufAuto ChainLiveness
open TxCommitFrame TxForward FrameAuto ConstructiveChainAuto Percolator.TypedAccounts TxBuilderAuto
open TypedWindDownAndLiveness TypedWindDownTrace TypedOutageExit TypedWindDownComplete
open Percolator.Core.Kernels.Specs TypedSequentialShortfall
/-- Leg view ignoring the two fields a `probeBankrupt` stamp writes. -/
def LegV (l : Leg) : Leg := { l with bankruptMark := 0, lastRefreshSlot := 0 }
/-- Per-probe preconditions on a leg view `V`: first-match scan, target leg and the bankruptcy loss bound. -/
structure Pk (mktKey : Pubkey) (M : Market) (H : PortfolioHeader) (V : Nat → Leg) (idx : UInt64) : Prop where
  lt : idx.toNat < 8
  first : ∀ j < idx.toNat, (V j).active = 0 ∨ (V j).marketId ≠ M.marketId
  target : (V idx.toNat).active ≠ 0 ∧ (V idx.toNat).marketId = M.marketId ∧ (V idx.toNat).market = mktKey ∧
    (V idx.toNat).side ≠ SIDE_FLAT ∧ 0 < (V idx.toNat).rawBasis
  loss : let l := V idx.toNat
    let k := if l.side == SIDE_LONG then M.kLong else M.kShort
    k < l.entryK ∧ l.posPnl.toNat + H.capital.toNat + l.lockedMm.toNat <
      min (2 ^ 64 - 1) ((l.rawBasis.toNat * (l.entryK - k).toNat + (POS_SCALE * K_SCALE).toNat - 1) /
        (POS_SCALE * K_SCALE).toNat)
theorem Pk.raw {mktKey : Pubkey} {M : Market} {H : PortfolioHeader} {idx : UInt64} (S : Nat → Leg)
    (p : Pk mktKey M H (fun j => LegV (S j)) idx) : Pk mktKey M H S idx := ⟨p.lt, p.first, p.target, p.loss⟩
theorem LegV_stamp (l : Leg) (a : UInt8) (b : UInt64) :
    LegV { l with bankruptMark := a, lastRefreshSlot := b } = LegV l := rfl
theorem Pk.congr {mktKey : Pubkey} {M : Market} {H H' : PortfolioHeader} {V V' : Nat → Leg} {idx : UInt64}
    (p : Pk mktKey M H V idx) (hv : ∀ j < 8, V' j = V j) (hh : H' = H) : Pk mktKey M H' V' idx := by
  subst hh
  refine ⟨p.lt, fun j hj => ?_, ?_, ?_⟩
  · have := p.lt
    rw [hv j (by omega)]
    exact p.first j hj
  · rw [hv _ p.lt]
    exact p.target
  · rw [hv _ p.lt]
    exact p.loss
/-- Strong compiled `probeBankrupt` (`RefreshLeg`, `optFlag = 2`): stamps only the target leg's `bankruptMark` and
`lastRefreshSlot`, while dex, market, portfolio header and every sibling slot are unchanged in all decoded fields. -/
theorem probe_strong (c : Chain) (pid dexKey mktKey pflKey : Pubkey) (d m f : ChainAcct)
    (bounds : AgaveTxBounds c (probeMetas dexKey mktKey pflKey) [] probeIx)
    (distinct : [dexKey, mktKey, pflKey].Nodup) (hd : c.accts dexKey = some d) (hm : c.accts mktKey = some m)
    (hf : c.accts pflKey = some f) (owner : d.owner = pid ∧ m.owner = pid ∧ f.owner = pid)
    (size : d.data.size = Dex.size.toNat ∧ m.data.size = Market.size.toNat ∧
      f.data.size = portfolioLayout.totalSize.toNat)
    (magic : (Dex.readBytes d.data).magic = MAGIC_DEX ∧ (Market.readBytes m.data).magic = MAGIC_MARKET ∧
      (PortfolioHeader.readBytes f.data).magic = MAGIC_PORTFOLIO)
    (linked : (Market.readBytes m.data).dex = dexKey ∧ (PortfolioHeader.readBytes f.data).dex = dexKey)
    (live : (Market.readBytes m.data).status = STATUS_ACTIVE ∨ (Market.readBytes m.data).status = STATUS_WINDDOWN)
    (idx : UInt64) (po : Pk mktKey (Market.readBytes m.data) (PortfolioHeader.readBytes f.data)
      (portfolioLayout.readSlotBytes f.data) idx) :
    ∃ t, Core.dispatch ACC_MEM_LO (serializeTx c (probeMetas dexKey mktKey pflKey) [] probeIx pid) = .ok () t ∧
      let post := commitTx c (probeMetas dexKey mktKey pflKey) [] t
      (∃ d' m' f', post.accts dexKey = some d' ∧ post.accts mktKey = some m' ∧ post.accts pflKey = some f' ∧
        d'.owner = pid ∧ m'.owner = pid ∧ f'.owner = pid ∧ d'.data.size = d.data.size ∧ m'.data.size = m.data.size ∧
        f'.data.size = f.data.size ∧ Dex.readBytes d'.data = Dex.readBytes d.data ∧
        Market.readBytes m'.data = Market.readBytes m.data ∧
        PortfolioHeader.readBytes f'.data = PortfolioHeader.readBytes f.data ∧
        portfolioLayout.readSlotBytes f'.data idx.toNat = { portfolioLayout.readSlotBytes f.data idx.toNat with
          bankruptMark := 1, lastRefreshSlot := c.slot } ∧
        ∀ j, j < 8 → j ≠ idx.toNat → portfolioLayout.readSlotBytes f'.data j = portfolioLayout.readSlotBytes f.data j) ∧
      ∀ key, key ≠ dexKey → key ≠ mktKey → key ≠ pflKey → post.accts key = c.accts key := by
  obtain ⟨idxLt, first, target, loss⟩ := po
  let S := exitSetup (ix := probeIx) pid (by decide) distinct hd hm hf size
  obtain ⟨pf, checks, rd, epi⟩ := exitFacts S hd hm hf owner size magic linked idxLt first
    ⟨target.1, target.2.1, target.2.2.1⟩
  let L := portfolioLayout.readSlotBytes f.data idx.toNat
  let M := Market.readBytes m.data
  let H := PortfolioHeader.readBytes f.data
  let lp := Core.Kernels.legPtrAt (S.slots.dataPtr 2) idx
  let k := if L.side == SIDE_LONG then M.kLong else M.kShort
  obtain ⟨clk, clock, clockFrame, spr⟩ := clock_sample S.slots
  obtain ⟨pre, _⟩ := rd _ (MemStackOr.refl _ _)
  obtain ⟨c0, scan⟩ := rd clk clockFrame
  obtain ⟨lossV, ls, runLoss, hLoss, lossFrame⟩ := ceil_sat_run (a := L.rawBasis) (b := L.entryK - k)
    (d := POS_SCALE * K_SCALE) (by decide) (show 8 ≤ clk.stackSp.toNat ∧ _ from spr ▸ by decide)
  obtain ⟨cL, _⟩ := rd ls (clockFrame.trans_same lossFrame)
  have available : L.posPnl.toNat + H.capital.toNat + L.lockedMm.toNat < lossV.toNat := hLoss.symm ▸ loss.2
  have enough1 : L.posPnl.toNat + H.capital.toNat < 2 ^ 64 :=
    Nat.lt_of_le_of_lt (Nat.le_add_right _ _) (Nat.lt_trans available lossV.toNat_lt)
  have enough2 : (L.posPnl + H.capital).toNat + L.lockedMm.toNat < 2 ^ 64 :=
    u64_add_toNat_noWrap enough1 ▸ Nat.lt_trans available lossV.toNat_lt
  have greater : L.posPnl + H.capital + L.lockedMm < lossV := UInt64.lt_iff_toNat_lt.mpr
    (u64_add_toNat_noWrap enough2 ▸ u64_add_toNat_noWrap enough1 ▸ available)
  have opt : loadU8 (ixSlice S.slots).ptr 1 clk = .ok 2 clk := (loadU8_ok_iff ..).mpr
    ⟨((clockFrame.readU8_outside S.slots.ixSpanValid (S.slots.ixSlice_len_toNat ▸ by decide) (by simp)).trans
      (S.ixByte 1 (by decide))).symm, rfl⟩
  let sMark := ls.writeU8 (lp + Leg.bankruptMarkOff) 1
  let sStamp := sMark.writeU64 (lp + Leg.lastRefreshSlotOff) c.slot
  have kTail : (Leg.get_entryK lp >>= fun entryK => do
      SolanaM.require (decide (entryK > k)) PErr.positionHealthy
      let loss ← Core.Kernels.mulDiv64CeilSat L.rawBasis (entryK - k) (POS_SCALE * K_SCALE)
      let __do_lift ← Leg.get_posPnl lp
      let __do_lift_1 ← PortfolioHeader.get_capital (S.slots.dataPtr 2)
      let avail1 ← checkedAdd64 __do_lift __do_lift_1
      let __do_lift ← Leg.get_lockedMm lp
      let availTot ← checkedAdd64 avail1 __do_lift
      SolanaM.require (decide (loss > availTot)) PErr.positionHealthy
      Leg.set_bankruptMark lp 1
      Leg.set_lastRefreshSlot lp c.slot) clk = .ok () sStamp :=
    bind_step (fieldRun Leg.entryK c0.rl) <| bind_step (guard (decide_eq_true loss.1)) <| bind_step runLoss <|
    bind_step (fieldRun Leg.posPnl cL.rl) <| bind_step (fieldRun PortfolioHeader.capital cL.rh) <|
    bind_step (checkedAdd64_succeeds L.posPnl H.capital ls enough1) <| bind_step (fieldRun Leg.lockedMm cL.rl) <|
    bind_step (checkedAdd64_succeeds _ _ ls enough2) (bind_step (guard (decide_eq_true greater)) rfl)
  have hrun : Core.TradeAndLiqOps.handleRefreshLeg ACC_MEM_LO S.slots.sPre = .ok () sStamp := by
    unfold Core.TradeAndLiqOps.handleRefreshLeg
    refine bind_step (dexMarketPortfolio_unpack S.slots rfl rfl rfl) <| checks _ _ <|
      bind_step (fieldRun Market.status pre.rm) <|
      bind_step (guard ((Bool.or_eq_true _ _).mpr (live.imp beq_iff_eq.mpr beq_iff_eq.mpr))) <|
      bind_step clock <| scan _ _ ?_
    rw [ite_eq_left (show UInt64.ofNat probeIx.size ≥ 2 by decide)]
    refine bind_step opt <| bind_step (fieldRun Leg.side c0.rl) <| bind_step (fieldRun Leg.rawBasis c0.rl) <|
      bind_step (guard ((Bool.and_eq_true _ _).mpr ⟨bne_iff_ne.mpr target.2.2.2.1, decide_eq_true target.2.2.2.2⟩)) ?_
    by_cases hs : (L.side == SIDE_LONG) = true
    · rw [ite_eq_left hs]
      exact bind_step ((Market.get_kLong_ok_iff ..).mpr
        ⟨(ite_eq_left hs : k = _).trans (congrArg Market.kLong c0.rm.symm), rfl⟩) kTail
    · rw [ite_eq_right hs]
      exact bind_step ((Market.get_kShort_ok_iff ..).mpr
        ⟨(ite_eq_right hs : k = _).trans (congrArg Market.kShort c0.rm.symm), rfl⟩) kTail
  obtain ⟨readMark, writeMark⟩ := Leg.read_after_set_bankruptMark lp 1 ls sMark (pf.leg idxLt).vl rfl
  obtain ⟨readStamp, writeStamp⟩ := Leg.read_after_set_lastRefreshSlot lp c.slot sMark sStamp (pf.leg idxLt).vl rfl
  have c3 := (cL.wL (pf.leg idxLt) (by decide) (by decide) (show Leg.read sMark lp = { L with bankruptMark := 1 } by
    rw [readMark]
    exact congrArg (fun l => { l with bankruptMark := 1 }) cL.rl) writeMark).wL (pf.leg idxLt) (by decide) (by decide)
    (show Leg.read sStamp lp = { L with bankruptMark := 1, lastRefreshSlot := c.slot } by
      rw [readStamp, readMark]
      exact congrArg (fun l => { l with bankruptMark := 1, lastRefreshSlot := c.slot }) cL.rl) writeStamp
  refine ⟨sStamp, (route_serialized bounds (by decide)).trans hrun,
    epi ls sStamp (clockFrame.trans_same lossFrame) (op17_wall_of_ctx (pf.leg idxLt) c3) fun _ _ _ eD eM eH eL eO => ?_⟩
  exact ⟨eD.trans c3.rd, eM.trans c3.rm, eH.trans c3.rh, eL.trans c3.rl, eO⟩
/-- Dex and portfolio account facts a probe needs. -/
structure Acc (pid dexKey : Pubkey) (d f : ChainAcct) : Prop where
  dOwn : d.owner = pid
  fOwn : f.owner = pid
  dSize : d.data.size = Dex.size.toNat
  fSize : f.data.size = portfolioLayout.totalSize.toNat
  dMagic : (Dex.readBytes d.data).magic = MAGIC_DEX
  fMagic : (PortfolioHeader.readBytes f.data).magic = MAGIC_PORTFOLIO
  fDex : (PortfolioHeader.readBytes f.data).dex = dexKey
/-- Market account facts a probe needs (live market linked to the dex). -/
structure MAcc (pid dexKey : Pubkey) (m : ChainAcct) : Prop where
  own : m.owner = pid
  size : m.data.size = Market.size.toNat
  magic : (Market.readBytes m.data).magic = MAGIC_MARKET
  dex : (Market.readBytes m.data).dex = dexKey
  live : (Market.readBytes m.data).status = STATUS_ACTIVE ∨ (Market.readBytes m.data).status = STATUS_WINDDOWN
/-- Stamp-invariant view of a portfolio's slots. -/
abbrev VW (f : ChainAcct) (j : Nat) : Leg := LegV (portfolioLayout.readSlotBytes f.data j)
/-- Successful permissionless dispatch with the exact account metas and instruction bytes. -/
def ExactTx (E : Pr) (metas : List TxAccMeta) (ix : ByteArray) (a b : Chain) : Prop :=
  ∃ t, AgaveTxBounds a metas [] ix ∧
    Core.dispatch ACC_MEM_LO (serializeTx a metas [] ix E.pid) = .ok () t ∧ b = commitTx a metas [] t

/-- Ordered transactions, retaining the exact metas and bytes of every dispatch. -/
def ExactTxs (E : Pr) : List (List TxAccMeta × ByteArray) → Chain → Chain → Prop
  | [], a, b => a = b
  | (metas, ix) :: xs, a, b => ∃ c, ExactTx E metas ix a c ∧ ExactTxs E xs c b

theorem exactTxs_append (E : Pr) : ∀ xs ys a b c,
    ExactTxs E xs a b → ExactTxs E ys b c → ExactTxs E (xs ++ ys) a c
  | [], _, _, _, _, rfl, h => h
  | _ :: _, _, _, _, _, ⟨x, hx, ht⟩, h => ⟨x, hx, exactTxs_append E _ _ _ _ _ ht h⟩

/-- **Op 10 `probeBankrupt` (`optFlag = 2`)**: one compiled permissionless `Core.dispatch` marks the bankrupt leg
`bankruptMark = 1` (stamping `lastRefreshSlot`), leaving the dex, market, header and all sibling slots untouched. -/
theorem op10_probeBankrupt_marks_leg (E : Pr) {dexKey mktKey pflKey : Pubkey} {c : Chain} {d m f : ChainAcct}
    {idx : UInt64} (cdb : ChainDataBounded c) (nd : [dexKey, mktKey, pflKey].Nodup) (hd : c.accts dexKey = some d)
    (hm : c.accts mktKey = some m) (hf : c.accts pflKey = some f) (da : Acc E.pid dexKey d f)
    (ma : MAcc E.pid dexKey m) (po : Pk mktKey (Market.readBytes m.data) (PortfolioHeader.readBytes f.data)
      (VW f) idx) :
    ∃ c' d' m' f', (StpOp E IxOp.refreshLeg c c' ∧
      ExactTx E (probeMetas dexKey mktKey pflKey) probeIx c c') ∧
      ChainDataBounded c' ∧ c'.accts dexKey = some d' ∧
      c'.accts mktKey = some m' ∧ c'.accts pflKey = some f' ∧ Acc E.pid dexKey d' f' ∧ MAcc E.pid dexKey m' ∧
      Dex.readBytes d'.data = Dex.readBytes d.data ∧ Market.readBytes m'.data = Market.readBytes m.data ∧
      PortfolioHeader.readBytes f'.data = PortfolioHeader.readBytes f.data ∧
      portfolioLayout.readSlotBytes f'.data idx.toNat = { portfolioLayout.readSlotBytes f.data idx.toNat with
        bankruptMark := 1, lastRefreshSlot := c.slot } ∧
      (∀ j, j < 8 → j ≠ idx.toNat → portfolioLayout.readSlotBytes f'.data j = portfolioLayout.readSlotBytes f.data j) ∧
      c'.slot = c.slot ∧ ∀ k, k ≠ dexKey → k ≠ mktKey → k ≠ pflKey → c'.accts k = c.accts k := by
  have bd : AgaveTxBounds c (probeMetas dexKey mktKey pflKey) [] probeIx :=
    bounds_of_cdb _ _ _ cdb (by simp [probeMetas]) (by decide)
  obtain ⟨t, ok, ⟨d', m', f', hd', hm', hf', od, om, ofp, sd, sm, sf, rd, rm, rh, rs, sib⟩, fr⟩ :=
    probe_strong c E.pid dexKey mktKey pflKey d m f bd nd hd hm hf ⟨da.dOwn, ma.own, da.fOwn⟩
      ⟨da.dSize, ma.size, da.fSize⟩ ⟨da.dMagic, ma.magic, da.fMagic⟩ ⟨ma.dex, da.fDex⟩ ma.live idx
      (Pk.raw _ po)
  exact ⟨_, d', m', f', ⟨⟨agaveStep_of_dispatch_ok bd ok (by simp), _, _, t, bd, by decide, by decide, ok, rfl⟩,
      ⟨t, bd, ok, rfl⟩⟩,
    cdb_update3 cdb hd hm hf hd' hm' hf' sd sm sf fr, hd', hm', hf',
    ⟨od, ofp, sd.trans da.dSize, sf.trans da.fSize, rd ▸ da.dMagic, rh ▸ da.fMagic, rh ▸ da.fDex⟩,
    ⟨om, sm.trans ma.size, rm ▸ ma.magic, rm ▸ ma.dex, rm ▸ ma.live⟩, rd, rm, rh, rs, sib, rfl, fr⟩
/-- One market's probe: the market account, its leg slot index and the leg's stamp-invariant preconditions. -/
structure Pb where
  mkt : Pubkey
  macct : ChainAcct
  idx : UInt64
/-- **`#66` / `boring_80`**: for any list of bankrupt legs in distinct markets of one portfolio, a `k`-step
compiled permissionless `RefreshLeg(optFlag = 2)` sequence marks every one of them (`bankruptMark = 1`) and
preserves every other slot, the dex and the header. The later legs' bankruptcy preconditions need no earlier
mark, so no mutual-freshness deadlock arises. -/
theorem probeBankrupt_sequence_marks_all_bankrupt_legs (E : Pr) {dexKey pflKey : Pubkey} :
    ∀ (bs : List Pb) {c : Chain} {d f : ChainAcct}, ChainDataBounded c → (dexKey :: pflKey :: bs.map Pb.mkt).Nodup →
    c.accts dexKey = some d → c.accts pflKey = some f → Acc E.pid dexKey d f → (bs.map (·.idx.toNat)).Nodup →
    (∀ b ∈ bs, c.accts b.mkt = some b.macct ∧ MAcc E.pid dexKey b.macct ∧
      Pk b.mkt (Market.readBytes b.macct.data) (PortfolioHeader.readBytes f.data) (VW f) b.idx) →
    ∃ c' d' f', StepsNOp E IxOp.refreshLeg bs.length c c' ∧ ChainDataBounded c' ∧ c'.accts dexKey = some d' ∧
      c'.accts pflKey = some f' ∧ Acc E.pid dexKey d' f' ∧ Dex.readBytes d'.data = Dex.readBytes d.data ∧
      PortfolioHeader.readBytes f'.data = PortfolioHeader.readBytes f.data ∧
      (∀ b ∈ bs, portfolioLayout.readSlotBytes f'.data b.idx.toNat = { portfolioLayout.readSlotBytes f.data b.idx.toNat
        with bankruptMark := 1, lastRefreshSlot := c.slot }) ∧
      (∀ j, j < 8 → (∀ b ∈ bs, b.idx.toNat ≠ j) → portfolioLayout.readSlotBytes f'.data j =
        portfolioLayout.readSlotBytes f.data j) ∧
      ∀ k, k ≠ dexKey → k ≠ pflKey → k ∉ bs.map Pb.mkt → c'.accts k = c.accts k := by
  intro bs
  induction bs with
  | nil =>
    exact fun {c d f} cdb _ hd hf da _ _ => ⟨c, d, f, rfl, cdb, hd, hf, da, rfl, rfl,
      fun _ h => absurd h List.not_mem_nil, fun _ _ _ => rfl, fun _ _ _ _ => rfl⟩
  | cons b bs ih =>
    intro c d f cdb nd hd hf da hidx hb
    have hb0 := hb b (List.mem_cons_self ..)
    have nd3 : [dexKey, b.mkt, pflKey].Nodup := by
      simp only [List.map_cons, List.nodup_cons, List.mem_cons, List.mem_map, not_or] at nd ⊢
      grind
    obtain ⟨c1, d1, m1, f1, st, cdb1, hd1, -, hf1, da1, -, rdx, -, rhd, rslot, rsib, rcs, rfr⟩ :=
      op10_probeBankrupt_marks_leg E cdb nd3 hd hb0.1 hf da hb0.2.1 hb0.2.2
    have nd2 : (dexKey :: pflKey :: bs.map Pb.mkt).Nodup :=
      nd.sublist (List.Sublist.cons_cons _ (List.Sublist.cons_cons _ (List.sublist_cons_self _ _)))
    simp only [List.map_cons, List.nodup_cons, List.mem_cons, List.mem_map, not_or] at nd hidx
    have ne (b' : Pb) (h : b' ∈ bs) : b'.mkt ≠ dexKey ∧ b'.mkt ≠ pflKey ∧ b'.mkt ≠ b.mkt := by
      grind
    have hv (b' : Pb) (h : b' ∈ bs) : ∀ j < 8, VW f1 j = VW f j := by
      intro j hj
      by_cases e : j = b.idx.toNat
      · subst e
        rw [VW, VW, rslot]
        exact LegV_stamp _ _ _
      · rw [VW, VW, rsib j hj e]
    obtain ⟨c2, d2, f2, st2, cdb2, hd2, hf2, da2, rdx2, rhd2, rslot2, rsib2, rfr2⟩ := ih cdb1 nd2 hd1 hf1 da1
      hidx.2 fun b' h => ⟨(rfr _ (ne b' h).1 (ne b' h).2.2 (ne b' h).2.1).trans (hb b' (List.mem_cons_of_mem _ h)).1,
        (hb b' (List.mem_cons_of_mem _ h)).2.1,
        ((hb b' (List.mem_cons_of_mem _ h)).2.2.congr (hv b' h) rhd)⟩
    refine ⟨c2, d2, f2, ⟨c1, st.1, st2⟩, cdb2, hd2, hf2, da2, rdx2.trans rdx, rhd2.trans rhd, fun b' h => ?_,
      fun j hj hne => ?_, fun k h1 h2 h3 => ?_⟩
    · rcases List.mem_cons.mp h with rfl | h'
      · rw [rsib2 _ hb0.2.2.lt (fun b'' hb'' e => hidx.1 ⟨b'', hb'', e⟩)]
        exact rslot
      · rw [rslot2 b' h', rsib _ (hb b' (List.mem_cons_of_mem _ h')).2.2.lt fun e => hidx.1 ⟨b', h', e⟩, rcs]
    · exact (rsib2 j hj fun b' h' => hne b' (List.mem_cons_of_mem _ h')).trans
        (rsib j hj fun e => hne b (List.mem_cons_self ..) e.symm)
    · exact (rfr2 k h1 h2 fun h => h3 (List.mem_cons_of_mem _ h)).trans
        (rfr k h1 (fun h => h3 (h ▸ List.mem_cons_self ..)) h2)
/-- State after the final claimant is paid `P` in total: `realizedPool` and `totalPosPnl` are drained, the
remaining pool `rem` is swept into insurance (`P + rem` is the whole frozen pool). -/
def Done (M1 : Market) (D1 : Dex) (P : Nat) (X : Market) (Y : Dex) : Prop :=
  ∃ rem : UInt64, rem.toNat + P = M1.realizedPool.toNat ∧
    X = { M1 with realizedPool := 0, totalPosPnl := 0, insurance := M1.insurance + rem, insFronted := 0 } ∧
    ∃ tr tc : UInt64, Y = { D1 with
      totalResidual := tr, totalCapital := tc, totalInsurance := D1.totalInsurance + rem } ∧
      tr.toNat + P + rem.toNat = D1.totalResidual.toNat ∧ tc.toNat = D1.totalCapital.toNat + P
/-- **Final-claimant `ClaimResolved`** (compiled, permissionless): the claimant with `posPnl = remaining totalPosPnl`
is still paid `⌊claim * num / den⌋`, the handler then runs `sweepResolvedDust`, which drains `totalPosPnl` to `0`
and moves the leftover pool to insurance. Scope: insurance and buffer authorities are set (the reward-recipient
and orphan-buffer sweep branches are not covered). -/
theorem claim_final_step (E : Pr) {dexKey mktKey : Pubkey} {M1 : Market} {D1 : Dex} {P C : Nat} {c : Chain}
    {d m : ChainAcct} (j : Jb) (en : Env E.pid dexKey mktKey (Market.readBytes m.data) c d m)
    (nd : [dexKey, mktKey, j.key].Nodup) (hj : c.accts j.key = some j.acct)
    (cu : Cur M1 D1 P C (Market.readBytes m.data) (Dex.readBytes d.data)) (st : M1.status = STATUS_RESOLVED)
    (mkt : M1.dex = dexKey) (hden : M1.resolvedDen ≠ 0) (hdt : M1.resolvedDen.toNat = M1.totalPosPnl.toNat)
    (hN : M1.resolvedNum.toNat ≤ M1.realizedPool.toNat) (hres : M1.realizedPool.toNat ≤ D1.totalResidual.toNat)
    (hcap : D1.totalCapital.toNat + M1.realizedPool.toNat < 2 ^ 64) (co : COk E.pid dexKey mktKey M1 j)
    (budP : P + j.pay M1 ≤ M1.resolvedNum.toNat) (fin : C + j.leg.posPnl.toNat = M1.totalPosPnl.toNat)
    (hIA : M1.insuranceAuth ≠ Pubkey.zero) (hBA : M1.bufferAuth ≠ Pubkey.zero)
    (hI : M1.insurance.toNat + M1.realizedPool.toNat < 2 ^ 64)
    (hTI : D1.totalInsurance.toNat + M1.realizedPool.toNat < 2 ^ 64) :
    ∃ c' d' m', StpOp E IxOp.claimResolved c c' ∧ Env E.pid dexKey mktKey (Market.readBytes m'.data) c' d' m' ∧
      Done M1 D1 (P + j.pay M1) (Market.readBytes m'.data) (Dex.readBytes d'.data) ∧
      (∃ f', c'.accts j.key = some f' ∧ PortfolioHeader.readBytes f'.data =
        { j.hdr with capital := j.hdr.capital + UInt64.ofNat (j.pay M1) }) ∧
      ∀ k, k ≠ dexKey → k ≠ mktKey → k ≠ j.key → c'.accts k = c.accts k := by
  obtain ⟨⟨rp, tp, hX, e1, e2⟩, tr, tc, hY, e3, e4⟩ := cu
  have bd : AgaveTxBounds c (op17Metas dexKey mktKey j.key) [] op17Ix :=
    bounds_of_cdb _ _ _ en.cdb (by simp [op17Metas]) (by decide)
  have hc : j.leg.posPnl.toNat ≤ M1.resolvedDen.toNat := by omega
  have hp : j.pay M1 ≤ M1.resolvedNum.toNat := Nat.div_le_of_le_mul (Nat.mul_le_mul_right _ hc)
  have lt1 := M1.realizedPool.toNat_lt
  have hpay : (UInt64.ofNat (j.pay M1)).toNat = j.pay M1 := by
    rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
  have hrp : (UInt64.ofNat (j.pay M1)) ≤ rp := UInt64.le_iff_toNat_le.mpr (by omega)
  have hrem : (rp - UInt64.ofNat (j.pay M1)).toNat = rp.toNat - j.pay M1 := by
    rw [UInt64.toNat_sub_of_le _ _ hrp, hpay]
  have htr : (UInt64.ofNat (j.pay M1)) ≤ tr := UInt64.le_iff_toNat_le.mpr (by omega)
  have hrt : rp - UInt64.ofNat (j.pay M1) ≤ tr - UInt64.ofNat (j.pay M1) :=
    UInt64.le_iff_toNat_le.mpr (by
      rw [hrem, UInt64.toNat_sub_of_le _ _ htr, hpay]
      omega)
  obtain ⟨t, -, ok, ⟨d', m', f', hd', hm', hf', od', om', of', sd', sm', sf', rd', rm', rf', -, -⟩, fr⟩ :=
    TypedGeneralLiveness.op17_claimResolved_final_sweep c E.pid dexKey mktKey j.key d m j.acct bd nd en.hd en.hm hj
      ⟨en.od, en.om, co.own⟩ ⟨en.sd, en.sm, co.size⟩ ⟨en.dmagic, en.mmagic, co.magic⟩
      ⟨(congrArg Market.dex hX).trans mkt, co.linked⟩ (hX ▸ st) j.idx co.idxLt (hX ▸ co.first)
      (hX ▸ co.target) (hX ▸ hden)
      (hX ▸ Nat.lt_of_le_of_lt hp (Nat.lt_of_le_of_lt hN lt1))
      (by
        rw [hX]
        show j.pay M1 ≤ rp.toNat
        omega)
      (by
        rw [hX, hY]
        show j.pay M1 ≤ tr.toNat
        omega)
      (by
        rw [hX]
        show j.hdr.capital.toNat + j.pay M1 < 2 ^ 64
        have := co.cap
        omega)
      (by
        rw [hX, hY]
        show tc.toNat + j.pay M1 < 2 ^ 64
        omega)
      (by
        rw [hX]
        exact UInt64.toNat_inj.mp (by
          show j.leg.posPnl.toNat = tp.toNat
          omega))
      (by
        rw [hX, hY]
        show rp.toNat ≤ tr.toNat
        omega)
      (by
        rw [hX]
        exact hIA)
      (by
        rw [hX]
        exact hBA)
      (by
        rw [hX]
        show M1.insurance.toNat + (rp - UInt64.ofNat (j.pay M1)).toNat < 2 ^ 64
        omega)
      (by
        rw [hY, hX]
        show D1.totalInsurance.toNat + (rp - UInt64.ofNat (j.pay M1)).toNat < 2 ^ 64
        omega)
  have dm := (congrArg Dex.magic rd').trans en.dmagic
  have mm := (congrArg Market.magic rm').trans en.mmagic
  rw [hX] at rm' rf'
  rw [hX, hY] at rd'
  exact ⟨_, d', m', ⟨agaveStep_of_dispatch_ok bd ok (by simp), _, _, t, bd, by decide, by decide, ok, rfl⟩,
    ⟨cdb_update3 en.cdb en.hd en.hm hj hd' hm' hf' sd' sm' sf' fr, hd', hm', od', om', sd'.trans en.sd,
      sm'.trans en.sm, dm, mm, same_refl _⟩,
    ⟨rp - UInt64.ofNat (j.pay M1), by omega, rm', (tr - UInt64.ofNat (j.pay M1)) - (rp - UInt64.ofNat (j.pay M1)),
      tc + UInt64.ofNat (j.pay M1), rd', by
        rw [UInt64.toNat_sub_of_le _ _ hrt, UInt64.toNat_sub_of_le _ _ htr, hpay, hrem]
        omega, by
        rw [UInt64.toNat_add, hpay, Nat.mod_eq_of_lt (by omega)]
        omega⟩, ⟨f', hf', rf'⟩, fr⟩
theorem stepsN_snoc (E : Pr) (op : UInt8) : ∀ (n : Nat) {a b x : Chain}, StepsNOp E op n a b → StpOp E op b x →
    StepsNOp E op (n + 1) a x := by
  intro n
  induction n with
  | zero => exact fun h s => h ▸ ⟨_, s, rfl⟩
  | succ n ih => exact fun ⟨y, s1, s2⟩ s => ⟨y, s1, ih s2 s⟩
/-- All claimants whose claims total at most `totalPosPnl` (starting from the frozen resolved state): below the
total the live market keeps the `Cur` bookkeeping, at the total the last claimant's `claim_final_step` sweep
yields `Done`. -/
theorem claims_all (E : Pr) {dexKey mktKey : Pubkey} {M1 : Market} {D1 : Dex} (st : M1.status = STATUS_RESOLVED)
    (mkt : M1.dex = dexKey) (hden : M1.resolvedDen ≠ 0) (hdt : M1.resolvedDen.toNat = M1.totalPosPnl.toNat)
    (hN : M1.resolvedNum.toNat ≤ M1.realizedPool.toNat) (hres : M1.realizedPool.toNat ≤ D1.totalResidual.toNat)
    (hcap : D1.totalCapital.toNat + M1.realizedPool.toNat < 2 ^ 64) (cs : List Jb) {c : Chain} {d m : ChainAcct}
    (en : Env E.pid dexKey mktKey (Market.readBytes m.data) c d m) (nd : (dexKey :: mktKey :: cs.map Jb.key).Nodup)
    (hj : ∀ j ∈ cs, c.accts j.key = some j.acct ∧ COk E.pid dexKey mktKey M1 j)
    (cu : Cur M1 D1 0 0 (Market.readBytes m.data) (Dex.readBytes d.data))
    (bP : (cs.map (Jb.pay M1)).sum ≤ M1.resolvedNum.toNat)
    (bC : (cs.map (·.leg.posPnl.toNat)).sum ≤ M1.totalPosPnl.toNat)
    (sw : (cs.map (·.leg.posPnl.toNat)).sum = M1.totalPosPnl.toNat → M1.insuranceAuth ≠ Pubkey.zero ∧
      M1.bufferAuth ≠ Pubkey.zero ∧ M1.insurance.toNat + M1.realizedPool.toNat < 2 ^ 64 ∧
      D1.totalInsurance.toNat + M1.realizedPool.toNat < 2 ^ 64) :
    ∃ c' d' m', StepsNOp E IxOp.claimResolved cs.length c c' ∧
      Env E.pid dexKey mktKey (Market.readBytes m'.data) c' d' m' ∧
      (∀ j ∈ cs, ∃ f', c'.accts j.key = some f' ∧ PortfolioHeader.readBytes f'.data =
        { j.hdr with capital := j.hdr.capital + UInt64.ofNat (j.pay M1) }) ∧
      (∀ k, k ≠ dexKey → k ≠ mktKey → k ∉ cs.map Jb.key → c'.accts k = c.accts k) ∧
      ((cs.map (·.leg.posPnl.toNat)).sum < M1.totalPosPnl.toNat → Cur M1 D1 (cs.map (Jb.pay M1)).sum
        (cs.map (·.leg.posPnl.toNat)).sum (Market.readBytes m'.data) (Dex.readBytes d'.data)) ∧
      ((cs.map (·.leg.posPnl.toNat)).sum = M1.totalPosPnl.toNat → Done M1 D1 (cs.map (Jb.pay M1)).sum
        (Market.readBytes m'.data) (Dex.readBytes d'.data)) := by
  rcases Nat.lt_or_eq_of_le bC with hlt | heq
  · obtain ⟨c', d', m', s, en', cu', hh, fr⟩ := claims_run E st mkt hden hdt hN hres hcap cs en nd hj cu (by omega)
      (by omega)
    exact ⟨c', d', m', s, en', hh, fr, by simpa only [Nat.zero_add] using fun _ => cu',
      fun h => absurd h (by omega)⟩
  · have hD : 0 < M1.resolvedDen.toNat :=
      Nat.pos_of_ne_zero fun h => hden (UInt64.toNat_inj.mp (h.trans UInt64.toNat_zero.symm))
    obtain ⟨cs0, jf, e⟩ | e := (List.eq_nil_or_concat cs).symm
    · rw [List.concat_eq_append] at e
      subst e
      have hjf : jf.key ≠ dexKey ∧ jf.key ≠ mktKey ∧ jf.key ∉ cs0.map Jb.key := by
        simp only [List.map_append, List.map_cons, List.map_nil, List.nodup_cons, List.mem_cons, List.mem_append,
          List.not_mem_nil, or_false, not_or, List.nodup_append] at nd
        grind
      have nd0 : (dexKey :: mktKey :: cs0.map Jb.key).Nodup :=
        nd.sublist (List.Sublist.cons_cons _ (List.Sublist.cons_cons _ (by simp)))
      have nd3 : [dexKey, mktKey, jf.key].Nodup := nd.sublist (List.Sublist.cons_cons _ (List.Sublist.cons_cons _
        (by simp)))
      have sP : (cs0.map (Jb.pay M1)).sum + jf.pay M1 ≤ M1.resolvedNum.toNat := by
        simpa only [List.map_append, List.sum_append, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
          Nat.add_zero] using bP
      have sT : (cs0.map (·.leg.posPnl.toNat)).sum + jf.leg.posPnl.toNat = M1.totalPosPnl.toNat := by
        simpa only [List.map_append, List.sum_append, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
          Nat.add_zero] using heq
      have hk : ∀ j ∈ cs0, j.key ≠ dexKey ∧ j.key ≠ mktKey ∧ j.key ≠ jf.key := by
        intro j h
        have := List.mem_map_of_mem (f := Jb.key) h
        simp only [List.map_append, List.map_cons, List.map_nil, List.nodup_cons, List.mem_cons, List.mem_append,
          List.not_mem_nil, or_false, not_or, List.nodup_append] at nd
        grind
      have hp := (hj jf (by simp)).2.target.2.2.2.2.2
      obtain ⟨c1, d1, m1, s1, en1, cu1, hh1, fr1⟩ := claims_run E st mkt hden hdt hN hres hcap cs0 en nd0
        (fun j h => hj j (List.mem_append_left _ h)) cu (by omega) (by omega)
      have hsw := sw heq
      obtain ⟨c2, d2, m2, s2, en2, dn, ⟨f2, hf2, rf2⟩, fr2⟩ := claim_final_step E jf en1 nd3
        ((fr1 _ hjf.1 hjf.2.1 hjf.2.2).trans (hj jf (by simp)).1) cu1 st mkt hden hdt hN hres hcap (hj jf (by simp)).2
        (by omega) (by omega) hsw.1 hsw.2.1 hsw.2.2.1 hsw.2.2.2
      have hlen : (cs0 ++ [jf]).length = cs0.length + 1 := List.length_append ..
      refine ⟨c2, d2, m2, hlen ▸ stepsN_snoc E _ cs0.length s1 s2, en2, fun j hj' => ?_,
        fun k h1 h2 h3 => ?_, fun h => absurd heq (Nat.ne_of_lt h), fun _ => ?_⟩
      · rcases List.mem_append.mp hj' with h | h
        · obtain ⟨f', hf', rf'⟩ := hh1 j h
          exact ⟨f', (fr2 j.key (hk j h).1 (hk j h).2.1 (hk j h).2.2).trans hf', rf'⟩
        · rcases List.mem_singleton.mp h with rfl
          exact ⟨f2, hf2, rf2⟩
      · have h3' : k ∉ cs0.map Jb.key ∧ k ≠ jf.key := by simpa only [List.map_append, List.mem_append, List.map_cons,
          List.map_nil, List.mem_singleton, not_or] using h3
        exact (fr2 k h1 h2 h3'.2).trans (fr1 k h1 h2 h3'.1)
      · simpa only [List.map_append, List.sum_append, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
          Nat.add_zero, Nat.zero_add] using dn
    · subst e
      simp at heq
      omega
/-- **Composed zero-OI wind-down exit for every claimant list with `Σ claim ≤ totalPosPnl`** (including `=`, where
`totalPosPnl` drains to `0`): permissionless `ClearDeadLeg` drain, `ResolveMarket`, then arbitrary-order
`ClaimResolved`, each claimant paid `⌊claim * num / den⌋`. Below the total the live pot keeps `Cur` bookkeeping, at
the total the final claimant's `sweepResolvedDust` drains pool and `totalPosPnl` (`Done`: leftover to insurance,
needs `sw`, i.e. insurance/buffer authorities set — the reward-recipient and orphan-buffer branches are not covered). -/
theorem winddown_zero_oi_exit_all_claimants (E : Pr) {dexKey mktKey : Pubkey} {M0 : Market} {c : Chain}
    {d m : ChainAcct} (js cs : List Jb) (en : Env E.pid dexKey mktKey M0 c d m) (wind : M0.status = STATUS_WINDDOWN)
    (mkt : M0.dex = dexKey) (ol : M0.oiLong = 0) (os : M0.oiShort = 0)
    (nd : (dexKey :: mktKey :: (js ++ cs).map Jb.key).Nodup)
    (hj : ∀ j ∈ js, c.accts j.key = some j.acct ∧ JOk E.pid dexKey mktKey M0 j)
    (fit : AllFit (Market.readBytes m.data) js)
    (hdr : (drain (Market.readBytes m.data) js).rawBasisLong = 0 ∧
      (drain (Market.readBytes m.data) js).rawBasisShort = 0 ∧ (drain (Market.readBytes m.data) js).activeLegs = 0)
    (pnl : M0.totalPosPnl ≠ 0)
    (hcs : ∀ j ∈ cs, c.accts j.key = some j.acct ∧
      COk E.pid dexKey mktKey (resolvedM (drain (Market.readBytes m.data) js)) j)
    (hres : M0.realizedPool.toNat ≤ (Dex.readBytes d.data).totalResidual.toNat)
    (hcap : (Dex.readBytes d.data).totalCapital.toNat + M0.realizedPool.toNat < 2 ^ 64)
    (hsum : (cs.map (·.leg.posPnl.toNat)).sum ≤ M0.totalPosPnl.toNat)
    (sw : (cs.map (·.leg.posPnl.toNat)).sum = M0.totalPosPnl.toNat →
      (resolvedM (drain (Market.readBytes m.data) js)).insuranceAuth ≠ Pubkey.zero ∧
      (resolvedM (drain (Market.readBytes m.data) js)).bufferAuth ≠ Pubkey.zero ∧
      (resolvedM (drain (Market.readBytes m.data) js)).insurance.toNat +
        (resolvedM (drain (Market.readBytes m.data) js)).realizedPool.toNat < 2 ^ 64 ∧
      (Dex.readBytes d.data).totalInsurance.toNat + M0.realizedPool.toNat < 2 ^ 64) :
    let R := resolvedM (drain (Market.readBytes m.data) js)
    ∃ c₁ c₂ c₃ d₃ m₃, StepsNOp E IxOp.clearDeadLeg js.length c c₁ ∧ StpOp E IxOp.resolveMarket c₁ c₂ ∧
      StepsNOp E IxOp.claimResolved cs.length c₂ c₃ ∧
      (∃ m₂, c₂.accts mktKey = some m₂ ∧ Market.readBytes m₂.data = R ∧ R.status = STATUS_RESOLVED ∧
        R.resolvedNum = min R.realizedPool R.totalPosPnl ∧ R.resolvedDen = M0.totalPosPnl) ∧
      (∀ j ∈ cs, ∃ f', c₃.accts j.key = some f' ∧ PortfolioHeader.readBytes f'.data =
        { j.hdr with capital := j.hdr.capital + UInt64.ofNat (j.pay R) }) ∧
      (cs.map (Jb.pay R)).sum ≤ R.resolvedNum.toNat ∧ c₃.accts mktKey = some m₃ ∧
      Env E.pid dexKey mktKey (Market.readBytes m₃.data) c₃ d₃ m₃ ∧
      ((cs.map (·.leg.posPnl.toNat)).sum < M0.totalPosPnl.toNat → Cur R (Dex.readBytes d.data)
        (cs.map (Jb.pay R)).sum (cs.map (·.leg.posPnl.toNat)).sum (Market.readBytes m₃.data) (Dex.readBytes d₃.data)) ∧
      ((cs.map (·.leg.posPnl.toNat)).sum = M0.totalPosPnl.toNat → Done R (Dex.readBytes d.data)
        (cs.map (Jb.pay R)).sum (Market.readBytes m₃.data) (Dex.readBytes d₃.data)) := by
  rw [List.map_append] at nd
  have nd1 : (dexKey :: mktKey :: js.map Jb.key).Nodup :=
    nd.sublist (List.Sublist.cons_cons _ (List.Sublist.cons_cons _ (List.sublist_append_left ..)))
  have nd2 : (dexKey :: mktKey :: cs.map Jb.key).Nodup :=
    nd.sublist (List.Sublist.cons_cons _ (List.Sublist.cons_cons _ (List.sublist_append_right ..)))
  have dm : dexKey ≠ mktKey := fun h => (List.nodup_cons.mp nd).1 (h ▸ List.mem_cons_self ..)
  have hk : ∀ j ∈ cs, j.key ≠ dexKey ∧ j.key ≠ mktKey ∧ j.key ∉ js.map Jb.key := by
    intro j hj
    have hm : j.key ∈ cs.map Jb.key := List.mem_map_of_mem hj
    have tl := List.nodup_cons.mp (List.nodup_cons.mp nd).2
    exact ⟨fun h => (List.nodup_cons.mp nd).1 (List.mem_cons_of_mem _ (List.mem_append_right _ (h ▸ hm))),
      fun h => tl.1 (List.mem_append_right _ (h ▸ hm)), fun h => (List.nodup_append.mp tl.2).2.2 _ h _ hm rfl⟩
  obtain ⟨c₁, d₁, m₁, st1, en1, rd1, rm1, -, -, fr1⟩ :=
    winddown_settled_zero_oi_clear_sequence E (Or.inr wind) ol os mkt js en nd1 hj fit
  obtain ⟨a1, a2, a3, a4, a5, a6, o1, o2, a9, p1, p2⟩ := en1.same
  obtain ⟨c₂, d₂, m₂, st2, en2, rd2, rm2, fr2⟩ := resolve_step E en1 dm wind mkt (o1.trans ol) (o2.trans os)
    ((congrArg Market.rawBasisLong rm1).trans hdr.1) ((congrArg Market.rawBasisShort rm1).trans hdr.2.1)
    ((congrArg Market.activeLegs rm1).trans hdr.2.2) pnl
  have hN : (resolvedM (Market.readBytes m₁.data)).resolvedNum.toNat ≤
      (resolvedM (Market.readBytes m₁.data)).realizedPool.toNat := UInt64.le_iff_toNat_le.mp (Std.min_le_left ..)
  have hT : (resolvedM (Market.readBytes m₁.data)).totalPosPnl.toNat = M0.totalPosPnl.toNat := congrArg _ p2
  have hD : 0 < (resolvedM (Market.readBytes m₁.data)).resolvedDen.toNat :=
    Nat.pos_of_ne_zero fun h => pnl (p2.symm.trans (UInt64.toNat_inj.mp (h.trans UInt64.toNat_zero.symm)))
  have hsN : (cs.map (Jb.pay (resolvedM (Market.readBytes m₁.data)))).sum ≤
      (resolvedM (Market.readBytes m₁.data)).resolvedNum.toNat := by
    have h1 := map_div_sum_le (cs.map (·.leg.posPnl.toNat)) (resolvedM (Market.readBytes m₁.data)).resolvedNum.toNat
      _ hD
    rw [List.map_map] at h1
    exact Nat.le_trans h1 (Nat.div_le_of_le_mul (Nat.mul_le_mul_right _ (hT ▸ hsum)))
  obtain ⟨c₃, d₃, m₃, st3, en3, hpay, fr3, cu3, dn3⟩ := claims_all E (M1 := resolvedM (Market.readBytes m₁.data))
    (D1 := Dex.readBytes d₂.data) rfl (a3.trans mkt) (fun h => pnl (p2.symm.trans h)) rfl hN
    (by show (Market.readBytes m₁.data).realizedPool.toNat ≤ _
        rw [p1, rd2, rd1]
        exact hres)
    (by show _ + (Market.readBytes m₁.data).realizedPool.toNat < _
        rw [p1, rd2, rd1]
        exact hcap) cs (env_self en2) nd2
    (fun j hj => ⟨(fr2 _ (hk j hj).1 (hk j hj).2.1).trans ((fr1 _ (hk j hj).1 (hk j hj).2.1 (hk j hj).2.2).trans
      (hcs j hj).1), (rm1 ▸ (hcs j hj).2)⟩) (cur_init rm2 rfl) hsN (by omega) (fun h => by
        have := sw (h.trans hT)
        show _ ∧ _ ∧ _ ∧ (Dex.readBytes d₂.data).totalInsurance.toNat +
          (Market.readBytes m₁.data).realizedPool.toNat < _
        rw [p1, rm1, rd2, rd1]
        exact this)
  intro R
  have hR : R = resolvedM (Market.readBytes m₁.data) := by simp only [R, rm1]
  rw [hR]
  refine ⟨c₁, c₂, c₃, d₃, m₃, st1, st2, st3, ⟨m₂, en2.hm, rm2, rfl, rfl, p2⟩, hpay, hsN, en3.hm, en3,
    fun h => ?_, fun h => ?_⟩
  · have := cu3 (hT ▸ h)
    rwa [rd2, rd1] at this
  · have := dn3 (h.trans hT.symm)
    rwa [rd2, rd1] at this
/-- **P0.7.** Zero-OI wind-down exit with claimants covering all of `totalPosPnl`: the committed claimant
sequence pays at most the resolved numerator, and the aggregate floor-rounding dust is at most one atom per
claimant, `R.resolvedNum ≤ Σ pay + cs.length`. -/
theorem winddown_all_claimants_rounding_bound (E : Pr) {dexKey mktKey : Pubkey} {M0 : Market} {c : Chain}
    {d m : ChainAcct} (js cs : List Jb) (en : Env E.pid dexKey mktKey M0 c d m) (wind : M0.status = STATUS_WINDDOWN)
    (mkt : M0.dex = dexKey) (ol : M0.oiLong = 0) (os : M0.oiShort = 0)
    (nd : (dexKey :: mktKey :: (js ++ cs).map Jb.key).Nodup)
    (hj : ∀ j ∈ js, c.accts j.key = some j.acct ∧ JOk E.pid dexKey mktKey M0 j)
    (fit : AllFit (Market.readBytes m.data) js)
    (hdr : (drain (Market.readBytes m.data) js).rawBasisLong = 0 ∧
      (drain (Market.readBytes m.data) js).rawBasisShort = 0 ∧ (drain (Market.readBytes m.data) js).activeLegs = 0)
    (pnl : M0.totalPosPnl ≠ 0)
    (hcs : ∀ j ∈ cs, c.accts j.key = some j.acct ∧
      COk E.pid dexKey mktKey (resolvedM (drain (Market.readBytes m.data) js)) j)
    (hres : M0.realizedPool.toNat ≤ (Dex.readBytes d.data).totalResidual.toNat)
    (hcap : (Dex.readBytes d.data).totalCapital.toNat + M0.realizedPool.toNat < 2 ^ 64)
    (full : (cs.map (·.leg.posPnl.toNat)).sum = M0.totalPosPnl.toNat)
    (sw : (cs.map (·.leg.posPnl.toNat)).sum = M0.totalPosPnl.toNat →
      (resolvedM (drain (Market.readBytes m.data) js)).insuranceAuth ≠ Pubkey.zero ∧
      (resolvedM (drain (Market.readBytes m.data) js)).bufferAuth ≠ Pubkey.zero ∧
      (resolvedM (drain (Market.readBytes m.data) js)).insurance.toNat +
        (resolvedM (drain (Market.readBytes m.data) js)).realizedPool.toNat < 2 ^ 64 ∧
      (Dex.readBytes d.data).totalInsurance.toNat + M0.realizedPool.toNat < 2 ^ 64) :
    let R := resolvedM (drain (Market.readBytes m.data) js)
    ∃ c₁ c₂ c₃ d₃ m₃, StepsNOp E IxOp.clearDeadLeg js.length c c₁ ∧ StpOp E IxOp.resolveMarket c₁ c₂ ∧
      StepsNOp E IxOp.claimResolved cs.length c₂ c₃ ∧
      (∃ m₂, c₂.accts mktKey = some m₂ ∧ Market.readBytes m₂.data = R ∧ R.status = STATUS_RESOLVED ∧
        R.resolvedNum = min R.realizedPool R.totalPosPnl ∧ R.resolvedDen = M0.totalPosPnl) ∧
      (∀ j ∈ cs, ∃ f', c₃.accts j.key = some f' ∧ PortfolioHeader.readBytes f'.data =
        { j.hdr with capital := j.hdr.capital + UInt64.ofNat (j.pay R) }) ∧
      c₃.accts mktKey = some m₃ ∧ Env E.pid dexKey mktKey (Market.readBytes m₃.data) c₃ d₃ m₃ ∧
      Done R (Dex.readBytes d.data) (cs.map (Jb.pay R)).sum (Market.readBytes m₃.data) (Dex.readBytes d₃.data) ∧
      (cs.map (Jb.pay R)).sum ≤ R.resolvedNum.toNat ∧
      R.resolvedNum.toNat ≤ (cs.map (Jb.pay R)).sum + cs.length := by
  obtain ⟨c₁, c₂, c₃, d₃, m₃, hc1, hc2, hc3, hRes, hCred, hle, hm₃, hEnv, _, hDone⟩ :=
    winddown_zero_oi_exit_all_claimants E js cs en wind mkt ol os nd hj fit hdr pnl hcs hres hcap
      (Nat.le_of_eq full) sw
  have ⟨m₂, _, _, _, _, hDen⟩ := hRes
  refine ⟨c₁, c₂, c₃, d₃, m₃, hc1, hc2, hc3, hRes, hCred, hm₃, hEnv, hDone full, hle, ?_⟩
  have hDenNat : (resolvedM (drain (Market.readBytes m.data) js)).resolvedDen.toNat = M0.totalPosPnl.toNat := by
    rw [hDen]
  have hpos : 0 < (resolvedM (drain (Market.readBytes m.data) js)).resolvedDen.toNat := by
    rw [hDenNat]
    exact Nat.pos_of_ne_zero fun h => pnl (UInt64.toNat_inj.mp (by simpa using h))
  have key := TypedSequentialShortfall.sum_le_map_div_add_length (cs.map (·.leg.posPnl.toNat))
    (resolvedM (drain (Market.readBytes m.data) js)).resolvedNum.toNat
    (resolvedM (drain (Market.readBytes m.data) js)).resolvedDen.toNat hpos
  rw [List.map_map, List.length_map] at key
  rw [full, ← hDenNat, Nat.mul_div_cancel_left _ hpos] at key
  exact key
end Percolator.Verify.TypedWindDownMulti
open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedWindDownMulti."
