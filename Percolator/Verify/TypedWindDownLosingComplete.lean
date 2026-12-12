/-
  Percolator.Verify.TypedWindDownLosingComplete -- Issue #102 Part 2:
  inductive mixed losing / bankrupt-marked + solvent-winning `ClearDeadLeg` OI-to-zero drain over the compiled
  `Core.dispatch` (`(probeBankrupt + solvent RefreshLeg)^* -> ClearDeadLeg`), its composition with
  `TypedWindDownComplete` (`ResolveMarket` -> `ClaimResolved`), and a concrete 3-leg regression witness.
-/
import Percolator.Verify.TypedWindDownLosingLeg
import LeanSVM.Verify.Hygiene

namespace Percolator.Verify.TypedWindDownLosingComplete

open LeanSVM hiding addU64At subU64At requireNonDup requireSigner requireWritable requireKeyEq requireKeyNe getClockSlot
open LeanSVM.Verify HandlerAuto ExecAuto SymExec TxBuilderAuto WireAuto WireAuto.CpiBufAuto ChainLiveness
open TxCommitFrame TxForward FrameAuto ConstructiveChainAuto Percolator.TypedAccounts
open LeanSVM.Verify.DoStep LeanSVM.Verify.MathSpecs
open TypedWindDownAndLiveness TypedWindDownTrace TypedOutageExit TypedWindDownComplete TypedWindDownMulti
open TypedGeneralLiveness TypedMultiMarketOutageExit TypedLiqForwardHelpers Percolator.Core.Kernels.Specs
open TypedWindDownLosingLeg

/-! ### 1. Step bundles -/

/-- All preconditions of `probe_and_clear_losing_step` for one losing target leg `j` with bankrupt siblings
    `bs`, solvent siblings `sols` and trailing markets `trailing`. -/
structure LPre (E : Pr) (dexKey mktKey : Pubkey) (c : Chain) (d m : ChainAcct) (j : Jb) (bs : List Pb)
    (sols : List RefreshSol) (trailing : List Pubkey) : Prop where
  en : WdEnv E.pid dexKey mktKey c d m
  ndTrail : (dexKey :: mktKey :: j.key :: trailing).Nodup
  ndRef : (bs.map Pb.mkt ++ sols.map RefreshSol.mkt).Nodup
  hj : c.accts j.key = some j.acct
  hidx : (j.idx.toNat :: (bs.map (·.idx.toNat) ++ sols.map (·.idx.toNat))).Nodup
  hb : ∀ b ∈ bs, c.accts b.mkt = some b.macct ∧ MAcc E.pid dexKey b.macct ∧
      Pk b.mkt (Market.readBytes b.macct.data) j.hdr (VW j.acct) b.idx ∧ b.mkt ∈ trailing
  hsol : SolAllFit E.pid dexKey c j.acct sols j.hdr ∧ ∀ s ∈ sols, s.mkt ∈ trailing
  own : j.acct.owner = E.pid
  size : j.acct.data.size = portfolioLayout.totalSize.toNat
  magic : j.hdr.magic = MAGIC_PORTFOLIO
  linked : j.hdr.dex = dexKey
  idxLt : j.idx.toNat < 8
  first : ∀ i < j.idx.toNat,
      (portfolioLayout.readSlotBytes j.acct.data i).active = 0 ∨
      (portfolioLayout.readSlotBytes j.acct.data i).marketId ≠ (Market.readBytes m.data).marketId
  target : j.leg.active ≠ 0 ∧ j.leg.marketId = (Market.readBytes m.data).marketId ∧
      j.leg.market = mktKey ∧ j.leg.side ≠ SIDE_FLAT ∧ 0 < j.leg.rawBasis.toNat
  trLen : trailing.length ≤ 8
  hTr : ∀ k ∈ trailing, TrailMktInfo E.pid c k
  hSibPre : ∀ i : Nat, i < 8 → i ≠ j.idx.toNat →
      let li := portfolioLayout.readSlotBytes j.acct.data i
      li.active ≠ 0 → li.side ≠ SIDE_FLAT →
      0 < li.rawBasis.toNat ∧
      ((∃ b ∈ bs, b.idx.toNat = i) ∨
        (∃ s ∈ sols, s.idx.toNat = i) ∨
        SiblingFresh c mktKey trailing (foldSolH j.acct j.hdr sols) li)
  hBsCap : ∀ b ∈ bs,
      let Lb := portfolioLayout.readSlotBytes j.acct.data b.idx.toNat
      let Mb := Market.readBytes b.macct.data
      kSideOf Lb Mb < Lb.entryK ∧
      Lb.posPnl.toNat + (foldSolH j.acct j.hdr sols).capital.toNat + Lb.lockedMm.toNat < (lossOf Lb Mb).toNat
  hSolFits : ∀ s ∈ sols,
      let Ls := portfolioLayout.readSlotBytes j.acct.data s.idx.toNat
      let Ms := Market.readBytes s.macct.data
      (effNat Ls Ms * Ms.markPrice.toNat + 1000000 - 1) / 1000000 < 2 ^ 64 ∧
      marginReqNat (effNat Ls Ms) Ms.markPrice.toNat Ms.mmBps.toNat +
        adlDustNat (effNat Ls Ms) (if Ls.side = SIDE_LONG then Ms.oiLong else Ms.oiShort).toNat
          (if Ls.side = SIDE_LONG then Ms.rawBasisLong else Ms.rawBasisShort).toNat < 2 ^ 64
  hPostBounds :
      let D0 := Dex.readBytes d.data
      let M0 := Market.readBytes m.data
      let H1 := foldSolH j.acct j.hdr sols
      kSideOf j.leg M0 < j.leg.entryK ∧
      0 < (shortfallOf j.leg M0 H1).toNat ∧
      j.leg.rawBasis.toNat ≤ (if j.leg.side = SIDE_LONG then M0.rawBasisLong else M0.rawBasisShort).toNat ∧
      0 < M0.activeLegs.toNat ∧
      j.leg.posPnl.toNat ≤ M0.totalPosPnl.toNat ∧
      j.leg.lockedMm.toNat ≤ H1.totalLockedMm.toNat ∧
      H1.capital.toNat + H1.totalLockedMm.toNat < 2 ^ 64 ∧
      (j.leg.posPnl.toNat ≤ (lossOf j.leg M0).toNat ∧ (H1.capital + j.leg.lockedMm).toNat ≤ D0.totalCapital.toNat) ∧
      (bufChargeOf j.leg M0 H1).toNat ≤ D0.totalBuffer.toNat ∧
      M0.insurance.toNat + (bufChargeOf j.leg M0 H1).toNat + (H1.capital + j.leg.lockedMm).toNat < 2 ^ 64 ∧
      D0.totalInsurance.toNat + (bufChargeOf j.leg M0 H1).toNat + (H1.capital + j.leg.lockedMm).toNat < 2 ^ 64 ∧
      M0.realizedPool.toNat + (bufChargeOf j.leg M0 H1).toNat + (H1.capital + j.leg.lockedMm).toNat < 2 ^ 64 ∧
      D0.totalResidual.toNat + (bufChargeOf j.leg M0 H1).toNat + (H1.capital + j.leg.lockedMm).toNat < 2 ^ 64 ∧
      (effNat j.leg M0 * M0.markPrice.toNat + 1000000 - 1) / 1000000 < 2 ^ 64 ∧
      marginReqNat (effNat j.leg M0) M0.markPrice.toNat M0.mmBps.toNat < 2 ^ 64 ∧
      marginReqNat (effNat j.leg M0) M0.markPrice.toNat M0.mmBps.toNat +
        adlDustNat (effNat j.leg M0) (if j.leg.side = SIDE_LONG then M0.oiLong else M0.oiShort).toNat
          (if j.leg.side = SIDE_LONG then M0.rawBasisLong else M0.rawBasisShort).toNat < 2 ^ 64 ∧
      marginReqNat (effNat j.leg M0) M0.markPrice.toNat M0.imBps.toNat < 2 ^ 64 ∧
      marginReqNat (effNat j.leg M0) M0.markPrice.toNat M0.imBps.toNat +
        adlDustNat (effNat j.leg M0) (if j.leg.side = SIDE_LONG then M0.oiLong else M0.oiShort).toNat
          (if j.leg.side = SIDE_LONG then M0.rawBasisLong else M0.rawBasisShort).toNat < 2 ^ 64 ∧
      (if H1.totalMm ≥ j.leg.cachedMm then H1.totalMm - j.leg.cachedMm else 0).toNat +
        newMarginNat j.leg M0 M0.mmBps < 2 ^ 64 ∧
      (if H1.totalIm ≥ j.leg.cachedIm then H1.totalIm - j.leg.cachedIm else 0).toNat +
        newMarginNat j.leg M0 M0.imBps < 2 ^ 64


/-- Post-state of one `probe_and_clear_losing_step` (after the `ClearDeadLeg`). -/
def LPost (E : Pr) (dexKey mktKey : Pubkey) (c : Chain) (d m : ChainAcct) (j : Jb) (bs : List Pb)
    (sols : List RefreshSol) (c₂ : Chain) (d₂ m₂ : ChainAcct) : Prop :=
  WdEnv E.pid dexKey mktKey c₂ d₂ m₂ ∧
  Dex.readBytes d₂.data = losingClearedD (Dex.readBytes d.data) (Market.readBytes m.data) j.leg
    (foldSolH j.acct j.hdr sols) ∧
  Market.readBytes m₂.data = losingClearedM (Market.readBytes m.data) j.leg (foldSolH j.acct j.hdr sols) ∧
  (∃ f', c₂.accts j.key = some f' ∧ f'.owner = E.pid ∧ f'.data.size = j.acct.data.size ∧
    PortfolioHeader.readBytes f'.data = losingClearedH (foldSolH j.acct j.hdr sols) j.leg ∧
    portfolioLayout.readSlotBytes f'.data j.idx.toNat = Core.Kernels.Specs.zeroLeg) ∧
  c₂.slot = c.slot ∧
  ∀ k, k ≠ dexKey → k ≠ mktKey → k ≠ j.key → k ∉ bs.map Pb.mkt → k ∉ sols.map RefreshSol.mkt →
    c₂.accts k = c.accts k

theorem LPre.run {E : Pr} {dexKey mktKey : Pubkey} {c : Chain} {d m : ChainAcct} {j : Jb} {bs : List Pb}
    {sols : List RefreshSol} {trailing : List Pubkey} (pre : LPre E dexKey mktKey c d m j bs sols trailing) :
    ∃ c₁ c₂ d₂ m₂, (StepsNOp E IxOp.refreshLeg (bs.length + sols.length) c c₁ ∧
      ExactTxs E ((bs.map fun b => (probeMetas dexKey b.mkt j.key, probeIx)) ++
        (sols.map fun s => (op17Metas dexKey s.mkt j.key, refreshSolIx))) c c₁) ∧
      (StpOp E IxOp.clearDeadLeg c₁ c₂ ∧
      ExactTx E (trailMetas dexKey mktKey j.key trailing) clearDeadIx c₁ c₂) ∧
      LPost E dexKey mktKey c d m j bs sols c₂ d₂ m₂ := by
  obtain ⟨c₁, c₂, d₂, m₂, h1, h2, h3, h4, h5, h6, h7, h8⟩ := probe_and_clear_losing_step E j bs sols trailing
    pre.en pre.ndTrail pre.ndRef pre.hj pre.hidx pre.hb pre.hsol pre.own pre.size pre.magic pre.linked pre.idxLt
    pre.first pre.target pre.trLen pre.hTr pre.hSibPre pre.hBsCap pre.hSolFits pre.hPostBounds
  exact ⟨c₁, c₂, d₂, m₂, h1, h2, h3, h4, h5, h6, h7, h8⟩

/-- Market with the winner's gain credited to `totalPosPnl`. -/
def solventPre (M : Market) (L : Leg) : Market := { M with totalPosPnl := M.totalPosPnl + winGain L M }

/-- Market after a solvent (non-losing) wind-down `ClearDeadLeg`. -/
def solventM (M : Market) (L : Leg) : Market :=
  { closeWdM (solventPre M L) L.side L.rawBasis with activeLegs := M.activeLegs - 1 }

/-- Portfolio header after a solvent wind-down `ClearDeadLeg`. -/
def solventH (H : PortfolioHeader) (L : Leg) : PortfolioHeader :=
  { H with
    totalMm := if H.totalMm ≥ L.cachedMm then H.totalMm - L.cachedMm else 0
    totalIm := if H.totalIm ≥ L.cachedIm then H.totalIm - L.cachedIm else 0
    capital := H.capital + L.lockedMm
    totalLockedMm := H.totalLockedMm - L.lockedMm }

/-- Preconditions of one solvent / winning `ClearDeadLeg` (no sibling freshness needed: `sf = 0`). -/
structure NPre (E : Pr) (dexKey mktKey : Pubkey) (c : Chain) (d m : ChainAcct) (j : Jb) : Prop where
  en : WdEnv E.pid dexKey mktKey c d m
  distinct : [dexKey, mktKey, j.key].Nodup
  hj : c.accts j.key = some j.acct
  own : j.acct.owner = E.pid
  size : j.acct.data.size = portfolioLayout.totalSize.toNat
  magic : j.hdr.magic = MAGIC_PORTFOLIO
  linked : j.hdr.dex = dexKey
  stale : (Market.readBytes m.data).lastOracleSlot.toNat + (Market.readBytes m.data).maxStaleness.toNat <
    c.slot.toNat
  idxLt : j.idx.toNat < 8
  first : ∀ i < j.idx.toNat, (portfolioLayout.readSlotBytes j.acct.data i).active = 0 ∨
    (portfolioLayout.readSlotBytes j.acct.data i).marketId ≠ (Market.readBytes m.data).marketId
  target : j.leg.active ≠ 0 ∧ j.leg.marketId = (Market.readBytes m.data).marketId ∧ j.leg.market = mktKey ∧
    j.leg.side ≠ SIDE_FLAT ∧ 0 < j.leg.rawBasis.toNat
  liveOi : 0 < (if j.leg.side = SIDE_LONG then (Market.readBytes m.data).oiLong
    else (Market.readBytes m.data).oiShort).toNat
  notLosing : j.leg.entryK ≤ kSideOf j.leg (Market.readBytes m.data)
  rawFits : j.leg.rawBasis.toNat ≤ (if j.leg.side = SIDE_LONG then (Market.readBytes m.data).rawBasisLong
    else (Market.readBytes m.data).rawBasisShort).toNat
  legsLeft : 0 < (Market.readBytes m.data).activeLegs.toNat
  marginFits : let l := j.leg
    let M := Market.readBytes m.data
    let h := j.hdr
    (effNat l M * M.markPrice.toNat + 1000000 - 1) / 1000000 < 2 ^ 64 ∧
    marginReqNat (effNat l M) M.markPrice.toNat M.mmBps.toNat < 2 ^ 64 ∧
    marginReqNat (effNat l M) M.markPrice.toNat M.mmBps.toNat +
      adlDustNat (effNat l M) (if l.side = SIDE_LONG then M.oiLong else M.oiShort).toNat
        (if l.side = SIDE_LONG then M.rawBasisLong else M.rawBasisShort).toNat < 2 ^ 64 ∧
    marginReqNat (effNat l M) M.markPrice.toNat M.imBps.toNat < 2 ^ 64 ∧
    marginReqNat (effNat l M) M.markPrice.toNat M.imBps.toNat +
      adlDustNat (effNat l M) (if l.side = SIDE_LONG then M.oiLong else M.oiShort).toNat
        (if l.side = SIDE_LONG then M.rawBasisLong else M.rawBasisShort).toNat < 2 ^ 64 ∧
    (if h.totalMm ≥ l.cachedMm then h.totalMm - l.cachedMm else 0).toNat + newMarginNat l M M.mmBps < 2 ^ 64 ∧
    (if h.totalIm ≥ l.cachedIm then h.totalIm - l.cachedIm else 0).toNat + newMarginNat l M M.imBps < 2 ^ 64
  lockFits : j.leg.lockedMm.toNat ≤ j.hdr.totalLockedMm.toNat
  capFits : j.hdr.capital.toNat + j.hdr.totalLockedMm.toNat < 2 ^ 64

/-- Post-state of one solvent `ClearDeadLeg`. -/
def NPost (E : Pr) (dexKey mktKey : Pubkey) (c : Chain) (d m : ChainAcct) (j : Jb) (c₂ : Chain)
    (d₂ m₂ : ChainAcct) : Prop :=
  WdEnv E.pid dexKey mktKey c₂ d₂ m₂ ∧ Dex.readBytes d₂.data = Dex.readBytes d.data ∧
  Market.readBytes m₂.data = solventM (Market.readBytes m.data) j.leg ∧
  (∃ f', c₂.accts j.key = some f' ∧ f'.owner = E.pid ∧ f'.data.size = j.acct.data.size ∧
    PortfolioHeader.readBytes f'.data = solventH j.hdr j.leg) ∧ c₂.slot = c.slot ∧
  ∀ k, k ≠ dexKey → k ≠ mktKey → k ≠ j.key → c₂.accts k = c.accts k

theorem solventM_fields (M : Market) (L : Leg) :
    (solventM M L).magic = M.magic ∧ (solventM M L).status = M.status ∧ (solventM M L).dex = M.dex := by
  have cw := closeWdM_unchanged_fields (solventPre M L) L.side L.rawBasis
  exact ⟨cw.1, cw.2.1, cw.2.2.2.1⟩

/-- Chain step for `ClearDeadLeg` on one solvent / winning leg with nonzero side OI. -/
theorem solvent_step (E : Pr) {dexKey mktKey : Pubkey} {c : Chain} {d m : ChainAcct} (j : Jb)
    (pre : NPre E dexKey mktKey c d m j) :
    ∃ c₂ d₂ m₂, (StpOp E IxOp.clearDeadLeg c c₂ ∧
      ExactTx E (op17Metas dexKey mktKey j.key) clearDeadIx c c₂) ∧ NPost E dexKey mktKey c d m j c₂ d₂ m₂ := by
  have en := pre.en
  have bd : AgaveTxBounds c (op17Metas dexKey mktKey j.key) [] clearDeadIx :=
    bounds_of_cdb _ _ _ en.cdb (by simp [op17Metas]) (by decide)
  obtain ⟨t, ok, okd, ⟨d', m', f', hd', hm', hf', od', om', of', sd', sm', sf', rd', rm', rh', -, -, -⟩, fr⟩ :=
    op13_clearDeadLeg_winddown_nonzero_oi c E.pid dexKey mktKey j.key d m j.acct bd pre.distinct en.hd en.hm
      pre.hj ⟨en.od, en.om, pre.own⟩ ⟨en.sd, en.sm, pre.size⟩ ⟨en.dmagic, en.mmagic, pre.magic⟩
      ⟨en.mdex, pre.linked⟩ en.winddown pre.stale j.idx pre.idxLt pre.first pre.target pre.liveOi
      pre.notLosing pre.rawFits pre.legsLeft pre.marginFits pre.lockFits pre.capFits
  have cw := solventM_fields (Market.readBytes m.data) j.leg
  have rm2 : Market.readBytes m'.data = solventM (Market.readBytes m.data) j.leg := rm'
  have e1 : (Market.readBytes m'.data).magic = (Market.readBytes m.data).magic := by
    rw [rm2]
    exact cw.1
  have e2 : (Market.readBytes m'.data).dex = (Market.readBytes m.data).dex := by
    rw [rm2]
    exact cw.2.2
  have e3 : (Market.readBytes m'.data).status = (Market.readBytes m.data).status := by
    rw [rm2]
    exact cw.2.1
  have hcdb' : ChainDataBounded (commitTx c (op17Metas dexKey mktKey j.key) [] t) :=
    cdb_update3 en.cdb en.hd en.hm pre.hj hd' hm' hf' sd' sm' sf' fr
  refine ⟨commitTx c (op17Metas dexKey mktKey j.key) [] t, d', m',
    ⟨⟨agaveStep_of_dispatch_ok bd okd (by simp), op17Metas dexKey mktKey j.key, clearDeadIx, t, bd,
      by decide, by decide, okd, rfl⟩, ⟨t, bd, okd, rfl⟩⟩,
    ⟨hcdb', hd', hm', od', om', sd'.trans en.sd, sm'.trans en.sm, rd' ▸ en.dmagic, e1.trans en.mmagic,
      e2.trans en.mdex, e3.trans en.winddown⟩, rd', rm2, ⟨f', hf', of', sf', rh'⟩, rfl, fr⟩

/-! ### 2. Mixed drain plan, trace and OI invariant -/

/-- One drain action on the market: a losing leg with its probe / refresh siblings, or a solvent winner. -/
inductive DrainStep where
  | losing (j : Jb) (bs : List Pb) (sols : List RefreshSol) (trailing : List Pubkey)
  | solvent (j : Jb)

/-- Inductive mixed chain trace: each losing action is `(probeBankrupt + solvent refresh)^* -> ClearDeadLeg`,
    each solvent action a single `ClearDeadLeg`. Exact dispatch witnesses bind every transaction to the
    planned dex, market, portfolio, ordered siblings and trailing metas. `probeIx` fixes `optFlag = 2`,
    while `refreshSolIx` fixes `optFlag = 0`. -/
inductive DrainTrace (E : Pr) (dexKey mktKey : Pubkey) : List DrainStep → Chain → Chain → Prop where
  | nil (c : Chain) : DrainTrace E dexKey mktKey [] c c
  | losing {c c₁ c₂ c₃ : Chain} (j : Jb) (bs : List Pb) (sols : List RefreshSol) (trailing : List Pubkey)
      (ss : List DrainStep) :
      (StepsNOp E IxOp.refreshLeg (bs.length + sols.length) c c₁ ∧
        ExactTxs E ((bs.map fun b => (probeMetas dexKey b.mkt j.key, probeIx)) ++
          (sols.map fun s => (op17Metas dexKey s.mkt j.key, refreshSolIx))) c c₁) →
      (StpOp E IxOp.clearDeadLeg c₁ c₂ ∧
        ExactTx E (trailMetas dexKey mktKey j.key trailing) clearDeadIx c₁ c₂) →
      DrainTrace E dexKey mktKey ss c₂ c₃ → DrainTrace E dexKey mktKey (DrainStep.losing j bs sols trailing :: ss) c c₃
  | solvent {c c₂ c₃ : Chain} (j : Jb) (ss : List DrainStep) :
      (StpOp E IxOp.clearDeadLeg c c₂ ∧
        ExactTx E (op17Metas dexKey mktKey j.key) clearDeadIx c c₂) →
      DrainTrace E dexKey mktKey ss c₂ c₃ → DrainTrace E dexKey mktKey (DrainStep.solvent j :: ss) c c₃

/-- Recursive drain plan. Each step's preconditions are stated at the chain reached by the previous steps,
    the tail is quantified over every post-state satisfying the previous step's exact conclusion. The empty
    plan demands that all raw basis and active legs are drained. -/
def Plan (E : Pr) (dexKey mktKey : Pubkey) : List DrainStep → Chain → ChainAcct → ChainAcct → Prop
  | [], _, _, m => (Market.readBytes m.data).rawBasisLong = 0 ∧ (Market.readBytes m.data).rawBasisShort = 0 ∧
      (Market.readBytes m.data).activeLegs = 0
  | DrainStep.losing j bs sols trailing :: ss, c, d, m =>
      LPre E dexKey mktKey c d m j bs sols trailing ∧
      ∀ c₂ d₂ m₂, LPost E dexKey mktKey c d m j bs sols c₂ d₂ m₂ → Plan E dexKey mktKey ss c₂ d₂ m₂
  | DrainStep.solvent j :: ss, c, d, m =>
      NPre E dexKey mktKey c d m j ∧
      ∀ c₂ d₂ m₂, NPost E dexKey mktKey c d m j c₂ d₂ m₂ → Plan E dexKey mktKey ss c₂ d₂ m₂

/-- A side with zero raw basis has zero open interest. -/
def RawOi (M : Market) : Prop :=
  (M.rawBasisLong = 0 → M.oiLong = 0) ∧ (M.rawBasisShort = 0 → M.oiShort = 0)

theorem rawOi_closeWdM {M : Market} {side : UInt8} {rawB : UInt64} (hrPos : 0 < rawB.toNat)
    (hrFit : rawB.toNat ≤ (if side = SIDE_LONG then M.rawBasisLong else M.rawBasisShort).toNat)
    (h : RawOi M) : RawOi (closeWdM M side rawB) := by
  have hz := closeWdM_oi_zero_of_raw_zero hrPos hrFit
  unfold closeWdM at hz ⊢
  by_cases hs : side = SIDE_LONG
  · simp only [hs, ↓reduceIte] at hz ⊢
    exact ⟨hz, h.2⟩
  · simp only [hs, ↓reduceIte] at hz ⊢
    exact ⟨h.1, hz⟩

theorem rawOi_waterfallM {M : Market} (pb buf capDeb : UInt64) (h : RawOi M) :
    RawOi (waterfallM M pb buf capDeb) := by
  obtain ⟨-, -, -, -, -, -, -, -, -, a, b, c, d, -⟩ := waterfallM_unchanged_fields M pb buf capDeb
  unfold RawOi
  rw [a, b, c, d]
  exact h

theorem rawOi_losingClearedM {M : Market} {L : Leg} {H : PortfolioHeader} (hrPos : 0 < L.rawBasis.toNat)
    (hrFit : L.rawBasis.toNat ≤ (if L.side = SIDE_LONG then M.rawBasisLong else M.rawBasisShort).toNat)
    (h : RawOi M) : RawOi (losingClearedM M L H) := by
  have wf := waterfallM_unchanged_fields M (minU (lossOf L M) L.posPnl) (bufChargeOf L M H) (capDebOf L M H)
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, a, b, -⟩ := wf
  have hw := rawOi_waterfallM (minU (lossOf L M) L.posPnl) (bufChargeOf L M H) (capDebOf L M H) h
  have hf : L.rawBasis.toNat ≤ (if L.side = SIDE_LONG then
      (waterfallM M (minU (lossOf L M) L.posPnl) (bufChargeOf L M H) (capDebOf L M H)).rawBasisLong
      else (waterfallM M (minU (lossOf L M) L.posPnl) (bufChargeOf L M H) (capDebOf L M H)).rawBasisShort).toNat := by
    rw [a, b]
    exact hrFit
  exact rawOi_closeWdM hrPos hf hw

theorem rawOi_solventM {M : Market} {L : Leg} (hrPos : 0 < L.rawBasis.toNat)
    (hrFit : L.rawBasis.toNat ≤ (if L.side = SIDE_LONG then M.rawBasisLong else M.rawBasisShort).toNat)
    (h : RawOi M) : RawOi (solventM M L) :=
  rawOi_closeWdM (M := solventPre M L) hrPos hrFit h

/-- Pure market transformer of one drain step. -/
def stepMkt (M : Market) : DrainStep → Market
  | DrainStep.losing j _ sols _ => losingClearedM M j.leg (foldSolH j.acct j.hdr sols)
  | DrainStep.solvent j => solventM M j.leg

/-- Pure `(dex, market)` transformer of one drain step (losing legs run the firewall waterfall). -/
def stepDex (p : Dex × Market) : DrainStep → Dex × Market
  | DrainStep.losing j _ sols _ =>
      (losingClearedD p.1 p.2 j.leg (foldSolH j.acct j.hdr sols),
        losingClearedM p.2 j.leg (foldSolH j.acct j.hdr sols))
  | DrainStep.solvent j => (p.1, solventM p.2 j.leg)

/-- Pure market after executing the drain plan. -/
def drainMkt (M : Market) (ds : List DrainStep) : Market := ds.foldl stepMkt M

/-- Pure dex after executing the drain plan from `(dex, market)` (losing legs run the firewall waterfall,
    solvent legs leave the dex unchanged). -/
def drainDex (p : Dex × Market) (ds : List DrainStep) : Dex := (ds.foldl stepDex p).1

theorem drainMkt_cons (M : Market) (s : DrainStep) (ss : List DrainStep) :
    drainMkt M (s :: ss) = drainMkt (stepMkt M s) ss := rfl

theorem drainDex_cons (p : Dex × Market) (s : DrainStep) (ss : List DrainStep) :
    drainDex p (s :: ss) = drainDex (stepDex p s) ss := rfl

/-- Accounts a drain step may write besides the dex and market. -/
def DrainStep.keys : DrainStep → List Pubkey
  | DrainStep.losing j bs sols _ => j.key :: (bs.map Pb.mkt ++ sols.map RefreshSol.mkt)
  | DrainStep.solvent j => [j.key]

/-- Accounts touched by a drain plan. -/
def drainKeys (ds : List DrainStep) : List Pubkey := ds.flatMap DrainStep.keys

/-- **Inductive mixed OI-to-zero drain.** Any plan of losing / bankrupt-marked legs (each preceded by its
    `probeBankrupt` + solvent `RefreshLeg` sibling sequence) and solvent winning legs that covers all raw
    basis and active legs of a wind-down market is realised by compiled `Core.dispatch` steps, ending with
    `oiLong = 0 ∧ oiShort = 0`, the exact pure market / dex, and every untouched account preserved. -/
theorem drain_mixed_oi_zero (E : Pr) {dexKey mktKey : Pubkey} :
    ∀ (ds : List DrainStep) {c : Chain} {d m : ChainAcct}, WdEnv E.pid dexKey mktKey c d m →
    RawOi (Market.readBytes m.data) → Plan E dexKey mktKey ds c d m →
    ∃ c' d' m', DrainTrace E dexKey mktKey ds c c' ∧ WdEnv E.pid dexKey mktKey c' d' m' ∧
      Market.readBytes m'.data = drainMkt (Market.readBytes m.data) ds ∧
      Dex.readBytes d'.data = drainDex (Dex.readBytes d.data, Market.readBytes m.data) ds ∧
      (Market.readBytes m'.data).oiLong = 0 ∧ (Market.readBytes m'.data).oiShort = 0 ∧
      (Market.readBytes m'.data).rawBasisLong = 0 ∧ (Market.readBytes m'.data).rawBasisShort = 0 ∧
      (Market.readBytes m'.data).activeLegs = 0 ∧
      ∀ k, k ≠ dexKey → k ≠ mktKey → k ∉ drainKeys ds → c'.accts k = c.accts k := by
  intro ds
  induction ds with
  | nil =>
    intro c d m en hr hp
    exact ⟨c, d, m, DrainTrace.nil c, en, rfl, rfl, hr.1 hp.1, hr.2 hp.2.1, hp.1, hp.2.1, hp.2.2,
      fun _ _ _ _ => rfl⟩
  | cons s ss ih =>
    intro c d m en hr hp
    cases s with
    | losing j bs sols trailing =>
      obtain ⟨pre, tl⟩ := hp
      obtain ⟨c₁, c₂, d₂, m₂, h1, h2, post⟩ := pre.run
      have hrPos := pre.target.2.2.2.2
      obtain ⟨-, -, hrFit, -⟩ := pre.hPostBounds
      have hr2 : RawOi (Market.readBytes m₂.data) := by
        rw [post.2.2.1]
        exact rawOi_losingClearedM hrPos hrFit hr
      obtain ⟨c', d', m', htr, en', hm', hd', rest⟩ := ih post.1 hr2 (tl c₂ d₂ m₂ post)
      refine ⟨c', d', m', DrainTrace.losing j bs sols trailing ss h1 h2 htr, en', ?_, ?_, rest.1, rest.2.1,
        rest.2.2.1, rest.2.2.2.1, rest.2.2.2.2.1, ?_⟩
      · rw [hm', post.2.2.1, drainMkt_cons]
        rfl
      · rw [hd', post.2.1, post.2.2.1, drainDex_cons]
        rfl
      · intro k h1 h2 h3
        simp only [drainKeys, DrainStep.keys, List.flatMap_cons, List.cons_append, List.mem_cons,
          List.mem_append, not_or] at h3
        rw [rest.2.2.2.2.2 k h1 h2 h3.2.2]
        exact post.2.2.2.2.2 k h1 h2 h3.1 h3.2.1.1 h3.2.1.2
    | solvent j =>
      obtain ⟨pre, tl⟩ := hp
      obtain ⟨c₂, d₂, m₂, h2, post⟩ := solvent_step E j pre
      have hr2 : RawOi (Market.readBytes m₂.data) := by
        rw [post.2.2.1]
        exact rawOi_solventM pre.target.2.2.2.2 pre.rawFits hr
      obtain ⟨c', d', m', htr, en', hm', hd', rest⟩ := ih post.1 hr2 (tl c₂ d₂ m₂ post)
      refine ⟨c', d', m', DrainTrace.solvent j ss h2 htr, en', ?_, ?_, rest.1, rest.2.1,
        rest.2.2.1, rest.2.2.2.1, rest.2.2.2.2.1, ?_⟩
      · rw [hm', post.2.2.1, drainMkt_cons]
        rfl
      · rw [hd', post.2.1, post.2.2.1, drainDex_cons]
        rfl
      · intro k h1 h2 h3
        simp only [drainKeys, DrainStep.keys, List.flatMap_cons, List.cons_append, List.mem_cons,
          List.mem_append, not_or] at h3
        rw [rest.2.2.2.2.2 k h1 h2 h3.2.2]
        exact post.2.2.2.2.2 k h1 h2 h3.1

/-! ### 3. Composed exit: mixed drain -> `ResolveMarket` -> `ClaimResolved` -/

/-- Exit-tail facts about the drained market `M1` / dex `D1` for the claimant list `cs`
    (stated against the pure drain fold, so they are satisfiable for every concrete plan). -/
structure ExitTail (E : Pr) (dexKey mktKey : Pubkey) (cs : List Jb) (M1 : Market) (D1 : Dex) : Prop where
  pnl : M1.totalPosPnl ≠ 0
  claims : ∀ j ∈ cs, COk E.pid dexKey mktKey (resolvedM M1) j
  pool : M1.realizedPool.toNat ≤ D1.totalResidual.toNat
  cap : D1.totalCapital.toNat + M1.realizedPool.toNat < 2 ^ 64
  sum : (cs.map (·.leg.posPnl.toNat)).sum < M1.totalPosPnl.toNat

/-- **Full composed wind-down exit.** `EnterWindDown`-ed market -> mixed losing / bankrupt-marked and solvent
    `ClearDeadLeg` drain (with `probeBankrupt` / solvent `RefreshLeg` siblings) to `OI = 0` -> `ResolveMarket` ->
    pro-rata `ClaimResolved` for every claimant portfolio outside the drain, all as compiled permissionless
    `Core.dispatch` steps. -/
theorem winddown_mixed_drain_resolve_claim (E : Pr) {dexKey mktKey : Pubkey} {c : Chain} {d m : ChainAcct}
    (ds : List DrainStep) (cs : List Jb) (en : WdEnv E.pid dexKey mktKey c d m)
    (hr : RawOi (Market.readBytes m.data)) (plan : Plan E dexKey mktKey ds c d m)
    (nd : (dexKey :: mktKey :: cs.map Jb.key).Nodup) (disj : ∀ j ∈ cs, j.key ∉ drainKeys ds)
    (hcs : ∀ j ∈ cs, c.accts j.key = some j.acct)
    (tail : ExitTail E dexKey mktKey cs (drainMkt (Market.readBytes m.data) ds)
      (drainDex (Dex.readBytes d.data, Market.readBytes m.data) ds)) :
    ∃ c₁ c₂ c₃ d₃ m₃, DrainTrace E dexKey mktKey ds c c₁ ∧ StpOp E IxOp.resolveMarket c₁ c₂ ∧
      StepsNOp E IxOp.claimResolved cs.length c₂ c₃ ∧
      (∃ m₁, c₁.accts mktKey = some m₁ ∧ (Market.readBytes m₁.data).oiLong = 0 ∧
        (Market.readBytes m₁.data).oiShort = 0 ∧ (Market.readBytes m₁.data).rawBasisLong = 0 ∧
        (Market.readBytes m₁.data).rawBasisShort = 0 ∧ (Market.readBytes m₁.data).activeLegs = 0) ∧
      (∃ m₂, c₂.accts mktKey = some m₂ ∧
        Market.readBytes m₂.data = resolvedM (drainMkt (Market.readBytes m.data) ds)) ∧
      (∀ j ∈ cs, ∃ f', c₃.accts j.key = some f' ∧ (PortfolioHeader.readBytes f'.data).capital =
        j.hdr.capital + UInt64.ofNat (j.pay (resolvedM (drainMkt (Market.readBytes m.data) ds)))) ∧
      (cs.map (Jb.pay (resolvedM (drainMkt (Market.readBytes m.data) ds)))).sum ≤
        (resolvedM (drainMkt (Market.readBytes m.data) ds)).resolvedNum.toNat ∧
      c₃.accts mktKey = some m₃ ∧
      (Market.readBytes m₃.data).realizedPool.toNat +
        (cs.map (Jb.pay (resolvedM (drainMkt (Market.readBytes m.data) ds)))).sum =
        (resolvedM (drainMkt (Market.readBytes m.data) ds)).realizedPool.toNat ∧
      Env E.pid dexKey mktKey (Market.readBytes m₃.data) c₃ d₃ m₃ := by
  obtain ⟨c', d', m', htr, en', hm', hd', ol, os, rl, rs, al, fr⟩ := drain_mixed_oi_zero E ds en hr plan
  have dm : dexKey ≠ mktKey := fun h => (List.nodup_cons.mp nd).1 (h ▸ List.mem_cons_self ..)
  have hk : ∀ j ∈ cs, j.key ≠ dexKey ∧ j.key ≠ mktKey := fun j hj =>
    ⟨fun h => (List.nodup_cons.mp nd).1 (List.mem_cons_of_mem _ (h ▸ List.mem_map_of_mem hj)),
     fun h => (List.nodup_cons.mp (List.nodup_cons.mp nd).2).1 (h ▸ List.mem_map_of_mem hj)⟩
  have hc' : ∀ j ∈ cs, c'.accts j.key = some j.acct := fun j hj =>
    (fr j.key (hk j hj).1 (hk j hj).2 (disj j hj)).trans (hcs j hj)
  obtain ⟨hpnl, hCO, hres, hcap, hsum⟩ := tail
  rw [← hm'] at hpnl hCO hres hcap hsum
  rw [← hd'] at hres hcap
  obtain ⟨c₁, c₂, c₃, d₃, m₃, st1, st2, st3, ⟨m₁, hm₁, -⟩, ⟨m₂, hm₂, e2, -⟩, hpay, hsN, -, em3, hpool, env3⟩ :=
    winddown_zero_oi_exit_claim_prefix E [] cs en'.toEnv en'.winddown en'.mdex ol os
      (by simpa using nd) (fun j hj => by simp at hj) (show AllFit _ [] from trivial) ⟨rl, rs, al⟩ hpnl
      (fun j hj => ⟨hc' j hj, hCO j hj⟩) hres hcap hsum
  have e1 : c' = c₁ := st1
  subst e1
  have e3 : m₁ = m' := Option.some.inj (hm₁.symm.trans en'.hm)
  subst e3
  refine ⟨c', c₂, c₃, d₃, m₃, htr, st2, st3, ⟨m₁, hm₁, ol, os, rl, rs, al⟩, ⟨m₂, hm₂, ?_⟩, ?_, ?_, em3, ?_, env3⟩
  · rw [e2, hm']
    rfl
  · intro j hj
    rw [← hm']
    exact hpay j hj
  · rw [← hm']
    exact hsN
  · rw [← hm']
    exact hpool

/-! ### 4. Permanent concrete 3-leg mixed-sibling regression witness -/

section ThreeLegWitness

/-- Clock slot of the witness chain. -/
def w3Slot : UInt64 := 100
private def w3Pid : Pubkey := ⟨10, 0, 0, 0⟩
private def w3DexKey : Pubkey := ⟨1, 0, 0, 0⟩
private def w3MktKey : Pubkey := ⟨2, 0, 0, 0⟩
private def w3PflKey : Pubkey := ⟨3, 0, 0, 0⟩
private def w3BKey : Pubkey := ⟨8, 0, 0, 0⟩
private def w3SKey : Pubkey := ⟨11, 0, 0, 0⟩
private def w3OwnerKey : Pubkey := ⟨9, 0, 0, 0⟩

private def w3Sparse (n : Nat) (cells : List (Nat × UInt8)) : ByteArray :=
  ⟨((List.range n).map fun k => (cells.lookup k).getD 0).toArray⟩

private theorem w3Sparse_size (n : Nat) (cells : List (Nat × UInt8)) : (w3Sparse n cells).size = n := by
  simp [w3Sparse, ByteArray.size]

private def w3U32 (off : Nat) (v : UInt32) : List (Nat × UInt8) :=
  [(off, v.toUInt8), (off + 1, (v >>> 8).toUInt8), (off + 2, (v >>> 16).toUInt8), (off + 3, (v >>> 24).toUInt8)]

private def w3U64 (off : Nat) (v : UInt64) : List (Nat × UInt8) :=
  [(off, v.toUInt8), (off + 1, (v >>> 8).toUInt8), (off + 2, (v >>> 16).toUInt8), (off + 3, (v >>> 24).toUInt8),
   (off + 4, (v >>> 32).toUInt8), (off + 5, (v >>> 40).toUInt8), (off + 6, (v >>> 48).toUInt8),
   (off + 7, (v >>> 56).toUInt8)]

private def w3Pubkey (off : Nat) (k : Pubkey) : List (Nat × UInt8) :=
  w3U64 off k.w0 ++ w3U64 (off + 8) k.w1 ++ w3U64 (off + 16) k.w2 ++ w3U64 (off + 24) k.w3

private def w3DexData : ByteArray :=
  w3Sparse 136 (
    w3U32 Dex.magicOff.toNat MAGIC_DEX ++
    w3U64 Dex.totalCapitalOff.toNat 100 ++
    w3U64 Dex.totalBufferOff.toNat 10)

/-- Market data: wind-down, mark price `10000`, one open leg on the given side with raw basis / OI `POS_SCALE`. -/
private def w3MktData (mid : UInt64) (long : Bool) (buffer : UInt64) : ByteArray :=
  w3Sparse 464 (
    w3U32 Market.magicOff.toNat MAGIC_MARKET ++
    [(Market.statusOff.toNat, STATUS_WINDDOWN)] ++
    w3U64 Market.marketIdOff.toNat mid ++
    w3Pubkey Market.dexOff.toNat w3DexKey ++
    w3U64 Market.markPriceOff.toNat 10000 ++
    w3U64 Market.lastOracleSlotOff.toNat w3Slot ++
    w3U64 Market.maxStalenessOff.toNat 10 ++
    w3U64 Market.imBpsOff.toNat 200 ++
    w3U64 Market.mmBpsOff.toNat 100 ++
    w3U64 Market.oiLongOff.toNat (if long then POS_SCALE else 0) ++
    w3U64 Market.oiShortOff.toNat (if long then 0 else POS_SCALE) ++
    w3U64 Market.rawBasisLongOff.toNat (if long then POS_SCALE else 0) ++
    w3U64 Market.rawBasisShortOff.toNat (if long then 0 else POS_SCALE) ++
    w3U64 Market.adlLongOff.toNat ADL_ONE ++
    w3U64 Market.adlShortOff.toNat ADL_ONE ++
    w3U64 Market.kLongOff.toNat K_SCALE ++
    w3U64 Market.kShortOff.toNat K_SCALE ++
    w3U64 Market.activeLegsOff.toNat 1 ++
    w3U64 Market.minMmOff.toNat 100 ++
    w3U64 Market.bufferOff.toNat buffer)

/-- Portfolio: slot 0 = losing target long leg (market 1), slot 1 = bankrupt short sibling (market 2),
    slot 2 = solvent long sibling (market 3), `capital = 2`, locked margins `8 / 3 / 100`. -/
private def w3PflData : ByteArray :=
  w3Sparse 976 (
    w3U32 PortfolioHeader.magicOff.toNat MAGIC_PORTFOLIO ++
    [(PortfolioHeader.legCountOff.toNat, 3)] ++
    w3U64 PortfolioHeader.portfolioIdOff.toNat 1 ++
    w3U64 PortfolioHeader.totalLockedMmOff.toNat 111 ++
    w3Pubkey PortfolioHeader.dexOff.toNat w3DexKey ++
    w3Pubkey PortfolioHeader.ownerOff.toNat w3OwnerKey ++
    w3U64 PortfolioHeader.capitalOff.toNat 2 ++
    w3U64 PortfolioHeader.totalMmOff.toNat 300 ++
    w3U64 PortfolioHeader.totalImOff.toNat 600 ++
    [(144 + Leg.activeOff.toNat, 1), (144 + Leg.sideOff.toNat, SIDE_LONG), (144 + Leg.postOracleOff.toNat, 1)] ++
    w3U64 (144 + Leg.marketIdOff.toNat) 1 ++
    w3Pubkey (144 + Leg.marketOff.toNat) w3MktKey ++
    w3U64 (144 + Leg.rawBasisOff.toNat) POS_SCALE ++
    w3U64 (144 + Leg.entryKOff.toNat) (21 * K_SCALE) ++
    w3U64 (144 + Leg.cachedMmOff.toNat) 100 ++
    w3U64 (144 + Leg.cachedImOff.toNat) 200 ++
    w3U64 (144 + Leg.lastRefreshSlotOff.toNat) w3Slot ++
    w3U64 (144 + Leg.lockedMmOff.toNat) 8 ++
    [(248 + Leg.activeOff.toNat, 1), (248 + Leg.sideOff.toNat, SIDE_SHORT), (248 + Leg.postOracleOff.toNat, 1)] ++
    w3U64 (248 + Leg.marketIdOff.toNat) 2 ++
    w3Pubkey (248 + Leg.marketOff.toNat) w3BKey ++
    w3U64 (248 + Leg.rawBasisOff.toNat) POS_SCALE ++
    w3U64 (248 + Leg.entryKOff.toNat) (101 * K_SCALE) ++
    w3U64 (248 + Leg.cachedMmOff.toNat) 100 ++
    w3U64 (248 + Leg.cachedImOff.toNat) 200 ++
    w3U64 (248 + Leg.lastRefreshSlotOff.toNat) w3Slot ++
    w3U64 (248 + Leg.lockedMmOff.toNat) 3 ++
    [(352 + Leg.activeOff.toNat, 1), (352 + Leg.sideOff.toNat, SIDE_LONG), (352 + Leg.postOracleOff.toNat, 1)] ++
    w3U64 (352 + Leg.marketIdOff.toNat) 3 ++
    w3Pubkey (352 + Leg.marketOff.toNat) w3SKey ++
    w3U64 (352 + Leg.rawBasisOff.toNat) POS_SCALE ++
    w3U64 (352 + Leg.entryKOff.toNat) K_SCALE ++
    w3U64 (352 + Leg.cachedMmOff.toNat) 100 ++
    w3U64 (352 + Leg.cachedImOff.toNat) 200 ++
    w3U64 (352 + Leg.lastRefreshSlotOff.toNat) w3Slot ++
    w3U64 (352 + Leg.lockedMmOff.toNat) 100)

private def w3DexAcct : ChainAcct := { key := w3DexKey, owner := w3Pid, lamports := 1, data := w3DexData }
private def w3MktAcct : ChainAcct := { key := w3MktKey, owner := w3Pid, lamports := 1, data := w3MktData 1 true 4 }
private def w3BAcct : ChainAcct := { key := w3BKey, owner := w3Pid, lamports := 1, data := w3MktData 2 false 0 }
private def w3SAcct : ChainAcct := { key := w3SKey, owner := w3Pid, lamports := 1, data := w3MktData 3 true 0 }
private def w3PflAcct : ChainAcct := { key := w3PflKey, owner := w3Pid, lamports := 1, data := w3PflData }

/-- Concrete witness chain: dex, target market, 3-leg portfolio, bankrupt-sibling market, solvent-sibling market. -/
def w3Chain : Chain :=
  { slot := w3Slot
    accts := fun k =>
      if k = w3DexKey then some w3DexAcct
      else if k = w3MktKey then some w3MktAcct
      else if k = w3PflKey then some w3PflAcct
      else if k = w3BKey then some w3BAcct
      else if k = w3SKey then some w3SAcct
      else none
    keysConsistent := fun k a h => by
      split at h
      · rename_i h0
        rw [Option.some.inj h.symm, h0]
        rfl
      split at h
      · rename_i h1
        rw [Option.some.inj h.symm, h1]
        rfl
      split at h
      · rename_i h2
        rw [Option.some.inj h.symm, h2]
        rfl
      split at h
      · rename_i h3
        rw [Option.some.inj h.symm, h3]
        rfl
      split at h
      · rename_i h4
        rw [Option.some.inj h.symm, h4]
        rfl
      cases h }

private theorem w3_dex : w3Chain.accts w3DexKey = some w3DexAcct := by
  simp [w3Chain]
private theorem w3_mkt : w3Chain.accts w3MktKey = some w3MktAcct := by
  simp [w3Chain, (by decide : w3MktKey ≠ w3DexKey)]
private theorem w3_pfl : w3Chain.accts w3PflKey = some w3PflAcct := by
  simp [w3Chain, (by decide : w3PflKey ≠ w3DexKey), (by decide : w3PflKey ≠ w3MktKey)]
private theorem w3_b : w3Chain.accts w3BKey = some w3BAcct := by
  simp [w3Chain, (by decide : w3BKey ≠ w3DexKey), (by decide : w3BKey ≠ w3MktKey),
    (by decide : w3BKey ≠ w3PflKey)]
private theorem w3_s : w3Chain.accts w3SKey = some w3SAcct := by
  simp [w3Chain, (by decide : w3SKey ≠ w3DexKey), (by decide : w3SKey ≠ w3MktKey),
    (by decide : w3SKey ≠ w3PflKey), (by decide : w3SKey ≠ w3BKey)]


private theorem w3Dex_size : w3DexAcct.data.size = Dex.size.toNat := by
  simp [w3DexAcct, w3DexData, w3Sparse_size, Dex.size]
private theorem w3Mkt_size (mid : UInt64) (long : Bool) (buffer : UInt64) :
    (w3MktData mid long buffer).size = Market.size.toNat := by
  simp [w3MktData, w3Sparse_size, Market.size]
private theorem w3Pfl_size : w3PflAcct.data.size = portfolioLayout.totalSize.toNat := by
  have hTot : portfolioLayout.totalSize.toNat = 976 := rfl
  rw [hTot]
  exact w3Sparse_size 976 _

private theorem w3_cdb : ChainDataBounded w3Chain := by
  intro k a h
  have hMax : MAX_PERMITTED_DATA_LENGTH = 10485760 := rfl
  have hDs : Dex.size.toNat = 136 := rfl
  have hMs : Market.size.toNat = 464 := rfl
  rw [hMax]
  simp only [w3Chain] at h
  split at h
  · cases Option.some.inj h
    have := w3Dex_size
    omega
  split at h
  · cases Option.some.inj h
    have := w3Mkt_size 1 true 4
    simp only [w3MktAcct]
    omega
  split at h
  · cases Option.some.inj h
    have := w3Pfl_size
    have hTot : portfolioLayout.totalSize.toNat = 976 := rfl
    omega
  split at h
  · cases Option.some.inj h
    have := w3Mkt_size 2 false 0
    simp only [w3BAcct]
    omega
  split at h
  · cases Option.some.inj h
    have := w3Mkt_size 3 true 0
    simp only [w3SAcct]
    omega
  cases h

/-- Environment of the witness (all `Pr` side conditions are irrelevant to the constructed dispatch steps). -/
def w3E : Pr :=
  { pid := w3Pid, off := fun _ => False, prog := fun _ => True, sig := fun _ => True,
    inb := fun _ => True, guard := fun _ => True }

private def w3J : Jb := ⟨w3PflKey, w3PflAcct, 0⟩
private def w3Pb : Pb := ⟨w3BKey, w3BAcct, 1⟩
private def w3Sol : RefreshSol := ⟨w3SKey, w3SAcct, 2⟩
private def w3Trail : List Pubkey := [w3BKey, w3SKey]

private theorem w3_env : WdEnv w3E.pid w3DexKey w3MktKey w3Chain w3DexAcct w3MktAcct :=
  ⟨w3_cdb, w3_dex, w3_mkt, rfl, rfl, w3Dex_size, w3Mkt_size 1 true 4, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel⟩


private theorem w3_maccB : MAcc w3E.pid w3DexKey w3BAcct :=
  ⟨rfl, w3Mkt_size 2 false 0, by decide +kernel, by decide +kernel, by decide +kernel⟩

private theorem w3_maccS : MAcc w3E.pid w3DexKey w3SAcct :=
  ⟨rfl, w3Mkt_size 3 true 0, by decide +kernel, by decide +kernel, by decide +kernel⟩

private theorem w3_pk : Pk w3BKey (Market.readBytes w3BAcct.data) w3J.hdr (VW w3J.acct) w3Pb.idx :=
  ⟨by decide, by decide +kernel, by decide +kernel, by decide +kernel⟩

private theorem w3_solOk : SolOk w3E.pid w3DexKey w3Chain w3J.hdr w3J.acct w3Sol :=
  ⟨w3_s, w3_maccS, by decide +kernel, by decide, by decide +kernel, by decide +kernel, by decide +kernel,
    by
      unfold SyncFits
      decide +kernel⟩

private theorem w3_trail : ∀ k ∈ w3Trail, TrailMktInfo w3E.pid w3Chain k := by
  intro k hk
  simp only [w3Trail, List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl
  · exact ⟨w3BAcct, w3_b, rfl, w3Mkt_size 2 false 0, by decide +kernel⟩
  · exact ⟨w3SAcct, w3_s, rfl, w3Mkt_size 3 true 0, by decide +kernel⟩


private theorem w3_slots : ∀ i : Nat, i < 8 → i ≠ 0 → (portfolioLayout.readSlotBytes w3PflData i).active ≠ 0 →
    (i = 1 ∨ i = 2) := by
  decide +kernel

/-- All `probe_and_clear_losing_step` preconditions hold on the concrete 3-leg portfolio: losing target
    (slot 0), bankrupt sibling (slot 1), solvent sibling (slot 2). -/
theorem w3_lpre : LPre w3E w3DexKey w3MktKey w3Chain w3DexAcct w3MktAcct w3J [w3Pb] [w3Sol] w3Trail where
  en := w3_env
  ndTrail := by decide +kernel
  ndRef := by decide +kernel
  hj := w3_pfl
  hidx := by decide +kernel
  hb := by
    intro b hb
    obtain rfl := List.mem_singleton.mp hb
    exact ⟨w3_b, w3_maccB, w3_pk, by simp [w3Trail, w3Pb]⟩
  hsol := ⟨⟨w3_solOk, trivial⟩, by
    intro s hs
    obtain rfl := List.mem_singleton.mp hs
    simp [w3Trail, w3Sol]⟩
  own := rfl
  size := w3Pfl_size
  magic := by decide +kernel
  linked := by decide +kernel
  idxLt := by decide
  first := by decide
  target := by decide +kernel
  trLen := by decide
  hTr := w3_trail
  hSibPre := by
    intro i hi hne li h1 h2
    rcases w3_slots i hi (fun h => hne (by simpa [w3J] using h)) h1 with rfl | rfl
    · exact ⟨by decide +kernel, Or.inl ⟨w3Pb, by simp, rfl⟩⟩
    · exact ⟨by decide +kernel, Or.inr (Or.inl ⟨w3Sol, by simp, rfl⟩)⟩
  hBsCap := by
    intro b hb
    obtain rfl := List.mem_singleton.mp hb
    decide +kernel
  hSolFits := by
    intro s hs
    obtain rfl := List.mem_singleton.mp hs
    decide +kernel
  hPostBounds := by
    decide +kernel


private theorem w3_numbers :
    lossOf w3J.leg (Market.readBytes w3MktAcct.data) = 20 ∧
    shortfallOf w3J.leg (Market.readBytes w3MktAcct.data) (foldSolH w3J.acct w3J.hdr [w3Sol]) = 10 ∧
    bufChargeOf w3J.leg (Market.readBytes w3MktAcct.data) (foldSolH w3J.acct w3J.hdr [w3Sol]) = 4 ∧
    (Market.readBytes w3MktAcct.data).oiLong = 1000000 ∧ (Market.readBytes w3MktAcct.data).oiShort = 0 ∧
    (Market.readBytes w3MktAcct.data).buffer = 4 := by
  decide +kernel

private theorem w3_after :
    let M2 := losingClearedM (Market.readBytes w3MktAcct.data) w3J.leg (foldSolH w3J.acct w3J.hdr [w3Sol])
    M2.oiLong = 0 ∧ M2.oiShort = 0 ∧ M2.rawBasisLong = 0 ∧ M2.rawBasisShort = 0 ∧ M2.activeLegs = 0 ∧
      M2.buffer = 0 ∧ M2.cumBadDebtPaid = 4 := by
  decide +kernel

/-- **Permanent concrete 3-leg mixed-sibling non-vacuity witness.** On a concrete wind-down chain whose portfolio
    holds a losing target leg (`sf > 0`), a bankrupt sibling and a solvent sibling, the compiled
    `(probeBankrupt + solvent RefreshLeg)^2 -> ClearDeadLeg` sequence (`probe_and_clear_losing_step`) exists and
    realises gross loss `20`, shortfall `10`, buffer charge `4`, draining OI from `1_000_000` to `0`. -/
theorem winddown_three_leg_mixed_sibling_witness :
    ∃ c₁ c₂ d₂ m₂, StepsNOp w3E IxOp.refreshLeg 2 w3Chain c₁ ∧ StpOp w3E IxOp.clearDeadLeg c₁ c₂ ∧
      WdEnv w3E.pid w3DexKey w3MktKey c₂ d₂ m₂ ∧
      lossOf w3J.leg (Market.readBytes w3MktAcct.data) = 20 ∧
      shortfallOf w3J.leg (Market.readBytes w3MktAcct.data) (foldSolH w3J.acct w3J.hdr [w3Sol]) = 10 ∧
      bufChargeOf w3J.leg (Market.readBytes w3MktAcct.data) (foldSolH w3J.acct w3J.hdr [w3Sol]) = 4 ∧
      (Market.readBytes w3MktAcct.data).oiLong = 1000000 ∧ (Market.readBytes w3MktAcct.data).oiShort = 0 ∧
      (Market.readBytes m₂.data).oiLong = 0 ∧ (Market.readBytes m₂.data).oiShort = 0 ∧
      (Market.readBytes m₂.data).rawBasisLong = 0 ∧ (Market.readBytes m₂.data).activeLegs = 0 ∧
      (Market.readBytes m₂.data).buffer = 0 ∧ (Market.readBytes m₂.data).cumBadDebtPaid = 4 ∧
      (∃ f', c₂.accts w3PflKey = some f' ∧
        portfolioLayout.readSlotBytes f'.data 0 = Core.Kernels.Specs.zeroLeg) := by
  obtain ⟨c₁, c₂, d₂, m₂, h1, h2, hen, -, hmk, ⟨f', hf', -, -, -, hz⟩, -⟩ := w3_lpre.run
  obtain ⟨n1, n2, n3, n4, n5, -⟩ := w3_numbers
  obtain ⟨a1, a2, a3, -, a5, a6, a7⟩ := w3_after
  have hM := hmk
  refine ⟨c₁, c₂, d₂, m₂, h1.1, h2.1, hen, n1, n2, n3, n4, n5, ?_, ?_, ?_, ?_, ?_, ?_, ⟨f', hf', hz⟩⟩
  · rw [hM]
    exact a1
  · rw [hM]
    exact a2
  · rw [hM]
    exact a3
  · rw [hM]
    exact a5
  · rw [hM]
    exact a6
  · rw [hM]
    exact a7

end ThreeLegWitness

end Percolator.Verify.TypedWindDownLosingComplete

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedWindDownLosingComplete."
