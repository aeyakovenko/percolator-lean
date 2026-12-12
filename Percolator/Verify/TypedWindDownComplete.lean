/-
  Percolator.Verify.TypedWindDownComplete -- wind-down exit: permissionless multi-leg `ClearDeadLeg`
  drain -> `ResolveMarket` -> pro-rata `ClaimResolved` for any ordered list of holders whose claims total
  strictly less than `totalPosPnl`, over the compiled `Core.dispatch`, every step with zero owner signatures.
-/
import Percolator.Verify.TypedOutageExit
import Percolator.Verify.TypedSequentialShortfall
namespace Percolator.Verify.TypedWindDownComplete
open LeanSVM hiding addU64At subU64At requireNonDup requireSigner requireWritable requireKeyEq requireKeyNe getClockSlot
open LeanSVM.Verify ChainLiveness TxBuilderAuto TxForward WireAuto TxCommitFrame FrameAuto TypedWindDownAndLiveness
open TypedWindDownTrace TypedOutageExit TypedSequentialShortfall
/-- Chain-level environment: program id and the permissionless-step side conditions. -/
structure Pr where
  pid : Pubkey
  off : IsOffCurvePda
  prog : Pubkey → Prop
  sig : Pubkey → Prop
  inb : Pubkey → Prop
  guard : ByteArray → Prop
/-- One compiled permissionless `Core.dispatch` transaction (empty signer list, explicit opcode byte `op`,
    successful execution + Agave step witness — excludes ticks and external transactions). -/
def StpOp (E : Pr) (op : UInt8) (a b : Chain) : Prop :=
  ProgramAgaveStep E.pid Core.dispatch E.off E.prog E.sig E.inb E.guard a b [] ∧
  ∃ (metas : List TxAccMeta) (ix : ByteArray) (t : SvmState),
    AgaveTxBounds a metas [] ix ∧ ix.size ≥ 1 ∧ ix.get! 0 = op ∧
    Core.dispatch ACC_MEM_LO (serializeTx a metas [] ix E.pid) = .ok () t ∧
    b = commitTx a metas [] t
/-- `n` consecutive compiled permissionless `Core.dispatch` transactions with opcode `op`. -/
def StepsNOp (E : Pr) (op : UInt8) : Nat → Chain → Chain → Prop
  | 0, a, b => a = b
  | n + 1, a, b => ∃ x, StpOp E op a x ∧ StepsNOp E op n x b
/-- Leg-level data of one portfolio slot to clear. -/
structure Jb where
  key : Pubkey
  acct : ChainAcct
  idx : UInt64
abbrev Jb.leg (j : Jb) : Leg := portfolioLayout.readSlotBytes j.acct.data j.idx.toNat
abbrev Jb.hdr (j : Jb) : PortfolioHeader := PortfolioHeader.readBytes j.acct.data
/-- Fields of the market that clearing never changes. -/
def Same (A B : Market) : Prop := B.status = A.status ∧ B.magic = A.magic ∧ B.dex = A.dex ∧
  B.marketId = A.marketId ∧ B.kLong = A.kLong ∧ B.kShort = A.kShort ∧ B.oiLong = A.oiLong ∧ B.oiShort = A.oiShort ∧
  B.minMm = A.minMm ∧ B.realizedPool = A.realizedPool ∧ B.totalPosPnl = A.totalPosPnl
theorem same_cleared {A B : Market} (l : Leg) (h : Same A B) : Same A (clearedM B l) := by
  unfold clearedM closeM
  split
  all_goals exact h
/-- Per-portfolio `ClearDeadLeg` preconditions (all stated against the initial market `M0`). -/
structure JOk (pid dexKey mktKey : Pubkey) (M0 : Market) (j : Jb) : Prop where
  own : j.acct.owner = pid
  size : j.acct.data.size = portfolioLayout.totalSize.toNat
  magic : j.hdr.magic = MAGIC_PORTFOLIO
  linked : j.hdr.dex = dexKey
  idxLt : j.idx.toNat < 8
  first : ∀ i < j.idx.toNat, (portfolioLayout.readSlotBytes j.acct.data i).active = 0 ∨
    (portfolioLayout.readSlotBytes j.acct.data i).marketId ≠ M0.marketId
  target : j.leg.active ≠ 0 ∧ j.leg.marketId = M0.marketId ∧ j.leg.market = mktKey ∧ j.leg.side ≠ SIDE_FLAT ∧
    0 < j.leg.rawBasis.toNat
  settled : j.leg.entryK = (if j.leg.side = SIDE_LONG then M0.kLong else M0.kShort) ∧ j.leg.posPnl = 0
  mm : (if j.hdr.totalMm ≥ j.leg.cachedMm then j.hdr.totalMm - j.leg.cachedMm else 0).toNat + M0.minMm.toNat < 2 ^ 64
  im : (if j.hdr.totalIm ≥ j.leg.cachedIm then j.hdr.totalIm - j.leg.cachedIm else 0).toNat + M0.minMm.toNat < 2 ^ 64
  lock : j.leg.lockedMm.toNat ≤ j.hdr.totalLockedMm.toNat
  cap : j.hdr.capital.toNat + j.hdr.totalLockedMm.toNat < 2 ^ 64
/-- Market-side room: the cleared leg fits in its side's raw basis and an open leg remains. -/
def AllFit : Market → List Jb → Prop
  | _, [] => True
  | M, j :: js => (j.leg.rawBasis.toNat ≤ (if j.leg.side = SIDE_LONG then M.rawBasisLong else M.rawBasisShort).toNat ∧
      0 < M.activeLegs.toNat) ∧ AllFit (clearedM M j.leg) js
/-- Market after clearing the legs in order. -/
def drain (M : Market) (js : List Jb) : Market := js.foldl (fun X j => clearedM X j.leg) M
theorem drain_cons (M : Market) (j : Jb) (js : List Jb) : drain M (j :: js) = drain (clearedM M j.leg) js :=
  List.foldl_cons ..
/-- Accounts invariant of the market/dex pair across permissionless steps. -/
structure Env (pid dexKey mktKey : Pubkey) (M0 : Market) (c : Chain) (d m : ChainAcct) : Prop where
  cdb : ChainDataBounded c
  hd : c.accts dexKey = some d
  hm : c.accts mktKey = some m
  od : d.owner = pid
  om : m.owner = pid
  sd : d.data.size = Dex.size.toNat
  sm : m.data.size = Market.size.toNat
  dmagic : (Dex.readBytes d.data).magic = MAGIC_DEX
  mmagic : M0.magic = MAGIC_MARKET
  same : Same M0 (Market.readBytes m.data)
theorem clear_step (E : Pr) {dexKey mktKey : Pubkey} {M0 : Market} {c : Chain} {d m : ChainAcct} (j : Jb)
    (en : Env E.pid dexKey mktKey M0 c d m) (nd : [dexKey, mktKey, j.key].Nodup) (hj : c.accts j.key = some j.acct)
    (live : M0.status = STATUS_ACTIVE ∨ M0.status = STATUS_WINDDOWN) (ol : M0.oiLong = 0) (os : M0.oiShort = 0)
    (jo : JOk E.pid dexKey mktKey M0 j) (fit : (j.leg.rawBasis.toNat ≤
      (if j.leg.side = SIDE_LONG then (Market.readBytes m.data).rawBasisLong else
        (Market.readBytes m.data).rawBasisShort).toNat) ∧ 0 < (Market.readBytes m.data).activeLegs.toNat)
    (mkt : M0.dex = dexKey) :
    ∃ c' d' m', StpOp E IxOp.clearDeadLeg c c' ∧ Env E.pid dexKey mktKey M0 c' d' m' ∧
      Dex.readBytes d'.data = Dex.readBytes d.data ∧
      Market.readBytes m'.data = clearedM (Market.readBytes m.data) j.leg ∧
      ∃ f', c'.accts j.key = some f' ∧ f'.data.size = j.acct.data.size ∧
      ∀ k, k ≠ dexKey → k ≠ mktKey → k ≠ j.key → c'.accts k = c.accts k := by
  obtain ⟨s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11⟩ := en.same
  have bd : AgaveTxBounds c (op17Metas dexKey mktKey j.key) [] clearDeadIx :=
    bounds_of_cdb _ _ _ en.cdb (by simp [op17Metas]) (by decide)
  have zo : (if j.leg.side = SIDE_LONG then (Market.readBytes m.data).oiLong else
      (Market.readBytes m.data).oiShort) = 0 := by
    split
    · exact s7.trans ol
    · exact s8.trans os
  obtain ⟨t, ok, ⟨d', m', f', hd', hm', hf', od', om', of', sd', sm', sf', rd', rm', -, -, -⟩, fr⟩ :=
    op13_clearDeadLeg_constructive c E.pid dexKey mktKey j.key d m j.acct bd nd en.hd en.hm hj
      ⟨en.od, en.om, jo.own⟩ ⟨en.sd, en.sm, jo.size⟩ ⟨en.dmagic, s2.trans en.mmagic, jo.magic⟩
      ⟨s3.trans mkt, jo.linked⟩ (live.imp s1.trans s1.trans) j.idx jo.idxLt (s4 ▸ jo.first)
      (s4 ▸ jo.target) (by simpa only [s5, s6] using jo.settled) zo fit.1 fit.2
      (by simpa only [s9] using jo.mm) (by simpa only [s9] using jo.im) jo.lock jo.cap
  exact ⟨_, d', m', ⟨agaveStep_of_dispatch_ok bd ok (by simp), _, _, t, bd, by decide, by decide, ok, rfl⟩,
    ⟨cdb_update3 en.cdb en.hd en.hm hj hd' hm' hf' sd' sm'
    sf' fr, hd', hm', od', om', sd'.trans en.sd, sm'.trans en.sm, rd' ▸ en.dmagic, en.mmagic,
    rm' ▸ same_cleared _ en.same⟩,
    rd', rm', f', hf', sf', fr⟩
/-- Permissionless, signer-free `ClearDeadLeg` drain of `js.length` settled zero-OI dead legs in sibling order.
OI stays zero, pot/credit fields are preserved (`Env.same`), and the dex is untouched.
Scope (Part 1): settled dead legs with `OI = 0` already established (no `probeBankrupt` step). -/
theorem winddown_settled_zero_oi_clear_sequence (E : Pr) {dexKey mktKey : Pubkey} {M0 : Market}
    (live : M0.status = STATUS_ACTIVE ∨ M0.status = STATUS_WINDDOWN) (ol : M0.oiLong = 0) (os : M0.oiShort = 0)
    (mkt : M0.dex = dexKey) : ∀ (js : List Jb) {c : Chain} {d m : ChainAcct},
    Env E.pid dexKey mktKey M0 c d m → (dexKey :: mktKey :: js.map Jb.key).Nodup →
    (∀ j ∈ js, c.accts j.key = some j.acct ∧ JOk E.pid dexKey mktKey M0 j) → AllFit (Market.readBytes m.data) js →
    ∃ c' d' m', StepsNOp E IxOp.clearDeadLeg js.length c c' ∧ Env E.pid dexKey mktKey M0 c' d' m' ∧
      Dex.readBytes d'.data = Dex.readBytes d.data ∧ Market.readBytes m'.data = drain (Market.readBytes m.data) js ∧
      (Market.readBytes m'.data).oiLong = 0 ∧ (Market.readBytes m'.data).oiShort = 0 ∧
      ∀ k, k ≠ dexKey → k ≠ mktKey → k ∉ js.map Jb.key → c'.accts k = c.accts k := by
  intro js
  induction js with
  | nil =>
    exact fun {c d m} en _ _ _ => ⟨c, d, m, rfl, en, rfl, rfl, en.same.2.2.2.2.2.2.1.trans ol,
      en.same.2.2.2.2.2.2.2.1.trans os, fun _ _ _ _ => rfl⟩
  | cons j js ih =>
    intro c d m en nd hj fit
    obtain ⟨c1, d1, m1, st, en1, rd, rm, f1, hf1, -, fr⟩ := clear_step E j en (nd.sublist (by simp))
      (hj j (List.mem_cons_self ..)).1 live ol os (hj j (List.mem_cons_self ..)).2 fit.1 mkt
    have nd2 : (dexKey :: mktKey :: js.map Jb.key).Nodup :=
      nd.sublist (List.Sublist.cons_cons _ (List.Sublist.cons_cons _ (List.sublist_cons_self _ _)))
    simp only [List.map_cons, List.nodup_cons, List.mem_cons, not_or] at nd
    have hk : ∀ k ∈ js.map Jb.key, k ≠ dexKey ∧ k ≠ mktKey ∧ k ≠ j.key := fun k hk =>
      ⟨fun h => nd.1.2.2 (h ▸ hk), fun h => nd.2.1.2 (h ▸ hk), fun h => nd.2.2.1 (h ▸ hk)⟩
    obtain ⟨c2, d2, m2, st2, en2, rd2, rm2, oa, ob, fr2⟩ := ih en1 nd2
      (fun j' hj' => ⟨(fr j'.key (hk _ (List.mem_map_of_mem hj')).1 (hk _ (List.mem_map_of_mem hj')).2.1
        (hk _ (List.mem_map_of_mem hj')).2.2).trans (hj j' (List.mem_cons_of_mem _ hj')).1,
        (hj j' (List.mem_cons_of_mem _ hj')).2⟩) (by
        rw [rm]
        exact fit.2)
    exact ⟨c2, d2, m2, ⟨c1, st, st2⟩, en2, rd2.trans rd, (by
      rw [drain_cons, ← rm]
      exact rm2), oa, ob, fun k h1 h2 h3 =>
      (fr2 k h1 h2 fun h => h3 (List.mem_cons_of_mem _ h)).trans
        (fr k h1 h2 fun h => h3 (h ▸ List.mem_cons_self ..))⟩
theorem same_refl (M : Market) : Same M M := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
theorem resolve_step (E : Pr) {dexKey mktKey : Pubkey} {M0 : Market} {c : Chain} {d m : ChainAcct}
    (en : Env E.pid dexKey mktKey M0 c d m) (ne : dexKey ≠ mktKey) (wind : M0.status = STATUS_WINDDOWN)
    (mkt : M0.dex = dexKey) (ol : (Market.readBytes m.data).oiLong = 0) (os : (Market.readBytes m.data).oiShort = 0)
    (rl : (Market.readBytes m.data).rawBasisLong = 0) (rs : (Market.readBytes m.data).rawBasisShort = 0)
    (flat : (Market.readBytes m.data).activeLegs = 0) (pnl : M0.totalPosPnl ≠ 0) :
    ∃ c' d' m', StpOp E IxOp.resolveMarket c c' ∧ Env E.pid dexKey mktKey (resolvedM (Market.readBytes m.data)) c' d' m' ∧
      Dex.readBytes d'.data = Dex.readBytes d.data ∧ Market.readBytes m'.data = resolvedM (Market.readBytes m.data) ∧
      ∀ k, k ≠ dexKey → k ≠ mktKey → c'.accts k = c.accts k := by
  obtain ⟨s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11⟩ := en.same
  have bd : AgaveTxBounds c (resolveMetas dexKey mktKey) [] resolveIx :=
    bounds_of_cdb _ _ _ en.cdb (by simp [resolveMetas]) (by decide)
  obtain ⟨t, ok, d', m', hd', hm', od', om', sd', sm', rd', rm'⟩ := op16_resolveMarket_constructive c E.pid dexKey
    mktKey d m ne en.hd en.hm en.od en.om en.sd en.sm en.dmagic (s2.trans en.mmagic) (s3.trans mkt) (s1.trans wind) ol
    os rl rs flat (fun h => pnl (s11.symm.trans h)) bd
  have fr : ∀ k, k ≠ dexKey → k ≠ mktKey → (commitTx c (resolveMetas dexKey mktKey) [] t).accts k = c.accts k :=
    fun k h1 h2 => commitTx_not_writable_eq _ _ _ _ (by
      simp [resolveMetas, metaIsWritable, beq_false_of_ne (Ne.symm h1), beq_false_of_ne (Ne.symm h2)])
  exact ⟨_, d', m', ⟨agaveStep_of_dispatch_ok bd ok (by simp), _, _, t, bd, by decide, by decide, ok, rfl⟩,
    ⟨cdb_update3 en.cdb en.hd en.hm en.hm hd' hm' hm' sd' sm' sm'
    fun k h1 h2 _ => fr k h1 h2,
    hd', hm', od', om', sd'.trans en.sd, sm'.trans en.sm, rd' ▸ en.dmagic, s2.trans en.mmagic,
    rm' ▸ same_refl _⟩, rd', rm', fr⟩
/-- Pro-rata payout `⌊claim * resolvedNum / resolvedDen⌋` of a claimant slot. -/
def Jb.pay (M1 : Market) (j : Jb) : Nat := j.leg.posPnl.toNat * M1.resolvedNum.toNat / M1.resolvedDen.toNat
/-- Per-claimant `ClaimResolved` preconditions against the resolved market `M1`. -/
structure COk (pid dexKey mktKey : Pubkey) (M1 : Market) (j : Jb) : Prop where
  own : j.acct.owner = pid
  size : j.acct.data.size = portfolioLayout.totalSize.toNat
  magic : j.hdr.magic = MAGIC_PORTFOLIO
  linked : j.hdr.dex = dexKey
  idxLt : j.idx.toNat < 8
  first : ∀ i < j.idx.toNat, (portfolioLayout.readSlotBytes j.acct.data i).active = 0 ∨
    (portfolioLayout.readSlotBytes j.acct.data i).marketId ≠ M1.marketId
  target : j.leg.active ≠ 0 ∧ j.leg.marketId = M1.marketId ∧ j.leg.market = mktKey ∧ j.leg.side = SIDE_FLAT ∧
    j.leg.rawBasis = 0 ∧ 0 < j.leg.posPnl.toNat
  cap : j.hdr.capital.toNat + M1.realizedPool.toNat < 2 ^ 64
/-- After paying `P` in total against claims totalling `C`, the live market/dex differ from the frozen
resolved ones `M1`/`D1` only by those amounts. -/
def Cur (M1 : Market) (D1 : Dex) (P C : Nat) (X : Market) (Y : Dex) : Prop :=
  (∃ rp tp : UInt64, X = { M1 with realizedPool := rp, totalPosPnl := tp } ∧
    rp.toNat + P = M1.realizedPool.toNat ∧ tp.toNat + C = M1.totalPosPnl.toNat) ∧
  ∃ tr tc : UInt64, Y = { D1 with totalResidual := tr, totalCapital := tc } ∧
    tr.toNat + P = D1.totalResidual.toNat ∧ tc.toNat = D1.totalCapital.toNat + P
theorem claim_step (E : Pr) {dexKey mktKey : Pubkey} {M1 : Market} {D1 : Dex} {P C : Nat} {c : Chain}
    {d m : ChainAcct} (j : Jb) (en : Env E.pid dexKey mktKey (Market.readBytes m.data) c d m)
    (nd : [dexKey, mktKey, j.key].Nodup) (hj : c.accts j.key = some j.acct)
    (cu : Cur M1 D1 P C (Market.readBytes m.data) (Dex.readBytes d.data)) (st : M1.status = STATUS_RESOLVED)
    (mkt : M1.dex = dexKey) (hden : M1.resolvedDen ≠ 0) (hdt : M1.resolvedDen.toNat = M1.totalPosPnl.toNat)
    (hN : M1.resolvedNum.toNat ≤ M1.realizedPool.toNat) (hres : M1.realizedPool.toNat ≤ D1.totalResidual.toNat)
    (hcap : D1.totalCapital.toNat + M1.realizedPool.toNat < 2 ^ 64) (co : COk E.pid dexKey mktKey M1 j)
    (budP : P + j.pay M1 ≤ M1.resolvedNum.toNat) (budC : C + j.leg.posPnl.toNat < M1.totalPosPnl.toNat) :
    ∃ c' d' m', StpOp E IxOp.claimResolved c c' ∧ Env E.pid dexKey mktKey (Market.readBytes m'.data) c' d' m' ∧
      Cur M1 D1 (P + j.pay M1) (C + j.leg.posPnl.toNat) (Market.readBytes m'.data) (Dex.readBytes d'.data) ∧
      (∃ f', c'.accts j.key = some f' ∧ PortfolioHeader.readBytes f'.data =
        { j.hdr with capital := j.hdr.capital + UInt64.ofNat (j.pay M1) }) ∧
      ∀ k, k ≠ dexKey → k ≠ mktKey → k ≠ j.key → c'.accts k = c.accts k := by
  obtain ⟨⟨rp, tp, hX, e1, e2⟩, tr, tc, hY, e3, e4⟩ := cu
  have bd : AgaveTxBounds c (op17Metas dexKey mktKey j.key) [] op17Ix :=
    bounds_of_cdb _ _ _ en.cdb (by simp [op17Metas]) (by decide)
  have hc : j.leg.posPnl.toNat ≤ M1.resolvedDen.toNat :=
    hdt ▸ Nat.le_of_lt (Nat.lt_of_le_of_lt (Nat.le_add_left _ _) budC)
  have hp : j.pay M1 ≤ M1.resolvedNum.toNat := Nat.div_le_of_le_mul (Nat.mul_le_mul_right _ hc)
  have lt1 := M1.realizedPool.toNat_lt
  have hpay : (UInt64.ofNat (j.pay M1)).toNat = j.pay M1 := by
    rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
  obtain ⟨t, ok, ⟨d', m', f', hd', hm', hf', od', om', of', sd', sm', sf', rd', rm', rf', -, -⟩, fr⟩ :=
    op17_claimResolved_constructive c E.pid dexKey mktKey j.key d m j.acct bd nd en.hd en.hm hj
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
        show j.leg.posPnl.toNat < tp.toNat
        omega)
  have hrp : (UInt64.ofNat (j.pay M1)) ≤ rp := UInt64.le_iff_toNat_le.mpr (by omega)
  have htr : (UInt64.ofNat (j.pay M1)) ≤ tr := UInt64.le_iff_toNat_le.mpr (by omega)
  have htp : j.leg.posPnl ≤ tp := UInt64.le_iff_toNat_le.mpr (by omega)
  have dm := (congrArg Dex.magic rd').trans en.dmagic
  have mm := (congrArg Market.magic rm').trans en.mmagic
  rw [hX] at rm' rf'
  rw [hX, hY] at rd'
  exact ⟨_, d', m', ⟨agaveStep_of_dispatch_ok bd ok (by simp), _, _, t, bd, by decide, by decide, ok, rfl⟩,
    ⟨cdb_update3 en.cdb en.hd en.hm hj hd' hm' hf' sd' sm' sf'
    fr, hd', hm', od', om', sd'.trans en.sd, sm'.trans en.sm, dm, mm, same_refl _⟩,
    ⟨⟨rp - UInt64.ofNat (j.pay M1), tp - j.leg.posPnl, rm',
      by
        rw [UInt64.toNat_sub_of_le _ _ hrp, hpay]
        omega, by
        rw [UInt64.toNat_sub_of_le _ _ htp]
        omega⟩,
      tr - UInt64.ofNat (j.pay M1), tc + UInt64.ofNat (j.pay M1), rd',
      by
        rw [UInt64.toNat_sub_of_le _ _ htr, hpay]
        omega, by
        rw [UInt64.toNat_add, hpay, Nat.mod_eq_of_lt (by omega)]
        omega⟩, ⟨f', hf', rf'⟩, fr⟩
theorem env_self {pid : Pubkey} {dexKey mktKey : Pubkey} {M0 : Market} {c : Chain} {d m : ChainAcct}
    (en : Env pid dexKey mktKey M0 c d m) : Env pid dexKey mktKey (Market.readBytes m.data) c d m :=
  ⟨en.cdb, en.hd, en.hm, en.od, en.om, en.sd, en.sm, en.dmagic, en.same.2.1.trans en.mmagic, same_refl _⟩
theorem cur_init {M1 : Market} {D1 : Dex} {X : Market} {Y : Dex} (hx : X = M1) (hy : Y = D1) : Cur M1 D1 0 0 X Y := by
  subst hx hy
  exact ⟨⟨_, _, rfl, rfl, rfl⟩, _, _, rfl, rfl, rfl⟩
/-- Every claimant, in any order, is paid its frozen pro-rata share, and payouts stay within the pot. -/
theorem claims_run (E : Pr) {dexKey mktKey : Pubkey} {M1 : Market} {D1 : Dex} (st : M1.status = STATUS_RESOLVED)
    (mkt : M1.dex = dexKey) (hden : M1.resolvedDen ≠ 0) (hdt : M1.resolvedDen.toNat = M1.totalPosPnl.toNat)
    (hN : M1.resolvedNum.toNat ≤ M1.realizedPool.toNat) (hres : M1.realizedPool.toNat ≤ D1.totalResidual.toNat)
    (hcap : D1.totalCapital.toNat + M1.realizedPool.toNat < 2 ^ 64) : ∀ (cs : List Jb) {c : Chain} {d m : ChainAcct}
    {P C : Nat}, Env E.pid dexKey mktKey (Market.readBytes m.data) c d m → (dexKey :: mktKey :: cs.map Jb.key).Nodup →
    (∀ j ∈ cs, c.accts j.key = some j.acct ∧ COk E.pid dexKey mktKey M1 j) →
    Cur M1 D1 P C (Market.readBytes m.data) (Dex.readBytes d.data) →
    P + (cs.map (Jb.pay M1)).sum ≤ M1.resolvedNum.toNat → C + (cs.map (·.leg.posPnl.toNat)).sum < M1.totalPosPnl.toNat →
    ∃ c' d' m', StepsNOp E IxOp.claimResolved cs.length c c' ∧
      Env E.pid dexKey mktKey (Market.readBytes m'.data) c' d' m' ∧
      Cur M1 D1 (P + (cs.map (Jb.pay M1)).sum) (C + (cs.map (·.leg.posPnl.toNat)).sum) (Market.readBytes m'.data)
        (Dex.readBytes d'.data) ∧ (∀ j ∈ cs, ∃ f', c'.accts j.key = some f' ∧ PortfolioHeader.readBytes f'.data =
        { j.hdr with capital := j.hdr.capital + UInt64.ofNat (j.pay M1) }) ∧
      ∀ k, k ≠ dexKey → k ≠ mktKey → k ∉ cs.map Jb.key → c'.accts k = c.accts k := by
  intro cs
  induction cs with
  | nil =>
    exact fun {c d m P C} en _ _ cu _ _ =>
      ⟨c, d, m, rfl, en, cu, fun _ h => absurd h (List.not_mem_nil), fun _ _ _ _ => rfl⟩
  | cons j js ih =>
    intro c d m P C en nd hj cu bP bC
    simp only [List.map_cons, List.sum_cons] at bP bC
    obtain ⟨c1, d1, m1, st1, en1, cu1, ⟨f1, hf1, rf1⟩, fr⟩ := claim_step E j en (nd.sublist (by simp))
      (hj j (List.mem_cons_self ..)).1 cu st mkt hden hdt hN hres hcap (hj j (List.mem_cons_self ..)).2
      (by omega) (by omega)
    have nd2 : (dexKey :: mktKey :: js.map Jb.key).Nodup :=
      nd.sublist (List.Sublist.cons_cons _ (List.Sublist.cons_cons _ (List.sublist_cons_self _ _)))
    simp only [List.map_cons, List.nodup_cons, List.mem_cons, not_or] at nd
    have hk : ∀ k ∈ js.map Jb.key, k ≠ dexKey ∧ k ≠ mktKey ∧ k ≠ j.key := fun k hk =>
      ⟨fun h => nd.1.2.2 (h ▸ hk), fun h => nd.2.1.2 (h ▸ hk), fun h => nd.2.2.1 (h ▸ hk)⟩
    obtain ⟨c2, d2, m2, st2, en2, cu2, hf2, fr2⟩ := ih en1 nd2
      (fun j' hj' => ⟨(fr j'.key (hk _ (List.mem_map_of_mem hj')).1 (hk _ (List.mem_map_of_mem hj')).2.1
        (hk _ (List.mem_map_of_mem hj')).2.2).trans (hj j' (List.mem_cons_of_mem _ hj')).1,
        (hj j' (List.mem_cons_of_mem _ hj')).2⟩) cu1 (by omega) (by omega)
    refine ⟨c2, d2, m2, ⟨c1, st1, st2⟩, en2, by simpa only [List.map_cons, List.sum_cons, Nat.add_assoc] using cu2,
      fun j' hj' => ?_, fun k h1 h2 h3 => (fr2 k h1 h2 (fun h => h3 (List.mem_cons_of_mem _ h))).trans
        (fr k h1 h2 (fun h => h3 (h ▸ List.mem_cons_self ..)))⟩
    rcases List.mem_cons.mp hj' with rfl | h
    · exact ⟨f1, (fr2 j'.key (fun h => nd.1.2.1 h.symm) (fun h => nd.2.1.1 h.symm) nd.2.2.1).trans hf1, rf1⟩
    · exact hf2 j' h
/-- Composed zero-OI wind-down exit for any prefix of distinct claimants (`Σ claim < totalPosPnl`):
    permissionless `ClearDeadLeg` drain (`js` settled zero-OI legs exhausting raw basis and active legs),
    then `ResolveMarket`, then arbitrary-order `ClaimResolved` paying each claimant `⌊claim * num / den⌋`
    with total payouts bounded by the pot. Nonzero-OI clearing, final-claimant sweep, and multi-bankrupt
    `probeBankrupt` steps are Part 2 extensions. -/
theorem winddown_zero_oi_exit_claim_prefix (E : Pr) {dexKey mktKey : Pubkey} {M0 : Market} {c : Chain}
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
    (hsum : (cs.map (·.leg.posPnl.toNat)).sum < M0.totalPosPnl.toNat) :
    let R := resolvedM (drain (Market.readBytes m.data) js)
    ∃ c₁ c₂ c₃ d₃ m₃, StepsNOp E IxOp.clearDeadLeg js.length c c₁ ∧ StpOp E IxOp.resolveMarket c₁ c₂ ∧
      StepsNOp E IxOp.claimResolved cs.length c₂ c₃ ∧
      (∃ m₁, c₁.accts mktKey = some m₁ ∧ (Market.readBytes m₁.data).oiLong = 0 ∧
        (Market.readBytes m₁.data).oiShort = 0 ∧ (Market.readBytes m₁.data).activeLegs = 0) ∧
      (∃ m₂, c₂.accts mktKey = some m₂ ∧ Market.readBytes m₂.data = R ∧ R.status = STATUS_RESOLVED ∧
        R.resolvedNum = min R.realizedPool R.totalPosPnl ∧ R.resolvedDen = M0.totalPosPnl) ∧
      (∀ j ∈ cs, ∃ f', c₃.accts j.key = some f' ∧
        (PortfolioHeader.readBytes f'.data).capital = j.hdr.capital + UInt64.ofNat (j.pay R)) ∧
      (cs.map (Jb.pay R)).sum ≤ R.resolvedNum.toNat ∧ R.resolvedNum.toNat ≤ R.realizedPool.toNat ∧
      c₃.accts mktKey = some m₃ ∧ (Market.readBytes m₃.data).realizedPool.toNat + (cs.map (Jb.pay R)).sum =
        R.realizedPool.toNat ∧ Env E.pid dexKey mktKey (Market.readBytes m₃.data) c₃ d₃ m₃ := by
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
    exact Nat.le_trans h1 (Nat.div_le_of_le_mul (Nat.mul_le_mul_right _ (Nat.le_of_lt (hT ▸ hsum))))
  obtain ⟨c₃, d₃, m₃, st3, en3, cu3, hpay, fr3⟩ := claims_run E (M1 := resolvedM (Market.readBytes m₁.data))
    (D1 := Dex.readBytes d₂.data) rfl (a3.trans mkt) (fun h => pnl (p2.symm.trans h)) rfl hN
    (by show (Market.readBytes m₁.data).realizedPool.toNat ≤ _
        rw [p1, rd2, rd1]
        exact hres)
    (by show _ + (Market.readBytes m₁.data).realizedPool.toNat < _
        rw [p1, rd2, rd1]
        exact hcap) cs (env_self en2) nd2
    (fun j hj => ⟨(fr2 _ (hk j hj).1 (hk j hj).2.1).trans ((fr1 _ (hk j hj).1 (hk j hj).2.1 (hk j hj).2.2).trans
      (hcs j hj).1), (rm1 ▸ (hcs j hj).2)⟩) (cur_init rm2 rfl) (by omega) (by omega)
  intro R
  have hR : R = resolvedM (Market.readBytes m₁.data) := by simp only [R, rm1]
  rw [hR]
  refine ⟨c₁, c₂, c₃, d₃, m₃, st1, st2, st3, ⟨m₁, en1.hm, o1.trans ol, o2.trans os,
    (congrArg Market.activeLegs rm1).trans hdr.2.2⟩, ⟨m₂, en2.hm, rm2, rfl, rfl, p2⟩, ?_, hsN, hN,
    en3.hm, ?_, en3⟩
  · intro j hj
    obtain ⟨f', hf', rf'⟩ := hpay j hj
    exact ⟨f', hf', congrArg PortfolioHeader.capital rf'⟩
  · obtain ⟨⟨rp, tp, hX, e1, -⟩, -⟩ := cu3
    rw [hX]
    show rp.toNat + _ = _
    omega
end Percolator.Verify.TypedWindDownComplete
open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedWindDownComplete."
