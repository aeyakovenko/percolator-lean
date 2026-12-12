import Percolator.Verify.TypedLiqMode1StackFrame
namespace Percolator.Verify.TypedLiqMode1Exists
open LeanSVM LeanSVM.Verify LeanSVM.Math LeanSVM.Verify.MathSpecs LeanSVM.Verify.TxForward
open Percolator.Core.Kernels Percolator.Core.Kernels.Specs
open Percolator.Verify.TypedWindDownAndLiveness Percolator.Verify.TypedWindDownTrace
open Percolator.Verify.TypedGeneralLiveness Percolator.Verify.TypedLiqForwardHelpers
open Percolator.Verify.TypedLiqMode1Helpers Percolator.Verify.TypedLiqMode1StackFrame
open LeanSVM.Verify.DoStep LeanSVM.Verify.ChainLiveness LeanSVM.Input
open LeanSVM.Verify.WireAuto LeanSVM.Verify.HandlerAuto LeanSVM.Verify.WireAuto.CpiBufAuto
theorem mulDiv64Ceil_belowSp {a b d r : UInt64} {s t : SvmState} {W : Ptr → Prop} (room : StackRoom s 8)
    (run : LeanSVM.Math.mulDiv64Ceil a b d s = .ok r t) :
    MemBelowSpOr s t W ∧ t.stackSp.toNat ≤ s.stackSp.toNat := by
  obtain ⟨-, -, stk, mem⟩ := LeanSVM.Math.mulDiv64Ceil_ok_spec a b d r s t room.1 run
  refine ⟨fun x hx => mem x (Or.inr (UInt64.le_iff_toNat_le.mpr (by omega))), ?_⟩
  rcases stk with h | h
  · rw [h]
    exact Nat.le_refl _
  · rw [h, u64_sub_toNat_noWrap (a := s.stackSp) (b := 8) room.1]
    omega
theorem effQtyCeil_belowSp {rawB oi raw q : UInt64} {s t : SvmState} {W : Ptr → Prop}
    (room : StackRoom s 8) (run : effQtyCeil rawB oi raw s = .ok q t) :
    MemBelowSpOr s t W ∧ t.stackSp.toNat ≤ s.stackSp.toNat := by
  unfold effQtyCeil at run
  split at run
  · obtain ⟨-, rfl⟩ := (pure_ok_iff ..).mp run
    exact ⟨MemBelowSpOr.refl _ _, Nat.le_refl _⟩
  split at run
  · obtain ⟨-, rfl⟩ := (pure_ok_iff ..).mp run
    exact ⟨MemBelowSpOr.refl _ _, Nat.le_refl _⟩
  exact mulDiv64Ceil_belowSp room run
theorem sideEffQty_belowSp {m : Ptr} {side : UInt8} {rawB q : UInt64} {s t : SvmState} {W : Ptr → Prop}
    (room : StackRoom s 8) (run : sideEffQty m side rawB s = .ok q t) :
    MemBelowSpOr s t W ∧ t.stackSp.toNat ≤ s.stackSp.toNat := by
  unfold sideEffQty at run
  replace run := bind_loadU64_ok run
  split at run
  all_goals exact effQtyCeil_belowSp room (bind_loadU64_ok run)
theorem hdr_pfl {p x : Ptr} (h : inSpan p PortfolioHeader.size x) : inSpan p PflOff.size x :=
  inSpan_mono (Nat.le_refl _) (Nat.add_le_add_left (by decide) _) h
open TypedTradeWire3 in
theorem foreign_gone {d m pA pB : Ptr} {ia : UInt64} (qf : QuadFrame d m pA pB) (ha : ia.toNat < 8) {x : Ptr}
    (hx : inSpan pB PflOff.size x) (hW : Op17Wall d m pA (legPtrAt pA ia) x) : False :=
  hW.elim (not_inSpan_of_spansDisjoint qf.pfS.dp hx) fun h => h.elim (not_inSpan_of_spansDisjoint qf.pfS.mp hx)
    fun h => h.elim (fun h => not_inSpan_of_spansDisjoint qf.disjLS hx (hdr_pfl h))
      fun h => not_inSpan_of_spansDisjoint qf.disjLS hx (legPtrAt_inSpan_pfl qf.pfL ha h)
open TypedTradeWire3 in
/-- A portfolio disjoint from the writer's `Dex`, `Market`, portfolio and leg keeps its header and legs. -/
theorem Ctx.foreign {d m pA pB : Ptr} {ia ib : UInt64} (qf : QuadFrame d m pA pB) (ha : ia.toNat < 8)
    (hb : ib.toNat < 8) {s0 s : SvmState} {D D0 : Dex} {M M0 : Market} {HA HB : PortfolioHeader} {LA LB : Leg}
    (cA : Ctx s0 s d m pA (legPtrAt pA ia) D M HA LA)
    (cB : Ctx s0 s0 d m pB (legPtrAt pB ib) D0 M0 HB LB) : Ctx s s d m pB (legPtrAt pB ib) D M HB LB := by
  have wall := op17_wall_of_ctx (qf.pfL.leg ha) cA
  refine ⟨cA.rd, cA.rm, ?_, ?_, MemStackOr.refl _ _⟩
  · exact (PortfolioHeader.read_eq_of_memStackOr (qf.pfS.leg hb).vp wall fun _ hx hW =>
      foreign_gone qf ha (hdr_pfl hx) hW).trans cB.rh
  · exact (Leg.read_eq_of_memStackOr (qf.pfS.leg hb).vl wall fun _ hx hW =>
      foreign_gone qf ha (legPtrAt_inSpan_pfl qf.pfS hb hx) hW).trans cB.rl
open TypedTradeWire3 in
theorem foreign_leg {d m pA pB : Ptr} {ia j : UInt64} (qf : QuadFrame d m pA pB) (ha : ia.toNat < 8)
    (hj : j.toNat < 8) {s0 s : SvmState} (w : MemStackOr s0 s (Op17Wall d m pA (legPtrAt pA ia))) :
    Leg.read s (legPtrAt pB j) = Leg.read s0 (legPtrAt pB j) :=
  Leg.read_eq_of_memStackOr (qf.pfS.leg hj).vl w fun _ hx hW =>
    foreign_gone qf ha (legPtrAt_inSpan_pfl qf.pfS hj hx) hW
/-- Margin lock rebalancing from an empty lock with enough free capital. -/
theorem lockRebal_zero (n cap tl : UInt64) (le : n.toNat ≤ cap.toNat) (fit : cap.toNat + tl.toNat < 2 ^ 64) :
    (lockRebal 0 n cap tl).1 = n ∧ (lockRebal 0 n cap tl).2.1.toNat + n.toNat = cap.toNat ∧
      (lockRebal 0 n cap tl).2.2.toNat = tl.toNat + n.toNat := by
  have m : (minU n cap).toNat = n.toNat := by
      rw [minU_toNat]
      omega
  have m' : minU n cap = n := UInt64.toNat_inj.mp m
  by_cases hz : n = 0
  · subst hz
    simp [lockRebal]
  · have pos : (0 : UInt64) < n := UInt64.pos_iff_ne_zero.mpr hz
    have ne' : ¬ n < 0 := fun h => UInt64.lt_asymm pos h
    simp only [lockRebal, UInt64.sub_zero, gt_iff_lt, ne', pos, ↓reduceIte, m', UInt64.zero_add]
    refine ⟨trivial, ?_, by rw [UInt64.toNat_add, Nat.mod_eq_of_lt (by omega)]⟩
    rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr le)]
    omega
/-- The market after one more active leg. -/
def bumped (M : Market) : Market := { M with activeLegs := M.activeLegs + 1 }
/-- The keeper's freshly allocated and settled flat leg. -/
def keeperSettled (LK : Leg) (M : Market) (key : Pubkey) (slot : UInt64) : Leg :=
  { allocLeg LK M.marketId key with lastRefreshSlot := slot, bankruptMark := 0,
                                     postOracle := if M.lastOracleSlot == slot then 1 else 0 }
structure Mode1Conditions (input : Ptr) (s : SvmState) where
  dex : AccountView
  mkt : AccountView
  victim : AccountView
  liqTok : AccountView
  mint : AccountView
  vault : AccountView
  tokProg : AccountView
  kp : AccountView
  ko : AccountView
  ix : LeanSVM.ByteSlice
  pid : Ptr
  sIn : SvmState
  D : Dex
  M : Market
  H : PortfolioHeader
  L : Leg
  HK : PortfolioHeader
  LK : Leg
  i : UInt64
  k : UInt64
  slot : UInt64
  unpack : Core.TradeAndLiqOps.LiquidateBaseAccs.unpack input s =
    .ok (dex, mkt, victim, liqTok, mint, vault, tokProg, ix, pid) s
  num : Input.numAccounts input s = .ok 9 s
  mode : loadOptU8 ix.ptr ix.len 1 s = .ok 1 s
  qty : loadOptU64 ix.ptr ix.len 2 s = .ok 0 s
  checks : TypedLiqMode1.checkDMP dex mkt victim pid s = .ok () s
  marketDex : Market.require_dex (AccountView.dataPtr mkt) (AccountView.keyPtr dex) PErr.dexMismatch s = .ok () s
  victimDex : PortfolioHeader.require_dex (AccountView.dataPtr victim) (AccountView.keyPtr dex)
    PErr.dexMismatch s = .ok () s
  vaultMint : checkDexVaultAndMint (AccountView.dataPtr dex) mint vault tokProg s = .ok () s
  distinct : requireKeyNe (AccountView.keyPtr liqTok) (AccountView.keyPtr vault) PErr.aliasedAccounts s = .ok () s
  statusRead : Market.get_status (AccountView.dataPtr mkt) s = .ok STATUS_ACTIVE s
  clock : Core.Kernels.getClockSlot s = .ok slot sIn
  oracle : checkOracleFresh (AccountView.dataPtr mkt) slot sIn = .ok () sIn
  scan : findLegLoop (AccountView.dataPtr victim) M.marketId 0 sIn = .ok i sIn
  marketKey : Leg.require_market (legPtrAt (AccountView.dataPtr victim) i) (AccountView.keyPtr mkt)
    PErr.marketMismatch sIn = .ok () sIn
  frame : TypedTradeWire3.QuadFrame (AccountView.dataPtr dex) (AccountView.dataPtr mkt)
    (AccountView.dataPtr victim) (AccountView.dataPtr kp)
  idx : i.toNat < 8
  kidx : k.toNat < 8
  reads : Ctx sIn sIn (AccountView.dataPtr dex) (AccountView.dataPtr mkt) (AccountView.dataPtr victim)
    (legPtrAt (AccountView.dataPtr victim) i) D M H L
  kreads : Ctx sIn sIn (AccountView.dataPtr dex) (AccountView.dataPtr mkt) (AccountView.dataPtr kp)
    (legPtrAt (AccountView.dataPtr kp) k) D M HK LK
  room : StackRoom sIn 2048
  guards : ∀ t, MemStackOr sIn t (Op17Wall (AccountView.dataPtr dex) (AccountView.dataPtr mkt)
      (AccountView.dataPtr victim) (legPtrAt (AccountView.dataPtr victim) i)) →
    AccountView.nextCursor tokProg t = .ok kp t ∧ AccountView.nextCursor kp t = .ok ko t ∧
    TypedLiqMode1.TakerGuards dex victim kp ko pid t
  pubkeys : ∀ t, MemStackOr sIn t (TypedTradeWire3.QuadWall (AccountView.dataPtr dex) (AccountView.dataPtr mkt)
      (AccountView.dataPtr victim) (AccountView.dataPtr kp)) →
    readPubkey t (AccountView.ownerPtr mkt) = readPubkey t pid ∧
    t.readU64 (mkt + ABI.accDataLenOffset) = Market.size ∧ readPubkey t (AccountView.keyPtr mkt) = L.market
  nonzero : mkt ≠ 0
  keyValid : SpanValid (AccountView.keyPtr mkt) 32
  keyDisj : spansDisjoint (AccountView.keyPtr mkt) 32 (AccountView.dataPtr kp) PflOff.size
  activeMarket : M.status = STATUS_ACTIVE
  magic : M.magic = MAGIC_MARKET
  fresh : (if slot ≥ M.lastOracleSlot then slot - M.lastOracleSlot else 0) ≤ M.maxStaleness
  activeLeg : L.active ≠ 0
  openLeg : L.side = SIDE_LONG ∨ L.side = SIDE_SHORT
  risk : 0 < L.rawBasis.toNat
  liveOi : 0 < (if L.side = SIDE_LONG then M.oiLong else M.oiShort).toNat
  entry : L.entryK = kSideOf L M
  noPnl : L.posPnl = 0
  noCapital : H.capital = 0
  noLock : L.lockedMm = 0
  noFee : M.liqFeeBps = 0
  fits : SyncFits L M H
  unhealthy : 0 < newMarginNat L M M.mmBps
  count : 1 ≤ M.activeLegs.toNat
  mm : (if H.totalMm ≥ L.cachedMm then H.totalMm - L.cachedMm else 0).toNat + M.minMm.toNat < 2 ^ 64
  im : (if H.totalIm ≥ L.cachedIm then H.totalIm - L.cachedIm else 0).toNat + M.minMm.toNat < 2 ^ 64
  dropMm : 0 < L.cachedMm.toNat ∧ L.cachedMm.toNat ≤ H.totalMm.toNat
  dropIm : 0 < L.cachedIm.toNat ∧ L.cachedIm.toNat ≤ H.totalIm.toNat
  other : ∀ j : UInt64, j.toNat < 8 → j ≠ i →
    (Leg.read sIn (legPtrAt (AccountView.dataPtr victim) j)).active = 0 ∨
    (Leg.read sIn (legPtrAt (AccountView.dataPtr victim) j)).side = SIDE_FLAT
  kfree : LK.active = 0
  kocc : ∀ j : UInt64, j.toNat < k.toNat → (Leg.read sIn (legPtrAt (AccountView.dataPtr kp) j)).active ≠ 0
  kmiss : ∀ j : UInt64, j.toNat < 8 →
    (Leg.read sIn (legPtrAt (AccountView.dataPtr kp) j)).active = 0 ∨
    (Leg.read sIn (legPtrAt (AccountView.dataPtr kp) j)).marketId ≠ M.marketId
  kother : ∀ j : UInt64, j.toNat < 8 → j ≠ k →
    (Leg.read sIn (legPtrAt (AccountView.dataPtr kp) j)).active = 0 ∨
    (Leg.read sIn (legPtrAt (AccountView.dataPtr kp) j)).side = SIDE_FLAT
  kmm : HK.totalMm.toNat + M.minMm.toNat < 2 ^ 64
  kim : HK.totalIm.toNat + M.minMm.toNat < 2 ^ 64
  kcap : HK.capital.toNat + HK.totalLockedMm.toNat < 2 ^ 64
  kcnt : M.activeLegs.toNat + 1 < 2 ^ 64
  kfits : SyncFits (creditedLeg (keeperSettled LK M L.market slot) M L.side L.rawBasis)
    (bumped M) HK
  kback : newMarginNat (creditedLeg (keeperSettled LK M L.market slot) M L.side L.rawBasis)
    (bumped M) M.mmBps ≤ HK.capital.toNat
  kcover : HK.totalIm.toNat + newMarginNat (creditedLeg (keeperSettled LK M L.market slot) M L.side L.rawBasis)
    (bumped M) M.imBps ≤ HK.capital.toNat + HK.totalLockedMm.toNat
/-- The Mode 1 remainder after the target settle: freshness context (with the two cursor advances),
target freshness scan, fee stage, taker guards and keeper steps. -/
def mode1Setup (mkt : AccountView) (pid : Ptr) (tokProg : AccountView) : SolanaM Ptr := do
  let arr ← stackAlloc 8
  storeU64 arr 0 mkt
  SolanaM.require true Err.notEnoughAccountKeys
  let lpTmp ← AccountView.nextCursor tokProg
  let _ ← AccountView.nextCursor lpTmp
  let ctx ← stackAlloc 40
  storeU64 ctx 0 pid
  storeU64 ctx 8 arr
  storeU64 ctx 16 1
  storeU64 ctx 24 0
  storeU64 ctx 32 0
  pure ctx
def mode1Next (dex mkt victim liqTok mint vault tokProg : AccountView) (pid : Ptr)
    (rawB nM : UInt64) (side : UInt8) (slot mid i : UInt64) : SolanaM Unit := do
  let ctx ← mode1Setup mkt pid tokProg
  checkAllLegsFreshLoop (AccountView.dataPtr victim) ctx slot 0 false
  TypedLiqPhases.liqPostFresh dex mkt victim liqTok mint vault tokProg
    (legPtrAt (AccountView.dataPtr victim) i) 0 rawB 0 0 0 nM 0 1 side
    (TypedLiqPhases.liqTail dex mkt victim tokProg pid 9 0 1 side rawB slot mid ctx i)
private theorem run_congr {α : Type} {f g : SolanaM α} {s t : SvmState} {a : α}
    (eq : f = g) (run : g s = .ok a t) : f s = .ok a t := eq ▸ run
theorem alloc_ok (t : SvmState) (size n : UInt64) (h : (size + 7) &&& 0xFFFFFFFFFFFFFFF8 = n) :
    stackAlloc size t = .ok (t.stackSp - n) { t with stackSp := t.stackSp - n } :=
  (stackAlloc_ok_iff ..).mpr ⟨by rw [h], rfl⟩
/-- The freshness-context setup, with the two (pure) cursor advances between its allocations. -/
theorem mode1_setup {mkt : AccountView} {pid : Ptr} {tp kp ko : AccountView} {t : SvmState} (room : StackRoom t 49)
    (cur : ∀ X, MemStackOr t X (fun _ => False) → AccountView.nextCursor tp X = .ok kp X ∧
      AccountView.nextCursor kp X = .ok ko X) :
    mode1Setup mkt pid tp t = .ok (freshSetupState mkt pid 0 0 t).stackSp (freshSetupState mkt pid 0 0 t) := by
  have lo := room.1
  have hi := room.2
  change t.stackSp.toNat ≤ 12884901888 at hi
  have an : (t.stackSp - 8).toNat = t.stackSp.toNat - 8 := u64_sub_toNat_noWrap (by
    change 8 ≤ _
    omega)
  have mem : MemStackOr t (({ t with stackSp := t.stackSp - 8 }).writeU64 (t.stackSp - 8) mkt) (fun _ => False) :=
    stackOnly_writeU64 (s := t) (a := t.stackSp - 8) mkt (by
      change (t.stackSp - 8).toNat + 8 ≤ 12884901888
      omega)
  obtain ⟨c1, c2⟩ := cur _ mem
  unfold mode1Setup
  have a8 := alloc_ok t 8 8 (by decide)
  have st (s : SvmState) (p o v : UInt64) : storeU64 p o v s = .ok () (s.writeU64 (p + o) v) :=
    (storeU64_ok_iff ..).mpr rfl
  refine bind_step a8 (bind_step (st _ _ 0 _) (bind_step (guard rfl) (bind_step (by simpa only [u64_add_0] using c1)
    (bind_step (by simpa only [u64_add_0] using c2) (bind_step (alloc_ok _ 40 40 (by decide)) ?_)))))
  simp only [st, Bind.bind, SolanaM.bind, pure, SolanaM.pure, freshSetupState, u64_add_0, writeU64_stackSp]
theorem mode1_wire_prefix {input : Ptr} {s : SvmState} (h : Mode1Conditions input s)
    {t post : SvmState} {nM : UInt64} {H' : PortfolioHeader} {L' : Leg}
    (settle : settleAndRefreshLeg (AccountView.dataPtr h.dex) (AccountView.dataPtr h.mkt)
      (AccountView.dataPtr h.victim) h.i h.slot false h.sIn = .ok 0 t)
    (ct : Ctx h.sIn t (AccountView.dataPtr h.dex) (AccountView.dataPtr h.mkt)
      (AccountView.dataPtr h.victim) (legPtrAt (AccountView.dataPtr h.victim) h.i) h.D h.M H' L')
    (hc : H'.capital = 0) (hl : L'.lockedMm = 0) (hm : L'.cachedMm = nM) (hp : L'.posPnl = 0)
    (next : mode1Next h.dex h.mkt h.victim h.liqTok h.mint h.vault h.tokProg h.pid h.L.rawBasis nM h.L.side
      h.slot h.M.marketId h.i t = .ok () post) :
    Core.TradeAndLiqOps.handleLiquidate input s = .ok () post := by
  have sideBool : (h.L.side != SIDE_FLAT) = true := by
    rcases h.openLeg with e | e
    all_goals simp [e, SIDE_LONG, SIDE_SHORT, SIDE_FLAT]
  have rawBool : decide (h.L.rawBasis > 0) = true := decide_eq_true (UInt64.lt_iff_toNat_lt.mpr h.risk)
  have idxBool : decide (h.i < MAX_LEGS) = true := decide_eq_true (UInt64.lt_iff_toNat_lt.mpr h.idx)
  have oiRun := TypedMultiMarketOutageExit.load_sideSel h.sIn (AccountView.dataPtr h.mkt) h.L.side
    Market.oiLongOff Market.oiShortOff h.M.oiLong h.M.oiShort
    (congrArg Market.oiLong h.reads.rm) (congrArg Market.oiShort h.reads.rm)
  have oiBool : decide ((if h.L.side = SIDE_LONG then h.M.oiLong else h.M.oiShort) > 0) = true :=
    decide_eq_true (UInt64.lt_iff_toNat_lt.mpr h.liveOi)
  unfold Core.TradeAndLiqOps.handleLiquidate
  refine bind_step h.unpack (bind_step h.num (bind_step h.mode ?_))
  refine bind_step (guard (by decide)) (bind_step h.qty (bind_step h.checks ?_))
  refine bind_step h.marketDex (bind_step h.victimDex (bind_step h.vaultMint (bind_step h.distinct ?_)))
  refine bind_step h.statusRead (bind_step (guard (by decide)) (bind_step h.clock (bind_step h.oracle ?_)))
  refine bind_step (fieldRun Market.marketId h.reads.rm) (bind_step h.scan (bind_step (guard idxBool) ?_))
  refine bind_step h.marketKey (bind_step (fieldRun Leg.side h.reads.rl)
    (bind_step (fieldRun Leg.rawBasis h.reads.rl) (bind_step (guard (by simp [sideBool, rawBool])) ?_)))
  refine bind_step oiRun (bind_step (guard oiBool) (bind_step settle ?_))
  refine bind_step (fieldRun PortfolioHeader.capital ct.rh) (bind_step (fieldRun Leg.lockedMm ct.rl)
    (bind_step (fieldRun Leg.cachedMm ct.rl) (bind_step (fieldRun Leg.posPnl ct.rl) ?_)))
  rw [hc, hl, hm, hp]
  refine run_congr ?_ next
  simp (config := {decide := true}) only [mode1Next, mode1Setup, TypedLiqPhases.liqPostFresh,
    TypedLiqPhases.liqFeeThen, TypedLiqPhases.liqTail, bind_assoc, pure_bind, beq_self_eq_true, ↓reduceIte,
    Bool.true_or, Bool.or_true, Bool.false_or, decide_true, decide_false, UInt64.sub_self, Bool.or_self,
    Bool.and_self, ge_iff_le, gt_iff_lt]
  all_goals rfl
/-- Assemble a supplied market from a one-element array, a live leg and the stack-cell readbacks. -/
def suppliedOf {p lp ctx slot arr : Ptr} {u : SvmState} (mkt : AccountView) (nz : mkt ≠ 0)
    (facts : LiveMarketFacts p lp mkt (u.readU64 ctx) slot u) (count : u.readU64 (ctx + 16) = 1)
    (array : u.readU64 (ctx + 8) = arr) (head : u.readU64 arr = mkt)
    (key : readPubkey u (AccountView.keyPtr mkt) = readPubkey u (lp + Leg.marketOff)) :
    SuppliedLiveLeg p lp ctx slot u :=
  ⟨mkt, mkt, by
    rw [count, array, ite_eq_left (by decide), findMktInArrLoop]
    simp only [show (0 : UInt64) < 1 from by decide, ↓reduceDIte]
    refine bind_step (a := mkt) (t := u) ?_ ?_
    · simpa only [loadU64, rawLoadU64, UInt64.zero_mul, u64_add_0] using congrArg (fun x => SvmStep.ok x u) head
    · exact bind_step (fwd_pubkeyEq_true _ _ u key).run rfl, Or.inl ⟨nz, rfl⟩, nz, facts⟩
/-- Live-market facts for a leg whose record is known through a `Ctx`. -/
theorem liveFacts {s0 u : SvmState} {d p lp pid slot : Ptr} {mkt : AccountView} {D : Dex} {M : Market}
    {H : PortfolioHeader} {L : Leg} (c : Ctx s0 u d (AccountView.dataPtr mkt) p lp D M H L)
    (vl : SpanValid lp Leg.size) (owner : readPubkey u (AccountView.ownerPtr mkt) = readPubkey u pid)
    (size : u.readU64 (mkt + ABI.accDataLenOffset) = Market.size) (magic : M.magic = MAGIC_MARKET)
    (side : L.side ≠ SIDE_FLAT) (raw : 0 < L.rawBasis.toNat) (bk : L.bankruptMark = 0)
    (entry : L.entryK = kSideOf L M) (post : L.postOracle = if M.lastOracleSlot == slot then 1 else 0)
    (fresh : (if slot ≥ M.lastOracleSlot then slot - M.lastOracleSlot else 0) ≤ M.maxStaleness)
    (mm : L.cachedMm.toNat = newMarginNat L M M.mmBps) (fits : SyncFits L M H) :
    LiveMarketFacts p lp mkt pid slot u := by
  refine ⟨vl, owner, size, c.rm ▸ magic, c.rl ▸ side, c.rl ▸ raw, c.rl ▸ bk, ?_, ?_, ?_, ?_, ?_⟩
  all_goals simp only [c.rl, c.rm, c.rh]
  · exact entry
  · exact fresh
  · rw [post]
    by_cases e : M.lastOracleSlot = slot
    all_goals simp [e]
  · exact mm
  · exact fits
theorem lockRebal_noCap (nM tlm : UInt64) : lockRebal 0 nM 0 tlm = (0, 0, tlm) := by
  unfold lockRebal minU
  by_cases h : nM > 0
  all_goals simp [h]
/-- The margin-fit bounds survive a margin refresh that rewrites cached margins and the header totals. -/
theorem syncFits_after {L L' : Leg} {M : Market} {H H' : PortfolioHeader} {nM nI : UInt64}
    (fit : SyncFits L M H) (hs : L'.side = L.side) (hr : L'.rawBasis = L.rawBasis)
    (hM : nM.toNat = newMarginNat L M M.mmBps) (hI : nI.toNat = newMarginNat L M M.imBps)
    (cm : L'.cachedMm = nM) (ci : L'.cachedIm = nI)
    (tm : H'.totalMm = (if H.totalMm ≥ L.cachedMm then H.totalMm - L.cachedMm else 0) + nM)
    (ti : H'.totalIm = (if H.totalIm ≥ L.cachedIm then H.totalIm - L.cachedIm else 0) + nI)
    (lk : L'.lockedMm.toNat ≤ H'.totalLockedMm.toNat) (cp : H'.capital.toNat + H'.totalLockedMm.toNat < 2 ^ 64) :
    SyncFits L' M H' := by
  obtain ⟨f1, f2, f3, f4, f5, f6, f7, -, -⟩ := fit
  have eN (b : UInt64) : newMarginNat L' M b = newMarginNat L M b := by simp [newMarginNat, effNat, hs, hr]
  have eE : effNat L' M = effNat L M := by simp [effNat, hs, hr]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, lk, cp⟩
  · simpa only [eE] using f1
  · simpa only [eE, hs] using f2
  · simpa only [eE, hs] using f3
  · simpa only [eE, hs] using f4
  · simpa only [eE, hs] using f5
  · rw [tm, cm, tot_back _ nM (by
      rw [hM]
      exact f6), eN]
    exact f6
  · rw [ti, ci, tot_back _ nI (by
      rw [hI]
      exact f7), eN]
    exact f7
abbrev Mode1Conditions.d {input : Ptr} {s : SvmState} (h : Mode1Conditions input s) : Ptr := AccountView.dataPtr h.dex
abbrev Mode1Conditions.m {input : Ptr} {s : SvmState} (h : Mode1Conditions input s) : Ptr := AccountView.dataPtr h.mkt
abbrev Mode1Conditions.pK {input : Ptr} {s : SvmState} (h : Mode1Conditions input s) : Ptr := AccountView.dataPtr h.kp
abbrev Mode1Conditions.pT {input : Ptr} {s : SvmState} (h : Mode1Conditions input s) : Ptr :=
  AccountView.dataPtr h.victim
abbrev Mode1Conditions.Q {input : Ptr} {s : SvmState} (h : Mode1Conditions input s) : Ptr → Prop :=
  TypedTradeWire3.QuadWall (AccountView.dataPtr h.dex) (AccountView.dataPtr h.mkt) h.pT h.pK
/-- A stack-pointer-anchored step: framed memory above the old pointer, and the pointer never rises. -/
def Below (a x : SvmState) (W : Ptr → Prop) : Prop :=
  MemBelowSpOr a x W ∧ x.stackSp.toNat ≤ a.stackSp.toNat
theorem Below.trans {a b c : SvmState} {W : Ptr → Prop} (h1 : Below a b W) (h2 : Below b c W) : Below a c W :=
  ⟨MemBelowSpOr.trans_same h1.1 h2.1 h1.2, Nat.le_trans h2.2 h1.2⟩
theorem Below.weaken {a b : SvmState} {W V : Ptr → Prop} (sub : ∀ x, W x → V x) (h : Below a b W) :
    Below a b V := ⟨h.1.weaken sub, h.2⟩
open TypedTradeWire3 in
theorem stack_not_wall {d m pA pB : Ptr} (qf : QuadFrame d m pA pB) {x : Ptr} (hx : x.toNat < STACK_MEM_HI.toNat) :
    ¬ QuadWall d m pA pB x := by
  rintro (h | h | h | h)
  · exact Nat.not_le.mpr hx (Nat.le_trans qf.pfL.vd.1 h.1)
  · exact Nat.not_le.mpr hx (Nat.le_trans qf.pfL.vm.1 h.1)
  · exact Nat.not_le.mpr hx (Nat.le_trans qf.pfL.vp.1 h.1)
  · exact Nat.not_le.mpr hx (Nat.le_trans qf.pfS.vp.1 h.1)
/-- A stack cell survives every step anchored at or below it. -/
theorem cell_eq {a u : SvmState} {Q : Ptr → Prop} (hb : Below a u Q) {c : Ptr}
    (lo : a.stackSp.toNat ≤ c.toNat) (hi : c.toNat + 8 ≤ STACK_MEM_HI.toNat)
    (nq : ∀ x : Ptr, x.toNat < STACK_MEM_HI.toNat → ¬ Q x) : u.readU64 c = a.readU64 c :=
  hb.1.readU64_eq_of_disj lo (Nat.le_trans hi (by decide)) fun x hx => nq x (by
    unfold inSpan at hx
    have : (8 : UInt64).toNat = 8 := rfl
    omega)
open TypedTradeWire3 in
theorem quadL {d m pA pB : Ptr} (qf : QuadFrame d m pA pB) {i : UInt64} (hi : i.toNat < 8) {s t : SvmState}
    (w : MemStackOr s t (Op17Wall d m pA (legPtrAt pA i))) : MemStackOr s t (QuadWall d m pA pB) :=
  w.weaken fun _ hx => hx.elim Or.inl fun h => h.elim (Or.inr ∘ Or.inl) fun h => h.elim
    (fun h => Or.inr (Or.inr (Or.inl (hdr_pfl h)))) fun h => Or.inr (Or.inr (Or.inl (legPtrAt_inSpan_pfl qf.pfL hi h)))
open TypedTradeWire3 in
theorem quadR {d m pA pB : Ptr} (qf : QuadFrame d m pA pB) {i : UInt64} (hi : i.toNat < 8) {s t : SvmState}
    (w : MemStackOr s t (Op17Wall d m pB (legPtrAt pB i))) : MemStackOr s t (QuadWall d m pA pB) :=
  w.weaken fun _ hx => hx.elim Or.inl fun h => h.elim (Or.inr ∘ Or.inl) fun h => h.elim
    (fun h => Or.inr (Or.inr (Or.inr (hdr_pfl h)))) fun h => Or.inr (Or.inr (Or.inr (legPtrAt_inSpan_pfl qf.pfS hi h)))
/-- Exact Mode 1 outcome. -/
def Mode1Post {input : Ptr} {s : SvmState} (h : Mode1Conditions input s) (post : SvmState) : Prop :=
  let pT := AccountView.dataPtr h.victim
  let pK := AccountView.dataPtr h.kp
  let kl := creditedLeg (keeperSettled h.LK h.M h.L.market h.slot) h.M h.L.side h.L.rawBasis
  let M' := (bumped h.M)
  Dex.read post (AccountView.dataPtr h.dex) = h.D ∧ Market.read post (AccountView.dataPtr h.mkt) = h.M ∧
  PortfolioHeader.read post pT =
    { h.H with totalMm := if h.H.totalMm ≥ h.L.cachedMm then h.H.totalMm - h.L.cachedMm else 0,
               totalIm := if h.H.totalIm ≥ h.L.cachedIm then h.H.totalIm - h.L.cachedIm else 0 } ∧
  (PortfolioHeader.read post pT).totalMm.toNat < h.H.totalMm.toNat ∧
  (PortfolioHeader.read post pT).totalIm.toNat < h.H.totalIm.toNat ∧
  Leg.read post (legPtrAt pT h.i) = zeroLeg ∧
  (∀ j : UInt64, j.toNat < 8 → j ≠ h.i → Leg.read post (legPtrAt pT j) = Leg.read h.sIn (legPtrAt pT j)) ∧
  (∃ nM nI : UInt64, nM.toNat = newMarginNat kl M' M'.mmBps ∧ nI.toNat = newMarginNat kl M' M'.imBps ∧
    Leg.read post (legPtrAt pK h.k) =
      { kl with cachedMm := nM, cachedIm := nI, lastRefreshSlot := h.slot, bankruptMark := 0,
                postOracle := if h.M.lastOracleSlot == h.slot then 1 else 0, lockedMm := nM }) ∧
  (∀ j : UInt64, j.toNat < 8 → j ≠ h.k → Leg.read post (legPtrAt pK j) = Leg.read h.sIn (legPtrAt pK j)) ∧
  MemStackOr h.sIn post (TypedTradeWire3.QuadWall (AccountView.dataPtr h.dex) (AccountView.dataPtr h.mkt) pT pK)
theorem handleLiquidate_mode1_exists {input : Ptr} {s : SvmState} (h : Mode1Conditions input s) :
    ∃ sPost, Core.TradeAndLiqOps.handleLiquidate input s = .ok () sPost ∧ Mode1Post h sPost := by
  have qf := h.frame
  have pfT := qf.pfL
  have pfK := qf.pfS
  have fT := pfT.leg h.idx
  have fK := pfK.leg h.kidx
  have kidx := h.kidx
  have sideNe : h.L.side ≠ SIDE_FLAT := by
    rcases h.openLeg with e | e
    all_goals simp [e, SIDE_LONG, SIDE_SHORT, SIDE_FLAT]
  obtain ⟨t, nM, nI, settle, vM, vI, ct0⟩ := settleAndRefreshLeg_open_settled_exists pfT h.idx h.slot false h.reads
    (h.room.mono (by omega)) h.activeMarket h.openLeg h.risk h.entry h.noPnl h.fits
  simp only [h.noLock, h.noCapital, lockRebal_noCap] at ct0
  have ct : Ctx h.sIn t _ _ _ (legPtrAt (AccountView.dataPtr h.victim) h.i) h.D h.M
      (PortfolioHeader.read t (AccountView.dataPtr h.victim))
      (Leg.read t (legPtrAt (AccountView.dataPtr h.victim) h.i)) :=
    ⟨ct0.rd, ct0.rm, rfl, rfl, ct0.w⟩
  have eL := ct0.rl
  have eH := ct0.rh
  generalize Leg.read t (legPtrAt (AccountView.dataPtr h.victim) h.i) = L1 at ct eL
  generalize PortfolioHeader.read t (AccountView.dataPtr h.victim) = H1 at ct eH
  have st1 : StackStep h.sIn t 56 :=
    ((TypedTradeWire1.settle_idk pfT h.idx h.slot false).run (fun _ => h.room.mono (by omega)) settle).1
  have roomT : StackRoom t 1992 := st1.room_after (h.room.mono (by omega))
  obtain ⟨-, nz, ast, amem⟩ := freshSetup_exists h.mkt h.pid 0 0 t (roomT.mono (by omega))
  have wT := quadL qf h.idx (op17_wall_of_ctx fT ct)
  have setup := mode1_setup (mkt := h.mkt) (pid := h.pid) (tp := h.tokProg) (kp := h.kp) (ko := h.ko)
    (roomT.mono (by omega)) fun X hX => by
      obtain ⟨c1, c2, -⟩ := h.guards X ((op17_wall_of_ctx fT ct).trans_same (hX.weaken fun _ => False.elim))
      exact ⟨c1, c2⟩
  have ca := ct.stackOnly fT amem
  have aroom : StackRoom (freshSetupState h.mkt h.pid 0 0 t) 1944 := (st1.trans ast).room_after (h.room.mono (by omega))
  obtain ⟨r0, r1, r2, r3⟩ := freshSetup_reads h.mkt h.pid t (roomT.mono (by omega))
  have wA := quadL qf h.idx (op17_wall_of_ctx fT ca)
  obtain ⟨owner, size, mkey⟩ := h.pubkeys _ wA
  have hnM : 0 < nM.toNat := by
      rw [vM]
      exact h.unhealthy
  have hfitT : SyncFits L1 h.M H1 := syncFits_after h.fits (by rw [eL]) (by rw [eL]) vM vI (by rw [eL])
    (by rw [eL]) (by rw [eH]) (by rw [eH]) (by
        rw [eL]
        exact Nat.zero_le _)
    (by
        rw [eH]
        simpa only [h.noCapital, UInt64.toNat_zero, Nat.zero_add] using h.fits.2.2.2.2.2.2.2.2)
  have factsT := liveFacts ca fT.vl (pid := (freshSetupState h.mkt h.pid 0 0 t).readU64
      (freshSetupState h.mkt h.pid 0 0 t).stackSp) (slot := h.slot) (by
          rw [r0]
          exact owner) size h.magic
    (by
        rw [eL]
        exact sideNe) (by
        rw [eL]
        exact h.risk) (by rw [eL]) (by
        rw [eL]
        exact h.entry) (by rw [eL])
    h.fresh (by
        rw [eL]
        exact vM) hfitT
  have suppliedT := suppliedOf h.mkt h.nonzero factsT r2 r1 r3 (by
    rw [mkey]
    have := congrArg Leg.market ca.rl
    rw [eL] at this
    exact this.symm)
  obtain ⟨b, fresh, cb, broom⟩ := checkAllLegsFreshLoop_single_live_exists pfT h.idx ca _ h.slot nz
    (aroom.mono (by omega)) (by rw [eL]) h.other suppliedT
  have bstep := TypedTradeWire3.checkAllLegsFreshLoop_stepB pfT _ h.slot 0 false
    (aroom.mono (by decide)) fresh
  obtain ⟨eff, e, effRun, effVal, effStep⟩ := sideEffQty_exists cb.rm h.L sideNe h.risk (broom.mono (by omega))
  have ce := cb.stackOnly fT effStep.2.1
  have eroom : StackRoom e 72 := effStep.1.room_after (broom.mono (by omega))
  have effVal' : eff.toNat = effNat h.L h.M := by simpa only [effNat] using effVal
  obtain ⟨notional, v, notRun, -, -, notStep, notMem, -⟩ :=
    mulDiv64Ceil_succeeds_full eff h.M.markPrice POS_SCALE e (by decide)
      (by
        change (eff.toNat * h.M.markPrice.toNat + 1000000 - 1) / 1000000 < 2 ^ 64
        rw [effVal']
        exact h.fits.1) (eroom.mono (by omega))
  have cv := ce.stackOnly fT (memStackOr_false_of_stack notMem)
  have b192 : StackStep (freshSetupState h.mkt h.pid 0 0 t) b 192 := bstep.1.1
  have vroom : StackRoom v 1000 := (b192.trans (effStep.1.trans notStep)).room_after (aroom.mono (by omega))
  have belowAB : Below (freshSetupState h.mkt h.pid 0 0 t) b
      (TypedTradeWire3.QuadWall (AccountView.dataPtr h.dex) (AccountView.dataPtr h.mkt)
        (AccountView.dataPtr h.victim) (AccountView.dataPtr h.kp)) :=
    ⟨TypedTradeWire3.StepOKB.weaken bstep.1, bstep.1.1.2⟩
  have belowAV := (belowAB.trans (sideEffQty_belowSp (broom.mono (by omega)) effRun)).trans
    (mulDiv64Ceil_belowSp (eroom.mono (by omega)) notRun)
  have kleg (j : UInt64) (hj : j.toNat < 8) : Leg.read v (legPtrAt h.pK j) = Leg.read h.sIn (legPtrAt h.pK j) :=
    foreign_leg qf h.idx hj (op17_wall_of_ctx fT cv)
  have ckv := Ctx.foreign qf h.idx h.kidx cv h.kreads
  have wV := quadL qf h.idx (op17_wall_of_ctx fT cv)
  obtain ⟨-, -, mkeyV⟩ := h.pubkeys v wV
  obtain ⟨u1, alloc, c1, sp1⟩ := findOrAllocLegSlot_alloc_exists pfK h.kidx ckv (AccountView.keyPtr h.mkt)
    h.M.marketId h.keyValid h.keyDisj (fun j hj => by
        rw [kleg j hj]
        exact h.kmiss j hj)
    (fun j hj => by
        rw [kleg j (by omega)]
        exact h.kocc j hj) h.kfree
  rw [mkeyV] at c1
  have room1 : StackRoom u1 1000 := vroom.of_sp_eq sp1
  obtain ⟨u2, settleK, c2, sp2⟩ := settleAndRefreshLeg_flat_exists pfK h.kidx h.slot false c1
    (room1.mono (by omega)) rfl rfl rfl rfl rfl h.kmm h.kim h.kcap
  have room2 : StackRoom u2 1000 := room1.of_sp_eq sp2
  obtain ⟨u3, nK, nIK, credit, hK, hIK, cr3⟩ := creditLegRaw_exists pfK h.kidx h.slot h.L.side h.L.rawBasis c2
    (room2.mono (by omega)) rfl sideNe h.kcnt (by simpa [allocLeg] using h.L.rawBasis.toNat_lt)
    (by simpa [allocLeg] using h.risk)
    h.kfits
  have hIK' : nIK.toNat = newMarginNat (creditedLeg (keeperSettled h.LK h.M h.L.market h.slot) h.M h.L.side
      h.L.rawBasis) (bumped h.M) h.M.imBps := hIK
  have fcr := TypedKernelInvPfl.rawLeg_frame (side := some h.L.side) pfK h.kidx (room2.mono (by omega)) credit
  have room3 : StackRoom u3 960 := fcr.stack.room_after (room2.mono (by omega))
  have belowAU3 : Below (freshSetupState h.mkt h.pid 0 0 t) u3 h.Q :=
    ((belowAV.trans (Below.weaken (fun _ hx => Or.inr (Or.inr (Or.inr hx)))
      (findOrAllocLegSlot_belowSp pfK alloc))).trans
      (Below.weaken (fun _ hx => hx.elim Or.inl fun hy => hy.elim (fun hz => Or.inr (Or.inl hz))
        fun hz => Or.inr (Or.inr (Or.inr hz)))
        (settleAndRefreshLeg_belowSp pfK h.kidx (room1.mono (by omega)) settleK))).trans
      (Below.weaken (fun _ hx => hx.elim (fun hz => Or.inr (Or.inl hz)) fun hz => Or.inr (Or.inr (Or.inr hz)))
        ⟨fcr.mem, fcr.stack.2⟩)
  have wU3 := wV.trans_same (quadR qf h.kidx (op17_wall_of_ctx fK cr3))
  obtain ⟨ownerK, sizeK, mkeyK⟩ := h.pubkeys u3 wU3
  have rl1 : 1992 ≤ t.stackSp.toNat := roomT.1
  have rl2 : t.stackSp.toNat ≤ 12884901888 := roomT.2
  have asp : (freshSetupState h.mkt h.pid 0 0 t).stackSp = t.stackSp - 8 - 40 := by
    simp only [freshSetupState, writeU64_stackSp]
  have tsp : (t.stackSp - 8).toNat = t.stackSp.toNat - 8 := u64_sub_toNat_noWrap (by
    change 8 ≤ _
    omega)
  have asp' : (freshSetupState h.mkt h.pid 0 0 t).stackSp.toNat = t.stackSp.toNat - 48 := by
    have h1 : (t.stackSp - 8 - 40).toNat = (t.stackSp - 8).toNat - 40 := u64_sub_toNat_noWrap (by
      change 40 ≤ (t.stackSp - 8).toNat
      omega)
    rw [asp, h1]
    omega
  have nq (x : Ptr) (hx : x.toNat < STACK_MEM_HI.toNat) := stack_not_wall qf hx
  have cell (o : UInt64) (ho : o.toNat ≤ 40) : u3.readU64 ((freshSetupState h.mkt h.pid 0 0 t).stackSp + o) =
      (freshSetupState h.mkt h.pid 0 0 t).readU64 ((freshSetupState h.mkt h.pid 0 0 t).stackSp + o) := by
    have add : ((freshSetupState h.mkt h.pid 0 0 t).stackSp + o).toNat =
        (freshSetupState h.mkt h.pid 0 0 t).stackSp.toNat + o.toNat := u64_add_toNat_noWrap (by omega)
    exact cell_eq belowAU3 (by omega) (by
      change _ + 8 ≤ 12884901888
      omega) nq
  have cell0 := cell 0 (by decide)
  rw [u64_add_0] at cell0
  have headK : u3.readU64 (t.stackSp - 8) = h.mkt :=
    (cell_eq belowAU3 (c := t.stackSp - 8) (by omega) (by
      change (t.stackSp - 8).toNat + 8 ≤ 12884901888
      omega) nq).trans r3
  have ck : Ctx v u3 h.d h.m h.pK (legPtrAt h.pK h.k) h.D (bumped h.M)
      (PortfolioHeader.read u3 h.pK) (Leg.read u3 (legPtrAt h.pK h.k)) := ⟨cr3.rd, cr3.rm, rfl, rfl, cr3.w⟩
  have eLc := cr3.rl
  have eHc := cr3.rh
  generalize Leg.read u3 (legPtrAt h.pK h.k) = Lc at ck eLc
  generalize PortfolioHeader.read u3 h.pK = Hc at ck eHc
  have LR := lockRebal_zero nK h.HK.capital h.HK.totalLockedMm (by
      rw [hK]
      exact h.kback) h.kcap
  have fLs : Lc.side = h.L.side := by
      rw [eLc]
      rfl
  have fLr : Lc.rawBasis = h.L.rawBasis := by
      rw [eLc]
      exact UInt64.zero_add _
  have fLm : Lc.cachedMm = nK := by rw [eLc]
  have fLl : Lc.lockedMm = nK := by
      rw [eLc]
      exact LR.1
  have lkc : Hc.totalLockedMm.toNat = h.HK.totalLockedMm.toNat + nK.toNat ∧ Hc.capital.toNat + nK.toNat =
      h.HK.capital.toNat := by
          rw [eHc]
          exact ⟨LR.2.2, LR.2.1⟩
  have kcap := h.kcap
  have bI : (if h.HK.totalIm ≥ (creditedLeg (keeperSettled h.LK h.M h.L.market h.slot) h.M h.L.side
      h.L.rawBasis).cachedIm then h.HK.totalIm - (creditedLeg (keeperSettled h.LK h.M h.L.market h.slot) h.M
      h.L.side h.L.rawBasis).cachedIm else 0) = h.HK.totalIm := by
    simp [creditedLeg, keeperSettled, allocLeg]
  have f7 : h.HK.totalIm.toNat + nIK.toNat < 2 ^ 64 := by
    have := h.kfits.2.2.2.2.2.2.1
    rw [bI] at this
    rw [hIK]
    exact this
  have eTI : Hc.totalIm.toNat = h.HK.totalIm.toNat + nIK.toNat := by
    have : Hc.totalIm = h.HK.totalIm + nIK := by
      rw [eHc]
      exact congrArg (· + nIK) bI
    rw [this, UInt64.toNat_add, Nat.mod_eq_of_lt f7]
  have hfitK : SyncFits Lc (bumped h.M) Hc :=
    syncFits_after h.kfits (by
        rw [eLc]
        rfl) (by
        rw [eLc]
        rfl) hK hIK fLm (by rw [eLc])
      (by
          rw [eHc]
          rfl) (by
          rw [eHc]
          rfl) (by
          rw [fLl]
          omega) (by omega)
  have factsK := liveFacts ck fK.vl (pid := u3.readU64 (freshSetupState h.mkt h.pid 0 0 t).stackSp)
    (slot := h.slot) (by
        rw [cell0, r0]
        exact ownerK) sizeK h.magic (by
        rw [fLs]
        exact sideNe)
    (by
        rw [fLr]
        exact h.risk) (by rw [eLc]) (by
        rw [eLc]
        rfl) (by
        rw [eLc]
        rfl) h.fresh (by
        rw [eLc]
        exact hK) hfitK
  let suppliedK := suppliedOf h.mkt h.nonzero factsK ((cell 16 (by decide)).trans r2)
    ((cell 8 (by decide)).trans r1) headK (by
      rw [mkeyK]
      have := congrArg Leg.market ck.rl
      rw [eLc] at this
      exact this.symm)
  have roomK : StackRoom u3 40 := room3.mono (by omega)
  obtain ⟨u4, imRun, c4⟩ := requirePortfolioIm_single_exists pfK h.kidx _ h.slot ck nz roomK
    (fun j hj ne => by
      rw [Ctx.other_leg pfK h.kidx hj (Ne.symm ne) ck, kleg j hj]
      exact h.kother j hj ne)
    (by
        rw [eLc]
        simp [creditedLeg, allocLeg]) (by
        rw [fLs]
        exact sideNe) (by rw [eLc])
    (by rw [eLc]) (by
        rw [fLm, fLl]
        exact Nat.le_refl _) suppliedK
    (by
      have : Market.read u3 (AccountView.dataPtr suppliedK.market) = (bumped h.M) := ck.rm
      rw [this, eLc]
      exact hIK)
    (by omega)
    (by
      rw [eTI]
      have := h.kcover
      have := hIK'
      have := lkc.1
      have := lkc.2
      omega)
  have cT0 : Ctx v v h.d h.m h.pT (legPtrAt h.pT h.i) h.D h.M H1 L1 := ⟨cv.rd, cv.rm, cv.rh, cv.rl, MemStackOr.refl _ _⟩
  have cT := Ctx.foreign qf.swap h.kidx h.idx c4 cT0
  have roomU4 : StackRoom u4 640 :=
    (TypedLiqMode1.requirePortfolioIm_stack _ _ _ (room3.mono (by omega)) imRun).2.room_after (room3.mono (by omega))
  have bm : (if H1.totalMm ≥ L1.cachedMm then H1.totalMm - L1.cachedMm else 0) =
      (if h.H.totalMm ≥ h.L.cachedMm then h.H.totalMm - h.L.cachedMm else 0) := by
    rw [eH, eL]
    exact tot_back _ nM (by
        rw [vM]
        exact h.fits.2.2.2.2.2.1)
  have bmI : (if H1.totalIm ≥ L1.cachedIm then H1.totalIm - L1.cachedIm else 0) =
      (if h.H.totalIm ≥ h.L.cachedIm then h.H.totalIm - h.L.cachedIm else 0) := by
    rw [eH, eL]
    exact tot_back _ nI (by
        rw [vI]
        exact h.fits.2.2.2.2.2.2.1)
  obtain ⟨f, debitRun, dexF, mktF, hdrF, legF, othF, wallF⟩ := debitFreeK_settled_exists pfT h.idx h.slot cT
    (roomU4.mono (by omega)) (by
        rw [eL]
        exact h.activeLeg) (by
        rw [eL]
        exact h.noPnl) (by rw [eL])
    (by
        simp only [bumped, UInt64.toNat_add]
        have := h.kcnt
        simp
        omega)
    (by
        rw [bm]
        exact h.mm) (by
        rw [bmI]
        exact h.im)
    (by
        rw [eH]
        simpa only [h.noCapital, UInt64.toNat_zero, Nat.zero_add] using h.fits.2.2.2.2.2.2.2.2)
  have fLr1 : L1.rawBasis = h.L.rawBasis := by rw [eL]
  have rest (oi : UInt64) (hoi : 0 < oi.toNat) : TypedLiqPhases.mode1Rest h.dex h.mkt h.victim h.kp h.L.side
      h.L.rawBasis h.slot h.M.marketId (freshSetupState h.mkt h.pid 0 0 t).stackSp h.i oi v = .ok () f := by
    unfold TypedLiqPhases.mode1Rest
    refine bind_step (guard (decide_eq_true (UInt64.lt_iff_toNat_lt.mpr hoi))) (bind_step alloc
      (bind_step (fieldRun Leg.side c1.rl) (bind_step (guard (by simp [allocLeg])) (bind_step settleK
      (bind_step credit (bind_step imRun (by
          rw [← fLr1]
          exact debitRun)))))))
  obtain ⟨cu1, cu2, ⟨g1, g2, g3, g4, g5, g6, g7, g8⟩⟩ := h.guards v (op17_wall_of_ctx fT cv)
  have tail : TypedLiqPhases.liqTail h.dex h.mkt h.victim h.tokProg h.pid 9 0 1 h.L.side h.L.rawBasis h.slot
      h.M.marketId (freshSetupState h.mkt h.pid 0 0 t).stackSp h.i v = .ok () f := by
    unfold TypedLiqPhases.liqTail
    simp only [beq_self_eq_true, ↓reduceIte]
    refine bind_step (guard rfl) (bind_step (guard (by decide)) (bind_step cu1 (bind_step cu2 (bind_step g1
      (bind_step g2 (bind_step g3 (bind_step g4 (bind_step g5 (bind_step g6 (bind_step g7 (bind_step g8 ?_)))))))))))
    by_cases hs : h.L.side = SIDE_LONG
    · rw [ite_eq_left (by simp [hs])]
      exact bind_step (fieldRun Market.oiLong cv.rm) (rest _ (by simpa [hs] using h.liveOi))
    · rw [ite_eq_right (by simpa using hs)]
      exact bind_step (fieldRun Market.oiShort cv.rm) (rest _ (by simpa [hs] using h.liveOi))
  have hnMu : (0 : UInt64) < nM := UInt64.lt_iff_toNat_lt.mpr (by simpa using hnM)
  have feeZero : mulDiv64 notional 0 BPS_DEN v = .ok 0 v := by
    simp only [mulDiv64, show (BPS_DEN != 0) = true from rfl, Bool.or_true, beq_self_eq_true, ↓reduceIte,
      SolanaM.require]
    rfl
  have run : mode1Next h.dex h.mkt h.victim h.liqTok h.mint h.vault h.tokProg h.pid h.L.rawBasis nM h.L.side
      h.slot h.M.marketId h.i t = .ok () f := by
    unfold mode1Next
    refine bind_step setup (bind_step fresh ?_)
    unfold TypedLiqPhases.liqPostFresh
    refine bind_step (checkedAdd64_succeeds 0 0 b (by decide)) (bind_step (checkedAdd64_succeeds 0 0 b (by decide)) ?_)
    simp only [UInt64.add_zero]
    refine bind_step (guard (by simp [hnMu])) (bind_step (guard rfl)
      (bind_step (fieldRun Market.markPrice cb.rm) ?_))
    refine bind_step effRun (bind_step notRun (bind_step (fieldRun Market.liqFeeBps cv.rm) ?_))
    rw [h.noFee]
    refine bind_step feeZero ?_
    simp only [↓reduceIte, (show ¬ (0 : UInt64) > 0 by decide)]
    unfold TypedLiqPhases.liqFeeThen
    simp only [(show ¬ (0 : UInt64) > 0 by decide), ↓reduceIte]
    exact tail
  have wire := mode1_wire_prefix h settle ct (by rw [eH]) (by rw [eL]) (by rw [eL]) (by
      rw [eL]
      exact h.noPnl) run
  have hdr3 : PortfolioHeader.read f h.pT = { h.H with
      totalMm := if h.H.totalMm ≥ h.L.cachedMm then h.H.totalMm - h.L.cachedMm else 0,
      totalIm := if h.H.totalIm ≥ h.L.cachedIm then h.H.totalIm - h.L.cachedIm else 0 } := by
    rw [hdrF, bm, bmI, eH]
    simp only [h.noCapital]
  have klegF : Leg.read f (legPtrAt h.pK h.k) = Lc := (foreign_leg qf h.idx h.kidx wallF).trans c4.rl
  have eLc' : Lc = { creditedLeg (keeperSettled h.LK h.M h.L.market h.slot) h.M h.L.side h.L.rawBasis with
      cachedMm := nK, cachedIm := nIK, lastRefreshSlot := h.slot, bankruptMark := 0,
      postOracle := if h.M.lastOracleSlot == h.slot then 1 else 0, lockedMm := nK } := by
    rw [eLc]
    exact congrArg (fun x => { creditedLeg (keeperSettled h.LK h.M h.L.market h.slot) h.M h.L.side h.L.rawBasis with
      cachedMm := nK, cachedIm := nIK, lastRefreshSlot := h.slot, bankruptMark := 0,
      postOracle := if h.M.lastOracleSlot == h.slot then 1 else 0, lockedMm := x }) LR.1
  have ge : h.H.totalMm ≥ h.L.cachedMm := UInt64.le_iff_toNat_le.mpr h.dropMm.2
  have geI : h.H.totalIm ≥ h.L.cachedIm := UInt64.le_iff_toNat_le.mpr h.dropIm.2
  refine ⟨f, wire, dexF, ?_, hdr3, ?_, ?_, legF, fun j hj ne => ?_, ⟨nK, nIK, hK, hIK, klegF.trans eLc'⟩,
    fun j hj ne => ?_, ?_⟩
  · rw [mktF]
    simp only [bumped, UInt64.add_sub_cancel]
  · rw [hdr3, ite_eq_left ge, UInt64.toNat_sub_of_le _ _ ge]
    have := h.dropMm
    omega
  · rw [hdr3, ite_eq_left geI, UInt64.toNat_sub_of_le _ _ geI]
    have := h.dropIm
    omega
  · rw [othF j hj ne, foreign_leg qf.swap h.kidx hj (op17_wall_of_ctx fK c4),
      Ctx.other_leg pfT h.idx hj (Ne.symm ne) cv]
  · rw [foreign_leg qf h.idx hj wallF, Ctx.other_leg pfK h.kidx hj (Ne.symm ne) c4, kleg j hj]
  · exact (wV.trans_same (quadR qf h.kidx (op17_wall_of_ctx fK c4))).trans_same (quadL qf h.idx wallF)
end Percolator.Verify.TypedLiqMode1Exists
open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedLiqMode1Exists."
