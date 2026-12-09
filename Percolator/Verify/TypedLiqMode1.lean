/- Liquidation prefix frames and mode-1 takeover invariants. -/
import LeanSVM.Verify.SymExec
import Percolator.Verify.TypedLiqPhases
import Percolator.Verify.TypedLiqMeta
import Percolator.Verify.TypedTradeWire1

namespace Percolator.Verify.TypedLiqMode1

open LeanSVM LeanSVM.Verify LeanSVM.Math LeanSVM.Verify.MathSpecs Percolator Percolator.Core.Kernels
open Percolator.Core.Kernels.Specs Percolator.Core.Kernels.Specs.InvMkt
open Percolator.Verify.TypedKernelInvPfl Percolator.Verify.TypedLiqPhases
open Percolator.Core.TradeAndLiqOps LeanSVM.Verify.WireAuto.CpiBufAuto
open Percolator.Verify.TypedTradeAndLiqSpecs (ifRun nextIndex verifyLegMktFresh_spec)
open Percolator.Verify.TypedChainComposition (MktGlobalInv DexBucketsConserved mktFrozenFields)
open Percolator.Verify.TypedLiqMeta (MPq mp_clock mp_settle mp_cafl)

theorem StackStep.mono' {s s' : SvmState} {k1 k2 : Nat} (h : StackStep s s' k1) (hle : k1 ≤ k2) :
    StackStep s s' k2 := h.mono hle

private theorem mds_r {a b d q : UInt64} {s s' : SvmState} (hd : 0 < d.toNat) (hSp : StackRoom s 8)
    (h : mulDiv64Sat a b d s = .ok q s') : StackStep s s' 8 := (mulDiv64Sat_spec hd hSp h).2.1

private theorem mdcs_r {a b d q : UInt64} {s s' : SvmState} (hd : 0 < d.toNat) (hSp : StackRoom s 8)
    (h : mulDiv64CeilSat a b d s = .ok q s') : StackStep s s' 8 := (mulDiv64CeilSat_spec hd hSp h).2.1

private theorem sfl_r {d m p lp pp ls : UInt64} {ab : Bool} {s s' : SvmState} {x : UInt64 × UInt64}
    (hSF : ∀ pp ls sa sb x, settleFirewallLoss d m p lp pp ls ab sa = .ok x sb → sb.stackSp = sa.stackSp)
    (h : settleFirewallLoss d m p lp pp ls ab s = .ok x s') : StackStep s s' 0 :=
  StackStep.of_sp_eq 0 (hSF _ _ _ _ _ h)

private theorem rwp_r {d m p pp x : UInt64} {s s' : SvmState}
    (hRW : ∀ pp' sa sb x, StackRoom sa 8 → realizeWinnerPnl d m p pp' sa = .ok x sb → StackStep sa sb 8)
    (hSp : StackRoom s 8) (h : realizeWinnerPnl d m p pp s = .ok x s') : StackStep s s' 8 := hRW _ _ _ _ hSp h

/-- **`settleAndRefreshLeg` lowers the stack pointer by at most `56` bytes** (`8` for the `mulDiv64*`
    callee, `8` for `realizeWinnerPnl`, `40` for `syncLegMargins`). -/
theorem settleAndRefreshLeg_stack {d m p : Ptr} (pf : PFrame d m p) {slotIdx : UInt64} (hi : slotIdx.toNat < 8)
    (curSlot : UInt64) (ab : Bool) {s s' : SvmState} {rr : UInt64} (hSp : StackRoom s (40 + 8 + 8))
    (hSF : ∀ pp ls sa sb x, settleFirewallLoss d m p (legPtrAt p slotIdx) pp ls ab sa = .ok x sb →
      sb.stackSp = sa.stackSp)
    (hRW : ∀ pp' sa sb x, StackRoom sa 8 → realizeWinnerPnl d m p pp' sa = .ok x sb → StackStep sa sb 8)
    (h : settleAndRefreshLeg d m p slotIdx curSlot ab s = .ok rr s') : StackStep s s' (8 + (8 + 40)) := by
  have hdPos : 0 < (POS_SCALE * K_SCALE).toNat := by
    unfold POS_SCALE K_SCALE
    decide
  unfold settleAndRefreshLeg at h
  svm_symexec +split h using [mds_r, mdcs_r, creditSatGain, sfl_r, rwp_r, syncLegMargins_stack]
  all_goals exact hstack.mono (by omega)

/-- `verifyLegMktFresh` as a `svm_symexec` rule: a stack-only step of at most `24` bytes (`40` when `rl`). -/
private theorem vlmf_r {p lp fc cs : UInt64} {rl : Bool} {s s' : SvmState} (hSp : StackRoom s (if rl then 40 else 24))
    (h : verifyLegMktFresh p lp fc cs rl s = .ok () s') :
    StackStep s s' (if rl then 40 else 24) ∧ MemStackOr s s' (fun _ => False) :=
  have hv := verifyLegMktFresh_spec _ _ _ _ _ _ _ hSp h
  ⟨hv.2, MemStackOr.of_stack_writes _ hv.1⟩

/-- **Freshness loop frame**: from `idx`, `checkAllLegsFreshLoop` writes only stack memory and lowers the stack
    pointer by at most `(8 - idx) * 24` bytes (`24` per leg visit; `40` with the `rl` IM check). -/
theorem checkAllLegsFreshLoop_stack (pflData freshCtx curSlot idx : UInt64) (rl : Bool) {s s' : SvmState}
    (hSp : StackRoom s ((8 - idx.toNat) * if rl then 40 else 24))
    (h : checkAllLegsFreshLoop pflData freshCtx curSlot idx rl s = .ok () s') :
    MemStackOr s s' (fun _ => False) ∧ StackStep s s' ((8 - idx.toNat) * if rl then 40 else 24) := by
  induction idx using checkAllLegsFreshLoop.induct pflData generalizing s with
  | case1 idx hge =>
    rw [checkAllLegsFreshLoop, dite_eq_left hge] at h
    obtain ⟨-, rfl⟩ := (pure_ok_iff _ _ _ _).mp h
    exact ⟨MemStackOr.refl _ _, StackStep.refl _ _⟩
  | case2 idx hge ih =>
    have hi : idx.toNat < 8 := Nat.lt_of_not_ge fun hh => hge (UInt64.le_iff_toNat_le.mpr hh)
    have hN : (8 - idx.toNat) * (if rl then 40 else 24) =
        (if rl then 40 else 24) + (8 - (idx + 1).toNat) * (if rl then 40 else 24) := by
      rw [nextIndex hi, show 8 - idx.toNat = (8 - (idx.toNat + 1)) + 1 by omega, Nat.add_mul, Nat.one_mul]
      omega
    have hwle : (if rl then 40 else 24) ≤ (8 - idx.toNat) * (if rl then 40 else 24) :=
      Nat.le_mul_of_pos_left _ (by omega)
    rw [checkAllLegsFreshLoop, dite_eq_right hge] at h
    svm_symexec +split h using [vlmf_r]
    all_goals first
      | obtain ⟨hm2, hs2⟩ := ih (StackStep.room_after (k := if rl then 40 else 24) (hSp.mono (by omega)) hstack) h
        exact ⟨MemStackOr.trans_same hverifyLegMktFresh_1 hm2, hN ▸ hstack.trans hs2⟩
      | obtain ⟨hm2, hs2⟩ := ih (hSp.mono (by omega)) h
        exact ⟨hm2, hs2.mono (by omega)⟩

/-- `requirePortfolioIm` = the freshness loop (`requireLocked = true`) plus three loads and a `require`. -/
theorem requirePortfolioIm_stack (pfl fc cur : UInt64) {s s' : SvmState} (hSp : StackRoom s 320)
    (h : requirePortfolioIm pfl fc cur s = .ok () s') :
    MemStackOr s s' (fun _ => False) ∧ StackStep s s' 320 := by
  unfold requirePortfolioIm at h
  svm_symexec h using [checkAllLegsFreshLoop_stack]
  exact ⟨hcheckAllLegsFreshLoop_1, hstack⟩

/-- The `Core` `getClockSlot` is the `LeanSVM` one. -/
private theorem kernClock_iff (r : UInt64) (s s' : SvmState) :
    Percolator.Core.Kernels.getClockSlot s = .ok r s' ↔ LeanSVM.getClockSlot s = .ok r s' := by
  unfold Percolator.Core.Kernels.getClockSlot LeanSVM.getClockSlot getClock loadU64
  simp only [bind_ok_iff, stackAlloc_ok_iff, require_ok_iff, rawLoadU64_ok_iff, UInt64.add_zero]

theorem getClockSlot_stk {r : UInt64} {s s' : SvmState} (hSp : StackRoom s 41)
    (h : Percolator.Core.Kernels.getClockSlot s = .ok r s') :
    MemStackOr s s' (fun _ => False) ∧ StackStep s s' 40 ∧ r = s.slot := by
  obtain ⟨h1, h2⟩ := hSp
  obtain ⟨hr, -, hsp, hm, -⟩ := DoStep.do_getSlot_ok (by omega) h2 ((kernClock_iff _ _ _).mp h)
  have h40 : (40 : UInt64).toNat = 40 := rfl
  have hSub : s'.stackSp.toNat = s.stackSp.toNat - 40 := by rw [hsp, u64_sub_toNat_noWrap (by omega), h40]
  exact ⟨MemStackOr.of_stack_writes _ hm, ⟨by omega, by omega⟩, hr⟩

/-- Literal copy of the (private) `checkDexMarketPortfolio` of `Core.TradeAndLiqOps`. -/
def checkDMP (dex mkt pfl : AccountView) (progId : Ptr) : SolanaM Unit := do
  requireWritable dex
  requireWritable mkt
  requireWritable pfl
  checkOwnedMagic dex progId Dex.size MAGIC_DEX PErr.invalidMagic
  checkOwnedMagic mkt progId Market.size MAGIC_MARKET PErr.invalidMagic
  checkOwnedMagic pfl progId PflOff.size MAGIC_PORTFOLIO PErr.invalidMagic

private local instance {a b e : Ptr} : SvmPeel.PureOp (requireKeyEq a b e) := ⟨PureM.requireKeyEq _ _ _⟩
private local instance {a : AccountView} {o : UInt64} : SvmPeel.PureOp (AccountView.readDataU32 a o) :=
  ⟨PureM.readDataU32 _ _⟩

/-- `unfold` the given definitions, then close the `PureM` goal by instance resolution, splitting binds. -/
local macro "pureU " xs:ident+ : tactic => `(tactic| (
  unfold $xs*
  repeat' first | exact SvmPeel.PureOp.pureM | with_reducible refine PureM.bind ?_ fun _ => ?_))

theorem checkDMP_pure (dex mkt pfl : AccountView) (progId : Ptr) : PureM (checkDMP dex mkt pfl progId) := by
  pureU checkDMP checkOwnedMagic checkOwned checkMagic

theorem requireDexM_pure (m k : Ptr) (e : UInt64) : PureM (Market.require_dex m k e) := by pureU Market.require_dex

theorem requireDexP_pure (m k : Ptr) (e : UInt64) : PureM (PortfolioHeader.require_dex m k e) := by
  pureU PortfolioHeader.require_dex

theorem checkTokProg_pure (tokProg : AccountView) : PureM (Percolator.Core.Kernels.checkTokenProg tokProg) := by
  pureU Percolator.Core.Kernels.checkTokenProg

theorem vaultMint_pure (d : Ptr) (mint vault tokProg : AccountView) :
    PureM (checkDexVaultAndMint d mint vault tokProg) := by
  pureU checkDexVaultAndMint Percolator.Core.Kernels.checkTokenProg

theorem oracleFresh_pure (m : Ptr) (c : UInt64) : PureM (checkOracleFresh m c) := by pureU checkOracleFresh

theorem legRequireMarket_pure (lp k : Ptr) (e : UInt64) : PureM (Leg.require_market lp k e) := by
  pureU Leg.require_market

theorem loadOptU8_pure (a b c : UInt64) : PureM (loadOptU8 a b c) := by pureU loadOptU8

theorem loadOptU64_pure (a b c : UInt64) : PureM (loadOptU64 a b c) := by pureU loadOptU64

theorem liqUnpack_pure (input : Ptr) : PureM (LiquidateBaseAccs.unpack input) := by pureU LiquidateBaseAccs.unpack

theorem findLegLoop_pureM (p mid idx : UInt64) : PureM (findLegLoop p mid idx) :=
  fun s r s' h => (findLegLoop_pure p mid _ idx r s s' rfl h).1

/-- `s ⟶ s'` writes only stack memory and lowers `stackSp` by at most `k` bytes. -/
def Stk (s s' : SvmState) (k : Nat) : Prop := MemStackOr s s' (fun _ => False) ∧ StackStep s s' k

theorem Stk.trans {s1 s2 s3 : SvmState} {k1 k2 : Nat} (h1 : Stk s1 s2 k1) (h2 : Stk s2 s3 k2) :
    Stk s1 s3 (k1 + k2) := ⟨MemStackOr.trans_same h1.1 h2.1, h1.2.trans h2.2⟩

theorem Stk.mono {s s' : SvmState} {k1 k2 : Nat} (h : Stk s s' k1) (hle : k1 ≤ k2) : Stk s s' k2 :=
  ⟨h.1, StackStep.mono' h.2 hle⟩

/-- A stack-only step keeps the `LiqKeeps` invariant. -/
theorem LiqKeeps.of_stk {d m p : Ptr} (pf : PFrame d m p) {s s' : SvmState} {k : Nat} (h : Stk s s' k) :
    LiqKeeps d m p s s' := by
  rintro ⟨hI, hC, hP⟩
  have hD := Dex.read_eq_of_memStackOr pf.vd h.1 (fun _ _ h => h)
  have hM := Market.read_eq_of_memStackOr pf.vm h.1 (fun _ _ h => h)
  exact ⟨⟨by rwa [hM], by rwa [hD], pflMm_frame pf h.1 (fun _ _ hh => hh) hP⟩,
    by rw [hM], MemStackOr.weaken (fun _ hh => hh.elim) h.1⟩

/-- `settleAndRefreshLeg` keeps the `LiqKeeps` invariant (and uses at most `56` bytes of stack). -/
theorem settle_keeps {d m p : Ptr} (pf : PFrame d m p) {slotIdx : UInt64} (hi : slotIdx.toNat < 8)
    (curSlot : UInt64) (ab : Bool) {s s' : SvmState} {rr : UInt64} (hSp : StackRoom s (40 + 8 + 8))
    (h : settleAndRefreshLeg d m p slotIdx curSlot ab s = .ok rr s') :
    LiqKeeps d m p s s' ∧ StackStep s s' (8 + (8 + 40)) := by
  obtain ⟨hSF, hRW⟩ := TypedCommitAndSplBridge.settleAndRefreshLeg_hSF_hRW_discharge d m p slotIdx ab
  refine ⟨?_, settleAndRefreshLeg_stack pf hi curSlot ab hSp hSF hRW h⟩
  rintro ⟨hI, hC, hP⟩
  obtain ⟨D', M', H', L', c, hk, hlk⟩ := settleAndRefreshLeg_preserves_inv pf hi curSlot ab s s' rr rfl rfl rfl rfl
    hSp hSF hRW hI hC h
  refine ⟨⟨c.rm ▸ hk.1, c.rd ▸ hk.2.2.2.2.2, ?_⟩, c.rm ▸ hk.2.1,
    MemStackOr.weaken (fun x hx => wall_pflFoot pf hi hx) c.w⟩
  unfold PflMmExactRead legSumRead
  rw [c.rh]
  exact hlk hP

/-- `stackAlloc` as a stack-only step. -/
theorem Stk.of_alloc {n p : UInt64} {k : Nat} {s s' : SvmState}
    (hk : ((n + 7) &&& 0xFFFFFFFFFFFFFFF8).toNat = k) (hSp : StackRoom s k) (h : stackAlloc n s = .ok p s') :
    Stk s s' k ∧ p.toNat + k = s.stackSp.toNat ∧ s'.stackSp = p := by
  have hm := stackAlloc_stackOnly h
  obtain ⟨rfl, rfl⟩ := (stackAlloc_ok_iff _ _ _ _).mp h
  have := u64_sub_toNat_noWrap (hk ▸ hSp.1)
  have := hSp.1
  refine ⟨⟨hm, ?_, ?_⟩, ?_, rfl⟩
  all_goals
    try dsimp only
    omega

/-- A `u64` store inside a freshly allocated stack frame of `k` bytes. -/
theorem Stk.of_frameStore {c off v : UInt64} {k : Nat} {s s' : SvmState} (hoff : off.toNat + 8 ≤ k)
    (hc : c.toNat + k ≤ STACK_MEM_HI.toNat) (h : storeU64 c off v s = .ok () s') : Stk s s' 0 := by
  exact ⟨storeU64_stackBuf hc hoff h, StackStep.of_sp_eq 0 (storeU64_sp h)⟩

private theorem sp_r {α : Type} {m : SolanaM α} (hp : PureM m) {s s' : SvmState} {r : α}
    (h : m s = .ok r s') : StackStep s s' 0 := hp s r s' h ▸ StackStep.refl _ _

private theorem fll_r {p mid idx r : UInt64} {s s' : SvmState} (h : findLegLoop p mid idx s = .ok r s') :
    StackStep s s' 0 := sp_r (findLegLoop_pureM p mid idx) h

private theorem fes_r {p idx r : UInt64} {s s' : SvmState} (h : findEmptySlotLoop p idx s = .ok r s') :
    StackStep s s' 0 := sp_r (fun s r s' h => (findEmptySlotLoop_pure p _ idx r s s' rfl h).1) h

private theorem zwl_r {b o n : UInt64} {s s' : SvmState} {u : Unit} (h : zeroWordsLoop b o n s = .ok u s') :
    StackStep s s' 0 :=
  StackStep.of_sp_eq 0 (PeelFrameAuto.zeroWords_stackSp (Specs.zeroWordsLoop_eq b _ o n rfl ▸ h))

theorem findOrAllocLegSlot_sp (p k mid : UInt64) : PreservesStackSp (findOrAllocLegSlot p k mid) := by
  intro s r s' h
  unfold findOrAllocLegSlot at h
  svm_symexec +split h using [fll_r, fes_r]
  all_goals exact UInt64.toNat_inj.mp (Nat.le_antisymm hstack.2 (by simpa using hstack.1))

theorem freeLegIfEmpty_sp (p i : UInt64) : PreservesStackSp (freeLegIfEmpty p i) := by
  intro s r s' h
  unfold freeLegIfEmpty at h
  svm_symexec +split h using [zwl_r]
  all_goals first
    | rw [hpost]
    | exact UInt64.toNat_inj.mp (Nat.le_antisymm hstack.2 (by simpa using hstack.1))

/-- Frame facts about the takeover portfolio `q` (data pointer of the cursor-derived `liqPfl`). -/
structure TakerFrame (d m p q mktKeyPtr : Ptr) (s : SvmState) : Prop where
  pf : PFrame d m q
  disj : spansDisjoint p PflOff.size q PflOff.size
  keyDisj : spansDisjoint mktKeyPtr 32 q PflOff.size
  keyNW : mktKeyPtr.toNat + 32 ≤ 2 ^ 64
  mm : PflMmExactRead s q
  clean : InactiveLegsClean s q

/-- Literal copy of the mode-1 arm of `liqTail` after the `oiSide` read. -/
def mode1Rest (dex mkt pfl lq : AccountView) (side : UInt8) (rawClose curSlot mid freshCtx slotIdx : UInt64)
    (oiSide : UInt64) : SolanaM Unit := do
  SolanaM.require (oiSide > 0) PErr.adlHaircutActive
  let liqSlot ← findOrAllocLegSlot (AccountView.dataPtr lq) (AccountView.keyPtr mkt) mid
  let liqLp := legPtrAt (AccountView.dataPtr lq) liqSlot
  let liqSide ← Leg.get_side liqLp
  SolanaM.require (liqSide == SIDE_FLAT || liqSide == side) PErr.invalidSide
  let _ ← settleAndRefreshLeg (AccountView.dataPtr dex) (AccountView.dataPtr mkt) (AccountView.dataPtr lq)
    liqSlot curSlot false
  creditLegRaw (AccountView.dataPtr mkt) (AccountView.dataPtr lq) liqSlot side rawClose curSlot
  requirePortfolioIm (AccountView.dataPtr lq) freshCtx curSlot
  debitFreeK (AccountView.dataPtr mkt) (AccountView.dataPtr pfl) slotIdx rawClose curSlot

/-- Conclusion shape of the mode-1 phase. -/
def Mode1Concl (d m p : Ptr) (tokProg : AccountView) (sFee sPost : SvmState) : Prop :=
  ∃ lq : AccountView, AccountView.nextCursor tokProg sFee = .ok lq sFee ∧
    (LiqInv d m p sFee → LiqInv d m p sPost ∧ PflMmExactRead sPost (AccountView.dataPtr lq) ∧
      mktFrozenFields (Market.read sPost m) = mktFrozenFields (Market.read sFee m) ∧
      MemStackOr sFee sPost (fun x => PflFoot d m p x ∨ PflFoot d m (AccountView.dataPtr lq) x)) ∧
    StackStep sFee sPost (56 + 40 + 320 + 40)

/-- The eight taker-side guards of the mode-1 arm of `liqTail` (each holds at `s` and leaves it unchanged):
    taker portfolio / owner are non-duplicate accounts, owner signs, portfolio is writable, differs from the victim
    portfolio, is program-owned with magic `MAGIC_PORTFOLIO` and exact `PflOff.size` length, and points at `dex`
    and at the owner. These are exactly the facts the caller needs to build `TakerFrame` for the cursor result. -/
def TakerGuards (dex pfl lq lo : AccountView) (progId : Ptr) (s : SvmState) : Prop :=
  requireNonDup lq PErr.aliasedAccounts s = .ok () s ∧
  requireNonDup lo PErr.aliasedAccounts s = .ok () s ∧
  requireSigner lo Err.missingRequiredSignature s = .ok () s ∧
  requireWritable lq Err.invalidAccountData s = .ok () s ∧
  requireKeyNe (AccountView.keyPtr pfl) (AccountView.keyPtr lq) PErr.aliasedAccounts s = .ok () s ∧
  checkOwnedMagic lq progId PflOff.size MAGIC_PORTFOLIO PErr.invalidMagic s = .ok () s ∧
  PortfolioHeader.require_dex (AccountView.dataPtr lq) (AccountView.keyPtr dex) PErr.dexMismatch s = .ok () s ∧
  PortfolioHeader.require_owner (AccountView.dataPtr lq) (AccountView.keyPtr lo) PErr.ownerMismatch s = .ok () s

/-- The guards of the mode-1 arm of `liqTail`, extracted from a successful run: `n ≥ 9`, the two cursor steps and the
eight `TakerGuards` checks at `sFee`. -/
theorem liqTail_mode1_split (dex mkt pfl tokProg : AccountView) (progId : Ptr) (n shortfall : UInt64) (side : UInt8)
    (rawClose curSlot mid freshCtx slotIdx : UInt64) {sFee sPost : SvmState}
    (h : liqTail dex mkt pfl tokProg progId n shortfall 1 side rawClose curSlot mid freshCtx slotIdx sFee =
      .ok () sPost) :
    n ≥ 9 ∧ ∃ lq lo : AccountView, AccountView.nextCursor tokProg sFee = .ok lq sFee ∧
      AccountView.nextCursor lq sFee = .ok lo sFee ∧ TakerGuards dex pfl lq lo progId sFee ∧
      ∃ oi, mode1Rest dex mkt pfl lq side rawClose curSlot mid freshCtx slotIdx oi sFee = .ok () sPost := by
  unfold liqTail at h
  simp only [beq_self_eq_true, ↓reduceIte] at h
  obtain ⟨hSf, h⟩ := bind_require_ok h
  obtain ⟨hN, h⟩ := bind_require_ok h
  obtain ⟨lq, hlq, h⟩ := SvmPeel.bind_pureM_ok h
  obtain ⟨lo, hlo, h⟩ := SvmPeel.bind_pureM_ok h
  obtain ⟨⟨⟩, g1, h⟩ := SvmPeel.bind_pureM_ok h
  obtain ⟨⟨⟩, g2, h⟩ := SvmPeel.bind_pureM_ok h
  obtain ⟨⟨⟩, g3, h⟩ := SvmPeel.bind_pureM_ok h
  obtain ⟨⟨⟩, g4, h⟩ := SvmPeel.bind_pureM_ok h
  obtain ⟨⟨⟩, g5, h⟩ := SvmPeel.bind_pureM_ok h
  obtain ⟨⟨⟩, g6, h⟩ := SvmPeel.bind_pureM_ok h
  obtain ⟨⟨⟩, g7, h⟩ := bind_pureM_ok (requireDexP_pure _ _ _) h
  obtain ⟨⟨⟩, g8, h⟩ := bind_pureM_ok (PureM.requireKeyEq _ _ _) h
  refine ⟨of_decide_eq_true hN, lq, lo, hlq, hlo, ⟨g1, g2, g3, g4, g5, g6, g7, g8⟩, ?_⟩
  by_cases hl : (side == SIDE_LONG) = true <;>
    simp only [hl, Bool.false_eq_true, ↓reduceIte] at h <;>
    exact ⟨_, SvmPeel.bind_loadU64_ok h⟩

theorem liqTail_mode1_guards (dex mkt pfl tokProg : AccountView) (progId : Ptr) (n shortfall : UInt64) (side : UInt8)
    (rawClose curSlot mid freshCtx slotIdx : UInt64) {sFee sPost : SvmState}
    (h : liqTail dex mkt pfl tokProg progId n shortfall 1 side rawClose curSlot mid freshCtx slotIdx sFee =
      .ok () sPost) :
    n ≥ 9 ∧ ∃ lq lo : AccountView, AccountView.nextCursor tokProg sFee = .ok lq sFee ∧
      AccountView.nextCursor lq sFee = .ok lo sFee ∧ TakerGuards dex pfl lq lo progId sFee := by
  obtain ⟨hn, lq, lo, hlq, hlo, hg, -⟩ := liqTail_mode1_split dex mkt pfl tokProg progId n shortfall side
    rawClose curSlot mid freshCtx slotIdx h
  exact ⟨hn, lq, lo, hlq, hlo, hg⟩

theorem liq_mode1_phase_preserves {d m p : Ptr} (pf : PFrame d m p) {slotIdx : UInt64} (hi : slotIdx.toNat < 8)
    (dex mkt pfl tokProg : AccountView) (progId : Ptr) (n shortfall : UInt64) (side : UInt8)
    (rawClose curSlot mid freshCtx : UInt64) {sFee sPost : SvmState}
    (hd : AccountView.dataPtr dex = d) (hm : AccountView.dataPtr mkt = m) (hp : AccountView.dataPtr pfl = p)
    (hSp : StackRoom sFee (56 + 40 + 320 + 40))
    (hTk : ∀ lq lo : AccountView, AccountView.nextCursor tokProg sFee = .ok lq sFee →
      AccountView.nextCursor lq sFee = .ok lo sFee → TakerGuards dex pfl lq lo progId sFee →
      TakerFrame d m p (AccountView.dataPtr lq) (AccountView.keyPtr mkt) sFee)
    (h : liqTail dex mkt pfl tokProg progId n shortfall 1 side rawClose curSlot mid freshCtx slotIdx sFee =
      .ok () sPost) :
    Mode1Concl d m p tokProg sFee sPost := by
  obtain ⟨-, lq, lo, hlq, hlo, hg, oi, h⟩ := liqTail_mode1_split _ _ _ _ _ _ _ _ _ _ _ _ _ h
  have tf := hTk lq lo hlq hlo hg
  subst hd hm hp
  unfold mode1Rest at h
  obtain ⟨-, h⟩ := bind_require_ok h
  obtain ⟨liqSlot, s4, hfind, h⟩ := (bind_ok_iff _ _ _ _ _).mp h
  obtain ⟨hs8, hExact, hDx, hMk, hW4⟩ := findOrAllocLegSlot_preserves_lockedMm tf.pf tf.keyDisj tf.keyNW sFee s4 hfind
  have hsp4 : s4.stackSp = sFee.stackSp := findOrAllocLegSlot_sp _ _ _ _ _ _ hfind
  have hR4 : StackRoom s4 (56 + 40 + 320 + 40) := hSp.of_sp_eq hsp4
  replace h := bind_loadU8_ok h
  obtain ⟨-, h⟩ := bind_require_ok h
  obtain ⟨sh, s6, hset, h⟩ := (bind_ok_iff _ _ _ _ _).mp h
  obtain ⟨k6, st6⟩ := settle_keeps tf.pf hs8 curSlot false (hR4.mono (by omega)) hset
  have hR6 : StackRoom s6 (40 + 320 + 40) := st6.room_after (hR4.mono (by omega))
  obtain ⟨u7, s7, hcr, h⟩ := (bind_ok_iff _ _ _ _ _).mp h
  have hc7 := creditLegRaw_preserves_inv tf.pf hs8 s6 s7 (hR6.mono (by omega)) hcr
  have st7 : StackStep s6 s7 40 := creditLegRaw_stack tf.pf hs8 s6 s7 (hR6.mono (by omega)) hcr
  have hR7 : StackRoom s7 (320 + 40) := StackStep.room_after (need := 320 + 40) (k := 40) hR6 st7
  obtain ⟨u8, s8, hIm, h⟩ := (bind_ok_iff _ _ _ _ _).mp h
  obtain ⟨hm8, st8⟩ := requirePortfolioIm_stack _ _ _ (hR7.mono (by omega)) hIm
  have hR8 : StackRoom s8 40 := StackStep.room_after (need := 40) (k := 320) hR7 st8
  -- the four taker steps, composed as one `LiqKeeps` step of the taker portfolio
  have k4 : LiqKeeps (AccountView.dataPtr dex) (AccountView.dataPtr mkt) (AccountView.dataPtr lq) sFee s4 :=
    fun ⟨I, C, P⟩ => ⟨⟨by rwa [hMk], by rwa [hDx], (hExact P tf.clean).1⟩, by rw [hMk], hW4⟩
  have k7 : LiqKeeps (AccountView.dataPtr dex) (AccountView.dataPtr mkt) (AccountView.dataPtr lq) s6 s7 :=
    fun ⟨I, C, P⟩ => ⟨⟨hc7.mkt.1 I, hc7.dex C, hc7.1 P⟩, hc7.mkt.2, hc7.2.2.2⟩
  have kq := ((k4.trans k6).trans k7).trans (LiqKeeps.of_stk tf.pf ⟨hm8, st8⟩)
  have kp := debitFree_keeps pf hi rawClose curSlot hR8 h
  obtain ⟨u9, s9, hdb, hfr⟩ := (bind_ok_iff _ _ _ _ _).mp h
  have st9 : StackStep s8 s9 40 := debitLegRaw_stack pf hi s8 s9 hR8 hdb
  refine ⟨lq, hlq, fun ⟨a, b, c⟩ => ?_, StackStep.mono' ((((StackStep.of_sp_eq 0 hsp4).trans st6).trans st7).trans
    st8 |>.trans (st9.trans_sp_eq (freeLegIfEmpty_sp _ _ _ _ _ hfr))) (by omega)⟩
  obtain ⟨⟨i1, i2, i3⟩, k1, w1⟩ := kq ⟨a, b, tf.mm⟩
  obtain ⟨⟨j1, j2, j3⟩, k2, w2⟩ := kp ⟨i1, i2, pflMm_frame pf w1 (pflFoot_disj pf tf.disj) c⟩
  exact ⟨⟨j1, j2, j3⟩, pflMm_frame tf.pf w2 (pflFoot_disj tf.pf (spansDisjoint_symm tf.disj)) i3, k2.trans k1,
    (w1.weaken fun _ => Or.inr).trans_same (w2.weaken fun _ => Or.inl)⟩

/-- Everything `liq_prefix_state` establishes about the run of `handleLiquidate` up to the mode dispatch. -/
def LiqPrefix (input : Ptr) (s sPost : SvmState)
    (dex mkt victim liqTok mint vault tokProg : AccountView) (slice : LeanSVM.ByteSlice) (pid : Ptr)
    (mode side : UInt8) (n reqQty rawB slotIdx curSlot mid shortfall freshCtx : UInt64)
    (sIn sSettle sFresh : SvmState) : Prop :=
      LiquidateBaseAccs.unpack input s = .ok (dex, mkt, victim, liqTok, mint, vault, tokProg, slice, pid) s ∧
      Input.numAccounts input s = .ok n s ∧
      checkDMP dex mkt victim pid s = .ok () s ∧
      Market.require_dex (AccountView.dataPtr mkt) (AccountView.keyPtr dex) PErr.dexMismatch s = .ok () s ∧
      PortfolioHeader.require_dex (AccountView.dataPtr victim) (AccountView.keyPtr dex) PErr.dexMismatch s = .ok () s ∧
      checkDexVaultAndMint (AccountView.dataPtr dex) mint vault tokProg s = .ok () s ∧
      requireKeyNe (AccountView.keyPtr liqTok) (AccountView.keyPtr vault) PErr.aliasedAccounts s = .ok () s ∧
      mode ≤ 1 ∧ slotIdx.toNat < 8 ∧ side ≠ SIDE_FLAT ∧ 0 < rawB.toNat ∧ curSlot = s.slot ∧
      Stk s sIn 40 ∧
      findLegLoop (AccountView.dataPtr victim) mid 0 sIn = .ok slotIdx sIn ∧
      settleAndRefreshLeg (AccountView.dataPtr dex) (AccountView.dataPtr mkt) (AccountView.dataPtr victim)
        slotIdx curSlot (mode == 0) sIn = .ok shortfall sSettle ∧
      Stk sSettle sFresh (48 + 192) ∧ StackStep s sFresh 336 ∧
      LiqKeeps (AccountView.dataPtr dex) (AccountView.dataPtr mkt) (AccountView.dataPtr victim) s sFresh ∧
      ∃ (liqFee : UInt64) (sFeeIn sFee : SvmState), StepOK sFresh sFeeIn 56 ∧
        Percolator.Verify.TypedLiqMeta.MPq s sFeeIn ∧
        liqFee.toNat ≤ (PortfolioHeader.read sSettle (AccountView.dataPtr victim)).capital.toNat +
          (Leg.read sSettle (legPtrAt (AccountView.dataPtr victim) slotIdx)).lockedMm.toNat ∧
        (mode = 1 ∨ 0 < shortfall.toNat) ∧
        liqFeeBlock (AccountView.dataPtr dex) (AccountView.dataPtr victim)
          (legPtrAt (AccountView.dataPtr victim) slotIdx)
          (PortfolioHeader.read sSettle (AccountView.dataPtr victim)).capital
          (Leg.read sSettle (legPtrAt (AccountView.dataPtr victim) slotIdx)).lockedMm liqFee
          tokProg vault mint liqTok (AccountView.keyPtr dex) sFeeIn = .ok () sFee ∧
        liqTail dex mkt victim tokProg pid n shortfall mode side
          (liqRawClose shortfall (PortfolioHeader.read sSettle (AccountView.dataPtr victim)).capital
            (Leg.read sSettle (legPtrAt (AccountView.dataPtr victim) slotIdx)).lockedMm reqQty rawB)
          curSlot mid freshCtx slotIdx sFee = .ok () sPost

set_option hygiene false in
/-- Peel one store into the freshly allocated 40-byte context frame, extending `hAl2` / `mC`. -/
local macro "fstore" : tactic => `(tactic| (
  obtain ⟨_, _, hD, h⟩ := (bind_ok_iff _ _ _ _ _).mp h
  have hAl2 := hAl2.trans (Stk.of_frameStore (k := 40) (by decide) hc40 hD)
  have mC := mC.trans (MPq.of_pres (SvmMetaPres.st64 _ _ _) hD)))

/-- The tracked peel of `handleLiquidate` up to the mode dispatch, from any entry state framing the base accounts. -/
private theorem liq_prefix_state {input : Ptr} {s sPost : SvmState} (hSp : StackRoom s 2048)
    (hPF : ∀ (dex mkt victim liqTok mint vault tokProg : AccountView) (slice : LeanSVM.ByteSlice) (pid : Ptr),
      LiquidateBaseAccs.unpack input s = .ok (dex, mkt, victim, liqTok, mint, vault, tokProg, slice, pid) s →
      checkDMP dex mkt victim pid s = .ok () s →
      PFrame (AccountView.dataPtr dex) (AccountView.dataPtr mkt) (AccountView.dataPtr victim))
    (h : handleLiquidate input s = .ok () sPost) :
    ∃ (dex mkt victim liqTok mint vault tokProg : AccountView) (slice : LeanSVM.ByteSlice) (pid : Ptr)
      (mode side : UInt8) (n reqQty rawB slotIdx curSlot mid shortfall freshCtx : UInt64)
      (sIn sSettle sFresh : SvmState),
      LiqPrefix input s sPost dex mkt victim liqTok mint vault tokProg slice pid mode side n reqQty rawB slotIdx
        curSlot mid shortfall freshCtx sIn sSettle sFresh := by
  unfold handleLiquidate at h
  obtain ⟨⟨dex, mkt, victim, liqTok, mint, vault, tokProg, slice, pid⟩, hParse, h⟩ :=
    bind_pureM_ok (liqUnpack_pure _) h
  dsimp only at h
  obtain ⟨n, hn, h⟩ := bind_pureM_ok (PureM.numAccounts _) h
  obtain ⟨mode, hmode, h⟩ := bind_pureM_ok (loadOptU8_pure _ _ _) h
  obtain ⟨hMode, h⟩ := bind_require_ok h
  obtain ⟨reqQty, hq, h⟩ := bind_pureM_ok (loadOptU64_pure _ _ _) h
  obtain ⟨⟨⟩, hDMP, h⟩ := bind_pureM_ok (checkDMP_pure dex mkt victim pid) h
  have pf := hPF dex mkt victim liqTok mint vault tokProg slice pid hParse hDMP
  obtain ⟨⟨⟩, hMD, h⟩ := bind_pureM_ok (requireDexM_pure _ _ _) h
  obtain ⟨⟨⟩, hPD, h⟩ := bind_pureM_ok (requireDexP_pure _ _ _) h
  obtain ⟨⟨⟩, hVM, h⟩ := bind_pureM_ok (vaultMint_pure _ _ _ _) h
  obtain ⟨⟨⟩, hKN, h⟩ := bind_pureM_ok (PureM.requireKeyNe _ _ _) h
  replace h := bind_loadU8_ok h
  obtain ⟨hActive, h⟩ := bind_require_ok h
  obtain ⟨curSlot, sIn, hClock, h⟩ := (bind_ok_iff _ _ _ _ _).mp h
  obtain ⟨cm, cs, cr⟩ := getClockSlot_stk (hSp.mono (by omega)) hClock
  have hIn : Stk s sIn 40 := ⟨cm, cs⟩
  have hSpIn : StackRoom sIn 2008 := StackStep.room_after (need := 2008) (k := 40) hSp cs
  obtain ⟨⟨⟩, hOr, h⟩ := bind_pureM_ok (oracleFresh_pure _ _) h
  obtain ⟨mid, hMid, h⟩ := SvmPeel.bind_pureM_ok h
  obtain ⟨slotIdx, hLoc, h⟩ := bind_pureM_ok (findLegLoop_pureM _ _ _) h
  obtain ⟨hIndex, h⟩ := bind_require_ok h
  obtain ⟨⟨⟩, hLM, h⟩ := bind_pureM_ok (legRequireMarket_pure _ _ _) h
  obtain ⟨side, hSide, h⟩ := SvmPeel.bind_pureM_ok h
  obtain ⟨rawB, hRaw, h⟩ := SvmPeel.bind_pureM_ok h
  obtain ⟨hOpen, h⟩ := bind_require_ok h
  obtain ⟨_, -, h⟩ := SvmPeel.bind_pureM_ok h -- victim side open interest
  obtain ⟨-, h⟩ := bind_require_ok h
  have hi : slotIdx.toNat < 8 := UInt64.lt_iff_toNat_lt.mp (of_decide_eq_true hIndex)
  obtain ⟨shortfall, sSettle, hSettle, h⟩ := (bind_ok_iff _ _ _ _ _).mp h
  obtain ⟨hKS, hStS⟩ := settle_keeps pf hi curSlot (mode == 0) (hSpIn.mono (by omega)) hSettle
  have hSpS : StackRoom sSettle 1952 := StackStep.room_after (need := 1952) (k := 56) hSpIn hStS
  unfold PortfolioHeader.get_capital Leg.get_lockedMm Leg.get_cachedMm Leg.get_posPnl at h
  svm_peel_ext_all h
  -- market pointer array: `stackAlloc 8` + one store
  obtain ⟨mktArr, sA, hA, h⟩ := (bind_ok_iff _ _ _ _ _).mp h
  obtain ⟨hAl1, hp1, hsp1⟩ := Stk.of_alloc (n := 8) (k := 8) (by decide) (hSpS.mono (by omega)) hA
  obtain ⟨u7, sB, hSt, h⟩ := (bind_ok_iff _ _ _ _ _).mp h
  have hStArr : Stk sSettle sB 8 :=
    (Stk.trans hAl1 (Stk.of_frameStore (k := 8) (by decide) (hp1 ▸ hSpS.2) hSt)).mono (by omega)
  have hSpB : StackRoom sB 1944 := StackStep.room_after (need := 1944) (k := 8) hSpS hStArr.2
  have mAB := (MPq.of_pres (SvmMetaPres.stackAlloc _) hA).trans (MPq.of_pres (SvmMetaPres.st64 _ _ _) hSt)
  let p := AccountView.dataPtr victim
  let close := liqRawClose shortfall (PortfolioHeader.read sSettle p).capital
    (Leg.read sSettle (legPtrAt p slotIdx)).lockedMm reqQty rawB
  suffices joined : ∃ context sFresh, Stk sSettle sFresh (48 + 192) ∧ MPq sB sFresh ∧
      liqPostFresh dex mkt victim liqTok mint vault tokProg (legPtrAt p slotIdx)
        (Leg.read sSettle (legPtrAt p slotIdx)).posPnl close (rawB - close) (PortfolioHeader.read sSettle p).capital
        (Leg.read sSettle (legPtrAt p slotIdx)).lockedMm (Leg.read sSettle (legPtrAt p slotIdx)).cachedMm shortfall
        mode side (liqTail dex mkt victim tokProg pid n shortfall mode side close curSlot mid context slotIdx) sFresh =
        .ok () sPost by
    obtain ⟨context, sFresh, hFr, hMPs, h⟩ := joined
    have hStAll : StackStep s sFresh 336 := StackStep.mono' (hIn.2.trans (hStS.trans hFr.2)) (by omega)
    have hSpF : StackRoom sFresh 64 := StackStep.room_after (need := 64) (k := 336) (hSp.mono (by omega)) hStAll
    simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, decide_eq_true_eq] at hOpen
    obtain ⟨lf, sFeeIn, sFee, hst, hmp, hrest⟩ :=
      liqPostFresh_split _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hSpF h
    have hMPs' := ((((MPq.of_pres mp_clock hClock).trans (MPq.of_pres (mp_settle _ _ _ _ _ _) hSettle)).trans
      mAB).trans hMPs).trans hmp
    exact ⟨dex, mkt, victim, liqTok, mint, vault, tokProg, slice, pid, mode, side, n, reqQty, rawB, slotIdx, curSlot,
      mid, shortfall, context, sIn, sSettle, sFresh, hParse, hn, hDMP, hMD, hPD, hVM, hKN, of_decide_eq_true hMode, hi,
      hOpen.1, UInt64.lt_iff_toNat_lt.mp hOpen.2, cr, hIn, hLoc, hSettle, hFr, hStAll,
      (LiqKeeps.of_stk pf hIn).trans (hKS.trans (LiqKeeps.of_stk pf hFr)), lf, sFeeIn, sFee, hst, hMPs', hrest⟩
  rcases ifRun h with ⟨_, h⟩ | ⟨_, h⟩ <;>
    (first
     | (obtain ⟨hCount, h⟩ := bind_require_ok h
        obtain ⟨_, h1, h⟩ := SvmPeel.bind_pureM_ok h
        obtain ⟨_, h2, h⟩ := SvmPeel.bind_pureM_ok h)
     | skip) <;>
    (rcases ifRun h with ⟨_, h⟩ | ⟨_, h⟩ <;> try obtain ⟨_, h3, h⟩ := SvmPeel.bind_pureM_ok h)
  all_goals
    obtain ⟨⟨trailStart, trailCount⟩, hTrail, h⟩ := SvmPeel.bind_pureM_ok h
    dsimp only at h
    obtain ⟨context, sC, hCtx, h⟩ := (bind_ok_iff _ _ _ _ _).mp h
    obtain ⟨hAl2, hp2, hsp2⟩ := Stk.of_alloc (n := 40) (k := 40) (by decide) (hSpB.mono (by omega)) hCtx
    have mC := MPq.of_pres (SvmMetaPres.stackAlloc _) hCtx
    have hc40 : context.toNat + 40 ≤ STACK_MEM_HI.toNat := hp2 ▸ hSpB.2
    iterate 5 fstore
    have hSpD : StackRoom _ 1904 := StackStep.room_after (need := 1904) (k := 40) hSpB hAl2.2
    obtain ⟨u13, sFresh, hFresh, h⟩ := (bind_ok_iff _ _ _ _ _).mp h
    obtain ⟨hlm, hls⟩ := checkAllLegsFreshLoop_stack _ _ _ 0 false (by simpa using hSpD.mono (by omega)) hFresh
    have hLoop : Stk _ sFresh 192 := ⟨hlm, by simpa using hls⟩
    exact ⟨context, sFresh, ((hStArr.trans hAl2).trans hLoop).mono (by omega),
      mC.trans (MPq.of_pres (mp_cafl _ _ _ _ _ 0 rfl) hFresh), h⟩

section Bundle

variable {c : Chain} {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray} {progId : Pubkey}

private theorem ownedMagic_cpi {k : Nat} {b : TxSlotBundle c metas signers ix progId k} {hCpi : VerifyCpiHandler}
    {i : Fin k} {sz : UInt64} {magic : UInt32} {err : UInt64} {s : SvmState}
    (nd : b.nonDup i = true) (hsz : 4 ≤ sz.toNat)
    (h : checkOwnedMagic (b.slotPtr i.val) b.progIdPtr sz magic err (b.sPreCpi hCpi) = .ok () s) :
    s = b.sPreCpi hCpi ∧ ∃ a, c.accts (b.key i) = some a ∧ a.owner = progId ∧ a.data.size = sz.toNat ∧
      byteArrayReadU32 a.data 0 = magic ∧ SpanValid (b.dataPtr i.val) sz := by
  obtain ⟨ho, hl, hm, rfl⟩ := TypedTradeWire1.dmp_checkOwnedMagic_ok h
  have hp : readPubkey (b.sPreCpi hCpi) b.progIdPtr = progId :=
    (b.sPreCpi_readPubkey hCpi _).trans b.lift_progId
  exact ⟨rfl, b.unpack_owned_magic_slot_of_agree (s := b.sPreCpi hCpi) nd hsz (fun _ _ => rfl) (ho.trans hp) hl hm⟩

private theorem writable_cpi {k : Nat} {b : TxSlotBundle c metas signers ix progId k} {hCpi : VerifyCpiHandler}
    {i : Fin k} {err : UInt64} {s : SvmState} (nd : b.nonDup i = true)
    (h : requireWritable (b.slotPtr i.val) err (b.sPreCpi hCpi) = .ok () s) :
    metaIsWritable metas (b.key i) = true ∧ s = b.sPreCpi hCpi :=
  b.unpack_requireWritable_meta_of_eq nd rfl h

/-- Bundle frames of `handleLiquidate`'s base accounts (`unpack` and the `checkDexMarketPortfolio` guard). -/
private theorem liq_bundle_frames (hB : AgaveTxBounds c metas signers ix) (hCpi : VerifyCpiHandler)
    {dex mkt victim liqTok mint vault tokProg : AccountView} {slice : LeanSVM.ByteSlice} {pid : Ptr}
    (hUnp : LiquidateBaseAccs.unpack ACC_MEM_LO (serializeTxWithCpi c metas signers ix progId hCpi) =
      .ok (dex, mkt, victim, liqTok, mint, vault, tokProg, slice, pid)
        (serializeTxWithCpi c metas signers ix progId hCpi))
    (hDMP : checkDMP dex mkt victim pid (serializeTxWithCpi c metas signers ix progId hCpi) =
      .ok () (serializeTxWithCpi c metas signers ix progId hCpi)) :
    ∃ b : TxSlotBundle c metas signers ix progId 7, (∀ i, b.nonDup i = true) ∧
      dex = b.slotPtr 0 ∧ mkt = b.slotPtr 1 ∧ victim = b.slotPtr 2 ∧ liqTok = b.slotPtr 3 ∧
      mint = b.slotPtr 4 ∧ vault = b.slotPtr 5 ∧ tokProg = b.slotPtr 6 ∧ pid = b.progIdPtr ∧
      PFrame (AccountView.dataPtr dex) (AccountView.dataPtr mkt) (AccountView.dataPtr victim) ∧
      metaIsWritable metas (b.key 0) = true ∧ metaIsWritable metas (b.key 1) = true ∧
      metaIsWritable metas (b.key 2) = true ∧
      (∃ a, c.accts (b.key 0) = some a ∧ a.owner = progId ∧ a.data.size = Dex.size.toNat ∧
        byteArrayReadU32 a.data 0 = MAGIC_DEX) ∧
      (∃ a, c.accts (b.key 1) = some a ∧ a.owner = progId ∧ a.data.size = Market.size.toNat ∧
        byteArrayReadU32 a.data 0 = MAGIC_MARKET) ∧
      (∃ a, c.accts (b.key 2) = some a ∧ a.owner = progId ∧ a.data.size = PflOff.size.toNat ∧
        byteArrayReadU32 a.data 0 = MAGIC_PORTFOLIO) := by
  unfold LiquidateBaseAccs.unpack at hUnp
  obtain ⟨⟨a0, a1, a2, a3, a4, a5, a6, ixS, pid'⟩, s1, hk, h2⟩ := (bind_ok_iff _ _ _ _ _).mp hUnp
  obtain ⟨⟨⟩, -⟩ := (pure_ok_iff _ _ _ _).mp h2
  have hv := validSerializedInput_of_mem_eq (s1 := serializeTx c metas signers ix progId)
    (s2 := serializeTxWithCpi c metas signers ix progId hCpi) rfl
    (serializeTx_valid_input_of_bounds c metas signers ix progId hB)
  obtain ⟨rfl, hL, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, m0, m1, m2, m3, m4, m5, m6⟩ :=
    hv.parseStrict7_ok hk
  have hLm : 7 ≤ metas.length := txAccSpecs_length .. ▸ hL
  let b : TxSlotBundle c metas signers ix progId 7 := mkStrictBundle hB hLm fun i => by
    rcases i with ⟨_ | _ | _ | _ | _ | _ | _ | n, hn⟩ <;> first | assumption | omega
  have hnd : ∀ i, b.nonDup i = true := fun _ => rfl
  unfold checkDMP at hDMP
  obtain ⟨_, sa, hw0, h⟩ := (bind_ok_iff _ _ _ _ _).mp hDMP
  obtain ⟨W0, rfl⟩ := writable_cpi (hnd 0) hw0
  obtain ⟨_, sb, hw1, h⟩ := (bind_ok_iff _ _ _ _ _).mp h
  obtain ⟨W1, rfl⟩ := writable_cpi (hnd 1) hw1
  obtain ⟨_, sc, hw2, h⟩ := (bind_ok_iff _ _ _ _ _).mp h
  obtain ⟨W2, rfl⟩ := writable_cpi (hnd 2) hw2
  obtain ⟨_, sd, ho0, h⟩ := (bind_ok_iff _ _ _ _ _).mp h
  obtain ⟨rfl, aD, hGD, hOD, hSD, hMgD, dspan⟩ := ownedMagic_cpi (hnd 0) (by decide) ho0
  obtain ⟨_, se, ho1, h⟩ := (bind_ok_iff _ _ _ _ _).mp h
  obtain ⟨rfl, aM, hGM, hOM, hSM, hMgM, mspan⟩ := ownedMagic_cpi (hnd 1) (by decide) ho1
  obtain ⟨-, aF, hGF, hOF, hSF, hMgF, fspan⟩ := ownedMagic_cpi (hnd 2) (by decide) h
  have acct : ∀ (i : Fin 7) (a : ChainAcct), c.accts (b.key i) = some a → b.acct i = a := fun i a ha => by
    rw [TxSlotBundle.acct, Chain.acctOrEmpty, ha]
  have ds : Dex.size.toNat ≤ (b.acct 0).data.size := Nat.le_of_eq (by rw [acct 0 aD hGD, hSD])
  have ms : Market.size.toNat ≤ (b.acct 1).data.size := Nat.le_of_eq (by rw [acct 1 aM hGM, hSM])
  have fs : PflOff.size.toNat ≤ (b.acct 2).data.size := Nat.le_of_eq (by rw [acct 2 aF hGF, hSF])
  exact ⟨b, hnd, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
    ⟨dspan, mspan, fspan,
      b.lift_disj_data (i := 0) (j := 1) (by decide) (hnd 0) (hnd 1) ds ms,
      b.lift_disj_data (i := 0) (j := 2) (by decide) (hnd 0) (hnd 2) ds fs,
      b.lift_disj_data (i := 1) (j := 2) (by decide) (hnd 1) (hnd 2) ms fs⟩,
    W0, W1, W2, ⟨aD, hGD, hOD, hSD, hMgD⟩, ⟨aM, hGM, hOM, hSM, hMgM⟩, ⟨aF, hGF, hOF, hSF, hMgF⟩⟩

theorem keyPtr_read_cpi {k : Nat} (b : TxSlotBundle c metas signers ix progId k) (hCpi : VerifyCpiHandler)
    {i : Fin k} (hnd : b.nonDup i = true) :
    readPubkey (serializeTxWithCpi c metas signers ix progId hCpi) (AccountView.keyPtr (b.slotPtr i.val)) =
      b.key i :=
  (b.sPreCpi_readPubkey hCpi _).trans (b.lift_read_keyPtr hnd)

/-- The vault / mint guard decoded: the mint and vault keys are the `Dex`'s `quoteMint` / `vaultPda`. -/
private theorem checkVault_keys {d : Ptr} {mint vault tok : AccountView} {s s' : SvmState}
    (h : checkDexVaultAndMint d mint vault tok s = .ok () s') :
    accKey s mint = (Dex.read s d).quoteMint ∧ accKey s vault = (Dex.read s d).vaultPda := by
  unfold checkDexVaultAndMint at h
  svm_symexec h using [@AccountView.requireNonDup, Percolator.Core.Kernels.checkTokenProg]
  exact ⟨by simpa only [accKey, Dex.read, Dex.ptr_quoteMint] using hkey,
    by simpa only [accKey, Dex.read, Dex.ptr_vaultPda] using hkey_1⟩

/-- **`liq_prefix_settle_fresh_preserves`** (bundle level).  A successful `handleLiquidate` on
    `serializeTxWithCpi` decomposes through the prefix, victim settle and freshness loop with:
    * the seven base accounts are the non-duplicate slots `0..6` of a `TxSlotBundle`, the first three are writable,
      program-owned and exactly `Dex`/`Market`/portfolio sized, and form a `PFrame`;
    * the mint / vault guard identifies `accKey mint = Dex.quoteMint` and `accKey vault = Dex.vaultPda`;
    * `LiqPrefix`: prefix reads only touch stack (`Stk s sIn 40`), the settle call, `Stk sSettle sFresh 240`, the
      explicit total `StackStep s sFresh 336`, `LiqKeeps` (`MktGlobalInv`, `DexBucketsConserved`, authority keys,
      `PflMmExactRead` and the `PflFoot` write footprint), and the fee and tail runs. -/
theorem liq_prefix_settle_fresh_preserves (hB : AgaveTxBounds c metas signers ix) (hCpi : VerifyCpiHandler)
    {sPost : SvmState}
    (h : handleLiquidate ACC_MEM_LO (serializeTxWithCpi c metas signers ix progId hCpi) = .ok () sPost) :
    ∃ (b : TxSlotBundle c metas signers ix progId 7) (slice : LeanSVM.ByteSlice)
      (mode side : UInt8) (n reqQty rawB slotIdx curSlot mid shortfall freshCtx : UInt64)
      (sIn sSettle sFresh : SvmState),
      (∀ i, b.nonDup i = true) ∧
      PFrame (b.dataPtr 0) (b.dataPtr 1) (b.dataPtr 2) ∧
      metaIsWritable metas (b.key 0) = true ∧ metaIsWritable metas (b.key 1) = true ∧
      metaIsWritable metas (b.key 2) = true ∧
      (∃ a, c.accts (b.key 0) = some a ∧ a.owner = progId ∧ a.data.size = Dex.size.toNat ∧
        byteArrayReadU32 a.data 0 = MAGIC_DEX) ∧
      (∃ a, c.accts (b.key 1) = some a ∧ a.owner = progId ∧ a.data.size = Market.size.toNat ∧
        byteArrayReadU32 a.data 0 = MAGIC_MARKET) ∧
      (∃ a, c.accts (b.key 2) = some a ∧ a.owner = progId ∧ a.data.size = PflOff.size.toNat ∧
        byteArrayReadU32 a.data 0 = MAGIC_PORTFOLIO) ∧
      (Market.read (serializeTxWithCpi c metas signers ix progId hCpi) (b.dataPtr 1)).dex = b.key 0 ∧
      (PortfolioHeader.read (serializeTxWithCpi c metas signers ix progId hCpi) (b.dataPtr 2)).dex = b.key 0 ∧
      b.key 3 ≠ b.key 5 ∧
      accKey (serializeTxWithCpi c metas signers ix progId hCpi) (b.slotPtr 4) =
        (Dex.read (serializeTxWithCpi c metas signers ix progId hCpi) (b.dataPtr 0)).quoteMint ∧
      accKey (serializeTxWithCpi c metas signers ix progId hCpi) (b.slotPtr 5) =
        (Dex.read (serializeTxWithCpi c metas signers ix progId hCpi) (b.dataPtr 0)).vaultPda ∧
      LiqPrefix ACC_MEM_LO (serializeTxWithCpi c metas signers ix progId hCpi) sPost
        (b.slotPtr 0) (b.slotPtr 1) (b.slotPtr 2) (b.slotPtr 3) (b.slotPtr 4) (b.slotPtr 5) (b.slotPtr 6)
        slice b.progIdPtr mode side n reqQty rawB slotIdx curSlot mid shortfall freshCtx sIn sSettle sFresh := by
  have hSp := TypedCommitAndSplBridge.serializeTxWithCpi_stackRoom c metas signers ix progId hCpi (k := 2048) (by omega)
  obtain ⟨dex, mkt, victim, liqTok, mint, vault, tokProg, slice, pid, mode, side, n, reqQty, rawB, slotIdx,
    curSlot, mid, shortfall, freshCtx, sIn, sSettle, sFresh, hPre⟩ := liq_prefix_state hSp
      (fun _ _ _ _ _ _ _ _ _ hU hD => (liq_bundle_frames hB hCpi hU hD).choose_spec.2.2.2.2.2.2.2.2.2.1) h
  obtain ⟨hU, -, hD, hMD, hPD, hVM, hKN, -⟩ := id hPre
  obtain ⟨b, hnd, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, pf, W0, W1, W2, o0, o1, o2⟩ := liq_bundle_frames hB hCpi hU hD
  obtain ⟨hm, hv⟩ := checkVault_keys hVM
  have k (i : Fin 7) := keyPtr_read_cpi b hCpi (hnd i)
  have kN := ((requireKeyNe_ok_iff ..).mp hKN).1
  exact ⟨b, slice, mode, side, n, reqQty, rawB, slotIdx, curSlot, mid, shortfall, freshCtx, sIn, sSettle, sFresh,
    hnd, pf, W0, W1, W2, o0, o1, o2, ((Market.require_dex_ok_iff ..).mp hMD).1.trans (k 0),
    ((PortfolioHeader.require_dex_ok_iff ..).mp hPD).1.trans (k 0), fun e => kN ((k 3).trans (e.trans (k 5).symm)),
    hm, hv, hPre⟩

/-- **Footprint → dirty slots.**  Everything the liquidation phases may write in the victim-side accounts
    (`PflFoot` of `Dex`, `Market`, victim portfolio) lies in the data regions of bundle slots `0, 1, 2`; in
    particular it is disjoint from the data region of slot `5` (the vault) — the shape consumed by
    `commitTx_untouched_of_memStackOr`. -/
theorem pflFoot_inDirty (b : TxSlotBundle c metas signers ix progId 7) (hnd : ∀ i, b.nonDup i = true)
    (pf : PFrame (b.dataPtr 0) (b.dataPtr 1) (b.dataPtr 2))
    (ds : Dex.size.toNat ≤ (b.acct 0).data.size) (ms : Market.size.toNat ≤ (b.acct 1).data.size)
    (fs : PflOff.size.toNat ≤ (b.acct 2).data.size) {x : Ptr}
    (hx : PflFoot (b.dataPtr 0) (b.dataPtr 1) (b.dataPtr 2) x) : b.inDirtyDataSlots [0, 1, 2] x := by
  have key (i : Fin 7) (sz : UInt64) (hi : i.val ∈ [0, 1, 2]) (hs : sz.toNat ≤ (b.acct i).data.size)
      (h : inSpan (b.dataPtr i.val) sz x) : b.inDirtyDataSlots [0, 1, 2] x := by
    unfold inSpan at h
    exact ⟨i, hi, hnd i, show _ ∧ _ by omega⟩
  rcases hx with h | h | h
  · exact key 0 _ (by decide) ds (inFieldSpans_inSpan pf.vd (by decide) h)
  · exact key 1 _ (by decide) ms (inFieldSpans_inSpan pf.vm (by decide) h)
  · exact key 2 _ (by decide) fs h

/-- **Stack room at the fee CPI.**  After prefix / settle / freshness loop (`336` bytes) and the pre-fee reads
    (`56` bytes), a `449 + 336 + 56` byte entry budget leaves the `449` bytes the vault-signed SPL transfer
    needs (`VaultXfer.hSpLo`), and `stackSp` stays below `STACK_MEM_HI`. -/
theorem liq_fee_sp_bounds {s sFresh sFeeIn sD : SvmState} (hSp : StackRoom s (336 + 56 + 449))
    (h1 : StackStep s sFresh 336) (h2 : StepOK sFresh sFeeIn 56) (h3 : sD.stackSp = sFeeIn.stackSp) :
    449 ≤ sD.stackSp.toNat ∧ sD.stackSp.toNat ≤ STACK_MEM_HI.toNat := by
  have hR : StackRoom sFeeIn 449 := StackStep.room_after (k := 336 + 56) hSp (h1.trans h2.1)
  exact hR.of_sp_eq h3

end Bundle

/-- Conclusion of the mode dispatch: mode `1` is the takeover (`Mode1Concl`, both portfolios), any other mode is
    the ADL / wind-down phase (`LiqKeeps` of the victim). -/
def TailConcl (d m p : Ptr) (tokProg : AccountView) (mode : UInt8) (sFee sPost : SvmState) : Prop :=
  (mode = 1 → Mode1Concl d m p tokProg sFee sPost) ∧ (mode ≠ 1 → LiqKeeps d m p sFee sPost)

/-- **`liqTail_preserves`**: the whole post-fee mode dispatch of `handleLiquidate` (Phase 3 `mode0Phase` for
    `mode ≠ 1`, the takeover `mode1` otherwise) preserves `MktGlobalInv`, `DexBucketsConserved`, the market
    authority keys and `PflMmExactRead` of the victim (and of the taker when `mode = 1`), writing only inside the
    `PflFoot` footprint of the victim (and of the taker). -/
theorem liqTail_preserves {d m p : Ptr} (pf : PFrame d m p) {slotIdx : UInt64} (hi : slotIdx.toNat < 8)
    (dex mkt pfl tokProg : AccountView) (progId : Ptr) (n shortfall : UInt64) (mode side : UInt8)
    (rawClose curSlot mid freshCtx : UInt64) {sFee sPost : SvmState}
    (hd : AccountView.dataPtr dex = d) (hm : AccountView.dataPtr mkt = m) (hp : AccountView.dataPtr pfl = p)
    (hSp : StackRoom sFee (56 + 40 + 320 + 40))
    (hTk : mode = 1 → ∀ lq lo : AccountView, AccountView.nextCursor tokProg sFee = .ok lq sFee →
      AccountView.nextCursor lq sFee = .ok lo sFee → TakerGuards dex pfl lq lo progId sFee →
      TakerFrame d m p (AccountView.dataPtr lq) (AccountView.keyPtr mkt) sFee)
    (h : liqTail dex mkt pfl tokProg progId n shortfall mode side rawClose curSlot mid freshCtx slotIdx sFee =
      .ok () sPost) :
    TailConcl d m p tokProg mode sFee sPost := by
  by_cases hmode : mode = 1
  · subst hmode
    exact ⟨fun _ => liq_mode1_phase_preserves pf hi dex mkt pfl tokProg progId n shortfall side rawClose curSlot
      mid freshCtx hd hm hp hSp (hTk rfl) h, fun hne => absurd rfl hne⟩
  · refine ⟨fun he => absurd he hmode, fun _ => ?_⟩
    rw [liqTail_mode0 dex mkt pfl tokProg progId n shortfall mode side rawClose curSlot mid freshCtx slotIdx hmode,
      hm, hp] at h
    exact liq_mode0_phase_preserves pf hi side rawClose curSlot (hSp.mono (by omega)) h

end Percolator.Verify.TypedLiqMode1
