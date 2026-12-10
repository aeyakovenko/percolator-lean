/- Liquidation prefix frames and mode-1 takeover invariants. -/
import LeanSVM.Verify.AccountFrameAuto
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

/-- `verifyLegMktFresh` as a `svm_symexec` rule: a stack-only step of at most `24` bytes (`40` when `rl`). -/
private theorem vlmf_r {p lp fc cs : UInt64} {rl : Bool} {s s' : SvmState} (hSp : StackRoom s (if rl then 40 else 24))
    (h : verifyLegMktFresh p lp fc cs rl s = .ok () s') :
    StackStep s s' (if rl then 40 else 24) ∧ MemStackOr s s' (fun _ => False) :=
  have hv := verifyLegMktFresh_spec _ _ _ _ _ _ _ hSp h
  ⟨hv.2, MemStackOr.of_stack_writes _ hv.1⟩

/-- Each remaining leg writes only to the stack and consumes at most 24 bytes, or 40 for an IM check. -/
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

theorem getClockSlot_stk {r : UInt64} {s s' : SvmState} (hSp : StackRoom s 41)
    (h : Percolator.Core.Kernels.getClockSlot s = .ok r s') :
    MemStackOr s s' (fun _ => False) ∧ StackStep s s' 40 ∧ r = s.slot :=
  have ⟨hr, hs⟩ := TypedTradeWire3.getClockSlot_stepB hSp h
  ⟨HandlerAuto.MemBelowSpOr.to_memStackOr hs.2.1 hSp.2, hs.1, hr⟩

/-- The three leading account checks are shared with the other portfolio instructions. -/
def checkDMP (dex mkt pfl : AccountView) (progId : Ptr) : SolanaM Unit :=
  TypedTradeWire1.DMPChecks dex mkt pfl progId

private local instance {a b e : Ptr} : SvmPeel.PureOp (requireKeyEq a b e) := ⟨PureM.requireKeyEq _ _ _⟩
private local instance {a : AccountView} {o : UInt64} : SvmPeel.PureOp (AccountView.readDataU32 a o) :=
  ⟨PureM.readDataU32 _ _⟩

local macro "pure_op" : tactic =>
  `(tactic| repeat' first | exact SvmPeel.PureOp.pureM | with_reducible refine PureM.bind ?_ fun _ => ?_)

theorem checkDMP_pure (dex mkt pfl : AccountView) (progId : Ptr) : PureM (checkDMP dex mkt pfl progId) := by
  unfold checkDMP TypedTradeWire1.DMPChecks checkOwnedMagic checkOwned checkMagic
  pure_op

theorem requireDexM_pure (m k : Ptr) (e : UInt64) : PureM (Market.require_dex m k e) := by
  unfold Market.require_dex
  pure_op

theorem requireDexP_pure (m k : Ptr) (e : UInt64) : PureM (PortfolioHeader.require_dex m k e) := by
  unfold PortfolioHeader.require_dex
  pure_op

theorem vaultMint_pure (d : Ptr) (mint vault tokProg : AccountView) :
    PureM (checkDexVaultAndMint d mint vault tokProg) := by
  unfold checkDexVaultAndMint Percolator.Core.Kernels.checkTokenProg
  pure_op

theorem oracleFresh_pure (m : Ptr) (c : UInt64) : PureM (checkOracleFresh m c) := by
  unfold checkOracleFresh
  pure_op

theorem legRequireMarket_pure (lp k : Ptr) (e : UInt64) : PureM (Leg.require_market lp k e) := by
  unfold Leg.require_market
  pure_op

theorem loadOptU8_pure (a b c : UInt64) : PureM (loadOptU8 a b c) := by
  unfold loadOptU8
  pure_op

theorem loadOptU64_pure (a b c : UInt64) : PureM (loadOptU64 a b c) := by
  unfold loadOptU64
  pure_op

theorem liqUnpack_pure (input : Ptr) : PureM (LiquidateBaseAccs.unpack input) := by
  unfold LiquidateBaseAccs.unpack
  pure_op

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
  refine ⟨?_, ((TypedTradeWire1.settle_idk pf hi curSlot ab).run (fun _ => hSp) h).1⟩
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
    (hc : c.toNat + k ≤ STACK_MEM_HI.toNat) (h : storeU64 c off v s = .ok () s') : Stk s s' 0 :=
  ⟨storeU64_stackBuf hc hoff h, StackStep.of_sp_eq 0 (storeU64_sp h)⟩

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
  iterate 6 obtain ⟨⟨⟩, guard, h⟩ := SvmPeel.bind_pureM_ok h
  obtain ⟨dexGuard, h⟩ := bind_pureM_unit_ok (requireDexP_pure _ _ _) h
  obtain ⟨owner, h⟩ := bind_pureM_unit_ok (PureM.requireKeyEq _ _ _) h
  refine ⟨of_decide_eq_true hN, lq, lo, hlq, hlo, ?_, ?_⟩
  · unfold TakerGuards
    repeat' apply And.intro
    all_goals assumption
  by_cases hl : (side == SIDE_LONG) = true
  all_goals
    simp only [hl, Bool.false_eq_true, ↓reduceIte] at h
    exact ⟨_, SvmPeel.bind_loadU64_ok h⟩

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

private theorem fresh_context {s t : SvmState} (room : StackRoom s 232)
    {pid arr start count pfl slot : Ptr} {k : Ptr → SolanaM Unit}
    (run : (do
      let ctx ← stackAlloc 40
      storeU64 ctx 0 pid
      storeU64 ctx 8 arr
      storeU64 ctx 16 1
      storeU64 ctx 24 start
      storeU64 ctx 32 count
      checkAllLegsFreshLoop pfl ctx slot 0 false
      k ctx) s = .ok () t) :
    ∃ ctx u, Stk s u 232 ∧ MPq s u ∧ k ctx u = .ok () t := by
  svm_symexec run
  have fit : ctx.toNat + 40 ≤ STACK_MEM_HI.toNat := by
    have := room.2
    omega
  svm_step_compose => setup
  have frame : MemStackOr s s₆ (fun _ => False) := by svm_frame_close
  have metadata : MPq s s₆ := by
    subst s₆ s₅ s₄ s₃ s₂ s₁
    exact ⟨rfl, rfl⟩
  obtain ⟨_, u, loop, rest⟩ := (bind_ok_iff ..).mp run
  have ⟨mem, step⟩ := checkAllLegsFreshLoop_stack _ _ _ 0 false (setup.room_of_le room (by decide)) loop
  have metadata' := MPq.of_pres (mp_cafl _ _ _ _ _ 0 rfl) loop
  have before : StackStep s s₆ 40 := setup.stack
  have after : StackStep s₆ u 192 := by simpa using step
  have budget := before.trans after
  exact ⟨ctx, u, ⟨frame.trans_same mem, budget⟩, metadata.trans metadata', rest⟩

/-- The tracked peel of `handleLiquidate` up to the mode dispatch, from any entry state framing the base accounts. -/
theorem liq_prefix_state {input : Ptr} {s sPost : SvmState} (hSp : StackRoom s 2048)
    (hPF : ∀ (dex mkt victim liqTok mint vault tokProg : AccountView) (slice : LeanSVM.ByteSlice) (pid : Ptr),
      LiquidateBaseAccs.unpack input s = .ok (dex, mkt, victim, liqTok, mint, vault, tokProg, slice, pid) s →
      checkDMP dex mkt victim pid s = .ok () s →
      Market.require_dex (AccountView.dataPtr mkt) (AccountView.keyPtr dex) PErr.dexMismatch s = .ok () s →
      PortfolioHeader.require_dex (AccountView.dataPtr victim) (AccountView.keyPtr dex) PErr.dexMismatch s = .ok () s →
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
  obtain ⟨⟨⟩, hMD, h⟩ := bind_pureM_ok (requireDexM_pure _ _ _) h
  obtain ⟨⟨⟩, hPD, h⟩ := bind_pureM_ok (requireDexP_pure _ _ _) h
  have pf := hPF dex mkt victim liqTok mint vault tokProg slice pid hParse hDMP hMD hPD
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
  rcases ifRun h with ⟨_, h⟩ | ⟨_, h⟩
  all_goals
    try
      obtain ⟨_, h⟩ := bind_require_ok h
      iterate 2 obtain ⟨_, _, h⟩ := SvmPeel.bind_pureM_ok h
    rcases ifRun h with ⟨_, h⟩ | ⟨_, h⟩ <;> try obtain ⟨_, _, h⟩ := SvmPeel.bind_pureM_ok h
  all_goals
    obtain ⟨⟨trailStart, trailCount⟩, hTrail, h⟩ := SvmPeel.bind_pureM_ok h
    dsimp only at h
    obtain ⟨ctx, u, step, metadata, tail⟩ := fresh_context (hSpB.mono (by omega)) h
    exact ⟨ctx, u, Stk.trans (k1 := 8) (k2 := 232) hStArr step, metadata, tail⟩

section Bundle

variable {c : Chain} {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray} {progId : Pubkey}

local notation "preCpi" => serializeTxWithCpi c metas signers ix progId

/-- Recover the shared dex/market/portfolio context from the seven strict liquidation slots. -/
theorem liquidation_accounts (hB : AgaveTxBounds c metas signers ix) (hCpi : VerifyCpiHandler)
    {dex mkt pfl token mint vault spl : AccountView} {slice : LeanSVM.ByteSlice} {pid : Ptr}
    (unpack : LiquidateBaseAccs.unpack ACC_MEM_LO (preCpi hCpi) =
      .ok (dex, mkt, pfl, token, mint, vault, spl, slice, pid) (preCpi hCpi))
    (checks : checkDMP dex mkt pfl pid (preCpi hCpi) = .ok () (preCpi hCpi))
    (md : Market.require_dex (AccountView.dataPtr mkt) (AccountView.keyPtr dex) PErr.dexMismatch
      (preCpi hCpi) = .ok () (preCpi hCpi))
    (pd : PortfolioHeader.require_dex (AccountView.dataPtr pfl) (AccountView.keyPtr dex) PErr.dexMismatch
      (preCpi hCpi) = .ok () (preCpi hCpi)) :
    ∃ (b : TxSlotBundle c metas signers ix progId 7) (u : TypedTradeWire1.DMPCtx c metas signers ix progId),
      PFrame (AccountView.dataPtr dex) (AccountView.dataPtr mkt) (AccountView.dataPtr pfl) ∧
      (∀ i, b.nonDup i = true) ∧ dex = b.slotPtr 0 ∧ mkt = b.slotPtr 1 ∧ pfl = b.slotPtr 2 ∧
      token = b.slotPtr 3 ∧ mint = b.slotPtr 4 ∧ vault = b.slotPtr 5 ∧ spl = b.slotPtr 6 ∧ pid = b.progIdPtr ∧
      c.accts (b.key 0) = some u.oD := by
  have hv : ValidSerializedInput (preCpi hCpi) ACC_MEM_LO (txAccSpecs c metas signers) (UInt64.ofNat ix.size) :=
    serializeTxWithCpi_valid_input_of_bounds c metas signers ix progId hCpi hB
  unfold LiquidateBaseAccs.unpack unpack7 at unpack
  svm_peel_prefix unpack with hv
  simp only [pure_ok_iff, Prod.mk.injEq] at unpack
  obtain ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, _, rfl⟩, _⟩ := unpack
  let b := mkStrictBundle (progId := progId) hB (show 7 ≤ metas.length by rwa [txAccSpecs_length] at h_count)
    fun i => by
      apply nonDup_of_marker_on_validInput hv
      rcases i with ⟨_ | _ | _ | _ | _ | _ | _ | j, bound⟩ <;> first | assumption | omega
  have parse : DexMarketPortfolioAccs.unpack ACC_MEM_LO (b.sPreCpi hCpi) =
      .ok (b.slotPtr 0, b.slotPtr 1, b.slotPtr 2, TxBuilderAuto.ixSlice b, b.progIdPtr) (b.sPreCpi hCpi) := by
    have p3 : Input.parse3 ACC_MEM_LO (b.sPreCpi hCpi) = .ok
        (b.slotPtr 0, b.slotPtr 1, b.slotPtr 2, TxBuilderAuto.ixSlice b, b.progIdPtr) (b.sPreCpi hCpi) :=
      hv.parse3_valid (by omega)
    have guard (i : Nat) (hm : (b.sPreCpi hCpi).mem (b.slotPtr i) = ABI.nonDupMarker) :=
      (AccountView.requireNonDup_ok_iff (b.slotPtr i) PErr.aliasedAccounts _ _).mpr ⟨hm, rfl⟩
    simp only [DexMarketPortfolioAccs.unpack, unpack3, Input.parseStrict3, Bind.bind, SolanaM.bind,
      p3, guard 0 h_nd_0, guard 1 h_nd_1, guard 2 h_nd_2]
    rfl
  obtain ⟨u, _, _, _, _, _, _, _, _⟩ := TypedTradeWire1.dmp_prefix hCpi hB parse checks md pd
  exact ⟨b, u, u.pf, fun _ => rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, u.hD⟩

theorem keyPtr_read_cpi {k : Nat} (b : TxSlotBundle c metas signers ix progId k) (hCpi : VerifyCpiHandler)
    {i : Fin k} (hnd : b.nonDup i = true) :
    readPubkey (serializeTxWithCpi c metas signers ix progId hCpi) (AccountView.keyPtr (b.slotPtr i.val)) =
      b.key i :=
  (b.sPreCpi_readPubkey hCpi _).trans (b.lift_read_keyPtr hnd)

/-- The verified three-account footprint embeds into the seven-slot liquidation bundle. -/
theorem pflFoot_inDirty (b : TxSlotBundle c metas signers ix progId 7) (nd : ∀ i, b.nonDup i = true)
    (accounts : TypedTradeWire1.DMPCtx c metas signers ix progId) {x : Ptr}
    (written : PflFoot (b.dataPtr 0) (b.dataPtr 1) (b.dataPtr 2) x) : b.inDirtyDataSlots [0, 1, 2] x := by
  obtain ⟨i, mem, _, span⟩ := TypedTradeWire1.dmp_foot_dirty accounts written
  let j : Fin 7 := ⟨i.val, Nat.lt_trans i.isLt (by decide)⟩
  exact ⟨j, mem, nd j, span⟩

end Bundle

end Percolator.Verify.TypedLiqMode1
