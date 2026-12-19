import LeanSVM.Verify.ExitInput
import LeanSVM.Verify.StrictInput
import LeanSVM.Verify.HandlerCertified
import Percolator.Verify.TypedCertifiedPercolatorVault
import Percolator.Verify.TypedVaultCpiForward
import Percolator.Verify.PromiseInsBufWithdrawFwd
import LeanSVM.Verify.ExitViewAuto
import LeanSVM.Verify.CheckedDispatch
import LeanSVM.Verify.Token2022Specs
import Percolator.Verify.PromiseVaultDelayedExitFwd

/-!
Full and partial WithdrawVault burns through conditional classic SPL settlement (#200, #203).
The general reduction isolates the fresh-leg scan and live-spot check. Both are discharged on
idle portfolios. The payout is the smaller of the live and queued pro rata amounts.
-/
set_option autoImplicit false
namespace Percolator.Verify.PromiseVaultPayFwd

open LeanSVM LeanSVM.Verify MathSpecs TxForward
open LeanSVM.Verify.ExitViewAuto
open Percolator.PercolatorVault
open LeanSVM.Verify.CheckedDispatch (bind_ok)
open LeanSVM.AccountView (dataPtr keyPtr ownerPtr)
open Percolator.Verify.PromiseInsBufWithdrawFwd (proRata fit stage stage_forward)
open Percolator.Verify.AbstractInsuranceSpecs.Kit (CoreAccountTable)
open Percolator.Verify.PromiseVaultDelayedExitFwd (scan_idle CtxAt fwd_ctx)

variable {s u : SvmState} {i : Ptr} {specs : List SerializedAccSpec} {width : UInt64}

structure Clock (before after : SvmState) : Prop where
  slot : after.slot = before.slot
  unix : after.unixTimestamp = before.unixTimestamp
  aligned : after.stackSp.toNat % 8 = 0

private theorem context_forward {α : Type} {base : SvmState} (start key count : Ptr) (room : StackRoom base 1825)
    (sp : s.stackSp = base.stackSp - 40) (clk : s.slot = base.slot ∧ s.unixTimestamp = base.unixTimestamp)
    (al : base.stackSp.toNat % 8 = 0) :
    ∃ t, StackRoom t 1761 ∧ Clock base t ∧ CtxAt t t.stackSp start key count ∧ MemStackOr s t (fun _ => False) ∧
      ∀ k : Ptr → SolanaM α, (do
        let m ← stackAlloc 24
        storeU64 m 0 start
        storeU64 m 8 key
        storeU64 m 16 count
        k m) s = k t.stackSp t := by
  obtain ⟨m, t, ok, ctx⟩ := fwd_ctx (k := (pure : Ptr → SolanaM Ptr)) (W := fun _ => False)
    (Q := fun m t => CtxAt t m start key count) (x := start) (y := key) (z := count)
    (room.mono (by decide)) sp (fun _ _ _ _ h _ => ⟨_, _, fwd_pure _ _, h⟩)
  have run := ok.run
  cases run
  have lo := room.1
  have hi := room.2
  have low : s.stackSp.toNat = base.stackSp.toNat - 40 :=
    sp ▸ u64_sub_toNat_noWrap (show 40 ≤ base.stackSp.toNat by omega)
  have pos : (s.stackSp - 24).toNat = s.stackSp.toNat - 24 :=
    u64_sub_toNat_noWrap (show 24 ≤ s.stackSp.toNat by omega)
  refine ⟨_, ?_, ?_, ctx, ok.mem, fun _ => rfl⟩
  · exact ⟨show 1761 ≤ (s.stackSp - 24).toNat by omega, show (s.stackSp - 24).toNat ≤ STACK_MEM_HI.toNat by omega⟩
  · exact ⟨clk.1, clk.2, show (s.stackSp - 24).toNat % 8 = 0 by omega⟩

private theorem word (t : SvmState) (ptr off val : UInt64) :
    ∃ v, v = t.writeU64 (ptr + off) val ∧ storeU64 ptr off val t = .ok () v :=
  ⟨_, rfl, rfl⟩

local notation "a" => accPtr i specs
local notation "p" => dataPtr (a 0)
local notation "r" => dataPtr (a 1)
local notation "f" => dataPtr (a 5)
local notation "x" => afterAccsPtr i specs + 8
local notation "burn" => s.readU64 (x + 1)

local notation "shares" => s.readU64 (r + PvRecOff.shares)
local notation "pending" => s.readU64 (r + PvRecOff.pendingWithdrawShares)
local notation "total" => s.readU64 (p + PvOff.totalShares)
local notation "reservations" => s.readU64 (p + PvOff.totalPendingShares)
local notation "capital" => s.readU64 (f + PflOff.capital)
local notation "locked" => s.readU64 (f + PflOff.totalLockedMm)
local notation "live" => proRata burn (capital + locked) total
local notation "pay" => min live (proRata burn (s.readU64 (r + PvRecOff.exitCapPayout)) pending)
local notation "rc" => a 1 + ABI.accLamportsOffset
local notation "wallet" => a 2 + ABI.accLamportsOffset

local notation "im0" => s.readU64 (f + PflOff.totalIm)
local notation "nacc" => UInt64.ofNat specs.length
local notation "trailing" => if nacc > 11 then a 11 else 0
local notation "markets" => if im0 == 0 then nacc - 11 else (nacc - 1 - 11) >>> 1
local notation "decrement" => inSpan (p + PvOff.totalPendingShares) 8

variable (i specs) in
def Layout : Prop :=
  ACC_MEM_LO.toNat ≤ (p).toNat ∧ (p).toNat + 304 ≤ (a 1).toNat ∧
  (a 1).toNat + 240 ≤ (a 2).toNat ∧ (a 2).toNat + 88 ≤ (a 5).toNat ∧
  (a 5).toNat + 1064 ≤ (a 10).toNat ∧ (a 10).toNat + 88 ≤ (x).toNat ∧
  (x).toNat + 9 < 2 ^ 64

variable (s i specs width) in
/-- Withdrawal checks independent of the pending amount and timer. -/
structure Entry : Prop extends
    ExitInput s (x + width) (a 0) (a 1) (a 2) PvRecOff.size MAGIC_PVREC PvRecOff.vault PvRecOff.owner where
  valid : ValidSerializedInput s i specs width
  packet : width ≥ 9
  len : nacc ≥ 11
  format : im0 ≠ 0 → nacc - 1 ≥ 13 ∧ ((nacc - 1 - 11) &&& 1) = 0 ∧ markets ≤ MAX_LEGS
  enough : nacc ≥ (11 : UInt64) + markets
  nd : ∀ j (hj : j < specs.length), (specs[j]'hj).isDup = false
  wr : ∀ j ∈ [0, 1, 2], (s.readU8 (a j + ABI.accIsWritableOffset) != 0) = true
  vaultApart : accKey s (a 0) ≠ accKey s (a 1)
  apart : accKey s (a 1) ≠ accKey s (a 2)
  vaultHeader : OwnedRecord s (x + width) PvOff.size MAGIC_PVAULT (a 0)
  core : readPubkey s (keyPtr (a 10)) = readPubkey s (p + PvOff.percProg)
  dex : readPubkey s (keyPtr (a 4)) = readPubkey s (p + PvOff.dex)
  token : accKey s (a 9) = splTokenProgId ∨ accKey s (a 9) = splToken2022ProgId
  lock : (s.readU64 (r + PvRecOff.lastDepositSlot)).toNat + (s.readU64 (p + PvOff.lockupSlots)).toNat ≤ s.slot.toNat
  key : readPubkey s (keyPtr (a 5)) = readPubkey s (p + PvOff.vaultPortfolio)
  portfolio : OwnedRecord s (keyPtr (a 10)) PflOff.size MAGIC_PORTFOLIO (a 5)
  cooled : im0 = 0 ∨ s.slot > s.readU64 (r + PvRecOff.lastDepositSlot)
  navFit : (capital).toNat + (locked).toNat < 2 ^ 64
  pos : burn > 0
  backed : shares ≤ total
  dead : DEAD_PV_SHARES ≤ total - burn
  queued : s.readU64 (p + PvOff.withdrawDelaySlots) > 0
  refund : shares = burn → (s.readU64 wallet).toNat + (s.readU64 rc).toNat < 2 ^ 64
  /-- Clock and context use 64 bytes. Reserve 472 for market checks, 24 for divisions, 56 for the table
      and 1209 to reach the signed transfer with nonzero scratch address. -/
  room : StackRoom s 1825
  align : s.stackSp.toNat % 8 = 0
  shape : Layout i specs

variable (s i specs width) in
/-- Receipt and vault coverage for a matured burn. -/
structure Ready : Prop extends Entry s i specs width where
  covered : burn ≤ pending
  allotted : pending ≤ shares
  reserved : burn ≤ reservations
  mature : s.slot ≥ s.readU64 (r + PvRecOff.withdrawUnlockSlot)

private theorem Ready.length (h : Ready s i specs width) : 11 ≤ specs.length := by
  have len := UInt64.le_iff_toNat_le.mp h.len
  rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt h.valid.lenLt64] at len
  exact len

private theorem Ready.binding (h : Ready s i specs width) (fr : MemStackOr s u decrement) :
    readPubkey u (keyPtr (a 5)) = readPubkey u (p + PvOff.vaultPortfolio) ∧
    u.readU64 (a 5 + ABI.accDataLenOffset) = PflOff.size := by
  obtain ⟨lo, vr, ro, ofl, fc, ci, hi⟩ := h.shape
  exact ⟨Eq.trans (by svm_frame_close) (h.key.trans (Eq.symm (by svm_frame_close))),
    Eq.trans (by svm_frame_close) h.portfolio.2.1⟩

private theorem Ready.count (h : Ready s i specs width) (fr : MemStackOr s u decrement) :
    pvDepositMktCount p (a 5) (nacc - 1) u = .ok markets u ∧
    (if nacc > 11 then AccountView.nextCursor (a 10) else pure 0) u = .ok trailing u ∧
    (im0 == 0 || decide (markets ≤ MAX_LEGS)) = true ∧
    (if im0 == 0 then nacc - 11 else markets) = markets := by
  obtain ⟨lo, vr, ro, ofl, fc, ci, hi⟩ := h.shape
  have nc := ((nextCursor_ok_iff ..).mp (h.valid.nextCursor_at
    (k := 10) (Nat.lt_of_lt_of_le (by decide) h.length))).2
  have next : AccountView.nextCursor (a 10) u = .ok (a 11) u := by
    refine (nextCursor_ok_iff ..).mpr ⟨rfl, ?_⟩
    rw [show u.readU8 (a 10) = s.readU8 (a 10) by svm_frame_close,
      show u.readU64 (a 10 + ABI.accDataLenOffset) = s.readU64 (a 10 + ABI.accDataLenOffset) by svm_frame_close]
    exact nc
  refine ⟨?_, ?_, ?_, ?_⟩
  · obtain ⟨ky, size⟩ := h.binding fr
    unfold pvDepositMktCount
    refine (sameKey ky).trans ?_
    refine (bind_ok (fwd_dataLen _ _).run).trans ?_
    refine (bind_ok (require_succeeds _ _ _ (beq_iff_eq.mpr size))).trans ?_
    refine (bind_ok (fwd_loadU64 _ _ _).run).trans ?_
    rw [show u.readU64 (f + PflOff.totalIm) = im0 by svm_frame_close]
    split
    · rw [UInt64.sub_eq_add_neg, UInt64.sub_eq_add_neg, UInt64.add_assoc, UInt64.sub_eq_add_neg]
      rfl
    · rename_i ne
      have hx := h.format (mt beq_iff_eq.mpr ne)
      refine (bind_ok (require_succeeds _ _ _ ?_)).trans ?_
      · rw [Bool.and_eq_true]
        exact ⟨decide_eq_true hx.1, beq_iff_eq.mpr hx.2.1⟩
      · rfl
  · split
    · exact next
    · rfl
  · rw [Bool.or_eq_true]
    by_cases ne : im0 = 0
    · exact .inl (beq_iff_eq.mpr ne)
    · exact .inr (decide_eq_true (h.format ne).2.2)
  · split
    all_goals rfl

variable (s i specs) in
/-- Only leg freshness and live-market alignment are external. The portfolio binding, count,
    equity additions, burn, timer, receipt and CPI table are proved by the handler reduction. -/
def MarketChecks : Prop :=
  ∀ u : SvmState, MemStackOr s u decrement → StackRoom u 1761 → Clock s u →
    CtxAt u u.stackSp trailing (keyPtr (a 10)) markets →
    ∃ (pnl : UInt64) (v w : SvmState), (capital + locked).toNat + pnl.toNat < 2 ^ 64 ∧
      TxExecState (fun _ => False) (scanPvPflPosPnlLoop f u.stackSp s.slot 0 0 0) u pnl v ∧
      TxExecState (fun _ => False) (pvCheckDepositSpotAligned p (a 5) (a 10) u.stackSp true) v () w ∧
      StackRoom w 1289

/-- No oracle or matcher premise is needed on an idle portfolio. -/
theorem Ready.idleChecks (h : Ready s i specs width) (flat : im0 = 0)
    (inactive : ∀ j : UInt64, j < MAX_LEGS →
      s.readU8 (f + PflOff.headerSize + j * PflOff.legStride + LegOff.active) = 0) : MarketChecks s i specs := by
  intro u fr room _ _
  obtain ⟨lo, vr, ro, ofl, fc, ci, hi⟩ := h.shape
  have idle (j : UInt64) (lt : j < MAX_LEGS) :
      u.readU8 (f + PflOff.headerSize + j * PflOff.legStride + LegOff.active) = 0 := by
    have b := (by decide : ∀ k : Fin MAX_LEGS.toNat, (PflOff.headerSize + UInt64.ofNat k.val *
      PflOff.legStride + LegOff.active).toNat + 1 ≤ 976) ⟨j.toNat, UInt64.lt_iff_toNat_lt.mp lt⟩
    simp only [UInt64.ofNat_toNat] at b
    refine Eq.trans ?_ (inactive j lt)
    simp only [UInt64.add_assoc] at b ⊢
    svm_frame_close
  refine ⟨0, u, u, (capital + locked).toNat_lt, fwd_of_eq (scan_idle idle 8 0 0 rfl), ?_, room.mono (by decide)⟩
  apply fwd_of_eq
  unfold pvCheckDepositSpotAligned
  refine (bind_ok (fwd_loadU64 _ _ _).run).trans ?_
  rw [show u.readU64 (f + PflOff.totalIm) = im0 by svm_frame_close, flat]
  rfl

private theorem Ready.market (h : Ready s i specs width) (checks : MarketChecks s i specs)
    (fr : MemStackOr s u decrement) (room : StackRoom u 1761) (clk : Clock s u)
    (ctx : CtxAt u u.stackSp trailing (keyPtr (a 10)) markets) :
    ∃ (pnl : UInt64) (v w : SvmState), MemStackOr u w (fun _ => False) ∧ StackRoom w 1289 ∧
      loadFreshPvNav p (a 5) (a 10) u.stackSp s.slot 0 u = .ok (capital + locked, capital + locked + pnl) v ∧
      pvCheckDepositSpotAligned p (a 5) (a 10) u.stackSp true v = .ok () w := by
  obtain ⟨pnl, b, w, fits, scan, spot, wr⟩ := checks u fr room clk ctx
  obtain ⟨lo, vr, ro, ofl, fc, ci, hi⟩ := h.shape
  have bf := fr.trans_same (scan.mem.weaken fun _ hn => hn.elim)
  obtain ⟨ky, size⟩ := h.binding fr
  have own : readPubkey u (ownerPtr (a 5)) = readPubkey u (keyPtr (a 10)) :=
    Eq.trans (by svm_frame_close) (h.portfolio.1.trans (Eq.symm (by svm_frame_close)))
  have magic : u.readU32 (f + PflOff.magic) = MAGIC_PORTFOLIO := Eq.trans (by svm_frame_close) h.portfolio.2.2
  have cash : b.readU64 (f + PflOff.capital) = capital := by svm_frame_close
  have lk : b.readU64 (f + PflOff.totalLockedMm) = locked := by svm_frame_close
  refine ⟨pnl, b, w, scan.mem.trans_same spot.mem, wr, ?_, spot.run⟩
  unfold loadFreshPvNav
  simp only [sameKey ky, sameKey own, bind_ok (fwd_dataLen _ _).run,
    bind_ok (require_succeeds _ _ _ (beq_iff_eq.mpr size)), bind_ok (fwd_loadU32 _ _ _).run,
    bind_ok (require_succeeds _ _ _ (beq_iff_eq.mpr magic)), bind_ok scan.run, bind_ok (fwd_loadU64 _ _ _).run,
    cash, lk, bind_ok (fwd_checkedAdd64 _ _ _ h.navFit).run, bind_ok (fwd_checkedAdd64 _ _ _ fits).run]
  rfl

variable (s i specs) in
/-- The pending-share and share debits, closed receipt marker and exact lamport refund before CPI. -/
structure Debited (t : SvmState) : Prop where
  supply : t.readU64 (p + PvOff.totalShares) = total - burn
  reserved : t.readU64 (p + PvOff.totalPendingShares) = reservations - burn
  closed : shares = burn → t.readU32 (r + PvRecOff.magic) = MAGIC_CLOSED ∧ t.readU64 rc = 0 ∧
    t.readU64 wallet = s.readU64 wallet + s.readU64 rc
  reduced : shares ≠ burn → t.readU64 (r + PvRecOff.shares) = shares - burn ∧
    t.readU64 (r + PvRecOff.pendingWithdrawShares) = pending - burn
  cash : t.readU64 (f + PflOff.capital) = capital
  lock : t.readU64 (f + PflOff.totalLockedMm) = locked
  bump : t.readU8 (p + PvOff.pdaBump) = s.readU8 (p + PvOff.pdaBump)
  rest : ∀ z : Ptr, (a 2).toNat + 88 ≤ z.toNat → z.toNat + 1 < 2 ^ 64 → t.readU8 z = s.readU8 z

private theorem Debited.stack {t : SvmState} (d : Debited s i specs u) (h : Layout i specs)
    (fr : MemStackOr u t (fun _ => False)) : Debited s i specs t := by
  obtain ⟨lo, vr, ro, ofl, fc, ci, hi⟩ := h
  exact ⟨Eq.trans (by svm_frame_close) d.supply, Eq.trans (by svm_frame_close) d.reserved,
    fun full => ⟨Eq.trans (by svm_frame_close) (d.closed full).1, Eq.trans (by svm_frame_close) (d.closed full).2.1,
      Eq.trans (by svm_frame_close) (d.closed full).2.2⟩,
    fun ne => ⟨Eq.trans (by svm_frame_close) (d.reduced ne).1, Eq.trans (by svm_frame_close) (d.reduced ne).2⟩,
    Eq.trans (by svm_frame_close) d.cash, Eq.trans (by svm_frame_close) d.lock, Eq.trans (by svm_frame_close) d.bump,
    fun pt hx hlt => Eq.trans (by svm_frame_close) (d.rest pt hx hlt)⟩

variable (s i specs) in
abbrev AtCore (t : SvmState) : Prop :=
  StackRoom t 1209 ∧ Debited s i specs t ∧
    CoreAccountTable t t.stackSp (a 4) (a 5) (a 6) (a 3) (a 7) (a 8) (a 9) ∧
    handleWithdrawVault i s = (do
      cpiVaultTransfer7 (a 10) t.stackSp IxOp.withdrawCollateral pay
        (keyPtr (a 0)) (t.readU8 (p + PvOff.pdaBump)) 1 trailing markets
      pvRequireExitGate f pay) t

variable (i specs) in
private def withdrawSlot : WithdrawPos → AccountView
  | .vault => a 0
  | .receipt => a 1
  | .owner => a 2
  | .destTok => a 3
  | .dex => a 4
  | .vaultPfl => a 5
  | .vaultAuthPda => a 6
  | .mint => a 7
  | .dexVault => a 8
  | .tokProg => a 9
  | .percProg => a 10

variable (s i specs) in
private def readyRead : WithdrawRead :=
  ⟨burn, s.readU64 (p + PvOff.lockupSlots), reservations, total, s.readU64 (p + PvOff.withdrawDelaySlots),
    s.readU8 (p + PvOff.pdaBump), s.readU64 (r + PvRecOff.lastDepositSlot), pending, shares,
    s.readU64 (r + PvRecOff.withdrawUnlockSlot), s.readU64 (r + PvRecOff.withdrawRequestSlot),
    s.readU64 (r + PvRecOff.exitCapPayout), s.readU64 (r + PvRecOff.minShares),
    s.readU64 (r + PvRecOff.lastAccrualSlot), s.readU64 (r + PvRecOff.cumShareSlots), im0, capital, locked⟩

variable (s i specs) in
private def readyPlan : WithdrawPlan :=
  mkWithdrawPlan (readyRead s i specs) s.slot (reservations - burn) pay
    (proRata burn (s.readU64 (r + PvRecOff.exitCapPayout)) pending)

private theorem Ready.queryRun (h : Ready s i specs width) :
    withdrawQuery.run ⟨withdrawSlot i specs, ⟨x, width⟩, x + width⟩ s = .ok (readyRead s i specs) s := by
  have qBind : ∀ {α β} (q : LeanSVM.Verify.Query WithdrawPos 9 α)
      (g : α → LeanSVM.Verify.Query WithdrawPos 9 β) (c : LeanSVM.Verify.Query.Cursor WithdrawPos),
      (q >>= g).run c = (q.run c >>= fun v => (g v).run c) := fun _ _ _ => rfl
  have vault : checkPvVault (a 0) (x + width) s = .ok () s := by
    unfold checkPvVault
    simp only [PvOff.magic, sameKey h.vaultHeader.1, bind_ok (fwd_dataLen _ _).run, bind_ok (fwd_loadU32 _ _ _).run,
      bind_ok (require_succeeds _ _ _ (beq_iff_eq.mpr h.vaultHeader.2.1)), require_succeeds _ _ _ (beq_iff_eq.mpr
        h.vaultHeader.2.2)]
  have tok : checkSplTokenProg (a 9) s = .ok () s :=
    (Token2022Specs.checkTokenOr2022ProgWithErr_ok_iff ..).mpr ⟨rfl, h.token⟩
  have flOwn : readPubkey s (ownerPtr (a 5)) = readPubkey s (keyPtr (a 10)) := h.portfolio.1
  simp only [withdrawQuery, qBind, LeanSVM.Verify.Query.specialize, LeanSVM.Verify.Query.check,
    LeanSVM.Verify.Query.same, LeanSVM.Verify.Query.writable, LeanSVM.Verify.Query.signer,
    LeanSVM.Verify.Query.size, LeanSVM.Verify.Query.tag, LeanSVM.Verify.Query.word,
    LeanSVM.Verify.Query.byte, LeanSVM.Verify.Query.arg, LeanSVM.Verify.Query.Key.ptr,
    LeanSVM.Verify.Query.pure, Pure.pure, pvCheckTokenProg, withdrawSlot]
  refine (checked (fwd_isSigner _ _) h.auth).trans ?_
  iterate 3 refine (checked (fwd_isWritable _ _) (h.wr _ (by decide))).trans ?_
  simp only [distinct h.vaultApart, distinct h.apart, bind_ok vault, sameKey h.core, sameKey h.dex, bind_ok tok,
    sameKey h.record.1, sameKey h.bound, sameKey h.mine, sameKey h.key, sameKey flOwn,
    PvRecOff.magic, PflOff.magic,
    bind_ok (fwd_dataLen _ _).run, bind_ok (fwd_loadU8 _ _ _).run, bind_ok (fwd_loadU32 _ _ _).run,
    bind_ok (fwd_loadU64 _ _ _).run,
    bind_ok (require_succeeds _ _ _ (beq_iff_eq.mpr h.record.2.1)),
    bind_ok (require_succeeds _ _ _ (beq_iff_eq.mpr h.record.2.2)),
    bind_ok (require_succeeds _ _ _ (beq_iff_eq.mpr h.portfolio.2.1)),
    bind_ok (require_succeeds _ _ _ (beq_iff_eq.mpr h.portfolio.2.2))]
  rfl

private theorem Ready.clockRun (h : Ready s i specs width) (checks : MarketChecks s i specs) :
    ∃ j, MemStackOr s j (fun _ => False) ∧ StackRoom j 1289 ∧
      withdrawClock nacc (a 0) (a 5) (a 10) s = .ok s.slot j := by
  obtain ⟨lo, vr, ro, ofl, fc, ci, hi⟩ := h.shape
  obtain ⟨ck, sp⟩ := (fwd_clock_of PercolatorVault.getClockSlot) s (h.room.mono (by decide)) h.align
  generalize Compiler.SourceSimulation.stepState (PercolatorVault.getClockSlot s) = t at ck sp
  have fr0 : MemStackOr s t (fun _ => False) := ck.mem
  have fr : MemStackOr s t decrement := fr0.weaken fun _ hn => hn.elim
  obtain ⟨count, next, cap, cnt⟩ := h.count fr
  obtain ⟨u, ur, uc, setup, uf, ctx⟩ := context_forward trailing (keyPtr (a 10)) markets h.room sp
    ⟨ck.slotEq, ck.clockUnixTs⟩ h.align
  have vf0 : MemStackOr s u (fun _ => False) := fr0.trans_same uf
  obtain ⟨pnl, b, j, jf, jr, nav, spot⟩ := h.market checks (vf0.weaken fun _ hn => hn.elim) ur uc setup
  have imT : t.readU64 (f + PflOff.totalIm) = im0 := by svm_frame_close
  refine ⟨j, vf0.trans_same jf, jr, ?_⟩
  unfold withdrawClock
  refine (bind_ok ck.run).trans ?_
  refine (bind_ok (fwd_loadU64 _ _ _).run).trans ?_
  rw [imT]
  refine (bind_ok count).trans ?_
  have stepNext : ∀ k : Ptr → SolanaM UInt64,
      (if nacc > 11 then AccountView.nextCursor (a 10) >>= k else pure 0 >>= k) t = k trailing t := by
    intro k
    by_cases hc : nacc > 11
    all_goals simp only [hc, ↓reduceIte] at next ⊢
    all_goals exact bind_ok next
  refine (stepNext _).trans ?_
  refine (ctx _).trans ?_
  refine (bind_ok (fwd_loadU64 _ _ _).run).trans ?_
  rw [setup.2.2]
  refine (bind_ok (require_succeeds _ _ _ cap)).trans ?_
  rw [cnt]
  refine (bind_ok (require_succeeds _ _ _ (decide_eq_true h.enough))).trans ?_
  refine (bind_ok nav).trans ?_
  exact (bind_ok spot).trans rfl

private theorem Ready.computeRun (h : Ready s i specs width) (room : StackRoom u 1289) :
    ∃ k, MemStackOr u k (fun _ => False) ∧ StackRoom k 1273 ∧
      withdrawComputeRun (readyRead s i specs) s.slot u = .ok (readyPlan s i specs) k := by
  have hd := UInt64.lt_of_lt_of_le h.pos (UInt64.le_trans (UInt64.le_trans h.covered h.allotted) h.backed)
  have hp := UInt64.lt_of_lt_of_le h.pos h.covered
  have okLock := Nat.lt_of_le_of_lt h.lock s.slot.toNat_lt
  have dueLock := UInt64.le_iff_toNat_le.mpr (Nat.le_trans (Nat.le_of_eq (u64_add_toNat_noWrap okLock)) h.lock)
  have cooled : (im0 == 0 || decide (s.slot > s.readU64 (r + PvRecOff.lastDepositSlot))) = true := by
    simpa only [Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq] using h.cooled
  have cut : (if burn ≥ pending then pending else burn) = burn := by
    split
    · exact UInt64.le_antisymm ‹_› h.covered
    · rfl
  have md1 := fwd_md burn (capital + locked) total u (UInt64.ne_of_lt hd).symm
    (fit _ (UInt64.le_trans (UInt64.le_trans h.covered h.allotted) h.backed)) (room.mono (by decide))
  generalize Compiler.SourceSimulation.stepState (Math.mulDiv64 burn (capital + locked) total u) = v at md1
  have vrm : StackRoom v 1281 := md1.2.2.1 1281 room
  have md2 := fwd_md burn (s.readU64 (r + PvRecOff.exitCapPayout)) pending v (UInt64.ne_of_lt hp).symm
    (fit _ h.covered) (vrm.mono (by decide))
  generalize Compiler.SourceSimulation.stepState
    (Math.mulDiv64 burn (s.readU64 (r + PvRecOff.exitCapPayout)) pending v) = k at md2
  have need1 : pvNeedCap (s.readU64 (p + PvOff.withdrawDelaySlots)) shares burn pending = 1 := by
    unfold pvNeedCap
    exact ite_eq_left h.queued
  have qpay : (if s.readU64 (p + PvOff.withdrawDelaySlots) > 0 then
      (if live ≤ proRata burn (s.readU64 (r + PvRecOff.exitCapPayout)) pending then live
        else proRata burn (s.readU64 (r + PvRecOff.exitCapPayout)) pending)
      else live) = pay := by
    rw [ite_eq_left h.queued]
    rfl
  refine ⟨k, md1.1.mem.trans_same md2.1.mem, md2.2.2.1 1273 vrm, ?_⟩
  unfold withdrawComputeRun
  dsimp only [readyRead, readyPlan]
  have reqSh : (decide (burn > 0) && decide (burn ≤ shares) && decide (shares ≤ total) &&
      decide (total - burn ≥ DEAD_PV_SHARES)) = true := by
    simp only [Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨⟨⟨h.pos, UInt64.le_trans h.covered h.allotted⟩, h.backed⟩, h.dead⟩
  have reqQ1 : (s.readU64 (p + PvOff.withdrawDelaySlots) == 0 || decide (pending > 0)) = true :=
    Bool.or_eq_true .. |>.mpr (.inr (decide_eq_true hp))
  have reqQ2 : (s.readU64 (p + PvOff.withdrawDelaySlots) == 0 || decide (burn ≤ pending)) = true :=
    Bool.or_eq_true .. |>.mpr (.inr (decide_eq_true h.covered))
  have reqQ3 : (s.readU64 (p + PvOff.withdrawDelaySlots) == 0 ||
      decide (s.slot ≥ s.readU64 (r + PvRecOff.withdrawUnlockSlot))) = true :=
    Bool.or_eq_true .. |>.mpr (.inr (decide_eq_true h.mature))
  refine (bind_ok (fwd_checkedAdd64 _ _ _ okLock).run).trans ?_
  refine (bind_ok (require_succeeds _ _ _ (decide_eq_true dueLock))).trans ?_
  refine (bind_ok (require_succeeds _ _ _ cooled)).trans ?_
  have hSubPend : (checkedSub64 reservations (if burn ≥ pending then pending else burn)) u =
      .ok (reservations - burn) u := by
    rw [cut]
    exact (fwd_checkedSub64 _ _ _ _ (UInt64.le_iff_toNat_le.mp h.reserved)).run
  refine (bind_ok hSubPend).trans ?_
  refine (bind_ok (require_succeeds _ _ _ reqSh)).trans ?_
  refine (bind_ok (fwd_checkedAdd64 _ _ _ h.navFit).run).trans ?_
  refine (bind_ok md1.1.run).trans ?_
  refine (bind_ok (require_succeeds _ _ _ reqQ1)).trans ?_
  refine (bind_ok (require_succeeds _ _ _ reqQ2)).trans ?_
  refine (bind_ok (require_succeeds _ _ _ reqQ3)).trans ?_
  rw [need1]
  simp only [show ((1 : UInt64) != 0) = true from rfl, ↓reduceIte]
  refine (bind_ok md2.1.run).trans ?_
  change SvmStep.ok (mkWithdrawPlan _ _ _ _ _) k = SvmStep.ok (mkWithdrawPlan _ _ _ _ _) k
  congr 2

private theorem Ready.closeReceipt (h : Ready s i specs width) {b : SvmState} (br : StackRoom b 1273)
    (debit : b.readU64 (p + PvOff.totalShares) = total - burn)
    (pd : b.readU64 (p + PvOff.totalPendingShares) = reservations - burn)
    (cash : b.readU64 (f + PflOff.capital) = capital) (lock : b.readU64 (f + PflOff.totalLockedMm) = locked)
    (bump : b.readU8 (p + PvOff.pdaBump) = s.readU8 (p + PvOff.pdaBump))
    (rent : b.readU64 rc = s.readU64 rc) (dest : b.readU64 wallet = s.readU64 wallet)
    (rest : ∀ z : Ptr, (a 2).toNat + 88 ≤ z.toNat → z.toNat + 1 < 2 ^ 64 → b.readU8 z = s.readU8 z)
    (full : shares = burn) :
    ∃ t, StackRoom t 1273 ∧ Debited s i specs t ∧ pvCloseReceipt (a 1) (a 2) b = .ok () t := by
  obtain ⟨lo, vr, ro, ofl, fc, ci, hi⟩ := h.shape
  have nv : (r).toNat = (a 1).toNat + 88 := u64_add_ofNat_toNat_noWrap (k := 88) (by omega)
  have fit : (r).toNat + 0 + 19 * 8 < 2 ^ 64 := by omega
  obtain ⟨⟨⟩, z, zero, sp, _⟩ := fwd_zeroWords r 0 (PvRecOff.size >>> 3) b fit
  have zm : MemStackOr b z (inSpan r PvRecOff.size) := by
    have mz := zero.mem
    rw [u64_add_0] at mz
    exact mz
  obtain ⟨w, hw⟩ : ∃ w, w = z.writeU32 (r + PvRecOff.magic) MAGIC_CLOSED := ⟨_, rfl⟩
  have rw1 : w.readU64 rc = s.readU64 rc := Eq.trans (by svm_frame_close) rent
  have rw2 : w.readU64 wallet = s.readU64 wallet := Eq.trans (by svm_frame_close) dest
  obtain ⟨y, hy, top⟩ := word w (a 2) ABI.accLamportsOffset (s.readU64 wallet + s.readU64 rc)
  obtain ⟨t, ht, clear⟩ := word y (a 1) ABI.accLamportsOffset 0
  refine ⟨t, ?_, ?_, ?_⟩
  · subst t y w
    exact ⟨sp ▸ br.1, sp ▸ br.2⟩
  · refine ⟨Eq.trans ?_ debit, Eq.trans ?_ pd, fun _ => ⟨?_, ?_, ?_⟩, fun ne => (ne full).elim,
      Eq.trans ?_ cash, Eq.trans ?_ lock, Eq.trans ?_ bump,
      fun pt hx hlt => Eq.trans ?_ (rest pt hx hlt)⟩
    all_goals svm_frame_close
  · have stamp : storeU32 r PvRecOff.magic MAGIC_CLOSED z = .ok () w := hw.symm ▸ rfl
    unfold pvCloseReceipt
    unfold storeU64 at top clear
    simp only [AccountView.setLamports, bind_ok zero.run, bind_ok stamp,
      bind_ok (fwd_lamports _ w).run, rw1, rw2, bind_ok (fwd_checkedAdd64 _ _ w (h.refund full)).run,
      bind_ok top, clear]

private theorem memStackOr_eq {s1 s2 : SvmState} {W : Ptr → Prop} {z : Ptr}
    (fr : MemStackOr s1 s2 W) (hLo : ACC_MEM_LO.toNat ≤ z.toNat) (hW : ¬ W z) : s2.mem z = s1.mem z := by
  have hsh : STACK_MEM_HI.toNat < ACC_MEM_LO.toNat := by decide
  exact fr z fun h => Or.elim h (fun hst => by omega) hW

private theorem writeWords_frame {base : Ptr} {sz : Nat} {fs : LeanSVM.Verify.HandlerContract.Contract.Words}
    {t : SvmState} (hHi : base.toNat + sz < 2 ^ 64) (hFit : ∀ w ∈ fs, w.1.toNat + 8 ≤ sz) :
    (LeanSVM.Verify.HandlerContract.Contract.writeWords base t fs).stackSp = t.stackSp ∧
    MemStackOr t (LeanSVM.Verify.HandlerContract.Contract.writeWords base t fs)
      (fun z => base.toNat ≤ z.toNat ∧ z.toNat < base.toNat + sz) := by
  induction fs generalizing t with
  | nil => exact ⟨rfl, MemStackOr.refl _ _⟩
  | cons hd tl ih =>
    have h8 : (8 : UInt64).toNat = 8 := rfl
    have hHd : hd.1.toNat + 8 ≤ sz := hFit hd List.mem_cons_self
    have hAdd : (base + hd.1).toNat = base.toNat + hd.1.toNat := u64_add_toNat_noWrap (by omega)
    have hStep : MemStackOr t (t.writeU64 (base + hd.1) hd.2)
        (fun z => base.toNat ≤ z.toNat ∧ z.toNat < base.toNat + sz) :=
      (fwd_storeU64 base hd.1 hd.2 t (by omega)).mem.weaken fun pt hpt => by
        have hp1 := hpt.1
        have hp2 := hpt.2
        exact ⟨by omega, by omega⟩
    obtain ⟨hSp, hTail⟩ := ih (t := t.writeU64 (base + hd.1) hd.2) fun w hw => hFit w (List.mem_cons_of_mem _ hw)
    exact ⟨hSp, hStep.trans_same hTail⟩

private theorem writeWords_readU64 {base : Ptr} {sz : Nat} {off val : UInt64}
    {fs : LeanSVM.Verify.HandlerContract.Contract.Words} {t : SvmState}
    (hLo : ACC_MEM_LO.toNat ≤ base.toNat) (hHi : base.toNat + sz < 2 ^ 64)
    (hOff : off.toNat + 8 ≤ sz) (hFit : ∀ w ∈ fs, w.1.toNat + 8 ≤ sz)
    (hHit : (off, val) ∈ fs)
    (hDisj : ∀ w ∈ fs, w = (off, val) ∨ w.1.toNat + 8 ≤ off.toNat ∨ off.toNat + 8 ≤ w.1.toNat) :
    (LeanSVM.Verify.HandlerContract.Contract.writeWords base t fs).readU64 (base + off) = val := by
  induction fs generalizing t with
  | nil => cases hHit
  | cons hd tl ih =>
    have h8 : (8 : UInt64).toNat = 8 := rfl
    have hsh : STACK_MEM_HI.toNat < ACC_MEM_LO.toNat := by decide
    have hA1 : (base + off).toNat = base.toNat + off.toNat := u64_add_toNat_noWrap (by omega)
    rcases List.mem_cons.mp hHit with rfl | hMem
    · have hKeep : ∀ w ∈ tl, w.1.toNat + 8 ≤ off.toNat ∨ off.toNat + 8 ≤ w.1.toNat ∨ w = (off, val) := fun w hw => by
        rcases hDisj w (List.mem_cons_of_mem _ hw) with h | h | h
        · exact Or.inr (Or.inr h)
        · exact Or.inl h
        · exact Or.inr (Or.inl h)
      have hInv : ∀ (ws : LeanSVM.Verify.HandlerContract.Contract.Words) (st : SvmState),
          (∀ w ∈ ws, w.1.toNat + 8 ≤ sz) →
          (∀ w ∈ ws, w.1.toNat + 8 ≤ off.toNat ∨ off.toNat + 8 ≤ w.1.toNat ∨ w = (off, val)) →
          st.readU64 (base + off) = val →
          (LeanSVM.Verify.HandlerContract.Contract.writeWords base st ws).readU64 (base + off) = val := by
        intro ws
        induction ws with
        | nil => exact fun _ _ _ h => h
        | cons w rest ihr =>
          intro st hFw hDw hEq
          apply ihr _ (fun y hy => hFw y (List.mem_cons_of_mem _ hy))
            (fun y hy => hDw y (List.mem_cons_of_mem _ hy))
          have hW : w.1.toNat + 8 ≤ sz := hFw w List.mem_cons_self
          by_cases hEqW : w = (off, val)
          · subst hEqW
            exact SvmState.readU64_writeU64_same _ _ _
          · have hDisj : w.1.toNat + 8 ≤ off.toNat ∨ off.toNat + 8 ≤ w.1.toNat := by
              rcases hDw w List.mem_cons_self with hL | hR | hEq'
              · exact .inl hL
              · exact .inr hR
              · exact absurd hEq' hEqW
            have hA2 : (base + w.1).toNat = base.toNat + w.1.toNat := u64_add_toNat_noWrap (by omega)
            have hf := (fwd_storeU64 base w.1 w.2 st (by omega)).mem
            refine (readU64_eq_of_mem_agree (by omega) fun z hz => ?_).trans hEq
            have hz1 := hz.1
            have hz2 := hz.2
            exact memStackOr_eq hf (by omega) fun hsp => by
              have := hsp.1
              have := hsp.2
              omega
      exact hInv tl _ (fun w hw => hFit w (List.mem_cons_of_mem _ hw)) hKeep (SvmState.readU64_writeU64_same _ _ _)
    · exact ih (fun w hw => hFit w (List.mem_cons_of_mem _ hw)) hMem
        (fun w hw => hDisj w (List.mem_cons_of_mem _ hw))

private theorem wordStores_run (base : Ptr) (fs : LeanSVM.Verify.HandlerContract.Contract.Words)
    (tail : SolanaM Unit) (st : SvmState) :
    LeanSVM.wordStores base fs tail st = tail (LeanSVM.Verify.HandlerContract.Contract.writeWords base st fs) := by
  induction fs generalizing st with
  | nil => rfl
  | cons _ _ ih => exact ih _

private theorem applyWithdrawWrites (h : Ready s i specs width) {k : SvmState}
    (fr : MemStackOr s k (fun _ => False)) (kr : StackRoom k 1273) :
    ∃ b, StackRoom b 1273 ∧
      b.readU64 (p + PvOff.totalShares) = total - burn ∧
      b.readU64 (p + PvOff.totalPendingShares) = reservations - burn ∧
      b.readU64 (r + PvRecOff.shares) = shares - burn ∧
      b.readU64 (r + PvRecOff.pendingWithdrawShares) = pending - burn ∧
      b.readU64 (f + PflOff.capital) = capital ∧
      b.readU64 (f + PflOff.totalLockedMm) = locked ∧
      b.readU8 (p + PvOff.pdaBump) = s.readU8 (p + PvOff.pdaBump) ∧
      b.readU64 rc = s.readU64 rc ∧
      b.readU64 wallet = s.readU64 wallet ∧
      (∀ z : Ptr, (a 2).toNat + 88 ≤ z.toNat → z.toNat + 1 < 2 ^ 64 → b.readU8 z = s.readU8 z) ∧
      ∀ tail : SolanaM Unit,
        ((withdrawVaultWrites (readyRead s i specs) s.slot (readyPlan s i specs)).emit p
          ((withdrawReceiptWrites (readyRead s i specs) s.slot (readyPlan s i specs)).emit r tail)) k = tail b := by
  obtain ⟨lo, vr, ro, ofl, fc, ci, hi⟩ := h.shape
  have rn : (r).toNat = (a 1).toNat + 88 := u64_add_ofNat_toNat_noWrap (k := 88) (by omega)
  have fn : (f).toNat = (a 5).toNat + 88 := u64_add_ofNat_toNat_noWrap (k := 88) (by omega)
  have hsh : STACK_MEM_HI.toNat < ACC_MEM_LO.toNat := by decide
  let pl := readyPlan s i specs
  have plPend : pl.newRecPend = pending - burn := by
    dsimp only [pl, readyPlan, mkWithdrawPlan, readyRead]
    by_cases hc : burn ≥ pending
    · simp only [hc, ↓reduceIte]
      rw [UInt64.le_antisymm hc h.covered, UInt64.sub_self]
    · simp only [hc, ↓reduceIte]
  let fs₁ := (withdrawVaultWrites (readyRead s i specs) s.slot pl).words
  let fs₂ := (withdrawReceiptWrites (readyRead s i specs) s.slot pl).words
  let wV := LeanSVM.Verify.HandlerContract.Contract.writeWords p k fs₁
  let b := LeanSVM.Verify.HandlerContract.Contract.writeWords r wV fs₂
  have hFit₁ : ∀ w ∈ fs₁, w.1.toNat + 8 ≤ 304 := by
    intro w hw
    simp only [fs₁, withdrawVaultWrites, Writes.put, Writes.nil, List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl
    all_goals dsimp only
    all_goals decide
  have hFit₂ : ∀ w ∈ fs₂, w.1.toNat + 8 ≤ 152 := by
    intro w hw
    simp only [fs₂, withdrawReceiptWrites, Writes.put, Writes.nil, List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals dsimp only
    all_goals decide
  obtain ⟨spV, frV⟩ := writeWords_frame (base := p) (sz := 304) (t := k) (by omega) hFit₁
  obtain ⟨spB, frR⟩ := writeWords_frame (base := r) (sz := 152) (t := wV) (by omega) hFit₂
  have rOut (z : Ptr) (hLoZ : ACC_MEM_LO.toNat ≤ z.toNat)
      (hOut : z.toNat < (r).toNat ∨ (r).toNat + 152 ≤ z.toNat) : b.mem z = wV.mem z :=
    frR z (by
      rintro (hst | hsp)
      · omega
      · omega)
  have pOut (z : Ptr) (hLoZ : ACC_MEM_LO.toNat ≤ z.toNat)
      (hOutP : z.toNat < (p).toNat ∨ (p).toNat + 304 ≤ z.toNat)
      (hOutR : z.toNat < (r).toNat ∨ (r).toNat + 152 ≤ z.toNat) : b.mem z = s.mem z :=
    (rOut z hLoZ hOutR).trans ((memStackOr_eq frV hLoZ (by omega)).trans (memStackOr_eq fr hLoZ id))
  have readOut64 (ptr : Ptr) (hLoZ : ACC_MEM_LO.toNat ≤ ptr.toNat) (hHiZ : ptr.toNat + 8 ≤ 2 ^ 64)
      (hOutP : ptr.toNat + 8 ≤ (p).toNat ∨ (p).toNat + 304 ≤ ptr.toNat)
      (hOutR : ptr.toNat + 8 ≤ (r).toNat ∨ (r).toNat + 152 ≤ ptr.toNat) : b.readU64 ptr = s.readU64 ptr :=
    readU64_eq_of_mem_agree hHiZ fun z hz => by
      have hz1 := hz.1
      have hz2 := hz.2
      exact pOut z (by omega) (hOutP.imp (fun h => by omega) (fun h => by omega))
        (hOutR.imp (fun h => by omega) (fun h => by omega))
  have vSupply : wV.readU64 (p + PvOff.totalShares) = total - burn :=
    writeWords_readU64 lo (by omega) (by decide) hFit₁ (by simp [fs₁, withdrawVaultWrites, Writes.put, Writes.nil,
      pl, readyPlan, mkWithdrawPlan, readyRead]) fun w hw => by
      simp only [fs₁, withdrawVaultWrites, Writes.put, Writes.nil, List.mem_cons, List.not_mem_nil, or_false] at hw
      rcases hw with rfl | rfl
      all_goals dsimp only
      · exact Or.inr (Or.inr (by decide))
      · exact Or.inl rfl
  have vPend : wV.readU64 (p + PvOff.totalPendingShares) = reservations - burn :=
    writeWords_readU64 lo (by omega) (by decide) hFit₁ (by simp [fs₁, withdrawVaultWrites, Writes.put, Writes.nil,
      pl, readyPlan, mkWithdrawPlan, readyRead]) fun w hw => by
      simp only [fs₁, withdrawVaultWrites, Writes.put, Writes.nil, List.mem_cons, List.not_mem_nil, or_false] at hw
      rcases hw with rfl | rfl
      all_goals dsimp only
      · exact Or.inl rfl
      · exact Or.inr (Or.inl (by decide))
  have bShares : b.readU64 (r + PvRecOff.shares) = shares - burn :=
    writeWords_readU64 (by omega) (by omega) (by decide) hFit₂ (by simp [fs₂, withdrawReceiptWrites, Writes.put,
      Writes.nil, pl, readyPlan, mkWithdrawPlan, readyRead]) fun w hw => by
      simp only [fs₂, withdrawReceiptWrites, Writes.put, Writes.nil, List.mem_cons, List.not_mem_nil, or_false] at hw
      rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      all_goals dsimp only
      · exact Or.inr (Or.inr (by decide))
      · exact Or.inr (Or.inr (by decide))
      · exact Or.inl rfl
      · exact Or.inr (Or.inr (by decide))
      · exact Or.inr (Or.inr (by decide))
      · exact Or.inr (Or.inr (by decide))
      · exact Or.inr (Or.inr (by decide))
      · exact Or.inr (Or.inr (by decide))
  have bRecPend : b.readU64 (r + PvRecOff.pendingWithdrawShares) = pending - burn :=
    writeWords_readU64 (by omega) (by omega) (by decide) hFit₂ (by simp [fs₂, withdrawReceiptWrites, Writes.put,
      Writes.nil, plPend]) fun w hw => by
      simp only [fs₂, withdrawReceiptWrites, Writes.put, Writes.nil, List.mem_cons, List.not_mem_nil, or_false] at hw
      rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      all_goals dsimp only
      · exact Or.inr (Or.inr (by decide))
      · exact Or.inr (Or.inr (by decide))
      · exact Or.inr (Or.inl (by decide))
      · exact Or.inr (Or.inr (by decide))
      · exact Or.inl (by simp [plPend])
      · exact Or.inr (Or.inr (by decide))
      · exact Or.inr (Or.inr (by decide))
      · exact Or.inr (Or.inr (by decide))
  have hoPend : PvOff.totalPendingShares.toNat + 8 ≤ 304 := by decide
  have hoTot : PvOff.totalShares.toNat + 8 ≤ 304 := by decide
  have bBump : b.readU8 (p + PvOff.pdaBump) = s.readU8 (p + PvOff.pdaBump) := by
    have ho : PvOff.pdaBump.toNat + 1 ≤ 304 := by decide
    have ha : (p + PvOff.pdaBump).toNat = (p).toNat + PvOff.pdaBump.toNat := u64_add_toNat_noWrap (by omega)
    have h1 := rOut (p + PvOff.pdaBump) (by omega) (Or.inl (by omega))
    have h2 : wV.mem (p + PvOff.pdaBump) = k.mem (p + PvOff.pdaBump) := by
      have ha1 : (p + PvOff.totalPendingShares).toNat = (p).toNat + PvOff.totalPendingShares.toNat :=
        u64_add_toNat_noWrap (by omega)
      have ha2 : (p + PvOff.totalShares).toNat = (p).toNat + PvOff.totalShares.toNat :=
        u64_add_toNat_noWrap (by omega)
      have h8 : (8 : UInt64).toNat = 8 := rfl
      have d1 : PvOff.pdaBump.toNat + 1 ≤ PvOff.totalPendingShares.toNat := by decide
      have d2 : PvOff.pdaBump.toNat + 1 ≤ PvOff.totalShares.toNat := by decide
      have f1 := (fwd_storeU64 p PvOff.totalPendingShares pl.newVaultPend k (by omega)).mem
      have f2 := (fwd_storeU64 p PvOff.totalShares pl.newTotSh
        (k.writeU64 (p + PvOff.totalPendingShares) pl.newVaultPend) (by omega)).mem
      exact (memStackOr_eq f2 (by omega) fun hsp => by
        have := hsp.1
        omega).trans (memStackOr_eq f1 (by omega) fun hsp => by
        have := hsp.1
        omega)
    exact h1.trans (h2.trans (memStackOr_eq fr (by omega) id))
  refine ⟨b, ⟨(spB.trans spV) ▸ kr.1, (spB.trans spV) ▸ kr.2⟩, ?_, ?_, bShares, bRecPend, ?_, ?_, bBump, ?_, ?_,
    fun z hlo _ => pOut z (by omega) (Or.inr (by omega)) (Or.inr (by omega)), fun tail => ?_⟩
  · have ha : (p + PvOff.totalShares).toNat = (p).toNat + PvOff.totalShares.toNat :=
      u64_add_toNat_noWrap (by omega)
    refine (readU64_eq_of_mem_agree (by omega) fun z hz => ?_).trans vSupply
    have hz1 := hz.1
    have hz2 := hz.2
    exact rOut z (by omega) (Or.inl (by omega))
  · have ha : (p + PvOff.totalPendingShares).toNat = (p).toNat + PvOff.totalPendingShares.toNat :=
      u64_add_toNat_noWrap (by omega)
    refine (readU64_eq_of_mem_agree (by omega) fun z hz => ?_).trans vPend
    have hz1 := hz.1
    have hz2 := hz.2
    exact rOut z (by omega) (Or.inl (by omega))
  · have ho : PflOff.capital.toNat + 8 ≤ 976 := by decide
    have ha : (f + PflOff.capital).toNat = (f).toNat + PflOff.capital.toNat := u64_add_toNat_noWrap (by omega)
    exact readOut64 _ (by omega) (by omega) (Or.inr (by omega)) (Or.inr (by omega))
  · have ho : PflOff.totalLockedMm.toNat + 8 ≤ 976 := by decide
    have ha : (f + PflOff.totalLockedMm).toNat = (f).toNat + PflOff.totalLockedMm.toNat :=
      u64_add_toNat_noWrap (by omega)
    exact readOut64 _ (by omega) (by omega) (Or.inr (by omega)) (Or.inr (by omega))
  · have ho : ABI.accLamportsOffset.toNat + 8 ≤ 88 := by decide
    have ha : (rc).toNat = (a 1).toNat + ABI.accLamportsOffset.toNat := u64_add_toNat_noWrap (by omega)
    exact readOut64 _ (by omega) (by omega) (Or.inr (by omega)) (Or.inl (by omega))
  · have ho : ABI.accLamportsOffset.toNat + 8 ≤ 88 := by decide
    have ha : (wallet).toNat = (a 2).toNat + ABI.accLamportsOffset.toNat := u64_add_toNat_noWrap (by omega)
    exact readOut64 _ (by omega) (by omega) (Or.inr (by omega)) (Or.inr (by omega))
  · rw [congrFun ((withdrawVaultWrites (readyRead s i specs) s.slot pl).valid _ _) k,
      (withdrawReceiptWrites (readyRead s i specs) s.slot pl).valid, wordStores_run, wordStores_run]

/-- Both paths use the same conservative quote and debit the same shares before any transfer. -/
private theorem Ready.burned (h : Ready s i specs width) (checks : MarketChecks s i specs) :
    ∃ v, StackRoom v 1273 ∧ Debited s i specs v ∧ handleWithdrawVault i s =
      (if pay > 0 then (do
        let nBox ← stackAlloc 8
        storeU64 nBox 0 (if im0 == 0 then nacc - 11 else (nacc - 12) >>> 1)
        let nMkts ← loadU64 nBox 0
        SolanaM.require (nMkts <= MAX_LEGS) PErr.invalidParams
        SolanaM.require (nacc >= 11 + nMkts) Err.notEnoughAccountKeys
        stage (a 4) (a 5) (a 6) (a 3) (a 7) (a 8) (a 9) fun tbl => do
          if nacc > 11 && nMkts > 0 then
            let mktStart ← AccountView.nextCursor (a 10)
            cpiVaultTransfer7 (a 10) tbl IxOp.withdrawCollateral pay (keyPtr (a 0))
              (s.readU8 (p + PvOff.pdaBump)) 1 mktStart nMkts
          else
            cpiVaultTransfer7 (a 10) tbl IxOp.withdrawCollateral pay (keyPtr (a 0))
              (s.readU8 (p + PvOff.pdaBump)) 1 0 0
          pvRequireExitGate f pay)
      else pvRequireExitGate f pay) v := by
  obtain ⟨j, jf, jr, clk⟩ := h.clockRun checks
  obtain ⟨k, kf, kr, comp⟩ := h.computeRun jr
  obtain ⟨b, brm, bSupply, bPend, bShares, bRecPend, bCash, bLock, bBump, bRent, bWall, bRest, writesEq⟩ :=
    applyWithdrawWrites h (jf.trans_same kf) kr
  have afterClose : ∃ v, StackRoom v 1273 ∧ Debited s i specs v ∧
      ∀ tail : SolanaM Unit,
        (if (shares - burn == 0) = true then pvCloseReceipt (a 1) (a 2) >>= fun _ => tail else tail) b = tail v := by
    by_cases full : shares = burn
    · obtain ⟨v, vrm, deb, cl⟩ := h.closeReceipt brm bSupply bPend bCash bLock bBump bRent bWall bRest full
      refine ⟨v, vrm, deb, fun tail => ?_⟩
      rw [full, UInt64.sub_self]
      exact bind_ok cl
    · have ne0 : (shares - burn == 0) = false := by
        refine beq_false_of_ne fun he => full ?_
        have eq := congrArg UInt64.toNat he
        have lim := UInt64.le_trans h.covered h.allotted
        rw [UInt64.toNat_sub_of_le _ _ lim] at eq
        exact UInt64.le_antisymm (UInt64.le_iff_toNat_le.mpr (Nat.le_of_sub_eq_zero eq)) lim
      refine ⟨b, brm, ⟨bSupply, bPend, fun eq => (full eq).elim, fun _ => ⟨bShares, bRecPend⟩,
        bCash, bLock, bBump, bRest⟩, fun tail => ?_⟩
      rw [ne0]
      rfl
  obtain ⟨v, vrm, deb, closeOk⟩ := afterClose
  have nc (j : Nat) (hj : j < 10) : AccountView.nextCursor (a j) s = .ok (a (j + 1)) s :=
    h.valid.nextCursor_at (Nat.lt_of_lt_of_le (Nat.lt_succ_of_lt hj) h.length)
  have nd (j : Nat) (hj : j < 11) : PercolatorVault.requireNonDup (a j) s = .ok () s :=
    h.valid.requireNonDup_at (Nat.lt_of_lt_of_le hj h.length) (h.nd _ _) _
  refine ⟨v, vrm, deb, ?_⟩
  unfold handleWithdrawVault
  refine (bind_ok h.valid.parseIxOnly_valid).trans ?_
  refine (bind_ok (require_succeeds _ _ _ (decide_eq_true h.len))).trans ?_
  iterate 10 refine (bind_ok (nc _ (by decide))).trans ?_
  iterate 11 refine (bind_ok (nd _ (by decide))).trans ?_
  unfold LeanSVM.Verify.Query.CpiUpdate2.run
  dsimp only [withdrawAction]
  refine (bind_ok (require_succeeds _ _ _ (decide_eq_true h.packet))).trans ?_
  have qr : withdrawQuery.run ⟨withdrawSlot i specs, ⟨x, width⟩, x + width⟩ s = .ok (readyRead s i specs) s :=
    h.queryRun
  refine (bind_ok qr).trans ?_
  refine (bind_ok clk).trans ?_
  refine (bind_ok comp).trans ?_
  refine (writesEq _).trans ?_
  unfold withdrawAfter
  dsimp only [readyPlan, mkWithdrawPlan, readyRead, withdrawSlot]
  refine (closeOk _).trans ?_
  by_cases hp : pay > 0
  all_goals simp only [hp, ↓reduceIte]
  all_goals rfl

/-- A burn priced at zero, including a dust amount or an empty portfolio, skips the transfer. -/
theorem dust_burn (h : Ready s i specs width) (checks : MarketChecks s i specs) (zero : pay = 0) :
    ∃ t, Debited s i specs t ∧ handleWithdrawVault i s = .ok () t := by
  obtain ⟨t, -, deb, run⟩ := h.burned checks
  refine ⟨t, deb, run.trans ?_⟩
  rw [zero, ite_eq_right (by decide)]
  unfold pvRequireExitGate
  iterate 3 refine (bind_ok (fwd_loadU64 _ _ _).run).trans ?_
  rw [deb.cash, deb.lock]
  exact (bind_ok (fwd_checkedAdd64 _ _ _ h.navFit).run).trans (require_succeeds _ _ _ rfl)

/-- A positive quote stages the signed transfer after the share debit. -/
theorem paying_reaches_core (h : Ready s i specs width) (checks : MarketChecks s i specs) (pos : pay > 0)
    (limit : markets ≤ MAX_LEGS) :
    ∃ t, AtCore s i specs t := by
  obtain ⟨v, vr, deb, run⟩ := h.burned checks
  have sub12 : nacc - 12 = nacc - 1 - 11 := by
    rw [UInt64.sub_eq_add_neg, UInt64.sub_eq_add_neg, UInt64.sub_eq_add_neg, UInt64.add_assoc]
    rfl
  have nBoxLo : 8 ≤ v.stackSp.toNat := Nat.le_trans (by decide : 8 ≤ 1273) vr.1
  have nBoxSub : (v.stackSp - 8).toNat = v.stackSp.toNat - 8 := u64_sub_toNat_noWrap nBoxLo
  have vHi : v.stackSp.toNat ≤ STACK_MEM_HI.toNat := vr.2
  have sHi : STACK_MEM_HI.toNat < ACC_MEM_LO.toNat := by decide
  have sHiLt : STACK_MEM_HI.toNat + 8 ≤ 2 ^ 64 := by decide
  have nBoxFit : (v.stackSp - 8).toNat + 8 ≤ 2 ^ 64 := by omega
  let v1 := ({ v with stackSp := v.stackSp - 8 }).writeU64 (v.stackSp - 8) markets
  have v1Rm : StackRoom v1 1265 := ⟨by
    change 1265 ≤ (v.stackSp - 8).toNat
    have h1 := vr.1
    omega, by
    change (v.stackSp - 8).toNat ≤ STACK_MEM_HI.toNat
    omega⟩
  have v1Fr : MemStackOr v v1 (fun _ => False) := by
    have hst := (fwd_storeU64 (v.stackSp - 8) 0 markets { v with stackSp := v.stackSp - 8 } (by
      rw [u64_add_0]
      exact nBoxFit)).mem
    intro pt hnot
    have h8 : (8 : UInt64).toNat = 8 := rfl
    change v1.mem pt = ({ v with stackSp := v.stackSp - 8 }).mem pt
    rw [show v1 = ({ v with stackSp := v.stackSp - 8 }).writeU64 ((v.stackSp - 8) + 0) markets by rw [u64_add_0]]
    apply hst pt
    rintro (h1 | h2)
    · exact hnot (Or.inl h1)
    · have hlt := h2.2
      rw [u64_add_0] at hlt
      exact hnot (Or.inl (Nat.lt_of_lt_of_le hlt (by omega)))
  obtain ⟨t, tr, tf, -, table, invoke⟩ := stage_forward 1208 (a 4) (a 5) (a 6) (a 3) (a 7) (a 8) (a 9) v1Rm
  have vtFr : MemStackOr v t (fun _ => False) := v1Fr.trans_same tf
  have debT : Debited s i specs t := deb.stack h.shape vtFr
  have bumpEq : s.readU8 (p + PvOff.pdaBump) = t.readU8 (p + PvOff.pdaBump) := debT.bump.symm
  have tailBranch (k : Unit → SolanaM Unit) : (if nacc > 11 && markets > 0 then (do
      let mktStart ← AccountView.nextCursor (a 10)
      let y ← cpiVaultTransfer7 (a 10) t.stackSp IxOp.withdrawCollateral pay (keyPtr (a 0))
        (s.readU8 (p + PvOff.pdaBump)) 1 mktStart markets
      k y)
    else (do
      let y ← cpiVaultTransfer7 (a 10) t.stackSp IxOp.withdrawCollateral pay (keyPtr (a 0))
        (s.readU8 (p + PvOff.pdaBump)) 1 0 0
      k y)) t =
      (cpiVaultTransfer7 (a 10) t.stackSp IxOp.withdrawCollateral pay (keyPtr (a 0))
        (t.readU8 (p + PvOff.pdaBump)) 1 trailing markets >>= k) t := by
    rw [bumpEq]
    by_cases more : nacc > 11
    · have h11 : (11 : UInt64).toNat = 11 := rfl
      have h1 : (1 : UInt64).toNat = 1 := rfl
      have h13 : (13 : UInt64).toNat = 13 := rfl
      have h0 : (0 : UInt64).toNat = 0 := rfl
      have mktPos : markets > 0 := by
        by_cases z : im0 = 0
        · simp only [z, BEq.rfl, ↓reduceIte]
          have hgt := UInt64.lt_iff_toNat_lt.mp more
          have hsub := u64_sub_toNat_noWrap (show (11 : UInt64).toNat ≤ (nacc).toNat by omega)
          exact UInt64.lt_iff_toNat_lt.mpr (by omega)
        · have hf := h.format z
          have hge13 := UInt64.le_iff_toNat_le.mp hf.1
          have hge11 := UInt64.le_iff_toNat_le.mp h.len
          have hsub1 : (nacc - 1).toNat = (nacc).toNat - 1 := u64_sub_toNat_noWrap (by omega)
          have hsub2 : (nacc - 1 - 11).toNat = (nacc - 1).toNat - 11 := u64_sub_toNat_noWrap (by omega)
          have hsh : ((nacc - 1 - 11) >>> 1).toNat = (nacc - 1 - 11).toNat / 2 := by
            rw [UInt64.toNat_shiftRight, show (1 : UInt64).toNat % 64 = 1 from rfl, Nat.shiftRight_eq_div_pow]
          simp only [beq_false_of_ne z, Bool.false_eq_true, ↓reduceIte]
          exact UInt64.lt_iff_toNat_lt.mpr (by omega)
      have cond : (decide (nacc > 11) && decide (markets > 0)) = true := by
        rw [Bool.and_eq_true]
        exact ⟨decide_eq_true more, decide_eq_true mktPos⟩
      have ten : 10 < specs.length := h.length
      have nc0 := ((nextCursor_ok_iff ..).mp (h.valid.nextCursor_at ten)).2
      obtain ⟨lo, vr', ro, ofl, fc, ci, hi⟩ := h.shape
      have h10Lo : (a 2).toNat + 88 ≤ (a 10).toNat := by omega
      have h10Hi : (a 10).toNat + 88 < 2 ^ 64 := by omega
      have ncT : AccountView.nextCursor (a 10) t = .ok (a 11) t := by
        refine (nextCursor_ok_iff ..).mpr ⟨rfl, ?_⟩
        have hDup : t.readU8 (a 10) = s.readU8 (a 10) := debT.rest _ h10Lo (by omega)
        have hLen : t.readU64 (a 10 + ABI.accDataLenOffset) = s.readU64 (a 10 + ABI.accDataLenOffset) := by
          have hoff : ABI.accDataLenOffset.toNat = 80 := rfl
          have hadd1 : (a 10 + ABI.accDataLenOffset).toNat = (a 10).toNat + 80 := by
            rw [u64_add_toNat_noWrap (by omega), hoff]
          refine readU64_eq_of_mem_agree (by omega) fun z hz => ?_
          have hz1 := hz.1
          have hz2 := hz.2
          exact debT.rest z (by omega) (by omega)
        rw [hDup, hLen]
        exact nc0
      rw [cond]
      simp only [↓reduceIte, ite_eq_left more, bind_ok ncT]
    · have cond : (decide (nacc > 11) && decide (markets > 0)) = false := by
        rw [decide_eq_false more, Bool.false_and]
      have eq11 : nacc = 11 := UInt64.le_antisymm (UInt64.not_lt.mp more) h.len
      have imZ : im0 = 0 := by
        by_cases nz : im0 = 0
        · exact nz
        · have hf := (h.format nz).1
          rw [eq11] at hf
          exact absurd hf (by decide)
      have mkt0 : markets = 0 := by
        simp only [imZ, BEq.rfl, ↓reduceIte, eq11, UInt64.sub_self]
      rw [cond]
      simp only [Bool.false_eq_true, ↓reduceIte, ite_eq_right more, mkt0]
  refine ⟨t, tr, debT, table, ?_⟩
  refine run.trans ((congrFun (ite_eq_left pos) _).trans ?_)
  rw [sub12]
  have stepNBox (k : UInt64 → SolanaM Unit) : (do
      let nBox ← stackAlloc 8
      storeU64 nBox 0 markets
      let nMkts ← loadU64 nBox 0
      k nMkts) v = k markets v1 := by
    simp only [Bind.bind, SolanaM.bind, stackAlloc, storeU64, loadU64, rawStackAlloc, rawStoreU64,
      rawLoadU64, u64_add_0, show (8 + 7 &&& 18446744073709551608 : UInt64) = 8 from rfl]
    rw [SvmState.readU64_writeU64_same]
  refine (stepNBox _).trans ?_
  refine (bind_ok (require_succeeds _ _ _ (decide_eq_true limit))).trans ?_
  refine (bind_ok (require_succeeds _ _ _ (decide_eq_true h.enough))).trans ?_
  unfold stage at invoke
  refine (invoke _).trans ?_
  exact tailBranch _

/-- A matured full or partial burn on an idle portfolio needs no scan or live-feed assumptions. -/
theorem idle_reaches_core (h : Ready s i specs width) (pos : pay > 0) (limit : markets ≤ MAX_LEGS) (flat : im0 = 0)
    (inactive : ∀ j : UInt64, j < MAX_LEGS →
      s.readU8 (f + PflOff.headerSize + j * PflOff.legStride + LegOff.active) = 0) :
    ∃ t, AtCore s i specs t :=
  paying_reaches_core h (h.idleChecks flat inactive) pos limit

/-- Finalize a successful signed transfer using only the returned portfolio's equity and margin. -/
theorem AtCore.finish {t : SvmState} (atCall : AtCore s i specs t)
    (called : cpiVaultTransfer7 (a 10) t.stackSp IxOp.withdrawCollateral pay
      (keyPtr (a 0)) (t.readU8 (p + PvOff.pdaBump)) 1 trailing markets t = .ok () u)
    (fits : (u.readU64 (f + PflOff.capital)).toNat + (u.readU64 (f + PflOff.totalLockedMm)).toNat < 2 ^ 64)
    (safe : u.readU64 (f + PflOff.totalIm) = 0 ∨ u.readU64 (f + PflOff.totalIm) ≤
      (u.readU64 (f + PflOff.capital) + u.readU64 (f + PflOff.totalLockedMm)) / 5) :
    handleWithdrawVault i s = .ok () u := by
  refine atCall.2.2.2.trans ((bind_ok called).trans ?_)
  unfold pvRequireExitGate
  iterate 3 refine (bind_ok (fwd_loadU64 _ _ _).run).trans ?_
  refine (bind_ok (fwd_checkedAdd64 _ _ _ fits).run).trans ?_
  apply require_succeeds
  simp only [Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq]
  exact safe.imp_left Or.inr

open LeanSVM.Verify.CpiInvokeAuto LeanSVM.Verify.CpiSlotEffect LeanSVM.Verify.CpiTrail
open LeanSVM.Verify.WireAuto.CpiBufAuto
open Percolator.Verify.TypedVaultCpiForward

variable {t : SvmState}

private theorem Ready.later (h : Ready s i specs width) {j : Nat} (lo : 3 ≤ j) (lt : j < specs.length) :
    (a 2).toNat + 88 ≤ (a j).toNat ∧ inAccMem (a j) 88 := by
  have two : 2 < specs.length := by omega
  have bound := (slot_bounds h.valid two (h.nd _ two)).2
  have sep := accOffsetNat_mono (show 2 + 1 ≤ j from lo) (Nat.le_of_lt lt)
  rw [accOffsetNat_succ two] at sep
  refine ⟨?_, (slot_bounds h.valid lt (h.nd j lt)).1.mono (Nat.le_add_right ..)⟩
  rw [h.valid.accPtr_toNat (Nat.le_of_lt two), h.valid.accPtr_toNat (Nat.le_of_lt lt)]
  omega

private theorem Debited.header (d : Debited s i specs t) (h : Ready s i specs width)
    {j : Nat} (lo : 3 ≤ j) (lt : j < specs.length) :
    t.mem (a j) = s.mem (a j) ∧
    HdrEq s t (a j) := by
  obtain ⟨low, span⟩ := h.later lo lt
  have hi := span.2
  refine ⟨d.rest _ low (by omega), HdrEq.of_unchanged span (fun z hz => ?_)⟩
  exact (d.rest z (Nat.le_trans low hz.1) (Nat.lt_of_le_of_lt hz.2 hi)).symm

private theorem Debited.walk (d : Debited s i specs t) (h : Ready s i specs width)
    {j n : Nat} (lo : 3 ≤ j) (fit : j + n ≤ specs.length) :
    Walk t (a j) ((List.range' j n).map (accPtr i specs)) := by
  induction n generalizing j with
  | zero => exact .done
  | succ n ih =>
    have lt : j < specs.length := by omega
    have slot := h.valid.slotsValid j lt
    simp only [ValidAccSlot, h.nd j lt, Bool.false_eq_true, ↓reduceIte] at slot
    obtain ⟨dup, hdr⟩ := d.header h lo lt
    rw [List.range'_succ, List.map_cons]
    exact .step (h.later lo lt).2 (dup.trans slot.1)
      (LinkedCpiAuto.nextCursor_of_hdr_agree dup (fun _ => hdr.dataLen) (h.valid.nextCursor_at lt))
      (ih (by omega) (by omega))

local notation "tailViews" => List.map (accPtr i specs) (List.range' 11 (UInt64.toNat markets))
local notation "fixed" => [a 4, a 5, a 6, a 3, a 7, a 8, a 9]
local notation "views" => fixed ++ tailViews
local notation "buf" T:max => SvmState.stackSp T - 1208
local notation "packet" T:max => layout (a 4) (a 5) (a 6) (a 3) (a 7) (a 8) (a 9) (buf T) tailViews
local notation "accounts" T:max => Accounts (a 4) (a 5) (a 6) (a 3) (a 7) (a 8) (a 9) T tailViews
  (keyPtr (a 0)) (SvmState.readU8 T (p + PvOff.pdaBump))

private theorem Ready.space (h : Ready s i specs width) (limit : markets ≤ MAX_LEGS) :
    11 + (markets).toNat ≤ specs.length := by
  have n := UInt64.le_iff_toNat_le.mp h.enough
  have cap : (markets).toNat ≤ 8 := UInt64.le_iff_toNat_le.mp limit
  have k : (11 : UInt64).toNat = 11 := rfl
  rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt h.valid.lenLt64, u64_add_toNat_noWrap (by omega)] at n
  exact n

private theorem Ready.indices (h : Ready s i specs width) (limit : markets ≤ MAX_LEGS) :
    ∀ z ∈ views, ∃ j, 3 ≤ j ∧ j < specs.length ∧ z = a j := by
  intro z hz
  rcases List.mem_append.mp hz with hw | hw
  · obtain ⟨j, hj, rfl⟩ := List.mem_map.mp
      (show z ∈ [4, 5, 6, 3, 7, 8, 9].map (accPtr i specs) from hw)
    have range : ∀ k ∈ [4, 5, 6, 3, 7, 8, 9], 3 ≤ k ∧ k < 11 := by simp
    exact ⟨j, (range _ hj).1, Nat.lt_of_lt_of_le (range _ hj).2 h.length, rfl⟩
  · obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hw
    obtain ⟨off, hi, eq⟩ := List.mem_range'.mp hj
    have endBound := h.space limit
    exact ⟨j, by omega, by omega, rfl⟩

private theorem Debited.trail (d : Debited s i specs t) (h : Ready s i specs width) (limit : markets ≤ MAX_LEGS) :
    Walk t trailing tailViews := by
  by_cases more : nacc > 11
  · rw [ite_eq_left more]
    exact d.walk h (by decide) (h.space limit)
  · rw [ite_eq_right more]
    have bound := h.space limit
    have le : (nacc).toNat ≤ 11 :=
      Nat.le_of_not_gt (fun gt => more (UInt64.lt_iff_toNat_lt.mpr gt))
    rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt h.valid.lenLt64] at le
    have zero : (markets).toNat = 0 := by omega
    rw [zero]
    exact .done

/-- After the receipt burn, the handler presents the exact capped amount on a signed Core call.
    If the nested call succeeds it returns the transfer's actual post-state. -/
theorem paying_transfer (h : Ready s i specs width) (checks : MarketChecks s i specs) (pos : pay > 0)
    (limit : markets ≤ MAX_LEGS) :
    ∃ t, AtCore s i specs t ∧ (accounts t →
      ∃ u, CpiInvokeSpec t u (packet t).call (a 10) ⟨buf t + 1120, 9⟩ (packet t).entries views ∧
        memReadBytes u.mem ((packet t).call.inv u).dataPtr 9 = [IxOp.withdrawCollateral] ++ u64ToLeBytes pay ∧
        CpiStaging.CfgKept t u ∧
        (Admitted t u (packet t).call → ∃ v,
          cpiVaultTransfer7 (a 10) t.stackSp IxOp.withdrawCollateral pay
            (keyPtr (a 0)) (t.readU8 (p + PvOff.pdaBump)) 1 trailing markets t = .ok () v ∧
          CpiForwardSpec t u v (packet t).call (a 10) ⟨buf t + 1120, 9⟩ (packet t).entries views 1208)) := by
  obtain ⟨t, reach⟩ := paying_reaches_core h checks pos limit
  refine ⟨t, reach, fun acc => ?_⟩
  have bg : CpiScratchBudget t 1208 (t.stackSp - 1208) :=
    .of_room (reach.1.mono (by decide)) (UInt64.lt_iff_toNat_lt.mpr reach.1.1)
  exact transfer bg reach.2.2.1 acc (reach.2.1.trail h limit) (by simp) limit

open LeanSVM.Verify.CalleeLinkDepth LeanSVM.Verify.LinkedCpiAuto LeanSVM.Verify.OpContractAuto
open Percolator.Verify.PromiseLinkedCoreCpi Percolator.Verify.TypedChainComposition
open Percolator.Verify.PromiseInsBufWithdrawFwd (Registered)
open LeanSVM.Verify.TxCpiFrameAuto

variable {reg : ProgramRegistry} {d : Nat} {fb : VerifyCpiFullHandler} {linked : List (List UInt8)}
  {caller : Pubkey} {stack : List Pubkey}

local notation "pid" => accKey s (a 10)
local notation "runtime" => linkedCore reg (d + 1) fb (caller :: stack) linked

private theorem paid_change {v : SvmState}
    (h : Ready s i specs width) (reach : AtCore s i specs t) (limit : markets ≤ MAX_LEGS)
    (acc : accounts t) (cfg : Registered pid reg fb caller stack) (handler : t.cpiHandler = runtime)
    (member : pubkeyToBytes pid ∈ u.linkedCalleeProgs)
    (classic : accKey s (a 9) = splTokenProgId) (room : 72 ≤ (s.readU64 (a 3 + ABI.accDataLenOffset)).toNat)
    (funds : CalleeFunds u.mem ((packet t).call.inv u))
    (spec : CpiForwardSpec t u v (packet t).call (a 10) ⟨buf t + 1120, 9⟩ (packet t).entries views 1208)
    (bytes : memReadBytes u.mem ((packet t).call.inv u).dataPtr 9 = [IxOp.withdrawCollateral] ++ u64ToLeBytes pay) :
    (splBalance u (a 3)).toNat + (pay).toNat = (splBalance v (a 3)).toNat ∧
      CpiHeader.Live v (a 3) (accOwner s (a 3)) (s.readU64 (a 3 + ABI.accDataLenOffset)).toNat := by
  obtain ⟨tag, amt⟩ := amount_packet bytes
  have hi := reach.1.2
  have de := reach.2.1
  have ten : 10 < specs.length := h.length
  have hp := (h.later (by decide) ten).2
  have prog := (isProgInv_iff_readPubkey pid u _).mpr
    ((spec.wire.programKey_inAccMem hp hi).trans (de.header h (by decide) ten).2.key)
  have eq : (packet t).entries.map Prod.fst = views := by
    simp [layout, TypedInsCpiForward.withdrawEntries, List.map_map, Function.comp_def]
  obtain ⟨res, nd⟩ := ordered spec.wire hi acc.mems eq acc.distinct
  have geom := serialized_geometry h.valid (v := t) («views» := views)
    (by
      intro z hz
      obtain ⟨j, _, lt, rfl⟩ := h.indices limit z hz
      exact ⟨j, lt, h.nd j lt, rfl⟩)
    (by
      intro z hz
      obtain ⟨j, lo, lt, rfl⟩ := h.indices limit z hz
      exact (de.header h lo lt).2.dataLen)
    acc.distinct spec.wire.infosEnd
  have fit : ((packet t).call.inv u).dataPtr.toNat + 9 ≤ 2 ^ 64 := by
    rw [spec.wire.dataPtr]
    have bg : CpiScratchBudget t 1208 (buf t) :=
      .of_room (reach.1.mono (by decide)) (UInt64.lt_iff_toNat_lt.mpr reach.1.1)
    exact Nat.le_trans (bg.fit (k := 1120) (w := 9) (by decide)).2 (Nat.le_trans hi (by decide))
  let ip := (packet t).call.infosPtr
  have token : accKey u (a 9) = splTokenProgId :=
    (keyAbove_window (AccWindow.of_inAccMem (acc.mems (a 9) (by simp)))
      (fun pt hx => spec.wire.above pt (Nat.le_trans hi hx))).trans
        ((de.header h (by decide) (by omega : 9 < specs.length)).2.key.trans classic)
  have wr := spec.ok.writable_view (i := 3) (w := 1) (sg := 0) (infoPtr := ip + 56 + 56 + 56)
    spec.wire hi (AccWindow.of_inAccMem (acc.mems (a 3) (by simp))) rfl (by decide)
    (acc.writable (a 3) (by simp))
  have dst : expectedCpiInfo t (ip + 56 + 56 + 56) (a 3) ∈ ((packet t).call.inv u).infos := by
    rw [spec.wire.infos]
    exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
  have size : 72 ≤ (t.readU64 (a 3 + ABI.accDataLenOffset)).toNat :=
    (de.header h (by decide) (by omega : 3 < specs.length)).2.dataLen.symm ▸ room
  have policy := stack_policy d linked cfg.covered cfg.token cfg.system cfg.policy
  have enough : 3 < (expectedCpiInfosList t ip views).length := by simp [expectedCpiInfosList]
  have credit := linked_core_credit .collateral spec.ok.run (spec.wire.handler.trans handler)
    cfg.dispatch prog cfg.not22 funds policy spec.wire.dataLen fit tag res nd geom enough
    dst wr (cpiModeOf_committed prog member) size (by
      simp only [calleeViewMetas, cpiResolved, res, Option.getD_some]
      exact fun _ => token)
  dsimp only at credit
  rw [show u.readU64 (((packet t).call.inv u).dataPtr + 1) = pay from amt] at credit
  have before := (de.header h (by decide) (by omega : 3 < specs.length)).2
  have span := acc.mems (a 3) (by simp)
  exact ⟨credit.2.1, CpiHeader.Live.before_call before span hi spec.wire.above credit.2.2⟩

open LeanSVM.Verify.TxCommitFrame Percolator.Verify.AbstractVaultSpecs

variable (s i specs) in
abbrev quote := pay

variable (s i specs) in
abbrev trailCount := markets

variable (i specs) in
def ExitGate (v : SvmState) : Prop :=
  (v.readU64 (f + PflOff.capital)).toNat + (v.readU64 (f + PflOff.totalLockedMm)).toNat < 2 ^ 64 ∧
  (v.readU64 (f + PflOff.totalIm) = 0 ∨ v.readU64 (f + PflOff.totalIm) ≤
    (v.readU64 (f + PflOff.capital) + v.readU64 (f + PflOff.totalLockedMm)) / 5)

variable (s i specs reg d fb linked caller stack) in
/-- The staged call, successful transfer and destination balance precede the margin check.
    Only a passing gate gives a dispatch success and committed result. -/
def Paid (result : SvmState → Prop) : Prop :=
  ∃ site, AtCore s i specs site ∧
    (accounts site → site.cpiHandler = runtime → pubkeyToBytes pid ∈ site.linkedCalleeProgs →
      Registered pid reg fb caller stack →
      ∃ staged, CpiInvokeSpec site staged (packet site).call (a 10) ⟨buf site + 1120, 9⟩ (packet site).entries views ∧
        (CalleeFunds staged.mem ((packet site).call.inv staged) → Admitted site staged (packet site).call →
          ∃ post, cpiVaultTransfer7 (a 10) site.stackSp IxOp.withdrawCollateral pay
            (keyPtr (a 0)) (site.readU8 (p + PvOff.pdaBump)) 1 trailing markets site = .ok () post ∧
            (splBalance staged (a 3)).toNat + (pay).toNat = (splBalance post (a 3)).toNat ∧
            (ExitGate i specs post →
            PercolatorVault.dispatch i s = .ok () post ∧ result post)))

variable {c : Chain} {ms : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray} {progId : Pubkey}
  (b : TxSlotBundle c ms sg ix progId 11)
local notation "start" => serializeTxWithLinkedCpi c ms sg ix progId runtime linked
local notation "dest" => (3 : Fin 11)
local notation "finish" => executeChainTxnWithLinkedCpi c progId PercolatorVault.dispatch ms sg ix runtime linked

variable (reg d fb linked caller stack) in
abbrev Settlement : Prop :=
    Paid start ACC_MEM_LO b.specs reg d fb linked caller stack fun post =>
      CpiHeader.Live post (b.slotPtr 3) (b.acct dest).owner (b.acct dest).data.size ∧
      ∃ acct, (finish).accts (b.key dest) = some acct ∧ acct.lamports ≠ 0 ∧
        (b.acct dest).splAmount.toNat + (quote start ACC_MEM_LO b.specs).toNat = acct.splAmount.toNat

/-- For a successful linked classic SPL call and a passing exit gate, commit adds the exact capped
    quote to the surviving destination. The caller must supply a writable, nonduplicate token slot. -/
theorem linked_withdraw
    (h : Ready start ACC_MEM_LO b.specs (UInt64.ofNat ix.size))
    (checks : MarketChecks start ACC_MEM_LO b.specs)
    (pos : quote start ACC_MEM_LO b.specs > 0) (limit : trailCount start ACC_MEM_LO b.specs ≤ MAX_LEGS)
    (op : (start).readU8 (afterAccsPtr ACC_MEM_LO b.specs + 8) = 3)
    (classic : accKey (start) (b.slotPtr 9) = splTokenProgId)
    (wr : WritableSlot b dest) (size : (b.acct dest).data.size = 165) :
    Settlement reg d fb linked caller stack b := by
  obtain ⟨site, reach, stageCall⟩ := paying_transfer h checks pos limit
  refine ⟨site, reach, fun acc handler member cfg => ?_⟩
  obtain ⟨staged, wire, bytes, kept, run⟩ := stageCall acc
  refine ⟨staged, wire, fun funds ok => ?_⟩
  obtain ⟨post, called, spec⟩ := run ok
  have data : (start).readU64 (b.slotPtr 3 + ABI.accDataLenOffset) = 165 :=
    (LeanSVM.Verify.CpiCallerTransport.AccountImage.of_input b (st := start) rfl dest wr.1).2.length (n := 165) size
  obtain ⟨credit, survived⟩ := paid_change h reach limit acc cfg handler (kept.2.2.symm ▸ member) classic
    (Nat.le_trans (by decide : 72 ≤ (165 : UInt64).toNat) (Nat.le_of_eq (congrArg UInt64.toNat data.symm)))
    funds spec bytes
  refine ⟨post, called, credit, fun gate => ?_⟩
  have ixLen := Nat.le_trans (by decide : 1 ≤ (9 : UInt64).toNat) (UInt64.le_iff_toNat_le.mp h.packet)
  have code : CheckedDispatch.OpcodeInput 3 ACC_MEM_LO start := ⟨_, _, _, _, h.valid.parseIxOnly_valid, ixLen, op⟩
  have runOk := (TypedCertifiedPercolatorVault.dispatch_eq_of_opcode code).trans
    (reach.finish called gate.1 gate.2)
  have dst := CpiHeader.Live.of_slot (j := dest) (before := start) (t := post) (post := post)
    b rfl wr.1 rfl survived
  refine ⟨runOk, dst, ?_⟩
  unfold executeChainTxnWithLinkedCpi
  simp only [runOk]
  have lt := Nat.lt_of_lt_of_le (by decide : 3 < 11) h.length
  have recD := record h.valid lt (h.nd 3 lt) (l := VaultTokenFields.size)
    (UInt64.le_trans (by decide : VaultTokenFields.size ≤ 165) (UInt64.le_of_eq data.symm))
  have before : AccMemUnchanged b.sPre staged (b.dataPtr 3) VaultTokenFields.size := by
    intro z hz
    have le := Nat.le_trans recD.span.1 hz.1
    have lo := Nat.le_trans (h.later (by decide) lt).1 (Nat.le_trans recD.lo hz.1)
    exact ((reach.2.1.rest z lo (Nat.lt_of_le_of_lt hz.2 recD.span.2)).symm).trans
      (wire.above z (Nat.le_trans reach.1.2 le)).symm
  have fit : VaultTokenFields.size.toNat ≤ (b.acct dest).data.size := size ▸ by decide
  exact commitEffect (i := dest) (s := staged) (t := post) (svm_codec VaultTokenFields)
    (fun pre out => pre.amount.toNat + (quote start ACC_MEM_LO b.specs).toNat = out.amount.toNat)
    wr dst.funded dst.owned dst.length fit before (fun _ _ => rfl) credit

open LeanSVM.Verify.LinkedCpiAuto
open LeanSVM.Verify.ConstructiveChainAuto LeanSVM.Verify.ConstructiveExitAuto
open Percolator.Verify.PromiseVaultDelayedExitFwd Percolator.Verify.PromiseDelayedExitFwdKit
variable {vault receipt owner pfl perc : Pubkey} {mkts : List TxAccMeta}
local notation "req" => exitMetas vault receipt owner false (TxAccMeta.mk pfl false :: TxAccMeta.mk perc false :: mkts)
local notation "rec" => (1 : Fin 11)
local notation "root" => (0 : Fin 11)

private theorem ticket_ready (b : TxSlotBundle c ms sg ix progId 11)
    {st : SvmState} {w : UInt64} {ticket : PvRec} {pool : PvVault}
    (h : Entry st ACC_MEM_LO b.specs w)
    (read : PvRec.read st (b.dataPtr 1) = ticket) (supply : PvVault.read st (b.dataPtr 0) = pool)
    (le : st.readU64 (afterAccsPtr ACC_MEM_LO b.specs + 8 + 1) ≤ ticket.pending)
    (backed : ticket.pending ≤ ticket.shares) (reserved : ticket.pending ≤ pool.totalPending)
    (time : ticket.unlock ≤ st.slot) :
    Ready st ACC_MEM_LO b.specs w ∧
      quote st ACC_MEM_LO b.specs ≤ proRata (st.readU64 (afterAccsPtr ACC_MEM_LO b.specs + 8 + 1))
        ticket.exitCap ticket.pending := by
  subst ticket pool
  have bound (left right : UInt64) : min left right ≤ right := by
    change (if left ≤ right then left else right) ≤ right
    split
    · assumption
    · exact UInt64.le_refl _
  exact ⟨⟨h, le, backed, UInt64.le_trans le reserved, time⟩, bound _ _⟩

/-- Commit a request on an open or idle portfolio, wait to unlock, then redeem all or part.
    Both account reads refer to the request's committed result. The market and call checks remain. -/
theorem delayed_settlement {P : AgavePolicy} {request : ByteArray}
    (S : LocalTxSetup c req [owner] request progId) (signed : P.Signed [owner]) (funded : Funded c req)
    (R : Bound progId vault receipt owner c) (N : Pinned vault pfl perc c) {pnl : UInt64}
    (F : PortfolioReady c req pfl perc pnl)
    (navFit : (equity (pflOf c pfl)).toNat + pnl.toNat < 2 ^ 64)
    (tag : byteArrayRead request 0 = 5) (len : 9 ≤ request.size) (pos : 0 < ixReq request)
    (le : ixReq request ≤ (recOf c receipt).shares) (tot : (recOf c receipt).shares ≤ (vaultOf c vault).totalShares)
    (dead : DEAD_PV_SHARES ≤ (vaultOf c vault).totalShares - ixReq request) (idle : (recOf c receipt).pending = 0)
    (due : c.slot.toNat + (vaultOf c vault).delay.toNat < 2 ^ 64)
    (fitPend : (vaultOf c vault).totalPending.toNat + (ixReq request).toNat < 2 ^ 64) :
    let ticket := requested c vault pfl request (recOf c receipt)
    ∃ t next, ExitStep P progId PercolatorVault.dispatch S exitD t ∧
      next = advanceSlot (commitTx c req [owner] t) ticket.unlock ∧ c.slot.toNat ≤ next.slot.toNat ∧
      recOf next receipt = ticket ∧
      ∀ b : TxSlotBundle next ms sg ix progId 11,
      let st := serializeTxWithLinkedCpi next ms sg ix progId runtime linked
      let data := afterAccsPtr ACC_MEM_LO b.specs + 8
      Entry st ACC_MEM_LO b.specs (UInt64.ofNat ix.size) → MarketChecks st ACC_MEM_LO b.specs →
      b.key root = vault → b.key rec = receipt → b.nonDup root = true → b.nonDup rec = true →
      st.readU8 data = 3 → st.readU64 (data + 1) ≤ ixReq request →
      quote st ACC_MEM_LO b.specs > 0 → trailCount st ACC_MEM_LO b.specs ≤ MAX_LEGS →
      accKey st (b.slotPtr 9) = splTokenProgId → WritableSlot b (3 : Fin 11) → (b.acct 3).data.size = 165 →
      quote st ACC_MEM_LO b.specs ≤ proRata (st.readU64 (data + 1)) ticket.exitCap ticket.pending ∧
      Settlement reg d fb linked caller stack b := by
  intro ticket
  obtain ⟨t, step, stored, updated⟩ := vault_request_withdraw_exists S signed funded R N F navFit tag len
    pos le tot dead idle due fitPend
  let next := advanceSlot (commitTx c req [owner] t) ticket.unlock
  refine ⟨t, next, step, rfl, wait_of_delay due, stored, ?_⟩
  intro b st data h checks kv kr nv nr op qty value limit classic wr size
  have read : PvRec.read st (b.dataPtr 1) = ticket :=
    (readSized b (st := st) (svm_codec PvRec) rfl nr h.record.2.1).trans
      (show recOf next (b.key rec) = ticket from kr.symm ▸ (show recOf next receipt = ticket from stored))
  have head : PvVault.read st (b.dataPtr 0) = vaultOf next vault :=
    (readSized b (st := st) (svm_codec PvVault) rfl nv h.vaultHeader.2.1).trans (congrArg (vaultOf next) kv)
  have reserved : ticket.pending ≤ (vaultOf next vault).totalPending := by
    change ixReq request ≤ (vaultOf (commitTx c req [owner] t) vault).totalPending
    rw [updated]
    apply UInt64.le_iff_toNat_le.mpr
    dsimp only
    rw [u64_add_toNat_noWrap fitPend]
    exact Nat.le_add_left ..
  obtain ⟨ready, cap⟩ := ticket_ready b h read head qty le reserved (UInt64.le_refl _)
  exact ⟨cap, linked_withdraw b ready checks value limit op classic wr size⟩

section WithdrawVaultContract
open LeanSVM.Verify.HandlerContract LeanSVM.Verify.HandlerContract.StrictInput
open LeanSVM.Verify.Query
open LeanSVM.Compiler LeanSVM.Compiler.ProgramMachine LeanSVM.Compiler.LowerObservation
open LeanSVM.Compiler.CertifiedAdmissibility LeanSVM.Verify.CertifiedProgramAuto
open LeanSVM.Verify.CheckedDispatch (CheckedCursorRuntimeObligations)
open Percolator.Verify.TypedCertifiedPercolatorVault

/-- Every read executed by `WithdrawVault`'s fixed-account query (`withdrawQuery`) stays inside
    the serialized account data, including on every rejection branch (SIMD-0460), while dynamic
    trailing-market scans in `withdrawClock` are separately guarded by runtime `dataLen` checks. -/
theorem withdrawVault_bounded (n : UInt64) : (withdrawAction n).Bounded := by
  intro y _
  svm_query_bounds [withdrawAction, withdrawQuery, pvCheckTokenProg]

/-- Every successful `WithdrawVault` local update writes distinct, writable, program-owned,
    in-bounds vault and receipt accounts. -/
theorem withdrawVault_safe (n : UInt64) : (withdrawAction n).Safe := by
  intro y slot v res fs₁ fs₂ h
  obtain ⟨_, hRead, _, hF1, hF2⟩ := (Query.CpiUpdate2.eval_ok ..).mp h
  svm_query_ok [withdrawAction, withdrawQuery, pvCheckTokenProg] at hRead
  obtain ⟨_, wrV, wrR, _, ne, _, ⟨ownV, szV, _⟩, _, _, _, ownR, szR, _⟩ := hRead
  have ne' : y.key .vault ≠ y.key .receipt :=
    fun heq => Bool.noConfusion ((congrArg (!·) (decide_eq_true heq)).symm.trans ne)
  have vSize : PvOff.size.toNat ≤ (y.acct .vault).data.size := by
    have hle := UInt64.le_iff_toNat_le.mp (UInt64.le_of_eq szV.symm)
    rw [UInt64.toNat_ofNat'] at hle
    exact Nat.le_trans hle (Nat.mod_le _ _)
  have rSize : PvRecOff.size.toNat ≤ (y.acct .receipt).data.size := by
    have hle := UInt64.le_iff_toNat_le.mp (UInt64.le_of_eq szR.symm)
    rw [UInt64.toNat_ofNat'] at hle
    exact Nat.le_trans hle (Nat.mod_le _ _)
  refine ⟨ne', wrV, of_decide_eq_true ownV, ?_, wrR, of_decide_eq_true ownR, ?_⟩
  · intro g hg
    rw [← hF1] at hg
    refine Nat.le_trans ?_ vSize
    revert g
    simp [withdrawAction, withdrawVaultWrites, Writes.put, Writes.nil]
    decide
  · intro g hg
    rw [← hF2] at hg
    refine Nat.le_trans ?_ rSize
    revert g
    simp [withdrawAction, withdrawReceiptWrites, Writes.put, Writes.nil]
    decide

def withdrawVaultIndex {ms : List TxAccMeta} (hLen : 11 ≤ ms.length) : WithdrawPos → Fin ms.length
  | .vault => ⟨0, by omega⟩
  | .receipt => ⟨1, by omega⟩
  | .owner => ⟨2, by omega⟩
  | .destTok => ⟨3, by omega⟩
  | .dex => ⟨4, by omega⟩
  | .vaultPfl => ⟨5, by omega⟩
  | .vaultAuthPda => ⟨6, by omega⟩
  | .mint => ⟨7, by omega⟩
  | .dexVault => ⟨8, by omega⟩
  | .tokProg => ⟨9, by omega⟩
  | .percProg => ⟨10, by omega⟩

private abbrev vEntry {c : Chain} {wm : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray} {progId : Pubkey}
    (S : Prefix 11 c wm sg ix progId) (sp : UInt64) : SvmState :=
  { S.slots.sPre with stackSp := sp }

private theorem withdrawVault_required {c : Chain} {wm : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray}
    {progId : Pubkey} (S : Prefix 11 c wm sg ix progId) (hLen : 11 ≤ wm.length) (pos : WithdrawPos) :
    S.slots.nonDup (withdrawVaultIndex hLen pos) = true := by
  apply S.full
  cases pos
  all_goals simp [withdrawVaultIndex]

/-- Routing opcode-3 `PercolatorVault.dispatch` directly into `(withdrawAction n).run (withdrawClock ...)`. -/
theorem withdrawVault_route {c : Chain} {wm : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray} {progId : Pubkey}
    (S : Prefix 11 c wm sg ix progId) (hLen : 11 ≤ wm.length) (tag : byteArrayRead ix 0 = 3) (sp : UInt64) :
    PercolatorVault.dispatch ACC_MEM_LO (vEntry S sp) =
      (withdrawAction (UInt64.ofNat wm.length)).run
        (withdrawClock (UInt64.ofNat wm.length) (S.slots.slotPtr 0) (S.slots.slotPtr 5) (S.slots.slotPtr 10))
        (Query.slotCursor S.slots (withdrawVaultIndex hLen)) (vEntry S sp) := by
  have op := StrictInput.opcode S.bounds tag (by decide) progId sp
  have hv := Contract.stack_input sp S.slots.validInput
  have h11 : 11 ≤ S.slots.specs.length := by simpa only [TxSlotBundle.specs, txAccSpecs_length] using hLen
  have hLenEq : UInt64.ofNat S.slots.specs.length = UInt64.ofNat wm.length := by
    simp only [TxSlotBundle.specs, txAccSpecs_length]
  have count : decide (UInt64.ofNat S.slots.specs.length ≥ 11) = true := decide_eq_true (UInt64.le_iff_toNat_le.mpr
    (((UInt64.toNat_ofNat' ..).trans (Nat.mod_eq_of_lt hv.lenLt64)).symm ▸ h11))
  have nc (j : Nat) (hj : j < 10) : AccountView.nextCursor (S.slots.slotPtr j) (vEntry S sp) =
      .ok (S.slots.slotPtr (j + 1)) (vEntry S sp) :=
    hv.nextCursor_at (Nat.lt_of_lt_of_le (Nat.lt_succ_of_lt hj) h11)
  have nd (j : Nat) (hj : j < 11) : PercolatorVault.requireNonDup (S.slots.slotPtr j) (vEntry S sp) =
      .ok () (vEntry S sp) :=
    hv.requireNonDup_at (k := j) (Nat.lt_of_lt_of_le hj h11)
      (S.slots.hNonDup ⟨j, Nat.lt_of_lt_of_le hj hLen⟩ (S.full _ hj)) PErr.aliasedAccounts
  refine Eq.trans (show _ = handleWithdrawVault ACC_MEM_LO (vEntry S sp) from dispatch_eq_of_opcode op) ?_
  unfold handleWithdrawVault
  refine (bind_ok hv.parseIxOnly_valid).trans ?_
  dsimp only
  refine (bind_ok (require_succeeds _ _ _ count)).trans ?_
  iterate 10 refine (bind_ok (nc _ (by decide))).trans ?_
  iterate 11 refine (bind_ok (nd _ (by decide))).trans ?_
  rw [hLenEq]
  apply congrArg (fun cur => (withdrawAction (UInt64.ofNat wm.length)).run
    (withdrawClock (UInt64.ofNat wm.length) (S.slots.slotPtr 0) (S.slots.slotPtr 5) (S.slots.slotPtr 10))
    cur (vEntry S sp))
  congr 1
  funext pos
  cases pos
  all_goals rfl

/-- Post-CPI `pvRequireExitGate` discharge from exact post-call `vaultPfl` word readbacks
    (`capital = freeCap - pay`, `totalLockedMm = lockedMm`, `totalIm = preIm`) and pre-state bounds. -/
theorem pvRequireExitGate_of_post_pfl {pflData payout freeCap lockedMm preIm : UInt64} {post : SvmState}
    (hCap : post.readU64 (pflData + PflOff.capital) = freeCap - payout)
    (hLk : post.readU64 (pflData + PflOff.totalLockedMm) = lockedMm)
    (hIm : post.readU64 (pflData + PflOff.totalIm) = preIm)
    (hFit : freeCap.toNat + lockedMm.toNat < 2 ^ 64)
    (hLe : payout ≤ freeCap)
    (hGate : preIm = 0 ∨ preIm ≤ (freeCap - payout + lockedMm) / 5) :
    pvRequireExitGate pflData payout post = .ok () post := by
  unfold pvRequireExitGate
  have hpay : payout.toNat ≤ freeCap.toNat := UInt64.le_iff_toNat_le.mp hLe
  have hFit' : (freeCap - payout).toNat + lockedMm.toNat < 2 ^ 64 := by
    rw [UInt64.toNat_sub_of_le _ _ hLe]
    omega
  have hcond : (payout == 0 || preIm == 0 || preIm <= (freeCap - payout + lockedMm) / 5) = true := by
    cases hGate with
    | inl h0 =>
      exact (Bool.or_eq_true _ _).mpr (Or.inl ((Bool.or_eq_true _ _).mpr (Or.inr (beq_iff_eq.mpr h0))))
    | inr h1 => exact (Bool.or_eq_true _ _).mpr (Or.inr (decide_eq_true h1))
  iterate 3 refine (bind_ok_iff ..).mpr ⟨_, post, rfl, ?_⟩
  rw [hCap, hLk, hIm]
  refine (bind_ok_iff ..).mpr ⟨_, post, (checkedAdd64_ok_iff ..).mpr ⟨hFit', rfl, MathAuto.toNat_add_eq hFit', rfl⟩, ?_⟩
  exact require_succeeds _ _ _ hcond

/-- Post-CPI `pvRequireExitGate` discharge directly from `coreCollatContract` post-state readbacks
    on `vaultPfl`, bridging `PromiseCoreDebitFwd.coreCollatContract_apply_effects` into
    `pvRequireExitGate_of_post_pfl`. -/
theorem collat_post_pfl_exit_gate
    {dex pfl mint vault dst : Pubkey} {db : HandlerContract.AccountDb} {amt : UInt64}
    {pflData : Ptr} {post : SvmState}
    (hSzDex : (db dex).data.size = Dex.size.toNat)
    (hSzPfl : (db pfl).data.size = PflOff.size.toNat)
    (hSzV : (db vault).data.size = 165) (hSzDst : (db dst).data.size = 165)
    (hDP : dex ≠ pfl) (hVD : vault ≠ dst) (hV0 : vault ≠ dex) (hV1 : vault ≠ pfl)
    (hD0 : dst ≠ dex) (hD1 : dst ≠ pfl)
    (hRead : ∀ off : UInt64, off.toNat + 8 ≤ PflOff.size.toNat →
      post.readU64 (pflData + off) =
        byteArrayReadU64 ((PromiseCoreDebitFwd.coreCollatContract dex pfl mint vault dst db amt).apply db pfl).data
          off.toNat)
    (hFit : (byteArrayReadU64 (db pfl).data PortfolioHeader.capitalOff.toNat).toNat +
      (byteArrayReadU64 (db pfl).data PortfolioHeader.totalLockedMmOff.toNat).toNat < 2 ^ 64)
    (hLe : amt ≤ byteArrayReadU64 (db pfl).data PortfolioHeader.capitalOff.toNat)
    (hGate : byteArrayReadU64 (db pfl).data PortfolioHeader.totalImOff.toNat = 0 ∨
      byteArrayReadU64 (db pfl).data PortfolioHeader.totalImOff.toNat ≤
        (byteArrayReadU64 (db pfl).data PortfolioHeader.capitalOff.toNat - amt +
          byteArrayReadU64 (db pfl).data PortfolioHeader.totalLockedMmOff.toNat) / 5) :
    pvRequireExitGate pflData amt post = .ok () post := by
  obtain ⟨_, _, hCapEff, hLkEff, hImEff, _, _, _⟩ :=
    PromiseCoreDebitFwd.coreCollatContract_apply_effects hSzDex hSzPfl hSzV hSzDst hDP hVD hV0 hV1 hD0 hD1
  refine pvRequireExitGate_of_post_pfl ?_ ?_ ?_ hFit hLe hGate
  · exact (hRead PflOff.capital (by decide)).trans hCapEff
  · exact (hRead PflOff.totalLockedMm (by decide)).trans hLkEff
  · exact (hRead PflOff.totalIm (by decide)).trans hImEff

/-- Validated partial zero-payout `WithdrawVault` (`CpiUpdate2.verify_local`): covers any partial
    burn (`newRecSh ≠ 0`) whose capped payout is zero (`payout = 0`), skipping both receipt closure
    and Core CPI while passing the read-only exit gate. Takes a `TxExecState` witness (`time`) that
    `withdrawClock` succeeds at `c.slot` touching only stack memory. -/
theorem withdrawVault_zero_verified {c : Chain} {wm : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray}
    {progId : Pubkey} (S : Prefix 11 c wm sg ix progId) (hLen : 11 ≤ wm.length) (tag : byteArrayRead ix 0 = 3)
    {sp : UInt64} {w : SvmState}
    (time : TxExecState (fun _ => False)
      (withdrawClock (UInt64.ofNat wm.length) (S.slots.slotPtr 0) (S.slots.slotPtr 5) (S.slots.slotPtr 10))
      (vEntry S sp) c.slot w)
    (partialZero : ∀ v res fs₁ fs₂,
      (withdrawAction (UInt64.ofNat wm.length)).eval
        (Query.inputs c wm sg ix progId (withdrawVaultIndex hLen)) c.slot = .ok (v, res, fs₁, fs₂) →
      res.newRecSh ≠ 0 ∧ res.payout = 0) :
    ((withdrawAction (UInt64.ofNat wm.length)).localModel
      (Query.inputs c wm sg ix progId (withdrawVaultIndex hLen)) c.slot).Validates (fun _ _ => False)
      ⟨progId, wm, sg⟩ c (PercolatorVault.dispatch ACC_MEM_LO (vEntry S sp)) := by
  let act := withdrawAction (UInt64.ofNat wm.length)
  let args := Query.inputs c wm sg ix progId (withdrawVaultIndex hLen)
  refine act.verify_local (withdrawVault_safe _) (withdrawVault_bounded _) S.slots (withdrawVaultIndex hLen)
    (withdrawVault_required S hLen) sp c.slot time (withdrawVault_route S hLen tag sp) ?_
  intro v res fs₁ fs₂ ok
  obtain ⟨hNe0, hPay0⟩ := partialZero v res fs₁ fs₂ ok
  obtain ⟨hIx, hRead, hComp, hF1, hF2⟩ := (Query.CpiUpdate2.eval_ok ..).mp ok
  obtain ⟨_, _, _, hFit₁, _, _, hFit₂⟩ := withdrawVault_safe (UInt64.ofNat wm.length) args c.slot v res fs₁ fs₂ ok
  have hCapFit : v.freeCap.toNat + v.lockedMm.toNat < 2 ^ 64 := by
    dsimp only [act, withdrawAction, withdrawCompute, withdrawComputeSpec] at hComp
    simp only [Query.Scalar.eval_ok_bind, Query.Scalar.eval_ok_pure, Query.exists_unit] at hComp
    obtain ⟨_, _, _, _, _, _, _, _, hAdd, _⟩ := hComp
    by_cases hLt : v.freeCap.toNat + v.lockedMm.toNat < 2 ^ 64
    · exact hLt
    · simp [Query.Scalar.add, hLt] at hAdd
  have hFacts5 := S.facts 5 (by omega) (by decide)
  have hHv := S.slots.validInput
  have hLenS : 11 ≤ S.slots.specs.length := by simpa only [TxSlotBundle.specs, txAccSpecs_length] using hLen
  have hDL (j : Nat) (hj : j < 11) :
      (S.slots.sPre.readU64 (S.slots.slotPtr j + ABI.accDataLenOffset)).toNat =
        (S.slots.acct ⟨j, by omega⟩).data.size := by
    have hdl := (S.slots.slot_info (S.full ⟨j, by omega⟩ hj)).2.2.2.2.2.2.1
    rw [hdl, UInt64.toNat_ofNat', Nat.mod_eq_of_lt]
    exact Nat.lt_of_le_of_lt (Nat.le_add_right _ _) (S.bounds.2.1 wm[j] (List.getElem_mem (by omega)))
  have hB5 := slot_bounds hHv (show 5 < S.slots.specs.length by omega)
    (S.slots.hNonDup ⟨5, by omega⟩ (S.full ⟨5, by omega⟩ (by simp)))
  have hSep (j : Nat) (hj : j < 5) :
      (S.slots.dataPtr j).toNat + (S.slots.acct ⟨j, by omega⟩).data.size ≤ (S.slots.slotPtr 5).toNat := by
    have hBj := slot_bounds hHv (show j < S.slots.specs.length by omega)
      (S.slots.hNonDup ⟨j, by omega⟩ (S.full ⟨j, by omega⟩ (show j < 11 by omega)))
    have hMono := accOffsetNat_mono (accs := S.slots.specs) (show j + 1 ≤ 5 by omega) (by omega)
    rw [accOffsetNat_succ (show j < S.slots.specs.length by omega)] at hMono
    have hPj := hHv.accPtr_toNat (k := j) (by omega)
    have hP5 := hHv.accPtr_toNat (k := 5) (by omega)
    have hdlj := hDL j (by omega)
    have hB1 := hBj.1.2
    have hB2 := hBj.2
    simp only [TxSlotBundle.dataPtr, AccountView.dataPtr, TxSlotBundle.slotPtr, ABI.accDataOffset] at hdlj ⊢
    have hDj : (accPtr ACC_MEM_LO S.slots.specs j + 88).toNat = (accPtr ACC_MEM_LO S.slots.specs j).toNat + 88 :=
      u64_add_ofNat_toNat_noWrap (k := 88) (by omega)
    omega
  have hSep05 := hSep 0 (by decide)
  have hSep15 := hSep 1 (by decide)
  have hB5lo : ACC_MEM_LO.toNat ≤ (S.slots.slotPtr 5).toNat := by
    have hP5 := hHv.accPtr_toNat (k := 5) (by omega)
    simp only [TxSlotBundle.slotPtr]
    omega
  have hB5hi : (S.slots.slotPtr 5).toNat + (88 + (S.slots.acct ⟨5, by omega⟩).data.size) < 2 ^ 64 := by
    have hdl5 := hDL 5 (by decide)
    have hhi := hB5.1.2
    simp only [TxSlotBundle.slotPtr] at hdl5 ⊢
    omega
  let mid := act.midState S.slots (withdrawVaultIndex hLen) w fs₁ fs₂
  have fr1 := (writeWords_frame (base := S.slots.dataPtr 0)
    (sz := (S.slots.acct ⟨0, by omega⟩).data.size) (t := w) (by omega) hFit₁).2
  have fr2 := (writeWords_frame (base := S.slots.dataPtr 1)
    (sz := (S.slots.acct ⟨1, by omega⟩).data.size)
    (t := Contract.writeWords (S.slots.dataPtr 0) w fs₁) (by omega) hFit₂).2
  have hD5 : (S.slots.dataPtr 5).toNat = (S.slots.slotPtr 5).toNat + 88 :=
    u64_add_ofNat_toNat_noWrap (k := 88) (by omega)
  have midMem5 (z : Ptr) (hz : (S.slots.dataPtr 5).toNat ≤ z.toNat) :
      mid.mem z = S.slots.sPre.mem z :=
    (memStackOr_eq fr2 (by omega) (by omega)).trans
      ((memStackOr_eq fr1 (by omega) (by omega)).trans (memStackOr_eq time.mem (by omega) id))
  dsimp only [act] at hRead
  svm_query_ok [withdrawAction, withdrawQuery, pvCheckTokenProg] at hRead
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, szF, _, hReadEq⟩ := hRead
  have hPflSz : PflOff.size.toNat ≤ (S.slots.acct ⟨5, by omega⟩).data.size := by
    have hle := UInt64.le_iff_toNat_le.mp (UInt64.le_of_eq szF.symm)
    rw [UInt64.toNat_ofNat'] at hle
    exact Nat.le_trans hle (Nat.mod_le _ _)
  have h5Hi : (S.slots.dataPtr 5).toNat + PflOff.size.toNat < 2 ^ 64 := by omega
  have hPflWord (off : UInt64) (ho : off.toNat + 8 ≤ PflOff.size.toNat) :
      mid.readU64 (S.slots.dataPtr 5 + off) =
        byteArrayReadU64 (S.slots.acct ⟨5, by omega⟩).data off.toNat := by
    have ha : (S.slots.dataPtr 5 + off).toNat = (S.slots.dataPtr 5).toNat + off.toNat :=
      u64_add_toNat_noWrap (by omega)
    exact (readU64_eq_of_mem_agree (by omega) fun z hz => midMem5 z (Nat.le_trans (by omega) hz.1)).trans
      (hFacts5.readU64 off (Nat.le_trans ho hPflSz))
  have hCapEq : mid.readU64 (S.slots.dataPtr 5 + PflOff.capital) = v.freeCap := by
    cases hReadEq
    exact hPflWord PflOff.capital (by decide)
  have hLkEq : mid.readU64 (S.slots.dataPtr 5 + PflOff.totalLockedMm) = v.lockedMm := by
    cases hReadEq
    exact hPflWord PflOff.totalLockedMm (by decide)
  refine ⟨mid, ?_, rfl⟩
  dsimp only [act, withdrawAction, withdrawAfter]
  rw [beq_false_of_ne hNe0, hPay0]
  simp only [Bool.false_eq_true, show ¬ ((0 : UInt64) > 0) from by decide, ↓reduceIte]
  unfold pvRequireExitGate
  iterate 3 refine (bind_ok (fwd_loadU64 _ _ _).run).trans ?_
  change (checkedAdd64 (mid.readU64 (S.slots.dataPtr 5 + PflOff.capital))
      (mid.readU64 (S.slots.dataPtr 5 + PflOff.totalLockedMm)) >>= _) mid = .ok () mid
  rw [hCapEq, hLkEq]
  exact (bind_ok (fwd_checkedAdd64 _ _ _ hCapFit).run).trans (require_succeeds _ _ _ rfl)

/-- All outcomes of a partial zero-payout `WithdrawVault` refine `(withdrawAction n).localModel`,
    given a `TxExecState` witness (`time`) that `withdrawClock` succeeds at `c.slot` on the stack. -/
theorem withdrawVault_zero_refines {c : Chain} {wm : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray}
    {progId : Pubkey} (S : Prefix 11 c wm sg ix progId) (hLen : 11 ≤ wm.length) (tag : byteArrayRead ix 0 = 3)
    {w : SvmState}
    (time : TxExecState (fun _ => False)
      (withdrawClock (UInt64.ofNat wm.length) (S.slots.slotPtr 0) (S.slots.slotPtr 5) (S.slots.slotPtr 10))
      (vEntry S STACK_MEM_HI) c.slot w)
    (partialZero : ∀ v res fs₁ fs₂,
      (withdrawAction (UInt64.ofNat wm.length)).eval
        (Query.inputs c wm sg ix progId (withdrawVaultIndex hLen)) c.slot = .ok (v, res, fs₁, fs₂) →
      res.newRecSh ≠ 0 ∧ res.payout = 0) :
    ((withdrawAction (UInt64.ofNat wm.length)).localModel
      (Query.inputs c wm sg ix progId (withdrawVaultIndex hLen)) c.slot).Outcome (fun _ _ => False)
      ⟨progId, wm, sg⟩ c
      (Contract.succeeded (PercolatorVault.dispatch ACC_MEM_LO S.slots.sPre))
      (executeChainTxn c progId PercolatorVault.dispatch wm sg ix).accts :=
  Contract.refines (prog := PercolatorVault.dispatch) (ix := ix)
    (withdrawVault_zero_verified S hLen tag time partialZero)

/-- At the actual entry stack the pinned `percolator_vault.so` binary realizes
    `(withdrawAction n).localModel` whenever `withdrawAction.eval` forces a partial zero-payout burn,
    given `TxExecState` witnesses (`time`, `timeHi`) that `withdrawClock` succeeds at `c.slot` on the stack. -/
theorem withdrawVault_zero_checked {c : Chain} {wm : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray}
    {progId : Pubkey} (S : Prefix 11 c wm sg ix progId) (hLen : 11 ≤ wm.length) (tag : byteArrayRead ix 0 = 3)
    (art : CheckedArtifact expectedElfSize expectedSha256Hex) {lowerPriv : Input → Ptr → Prop}
    {inp : Input} {sp : UInt64} {w wHi : SvmState} (ptr : inp.ptr = ACC_MEM_LO)
    (time : TxExecState (fun _ => False)
      (withdrawClock (UInt64.ofNat wm.length) (S.slots.slotPtr 0) (S.slots.slotPtr 5) (S.slots.slotPtr 10))
      (vEntry S sp) c.slot w)
    (timeHi : TxExecState (fun _ => False)
      (withdrawClock (UInt64.ofNat wm.length) (S.slots.slotPtr 0) (S.slots.slotPtr 5) (S.slots.slotPtr 10))
      (vEntry S STACK_MEM_HI) c.slot wHi)
    (partialZero : ∀ v res fs₁ fs₂,
      (withdrawAction (UInt64.ofNat wm.length)).eval
        (Query.inputs c wm sg ix progId (withdrawVaultIndex hLen)) c.slot = .ok (v, res, fs₁, fs₂) →
      res.newRecSh ≠ 0 ∧ res.payout = 0)
    (obs : CheckedCursorRuntimeObligations art PercolatorVault.dispatch lowerPriv inp
      (serializeTxSp c wm sg ix progId sp)) :
    Contract.CheckedResult art inp
      ((withdrawAction (UInt64.ofNat wm.length)).localModel
        (Query.inputs c wm sg ix progId (withdrawVaultIndex hLen)) c.slot)
      (fun _ _ => False) ⟨progId, wm, sg⟩ c ∧
    ∀ z, MachineHalts art.result.insns art.result.optProg.rodata inp z →
      (z.retCode == 0) = Contract.succeeded (PercolatorVault.dispatch ACC_MEM_LO S.slots.sPre) ∧
      Contract.machineAccounts c ⟨progId, wm, sg⟩ z =
        (executeChainTxn c progId PercolatorVault.dispatch wm sg ix).accts := by
  have checked : Contract.CheckedResult art inp
      ((withdrawAction (UInt64.ofNat wm.length)).localModel
        (Query.inputs c wm sg ix progId (withdrawVaultIndex hLen)) c.slot)
      (fun _ _ => False) ⟨progId, wm, sg⟩ c := by
    refine Contract.Validates.checked_result art (.inl obs) S.slots.hB ?_
    rw [ptr]
    exact withdrawVault_zero_verified S hLen tag time partialZero
  exact ⟨checked, fun _ halt => checked.agrees (withdrawVault_zero_refines S hLen tag timeHi partialZero) halt⟩

end WithdrawVaultContract

open Lean Elab Command in
#eval show CommandElabM Unit from
  liftTermElabM (LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.PromiseVaultPayFwd.")
end Percolator.Verify.PromiseVaultPayFwd
