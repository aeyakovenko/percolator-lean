import LeanSVM.Verify.ExitInput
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

private theorem choose {c : Prop} [Decidable c] {left right : SolanaM Ptr} {k : Ptr → SolanaM Unit}
    {v : Ptr} (ok : (if c then left else right) s = .ok v s) :
    (if c then left >>= k else right >>= k) s = k v s := by
  by_cases hc : c
  all_goals simp only [hc, ↓reduceIte] at ok ⊢
  all_goals exact bind_ok ok

structure Clock (before after : SvmState) : Prop where
  slot : after.slot = before.slot
  unix : after.unixTimestamp = before.unixTimestamp
  aligned : after.stackSp.toNat % 8 = 0

private theorem context_forward {base : SvmState} (start key count : Ptr) (room : StackRoom base 1825)
    (sp : s.stackSp = base.stackSp - 40) (clk : s.slot = base.slot ∧ s.unixTimestamp = base.unixTimestamp)
    (al : base.stackSp.toNat % 8 = 0) :
    ∃ t, StackRoom t 1761 ∧ Clock base t ∧ CtxAt t t.stackSp start key count ∧ MemStackOr s t (fun _ => False) ∧
      ∀ k : Ptr → SolanaM Unit, (do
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

private theorem partial_queue {d n : UInt64} (room : StackRoom u 1273)
    (fit : ACC_MEM_LO.toNat ≤ d.toNat ∧ d.toNat + 152 < 2 ^ 64)
    (pos : n > 0) (le : n ≤ u.readU64 (d + PvRecOff.pendingWithdrawShares)) :
    ∃ t, pvCommitExitQueue d n u = .ok () t ∧ StackRoom t 1265 ∧
      MemStackOr u t (inSpan (d + PvRecOff.pendingWithdrawShares) 40) ∧
      t.readU64 (d + PvRecOff.pendingWithdrawShares) = u.readU64 (d + PvRecOff.pendingWithdrawShares) - n := by
  obtain ⟨lo, hi⟩ := fit
  have hp := UInt64.lt_of_lt_of_le pos le
  unfold pvCommitExitQueue
  rw [bind_ok (fwd_loadU64 _ _ _).run, ite_eq_left hp]
  split
  · rename_i drained
    obtain ⟨b, hb, bp⟩ := word u d PvRecOff.pendingWithdrawShares 0
    obtain ⟨c, hc, cp⟩ := word b d PvRecOff.withdrawRequestSlot 0
    obtain ⟨e, he, ep⟩ := word c d PvRecOff.withdrawUnlockSlot 0
    obtain ⟨t, ht, tp⟩ := word e d PvRecOff.exitCapPayout 0
    refine ⟨t, (bind_ok bp).trans ((bind_ok cp).trans ((bind_ok ep).trans tp)), ?_, ?_, ?_⟩
    · subst t e c b
      exact room.mono (by decide)
    · svm_frame_close
    · rw [UInt64.le_antisymm drained le, UInt64.sub_self]
      svm_frame_close
  · have md := fwd_md n (u.readU64 (d + PvRecOff.exitCapPayout)) (u.readU64 (d + PvRecOff.pendingWithdrawShares))
      _ (UInt64.ne_of_lt hp).symm (PromiseInsBufWithdrawFwd.fit _ le) (room.mono (by decide))
    generalize Compiler.SourceSimulation.stepState (Math.mulDiv64 _ _ _ _) = b at md
    have fr := md.1.mem
    obtain ⟨c, hc, cp⟩ := word b d PvRecOff.pendingWithdrawShares (u.readU64 (d + PvRecOff.pendingWithdrawShares) - n)
    let cap := u.readU64 (d + PvRecOff.exitCapPayout)
    obtain ⟨t, ht, tp⟩ := word c d PvRecOff.exitCapPayout
      (cap - proRata n cap (u.readU64 (d + PvRecOff.pendingWithdrawShares)))
    refine ⟨t, ?_, ?_, ?_, ?_⟩
    · refine (bind_ok (fwd_loadU64 _ _ _).run).trans ?_
      refine (bind_ok md.1.run).trans ?_
      exact (bind_ok cp).trans tp
    · subst t c
      exact md.2.2.1 1265 room
    · svm_frame_close
    · svm_frame_close

private theorem partial_receipt (h : Ready s i specs width) (room : StackRoom u 1273)
    (notFull : shares ≠ burn) (pd : u.readU64 (r + PvRecOff.pendingWithdrawShares) = pending) :
    ∃ t, pvApplyWithdrawReceipt (a 1) (a 2) (shares - burn) burn u = .ok () t ∧
      StackRoom t 1265 ∧ MemStackOr u t (inSpan r PvRecOff.size) ∧
      t.readU64 (r + PvRecOff.shares) = shares - burn ∧
      t.readU64 (r + PvRecOff.pendingWithdrawShares) = pending - burn := by
  obtain ⟨lo, vr, ro, ofl, fc, ci, hi⟩ := h.shape
  have rn : (r).toNat = (a 1).toNat + 88 := u64_add_ofNat_toNat_noWrap (k := 88) (by omega)
  have bound : ACC_MEM_LO.toNat ≤ (r).toNat ∧ (r).toNat + 152 < 2 ^ 64 := ⟨by omega, by omega⟩
  let old := u.readU64 (r + PvRecOff.minShares)
  obtain ⟨b, hb, bs⟩ := word u r PvRecOff.shares (shares - burn)
  obtain ⟨c, hc, cs⟩ := word b r PvRecOff.minShares (if old ≤ shares - burn then old else shares - burn)
  have q : c.readU64 (r + PvRecOff.pendingWithdrawShares) = pending := Eq.trans (by svm_frame_close) pd
  have cr : StackRoom c 1273 := by
    subst c b
    exact room
  obtain ⟨t, run, tr, tf, remq⟩ := partial_queue cr bound h.pos (q.symm ▸ h.covered)
  have cf : MemStackOr u c (inSpan r PvRecOff.size) := by svm_frame_close
  refine ⟨t, ?_, tr, by svm_frame_close, ?_, by rw [remq, q]⟩
  · unfold pvApplyWithdrawReceipt
    refine (congrFun (ite_eq_right ?_) _).trans ?_
    · intro he
      apply notFull
      have eq := congrArg UInt64.toNat (beq_iff_eq.mp he)
      have lim := UInt64.le_trans h.covered h.allotted
      rw [UInt64.toNat_sub_of_le _ _ lim] at eq
      exact UInt64.le_antisymm (UInt64.le_iff_toNat_le.mpr (Nat.le_of_sub_eq_zero eq)) lim
    · refine (bind_ok (fwd_loadU64 _ _ _).run).trans ?_
      exact (bind_ok bs).trans ((bind_ok cs).trans run)
  · svm_frame_close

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

private theorem Ready.settle (h : Ready s i specs width) {b : SvmState} (br : StackRoom b 1273)
    (debit : b.readU64 (p + PvOff.totalShares) = total - burn)
    (pd : b.readU64 (p + PvOff.totalPendingShares) = reservations - burn)
    (cash : b.readU64 (f + PflOff.capital) = capital) (lock : b.readU64 (f + PflOff.totalLockedMm) = locked)
    (bump : b.readU8 (p + PvOff.pdaBump) = s.readU8 (p + PvOff.pdaBump))
    (q : b.readU64 (r + PvRecOff.pendingWithdrawShares) = pending)
    (rent : b.readU64 rc = s.readU64 rc) (dest : b.readU64 wallet = s.readU64 wallet)
    (rest : ∀ z : Ptr, (a 2).toNat + 88 ≤ z.toNat → z.toNat + 1 < 2 ^ 64 → b.readU8 z = s.readU8 z) :
    ∃ t, StackRoom t 1265 ∧ Debited s i specs t ∧
      pvApplyWithdrawReceipt (a 1) (a 2) (shares - burn) burn b = .ok () t := by
  obtain ⟨lo, vr, ro, ofl, fc, ci, hi⟩ := h.shape
  by_cases full : shares = burn
  case neg =>
    obtain ⟨t, run, tr, tf, sh, left⟩ := partial_receipt h br full q
    refine ⟨t, tr, ⟨Eq.trans ?_ debit, Eq.trans ?_ pd, fun eq => (full eq).elim,
      fun _ => ⟨sh, left⟩, Eq.trans ?_ cash, Eq.trans ?_ lock, Eq.trans ?_ bump,
      fun pt hx hlt => Eq.trans ?_ (rest pt hx hlt)⟩, run⟩
    all_goals svm_frame_close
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
    have space := br.mono (show 1265 ≤ 1273 by decide)
    exact ⟨sp ▸ space.1, sp ▸ space.2⟩
  · refine ⟨Eq.trans ?_ debit, Eq.trans ?_ pd, fun _ => ⟨?_, ?_, ?_⟩, fun ne => (ne full).elim,
      Eq.trans ?_ cash, Eq.trans ?_ lock, Eq.trans ?_ bump,
      fun pt hx hlt => Eq.trans ?_ (rest pt hx hlt)⟩
    all_goals svm_frame_close
  · have stamp : storeU32 r PvRecOff.magic MAGIC_CLOSED z = .ok () w := hw.symm ▸ rfl
    rw [full, UInt64.sub_self]
    unfold pvApplyWithdrawReceipt
    unfold storeU64 at top clear
    simp only [BEq.rfl, ite_true, AccountView.setLamports, bind_ok zero.run, bind_ok stamp,
      bind_ok (fwd_lamports _ w).run, rw1, rw2, bind_ok (fwd_checkedAdd64 _ _ w (h.refund full)).run,
      bind_ok top, clear]

private theorem Ready.close (h : Ready s i specs width) (fr : MemStackOr s u decrement)
    (room : StackRoom u 1273) (pd : u.readU64 (p + PvOff.totalPendingShares) = reservations - burn) :
    ∃ t, StackRoom t 1265 ∧ Debited s i specs t ∧ ∀ k : SolanaM Unit, (do
      accruePvReceipt r s.slot
      storeU64 p PvOff.totalShares (total - burn)
      pvApplyWithdrawReceipt (a 1) (a 2) (shares - burn) burn
      k) u = k t := by
  obtain ⟨lo, vr, ro, ofl, fc, ci, hi⟩ := h.shape
  let active := u.readU64 (r + PvRecOff.shares)
  let held := u.readU64 (r + PvRecOff.pendingWithdrawShares)
  let prev := u.readU64 (r + PvRecOff.lastAccrualSlot)
  let extra := satMul64 (if active ≥ held then active - held else 0) (if s.slot > prev then s.slot - prev else 0)
  obtain ⟨g, hg, add⟩ := word u r PvRecOff.cumShareSlots
    (PercolatorVault.satAdd64 (u.readU64 (r + PvRecOff.cumShareSlots)) extra)
  obtain ⟨j, hj, last⟩ := word g r PvRecOff.lastAccrualSlot s.slot
  obtain ⟨b, hb, debit⟩ := word j p PvOff.totalShares (total - burn)
  have accrue : accruePvReceipt r s.slot u = .ok () j := by
    unfold accruePvReceipt
    iterate 4 refine (bind_ok (fwd_loadU64 _ _ _).run).trans ?_
    refine (bind_ok add).trans last
  have br : StackRoom b 1273 := by
    subst b j g
    exact room
  obtain ⟨t, tr, deb, run⟩ := h.settle br (by svm_frame_close) (Eq.trans (by svm_frame_close) pd)
    (by svm_frame_close) (by svm_frame_close) (by svm_frame_close) (by svm_frame_close)
    (by svm_frame_close) (by svm_frame_close) (fun _ _ _ => by svm_frame_close)
  exact ⟨t, tr, deb, fun _ => (bind_ok accrue).trans ((bind_ok debit).trans (bind_ok run))⟩

private theorem Ready.unlock (h : Ready s i specs width) :
    ∃ w, w.stackSp = s.stackSp - 40 ∧ (w.slot = s.slot ∧ w.unixTimestamp = s.unixTimestamp) ∧
      MemStackOr s w decrement ∧ w.readU64 (p + PvOff.totalPendingShares) = reservations - burn ∧
      ∀ k : UInt64 → UInt64 → SolanaM Unit, (do
        let now ← PercolatorVault.getClockSlot
        let stop ← checkedAdd64 (← loadU64 r PvRecOff.lastDepositSlot) (← loadU64 p PvOff.lockupSlots)
        SolanaM.require (now ≥ stop) VErr.lockupActive
        let im ← loadU64 f PflOff.totalIm
        SolanaM.require (im == 0 || now > (← loadU64 r PvRecOff.lastDepositSlot)) VErr.lockupActive
        let n ← loadU64 x 1
        let q ← loadU64 r PvRecOff.pendingWithdrawShares
        let pend ← loadU64 p PvOff.totalPendingShares
        let left ← checkedSub64 pend (if n ≥ q then q else n)
        storeU64 p PvOff.totalPendingShares left
        k now im) s = k s.slot im0 w := by
  obtain ⟨lo, vr, ro, ofl, fc, ci, hi⟩ := h.shape
  obtain ⟨ck, sp⟩ := (fwd_clock_of PercolatorVault.getClockSlot) s (h.room.mono (by decide)) h.align
  generalize Compiler.SourceSimulation.stepState (PercolatorVault.getClockSlot s) = t at ck sp
  have fr := ck.mem
  have last : t.readU64 (r + PvRecOff.lastDepositSlot) = s.readU64 (r + PvRecOff.lastDepositSlot) := by
    svm_frame_close
  have lockup : t.readU64 (p + PvOff.lockupSlots) = s.readU64 (p + PvOff.lockupSlots) := by svm_frame_close
  have flat : t.readU64 (f + PflOff.totalIm) = im0 := by svm_frame_close
  have n : t.readU64 (x + 1) = burn := by svm_frame_close
  have q : t.readU64 (r + PvRecOff.pendingWithdrawShares) = pending := by svm_frame_close
  have res : t.readU64 (p + PvOff.totalPendingShares) = reservations := by svm_frame_close
  have bound : (p + PvOff.totalPendingShares).toNat + 8 ≤ 2 ^ 64 := by
    have off : PvOff.totalPendingShares.toNat = 296 := rfl
    rw [u64_add_toNat_noWrap (by omega)]
    omega
  have debit := fwd_storeU64 p PvOff.totalPendingShares (reservations - burn) t bound
  refine ⟨t.writeU64 (p + PvOff.totalPendingShares) (reservations - burn),
    sp, ⟨ck.slotEq, ck.clockUnixTs⟩,
    (fr.weaken fun _ hn => hn.elim).trans_same debit.mem, SvmState.readU64_writeU64_same .., ?_⟩
  intro k
  have ok := Nat.lt_of_le_of_lt h.lock s.slot.toNat_lt
  have due := UInt64.le_iff_toNat_le.mpr (Nat.le_trans (Nat.le_of_eq (u64_add_toNat_noWrap ok)) h.lock)
  have cooled : (im0 == 0 || decide (s.slot > s.readU64 (r + PvRecOff.lastDepositSlot))) = true := by
    simpa only [Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq] using h.cooled
  have cut : (if burn ≥ pending then pending else burn) = burn := by
    split
    · exact UInt64.le_antisymm ‹_› h.covered
    · rfl
  simp only [bind_ok ck.run, bind_ok (fwd_loadU64 _ _ _).run, last, lockup, flat, n, q, res, cut,
    bind_ok (fwd_checkedAdd64 _ _ _ ok).run, bind_ok (require_succeeds _ _ _ (decide_eq_true due)),
    bind_ok (require_succeeds _ _ _ cooled), bind_ok debit.run,
    bind_ok (fwd_checkedSub64 _ _ _ _ (UInt64.le_iff_toNat_le.mp h.reserved)).run]

private theorem Ready.price (h : Ready s i specs width) (fr : MemStackOr s u decrement)
    (room : StackRoom u 1289) (pd : u.readU64 (p + PvOff.totalPendingShares) = reservations - burn) :
    ∃ t, StackRoom t 1265 ∧ Debited s i specs t ∧
      ∀ k : UInt64 → SolanaM Unit, (do
        let n ← loadU64 x 1
        let m ← loadU64 r PvRecOff.shares
        let z ← loadU64 p PvOff.totalShares
        SolanaM.require (n > 0 && n ≤ m && m ≤ z && z - n ≥ DEAD_PV_SHARES) PErr.insufficientFunds
        let cash ← if capital + locked == 0 then pure 0 else Math.mulDiv64 n (capital + locked) z
        let delay ← loadU64 p PvOff.withdrawDelaySlots
        let amount ← pvQueuedPayout r delay n cash s.slot
        accruePvReceipt r s.slot
        storeU64 p PvOff.totalShares (z - n)
        pvApplyWithdrawReceipt (a 1) (a 2) (m - n) n
        k amount) u = k pay t := by
  have hd := UInt64.lt_of_lt_of_le h.pos (UInt64.le_trans (UInt64.le_trans h.covered h.allotted) h.backed)
  obtain ⟨lo, vr, ro, ofl, fc, ci, hi⟩ := h.shape
  have quote : ∃ v, TxExecState (fun _ => False)
      (if capital + locked == 0 then pure 0 else Math.mulDiv64 burn (capital + locked) total) u live v ∧
      StackRoom v 1281 := by
    split
    next zero =>
      have z : live = 0 := by
        rw [beq_iff_eq.mp zero, proRata, UInt64.toNat_zero, floorMulDiv_zero_right]
        rfl
      exact ⟨u, z.symm ▸ fwd_pure u 0, room.mono (by decide)⟩
    next =>
      have md := fwd_md burn (capital + locked) total u (UInt64.ne_of_lt hd).symm
        (fit _ (UInt64.le_trans (UInt64.le_trans h.covered h.allotted) h.backed)) (room.mono (by decide))
      exact ⟨_, md.1, md.2.2.1 _ room⟩
  obtain ⟨v, md, vrm⟩ := quote
  have vf := fr.trans_same (md.mem.weaken fun _ hn => hn.elim)
  have delay : v.readU64 (p + PvOff.withdrawDelaySlots) = s.readU64 (p + PvOff.withdrawDelaySlots) :=
    by svm_frame_close
  have due : v.readU64 (r + PvRecOff.withdrawUnlockSlot) = s.readU64 (r + PvRecOff.withdrawUnlockSlot) :=
    by svm_frame_close
  have q : v.readU64 (r + PvRecOff.pendingWithdrawShares) = pending := by svm_frame_close
  have lim : v.readU64 (r + PvRecOff.exitCapPayout) = s.readU64 (r + PvRecOff.exitCapPayout) := by svm_frame_close
  obtain ⟨w, ok, wr⟩ := PromiseVaultDelayedExitFwd.fwd_queuedPayout_room (n := 1273)
    («burn» := burn) («live» := live) (delay.symm ▸ h.queued)
    (q.symm ▸ UInt64.lt_of_lt_of_le h.pos h.covered)
    (q.symm ▸ h.covered) (due.symm ▸ h.mature) vrm
  rw [lim, q] at ok
  have wf := md.mem.trans_same ok.mem
  obtain ⟨t, tr, deb, finish⟩ := h.close (fr.trans_same (wf.weaken fun _ hn => hn.elim)) wr (Eq.trans
    (by svm_frame_close) pd)
  have n : u.readU64 (x + 1) = burn := by svm_frame_close
  have m : u.readU64 (r + PvRecOff.shares) = shares := by svm_frame_close
  have z : u.readU64 (p + PvOff.totalShares) = total := by svm_frame_close
  refine ⟨t, tr, deb, fun _ => ?_⟩
  iterate 3 refine (bind_ok (fwd_loadU64 _ _ _).run).trans ?_
  rw [n, m, z]
  refine (bind_ok (require_succeeds _ _ _ ?_)).trans ?_
  · simp only [Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨⟨⟨h.pos, UInt64.le_trans h.covered h.allotted⟩, h.backed⟩, h.dead⟩
  have priced {k : UInt64 → SolanaM Unit} :
      (if capital + locked == 0 then pure 0 >>= k else Math.mulDiv64 burn (capital + locked) total >>= k) u =
        k live v := by
    split at md
    all_goals
      rename_i branch
      simp only [branch, ↓reduceIte]
      exact bind_ok md.run
  refine priced.trans ?_
  refine (bind_ok (fwd_loadU64 _ _ _).run).trans ?_
  refine (bind_ok ok.run).trans ?_
  exact finish _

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

/-- Both paths use the same conservative quote and debit the same shares before any transfer. -/
private theorem Ready.burned (h : Ready s i specs width) (checks : MarketChecks s i specs) :
    ∃ v, StackRoom v 1265 ∧ Debited s i specs v ∧ handleWithdrawVault i s =
      (if pay > 0 then stage (a 4) (a 5) (a 6) (a 3) (a 7) (a 8) (a 9) fun tbl => do
        let bump ← loadU8 p PvOff.pdaBump
        cpiVaultTransfer7 (a 10) tbl IxOp.withdrawCollateral pay (keyPtr (a 0)) bump 1 trailing markets
        pvRequireExitGate f pay
      else pvRequireExitGate f pay) v := by
  obtain ⟨w, wr, wc, wf, pd, unlock⟩ := h.unlock
  obtain ⟨count, next, cap, cnt⟩ := h.count wf
  obtain ⟨u, ur, uc, setup, uf, ctx⟩ := context_forward trailing (keyPtr (a 10)) markets h.room wr wc h.align
  have vf := wf.trans_same (uf.weaken fun _ hn => hn.elim)
  obtain ⟨pnl, b, j, jf, jr, nav, spot⟩ := h.market checks vf ur uc setup
  have pd' : j.readU64 (p + PvOff.totalPendingShares) = reservations - burn := by
    obtain ⟨lo, vr, ro, ofl, fc, ci, hi⟩ := h.shape
    exact Eq.trans (by svm_frame_close) pd
  obtain ⟨v, vr, deb, price⟩ := h.price (vf.trans_same (jf.weaken fun _ hn => hn.elim)) jr pd'
  refine ⟨v, vr, deb, ?_⟩
  have nc (j : Nat) (hj : j < 10) : AccountView.nextCursor (a j) s = .ok (a (j + 1)) s :=
    h.valid.nextCursor_at (Nat.lt_of_lt_of_le (Nat.lt_succ_of_lt hj) h.length)
  have nd (j : Nat) (hj : j < 11) : PercolatorVault.requireNonDup (a j) s = .ok () s :=
    h.valid.requireNonDup_at (Nat.lt_of_lt_of_le hj h.length) (h.nd _ _) _
  have vault : checkPvVault (a 0) (x + width) s = .ok () s := by
    unfold checkPvVault
    simp only [PvOff.magic, sameKey h.vaultHeader.1, bind_ok (fwd_dataLen _ _).run, bind_ok (fwd_loadU32 _ _ _).run,
      bind_ok (require_succeeds _ _ _ (beq_iff_eq.mpr h.vaultHeader.2.1)), require_succeeds _ _ _ (beq_iff_eq.mpr
        h.vaultHeader.2.2)]
  have tok : checkSplTokenProg (a 9) s = .ok () s :=
    (Token2022Specs.checkTokenOr2022ProgWithErr_ok_iff ..).mpr ⟨rfl, h.token⟩
  unfold handleWithdrawVault
  refine (bind_ok h.valid.parseIxOnly_valid).trans ?_
  refine (bind_ok (require_succeeds _ _ _ ?_)).trans ?_
  · rw [Bool.and_eq_true]
    exact ⟨decide_eq_true h.len, decide_eq_true h.packet⟩
  iterate 10 refine (bind_ok (nc _ (by decide))).trans ?_
  iterate 11 refine (bind_ok (nd _ (by decide))).trans ?_
  refine (checked (fwd_isSigner _ _) h.auth).trans ?_
  iterate 3 refine (checked (fwd_isWritable _ _) (h.wr _ (by decide))).trans ?_
  simp only [distinct h.apart, bind_ok vault, sameKey h.core, sameKey h.dex, bind_ok tok]
  refine h.toExitInput.check.trans ?_
  refine (unlock _).trans ?_
  refine (bind_ok count).trans ?_
  refine (choose next).trans ?_
  refine (ctx _).trans ?_
  refine (bind_ok (fwd_loadU64 _ _ _).run).trans ?_
  rw [setup.2.2]
  refine (bind_ok (require_succeeds _ _ _ cap)).trans ?_
  rw [cnt]
  refine (bind_ok (require_succeeds _ _ _ (decide_eq_true h.enough))).trans ?_
  refine (bind_ok nav).trans ?_
  refine (bind_ok spot).trans ?_
  exact price _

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
theorem paying_reaches_core (h : Ready s i specs width) (checks : MarketChecks s i specs) (pos : pay > 0) :
    ∃ t, AtCore s i specs t := by
  obtain ⟨v, vr, deb, run⟩ := h.burned checks
  obtain ⟨t, tr, tf, -, table, invoke⟩ := stage_forward 1208 (a 4) (a 5) (a 6) (a 3) (a 7) (a 8) (a 9) vr
  refine ⟨t, tr, deb.stack h.shape tf, table, ?_⟩
  refine run.trans ((congrFun (ite_eq_left pos) _).trans ?_)
  unfold stage at invoke
  refine (invoke _).trans ?_
  exact bind_ok (fwd_loadU8 _ _ _).run

/-- A matured full or partial burn on an idle portfolio needs no scan or live-feed assumptions. -/
theorem idle_reaches_core (h : Ready s i specs width) (pos : pay > 0) (flat : im0 = 0)
    (inactive : ∀ j : UInt64, j < MAX_LEGS →
      s.readU8 (f + PflOff.headerSize + j * PflOff.legStride + LegOff.active) = 0) :
    ∃ t, AtCore s i specs t :=
  paying_reaches_core h (h.idleChecks flat inactive) pos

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
    t.readU64 (a j + ABI.accDataLenOffset) = s.readU64 (a j + ABI.accDataLenOffset) := by
  obtain ⟨low, _, high⟩ := h.later lo lt
  have k : ABI.accDataLenOffset.toNat = 80 := rfl
  have eq : (a j + ABI.accDataLenOffset).toNat = (a j).toNat + 80 := u64_add_toNat_noWrap (by omega)
  refine ⟨d.rest _ low (by omega), readU64_eq_of_memEqRange (by omega) (fun z hz => ?_)⟩
  unfold inSpan at hz
  have : (8 : UInt64).toNat = 8 := rfl
  exact d.rest z (by omega) (by omega)

private theorem Debited.walk (d : Debited s i specs t) (h : Ready s i specs width)
    {j n : Nat} (lo : 3 ≤ j) (fit : j + n ≤ specs.length) :
    Walk t (a j) ((List.range' j n).map (accPtr i specs)) := by
  induction n generalizing j with
  | zero => exact .done
  | succ n ih =>
    have lt : j < specs.length := by omega
    have slot := h.valid.slotsValid j lt
    simp only [ValidAccSlot, h.nd j lt, Bool.false_eq_true, ↓reduceIte] at slot
    obtain ⟨dup, len⟩ := d.header h lo lt
    rw [List.range'_succ, List.map_cons]
    exact .step (h.later lo lt).2 (dup.trans slot.1)
      (LinkedCpiAuto.nextCursor_of_hdr_agree dup (fun _ => len) (h.valid.nextCursor_at lt))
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
  obtain ⟨t, reach⟩ := paying_reaches_core h checks pos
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

private theorem Debited.key (de : Debited s i specs t) (h : Ready s i specs width)
    {j : Nat} (lo : 3 ≤ j) (lt : j < specs.length) : accKey t (a j) = accKey s (a j) := by
  obtain ⟨low, _, high⟩ := h.later lo lt
  have eq : (keyPtr (a j)).toNat = (a j).toNat + 8 := u64_add_ofNat_toNat_noWrap (k := 8) (by omega)
  refine readPubkey_eq_of_memEqRange (by omega) (fun z hz => ?_)
  unfold inSpan at hz
  have : (32 : UInt64).toNat = 32 := rfl
  exact de.rest z (by omega) (by omega)

private theorem paid_change {v : SvmState}
    (h : Ready s i specs width) (reach : AtCore s i specs t) (limit : markets ≤ MAX_LEGS)
    (acc : accounts t) (cfg : Registered pid reg fb caller stack) (handler : t.cpiHandler = runtime)
    (member : pubkeyToBytes pid ∈ u.linkedCalleeProgs)
    (classic : accKey s (a 9) = splTokenProgId) (room : 72 ≤ (s.readU64 (a 3 + ABI.accDataLenOffset)).toNat)
    (funds : CalleeFunds u.mem ((packet t).call.inv u))
    (spec : CpiForwardSpec t u v (packet t).call (a 10) ⟨buf t + 1120, 9⟩ (packet t).entries views 1208)
    (bytes : memReadBytes u.mem ((packet t).call.inv u).dataPtr 9 = [IxOp.withdrawCollateral] ++ u64ToLeBytes pay) :
    (splBalance u (a 3)).toNat + (pay).toNat = (splBalance v (a 3)).toNat := by
  obtain ⟨tag, amt⟩ := amount_packet bytes
  have hi := reach.1.2
  have de := reach.2.1
  have ten : 10 < specs.length := h.length
  have hp := (h.later (by decide) ten).2
  have prog := (isProgInv_iff_readPubkey pid u _).mpr
    ((spec.wire.programKey_inAccMem hp hi).trans (de.key h (by decide) ten))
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
      exact (de.header h lo lt).2)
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
        ((de.key h (by decide) (by omega : 9 < specs.length)).trans classic)
  have wr := spec.ok.writable_view (i := 3) (w := 1) (sg := 0) (infoPtr := ip + 56 + 56 + 56)
    spec.wire hi (AccWindow.of_inAccMem (acc.mems (a 3) (by simp))) rfl (by decide)
    (acc.writable (a 3) (by simp))
  have dst : expectedCpiInfo t (ip + 56 + 56 + 56) (a 3) ∈ ((packet t).call.inv u).infos := by
    rw [spec.wire.infos]
    exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
  have size : 72 ≤ (t.readU64 (a 3 + ABI.accDataLenOffset)).toNat :=
    (de.header h (by decide) (by omega : 3 < specs.length)).2.symm ▸ room
  have policy := stack_policy d linked cfg.covered cfg.token cfg.system cfg.policy
  have enough : 3 < (expectedCpiInfosList t ip views).length := by simp [expectedCpiInfosList]
  have credit := linked_core_credit .collateral spec.ok.run (spec.wire.handler.trans handler)
    cfg.dispatch prog cfg.not22 funds policy spec.wire.dataLen fit tag res nd geom enough
    dst wr (cpiModeOf_committed prog member) size (by
      simp only [calleeViewMetas, cpiResolved, res, Option.getD_some]
      exact fun _ => token)
  dsimp only at credit
  rw [show u.readU64 (((packet t).call.inv u).dataPtr + 1) = pay from amt] at credit
  exact credit.2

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
      post.readU64 (b.slotPtr 3 + ABI.accLamportsOffset) ≠ 0 →
      accOwner post (b.slotPtr 3) = (b.acct dest).owner →
      (post.readU64 (b.slotPtr 3 + ABI.accDataLenOffset)).toNat = (b.acct dest).data.size →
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
  obtain ⟨_, _, _, _, _, _, sz, _⟩ := b.slot_info wr.1
  change b.sPre.readU64 (b.slotPtr 3 + ABI.accDataLenOffset) = UInt64.ofNat (b.acct dest).data.size at sz
  rw [size] at sz
  have data : (start).readU64 (b.slotPtr 3 + ABI.accDataLenOffset) = 165 := sz
  have credit := paid_change h reach limit acc cfg handler (kept.2.2.symm ▸ member) classic
    (Nat.le_trans (by decide : 72 ≤ (165 : UInt64).toNat) (Nat.le_of_eq (congrArg UInt64.toNat data.symm)))
    funds spec bytes
  refine ⟨post, called, credit, fun gate => ?_⟩
  have ixLen := Nat.le_trans (by decide : 1 ≤ (9 : UInt64).toNat) (UInt64.le_iff_toNat_le.mp h.packet)
  have code : CheckedDispatch.OpcodeInput 3 ACC_MEM_LO start := ⟨_, _, _, _, h.valid.parseIxOnly_valid, ixLen, op⟩
  have runOk := (TypedCertifiedPercolatorVault.dispatch_eq_of_opcode code).trans
    (reach.finish called gate.1 gate.2)
  refine ⟨runOk, fun alive own len => ?_⟩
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
    wr alive own len fit before (fun _ _ => rfl) credit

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

open Lean Elab Command in
#eval show CommandElabM Unit from
  liftTermElabM (LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.PromiseVaultPayFwd.")
end Percolator.Verify.PromiseVaultPayFwd
