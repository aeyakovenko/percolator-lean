import LeanSVM.Verify.CpiFunding
import LeanSVM.Verify.CalleeOrdered
import LeanSVM.Verify.ExitInput
import Percolator.Verify.PromiseInsBufDelayedExitFwd
import Percolator.Verify.PromiseCoreDebitFwd
import LeanSVM.Verify.OpContractAuto
import LeanSVM.Verify.ExitViewAuto
import LeanSVM.Verify.CheckedDispatch
import Percolator.Verify.TypedInsCpiForward
import LeanSVM.Verify.Token2022Specs
import Percolator.Verify.TypedCertifiedInsuranceModule

/-!
Forward execution of delayed insurance and buffer withdrawals (#200, #206).
The outer handler prices a share burn using two floor quotients, consumes the queued request and stages
the seven-account table. A successful linked classic SPL withdrawal credits the destination by the
market debit under the caller, runtime and ledger assumptions of `linked_withdraw`.
-/
set_option autoImplicit false
namespace Percolator.Verify.PromiseInsBufWithdrawFwd

open LeanSVM LeanSVM.Verify MathSpecs TxForward
open LeanSVM.Verify.ExitViewAuto LeanSVM.Verify.CpiSlotEffect
open Percolator.InsuranceModule Percolator.Verify.TypedInsCpiForward
open LeanSVM.Verify.CheckedDispatch (bind_ok)
open LeanSVM.AccountView (dataPtr keyPtr ownerPtr)
open Percolator.Verify.AbstractInsuranceSpecs (moduleWrites peel_accs7_alloc ins_clock)
open LeanSVM.Verify.TxCpiFrameAuto (CfgEq)
open Percolator.Verify.AbstractInsuranceSpecs.Kit (CoreAccountTable commitExitFrame exitCapOfRun)

open LeanSVM.Verify.WireAuto.CpiBufAuto

def proRata (burn cash supply : UInt64) : UInt64 :=
  UInt64.ofNat (floorMulDiv burn.toNat cash.toNat supply.toNat)

theorem fit {burn supply : UInt64} (cash : UInt64) (le : burn ≤ supply) :
    floorMulDiv burn.toNat cash.toNat supply.toNat < 2 ^ 64 :=
  Nat.lt_of_le_of_lt (floorMulDiv_le_right _ _ _ (UInt64.le_iff_toNat_le.mp le)) cash.toNat_lt

private theorem clock_room {s : SvmState} {n : Nat} (room : StackRoom s (n + 40))
    (positive : 0 < n) (align : s.stackSp.toNat % 8 = 0) :
    ∃ t, TxExecState (fun _ => False) InsuranceModule.getClockSlot s s.slot t ∧
      StackRoom t n ∧ t.stackSp.toNat % 8 = 0 := by
  have ck := (fwd_clock_of InsuranceModule.getClockSlot) s (room.mono (by omega)) align
  have lo := room.1
  have hi := room.2
  have sp := congrArg UInt64.toNat ck.2
  have forty : (40 : UInt64).toNat = 40 := rfl
  rw [u64_sub_toNat_noWrap (by omega)] at sp
  exact ⟨_, ck.1, ⟨by omega, by omega⟩, by omega⟩

/-- A matured request caps the burn using the balance and pending shares on its receipt. -/
theorem queued_cap {s : SvmState} {r : Ptr} {delay burn : UInt64} {n : Nat}
    (room : StackRoom s (n + 48)) (align : s.stackSp.toNat % 8 = 0)
    (mem : inAccMem r InsRecOff.size.toNat) (queued : delay > 0) (pos : burn > 0)
    (covered : burn ≤ s.readU64 (r + InsRecOff.pendingWithdrawShares))
    (mature : s.slot ≥ s.readU64 (r + InsRecOff.withdrawUnlockSlot)) :
    ∃ t, TxExecState (fun _ => False) (exitCapLimit r delay burn) s
        (proRata burn (s.readU64 (r + InsRecOff.exitCapPayout)) (s.readU64 (r + InsRecOff.pendingWithdrawShares))) t ∧
      StackRoom t n := by
  have pend := UInt64.lt_of_lt_of_le pos covered
  obtain ⟨v, ck, left, _⟩ := clock_room (n := n + 8) room (by omega) align
  have read := stackOnly_preserves_readU64 ck.mem
    (inAccMem_sub mem (off := InsRecOff.exitCapPayout) (by decide))
  have md := fwd_md burn (s.readU64 (r + InsRecOff.exitCapPayout))
    (s.readU64 (r + InsRecOff.pendingWithdrawShares)) _ (UInt64.ne_of_lt pend).symm (fit _ covered)
      (left.mono (by omega))
  refine ⟨_, ?_, md.2.2.1 n left⟩
  unfold exitCapLimit
  rw [ite_eq_left queued]
  iterate 7 svm_fwd_step using [ck]
  rw [read]
  exact md.1

def minimum (st : SvmState) (ptr len : UInt64) : UInt64 :=
  if len == 17 then st.readU64 (ptr + 9) else 0

variable {s : SvmState} {i : Ptr} {specs : List SerializedAccSpec} {width : UInt64}

local notation "a" => accPtr i specs
local notation "p" => dataPtr (a 0)
local notation "r" => dataPtr (a 1)
local notation "m" => dataPtr (a 4)
local notation "x" => afterAccsPtr i specs + 8
local notation "burn" => s.readU64 (x + 1)
local notation "delay" => s.readU64 (p + InsPoolOff.withdrawDelaySlots)
local notation "kind" => s.readU8 (p + InsPoolOff.poolKind)
local notation "cash" => s.readU64 (m + poolCashOff kind)
local notation "total" => s.readU64 (p + InsPoolOff.totalShares)
local notation "shares" => s.readU64 (r + InsRecOff.shares)
local notation "cool" => s.readU64 (p + InsPoolOff.cooldownSlots)
local notation "cap" => proRata burn
  (s.readU64 (r + InsRecOff.exitCapPayout)) (s.readU64 (r + InsRecOff.pendingWithdrawShares))
local notation "pay" => min (proRata burn cash total) cap

variable (s i specs width) in
/-- Withdrawal checks independent of the queued amount and unlock time. -/
structure Entry : Prop extends
    ExitInput s (x + width) (a 0) (a 1) (a 2) InsRecOff.size MAGIC_INS_RECPT InsRecOff.pool InsRecOff.owner where
  valid : ValidSerializedInput s i specs width
  packet : width ≥ 9
  len : 10 ≤ specs.length
  nd : ∀ j (hj : j < 10), (specs[j]'(Nat.lt_of_lt_of_le hj len)).isDup = false
  wr : ∀ j ∈ [0, 1, 3, 4, 5, 7], (s.readU8 (a j + ABI.accIsWritableOffset) != 0) = true
  poolOwn : readPubkey s (ownerPtr (a 0)) = readPubkey s (x + width)
  poolLen : s.readU64 (a 0 + ABI.accDataLenOffset) ≥ InsPoolOff.size
  poolMagic : s.readU32 (p + InsPoolOff.magic) = MAGIC_INS_POOL
  core : readPubkey s (keyPtr (a 9)) = readPubkey s (p + InsPoolOff.percolatorProg)
  dex : readPubkey s (keyPtr (a 3)) = readPubkey s (p + InsPoolOff.dex)
  market : readPubkey s (keyPtr (a 4)) = readPubkey s (p + InsPoolOff.market)
  mint : readPubkey s (keyPtr (a 6)) = readPubkey s (p + InsPoolOff.quoteMint)
  pos : burn > 0
  backed : shares ≤ total
  cooldown : cool > 0 → (s.readU64 (r + InsRecOff.lastDepositSlot)).toNat + (cool).toNat ≤ s.slot.toNat
  queued : delay > 0
  active : readPubkey s (ownerPtr (a 4)) = readPubkey s (keyPtr (a 9))
  mktLen : s.readU64 (a 4 + ABI.accDataLenOffset) ≥ MktOff.size
  mktMagic : s.readU32 (m + MktOff.magic) = MAGIC_MARKET
  live : s.readU64 (m + MktOff.marketId) = s.readU64 (p + InsPoolOff.marketId)
  token : accKey s (a 8) = splTokenProgId ∨ accKey s (a 8) = splToken2022ProgId
  room : StackRoom s 889
  align : s.stackSp.toNat % 8 = 0

variable (s i specs width) in
/-- A matured full or partial burn with a positive quote meeting the instruction minimum. -/
structure Ready : Prop extends Entry s i specs width where
  enough : burn ≤ shares
  covered : burn ≤ s.readU64 (r + InsRecOff.pendingWithdrawShares)
  mature : s.slot ≥ s.readU64 (r + InsRecOff.withdrawUnlockSlot)
  payable : pay > 0
  floor : minimum s x width ≤ pay

private theorem Entry.poolRegion (h : Entry s i specs width) : Region i specs 0 p InsPoolOff.size :=
  record h.valid (Nat.lt_of_lt_of_le (by decide) h.len) (h.nd 0 (by decide)) h.poolLen

private theorem Entry.receiptRegion (h : Entry s i specs width) : Region i specs 1 r InsRecOff.size :=
  record h.valid (Nat.lt_of_lt_of_le (by decide) h.len) (h.nd 1 (by decide)) (UInt64.le_of_eq h.record.2.1.symm)

private theorem Ready.marketRegion (h : Ready s i specs width) : Region i specs 4 m MktOff.size :=
  record h.valid (Nat.lt_of_lt_of_le (by decide) h.len) (h.nd 4 (by decide)) h.mktLen

private theorem Entry.poolMem (h : Entry s i specs width) : inAccMem p InsPoolOff.size.toNat := h.poolRegion.span
private theorem Ready.receipt (h : Ready s i specs width) : inAccMem r InsRecOff.size.toNat := h.receiptRegion.span
private theorem Ready.mktMem (h : Ready s i specs width) : inAccMem m MktOff.size.toNat := h.marketRegion.span

private theorem Entry.headers (h : Entry s i specs width) (j : Nat) (hj : j < 10) :
    inAccMem (a j) 88 ∧ Avoids (a j) 88 (moduleWrites (a 0) (a 1)) := by
  have lt := Nat.lt_of_lt_of_le hj h.len
  have nd := h.nd j hj
  refine ⟨(slot_bounds h.valid lt nd).1.mono (Nat.le_add_right ..),
    (header_avoids h.valid lt nd h.receiptRegion).or ((header_avoids h.valid lt nd h.poolRegion).weaken ?_)⟩
  have nw := h.poolMem.2
  exact fun _ hx => inSpan_sub_offset
    (Nat.lt_of_le_of_lt (Nat.add_le_add_left (by decide) _) nw) (by decide) hx

private theorem Ready.marketClean (h : Ready s i specs width) : Avoids m MktOff.size (moduleWrites (a 0) (a 1)) :=
  Avoids.spans₂ (h.marketRegion.disjoint h.receiptRegion h.valid (by decide))
    (h.marketRegion.disjoint (h.poolRegion.field (by decide)) h.valid (by decide))

private theorem minimum_read {ptr : Ptr} {next : UInt64 → SolanaM Unit} :
    (if width == 17 then loadU64 ptr 9 >>= next else pure 0 >>= next) s = next (minimum s ptr width) s := by
  unfold minimum
  split
  all_goals rfl

private theorem Ready.liveCash (h : Ready s i specs width) {u : SvmState} (fr : MemStackOr s u (fun _ => False)) :
    (decide (readPubkey u (ownerPtr (a 4)) = readPubkey u (keyPtr (a 9))) &&
      decide (u.readU64 (a 4 + ABI.accDataLenOffset) ≥ MktOff.size) &&
      u.readU32 (m + MktOff.magic) == MAGIC_MARKET &&
      u.readU64 (m + MktOff.marketId) == u.readU64 (p + InsPoolOff.marketId)) = true ∧
      u.readU64 (m + poolCashOff kind) = cash := by
  have market := (h.headers 4 (by decide)).1
  have coreMem := (h.headers 9 (by decide)).1
  have fits : (poolCashOff kind).toNat + 8 ≤ MktOff.size.toNat := by
    unfold poolCashOff
    split
    all_goals decide
  unfold ownerPtr keyPtr
  simp (disch := first
    | exact inAccMem_sub market (by decide)
    | exact inAccMem_sub coreMem (by decide)
    | exact inAccMem_sub h.poolMem (by decide)
    | exact inAccMem_sub h.mktMem (by decide)
    | exact inAccMem_sub h.mktMem fits) only
    [stackOnly_preserves_readU64 fr, stackOnly_preserves_readU32 fr, stackOnly_preserves_readPubkey fr,
      Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, and_true]
  exact ⟨⟨⟨h.active, h.mktLen⟩, h.mktMagic⟩, h.live⟩

def stage {α : Type} (dex mkt pool dest mint vault token : AccountView) (f : Ptr → SolanaM α) : SolanaM α := do
  let tbl ← stackAlloc 56
  storeU64 tbl 0 dex
  storeU64 tbl 8 mkt
  storeU64 tbl 16 pool
  storeU64 tbl 24 dest
  storeU64 tbl 32 mint
  storeU64 tbl 40 vault
  storeU64 tbl 48 token
  f tbl

theorem stage_forward (n : Nat) (dex mkt pool dest mint vault token : AccountView) (room : StackRoom s (n + 57)) :
    ∃ t, StackRoom t (n + 1) ∧ MemStackOr s t (fun _ => False) ∧
      CfgEq s t ∧ CoreAccountTable t t.stackSp dex mkt pool dest mint vault token ∧
      ∀ f : Ptr → SolanaM Unit, stage dex mkt pool dest mint vault token f s = f t.stackSp t := by
  let act := stage dex mkt pool dest mint vault token (pure : Ptr → SolanaM Ptr)
  let t := LeanSVM.Compiler.SourceSimulation.stepState (act s)
  have ready : act s = .ok t.stackSp t := rfl
  have lo := room.1
  have hi := room.2
  obtain ⟨tbl, u, sp, cfg, mem, tab, tail⟩ := peel_accs7_alloc (show 56 < s.stackSp.toNat by omega) hi ready
  have eq : u = t := (SvmStep.ok.inj tail).2
  subst u
  have idx : tbl = t.stackSp := (SvmStep.ok.inj tail).1
  exact ⟨t, ⟨by omega, by omega⟩, stackOnly_of_memEqOutside mem, cfg, idx ▸ tab, fun _ => rfl⟩

private theorem queue_forward {rd : Ptr} {wait qty limit : UInt64} (valid : SpanValid rd InsRecOff.size)
    (hi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat) (queued : wait > 0) :
    ∃ u, commitExitQueue rd wait qty limit s = .ok () u ∧ u.stackSp.toNat = s.stackSp.toNat ∧
      CfgEq s u ∧ MemStackOr s u (inSpan rd InsRecOff.size) := by
  have ex : ∃ t, commitExitQueue rd wait qty limit s = .ok () t := by
    unfold commitExitQueue
    rw [ite_eq_left queued]
    simp only [Bind.bind, SolanaM.bind, loadU64, rawLoadU64, storeU64, rawStoreU64]
    split
    all_goals exact ⟨_, rfl⟩
  obtain ⟨t, ok⟩ := ex
  have whole : (commitExitQueue rd wait qty limit >>= fun _ => pure ()) s = .ok () t :=
    (bind_ok ok).trans rfl
  obtain ⟨u, fr, st, cfg, _, tail⟩ := commitExitFrame whole
  have eq : u = t := (SvmStep.ok.inj tail).2
  subst u
  exact ⟨t, ok, Nat.le_antisymm st.2 st.1, cfg, by svm_frame_close⟩

private theorem Ready.debit (h : Ready s i specs width) {u : SvmState}
    (fr : MemStackOr s u (fun _ => False)) (room : StackRoom u 793) :
    ∃ t, StackRoom t 793 ∧ CfgEq u t ∧ MemStackOr s t (moduleWrites (a 0) (a 1)) ∧ ∀ next : SolanaM Unit,
      (do
        let left := shares - burn
        storeU64 r InsRecOff.shares left
        let old ← loadU64 r InsRecOff.minShares
        storeU64 r InsRecOff.minShares (if left == 0 then 0 else if old ≤ left then old else left)
        storeU64 p InsPoolOff.totalShares (total - burn)
        commitExitQueue r delay burn cap
        next) u = next t := by
  have recValid := h.receipt.spanValid (by decide : InsRecOff.size.toNat ≤ InsRecOff.size.toNat)
  have poolValid := h.poolMem.spanValid (by decide : InsPoolOff.size.toNat ≤ InsPoolOff.size.toNat)
  let left := shares - burn
  let v := u.writeU64 (r + InsRecOff.shares) left
  let old := v.readU64 (r + InsRecOff.minShares)
  let low := if left == 0 then 0 else if old ≤ left then old else left
  let w := v.writeU64 (r + InsRecOff.minShares) low
  let y := w.writeU64 (p + InsPoolOff.totalShares) (total - burn)
  obtain ⟨t, run, sp, cfg, mem⟩ := queue_forward (s := y) (wait := delay) (qty := burn) (limit := cap)
    recValid room.2 h.queued
  have dst : StackRoom t 793 := by
    rw [StackRoom, sp]
    exact room
  refine ⟨t, dst, (show CfgEq u y from CfgEq.refl _).trans cfg, ?_, fun _ => ?_⟩
  · have vs : v = u.writeU64 (r + InsRecOff.shares) left := rfl
    have ws : w = v.writeU64 (r + InsRecOff.minShares) low := rfl
    have ys : y = w.writeU64 (p + InsPoolOff.totalShares) (total - burn) := rfl
    unfold moduleWrites
    svm_frame_close
  · exact bind_ok run

private theorem Ready.cooled (h : Ready s i specs width) :
    ∃ v, MemStackOr s v (fun _ => False) ∧ StackRoom v 849 ∧ v.stackSp.toNat % 8 = 0 ∧ v.slot = s.slot ∧ CfgEq s v ∧
      ∀ next : SolanaM Unit, (if cool > 0 then do
        let now ← InsuranceModule.getClockSlot
        let last ← loadU64 r InsRecOff.lastDepositSlot
        let due ← checkedAdd64 last cool
        SolanaM.require (now ≥ due) IErr.cooldownActive
        next
      else next) s = next v := by
  by_cases active : cool > 0
  · obtain ⟨v, ck, room, aligned⟩ := clock_room (n := 849) h.room (by decide) h.align
    have whole : (InsuranceModule.getClockSlot >>= fun _ => pure ()) s = .ok () v := (bind_ok ck.run).trans rfl
    obtain ⟨_, cfg, _, _, tail⟩ := ins_clock (Nat.le_trans (by decide) h.room.1) whole
    refine ⟨v, ck.mem, room, aligned, ck.slotEq, (SvmStep.ok.inj tail).2 ▸ cfg, fun _ => ?_⟩
    rw [ite_eq_left active]
    refine (bind_ok ck.run).trans ?_
    refine (bind_ok (fwd_loadU64 _ _ _).run).trans ?_
    rw [stackOnly_preserves_readU64 ck.mem (inAccMem_sub h.receipt (off := InsRecOff.lastDepositSlot) (by decide))]
    have small := Nat.lt_of_le_of_lt (h.cooldown active) s.slot.toNat_lt
    refine (bind_ok (fwd_checkedAdd64 _ _ _ small).run).trans ?_
    exact bind_ok (require_succeeds _ _ _ (decide_eq_true
      (UInt64.le_iff_toNat_le.mpr (Nat.le_trans (Nat.le_of_eq (u64_add_toNat_noWrap small)) (h.cooldown active)))))
  · exact ⟨s, .refl _ _, h.room.mono (by decide), h.align, rfl, .refl s, fun _ => congrFun (ite_eq_right active) s⟩

variable (s i specs) in
/-- Exact reduction to the Core invocation after validation, pricing, burn and account staging. -/
abbrev AtCore (t : SvmState) : Prop :=
    StackRoom t 737 ∧ MemStackOr s t (moduleWrites (a 0) (a 1)) ∧
      CfgEq s t ∧ CoreAccountTable t t.stackSp (a 3) (a 4) (a 0) (a 5) (a 6) (a 7) (a 8) ∧
      handleWithdraw i s = (do
        cpiWithdrawInsurance (a 9) t.stackSp pay (keyPtr (a 4)) (p + InsPoolOff.cooldownSlots)
          (p + InsPoolOff.withdrawDelaySlots) (t.readU8 (p + InsPoolOff.bump)) (poolWithdrawOp kind) (poolTag kind)
        log64 EVT_INS_WITHDRAW burn pay (total - burn) cash) t

/-- At the CPI boundary the amount is the smaller of live cash pro rata and the queued cap pro rata. -/
theorem paying_withdraw_reaches_core (h : Ready s i specs width) : ∃ t, AtCore s i specs t := by
  have enough := UInt64.le_trans h.enough h.backed
  have totalPos := UInt64.lt_of_lt_of_le h.pos enough
  obtain ⟨w, wf, wr, wa, slot, wc, cd⟩ := h.cooled
  have same (off : UInt64) (ok : off.toNat + 8 ≤ InsRecOff.size.toNat) :=
    stackOnly_preserves_readU64 wf (inAccMem_sub h.receipt ok)
  have pending := same InsRecOff.pendingWithdrawShares (by decide)
  have unlock := same InsRecOff.withdrawUnlockSlot (by decide)
  obtain ⟨u, cq, ur⟩ := queued_cap (n := 801) wr wa h.receipt h.queued h.pos
    (pending.symm ▸ h.covered) (by
      rw [slot, unlock]
      exact h.mature)
  have capRun : (exitCapLimit r delay burn >>= fun _ => pure ()) w = .ok () u := (bind_ok cq.run).trans rfl
  obtain ⟨_, _, _, _, cfg, _, _, _, tail⟩ := exitCapOfRun (wr.mono (by decide)) capRun
  have uc : CfgEq w u := (SvmStep.ok.inj tail).2 ▸ cfg
  rw [same InsRecOff.exitCapPayout (by decide), pending] at cq
  have uf := wf.trans_same cq.mem
  obtain ⟨live, value⟩ := h.liveCash uf
  have md := fwd_md burn cash total u (UInt64.ne_of_lt totalPos).symm (fit _ enough) (ur.mono (by decide))
  have mc := CfgEq.mulDiv64 md.1.run
  obtain ⟨v, vr, vc, vf, debit⟩ := h.debit (uf.trans_same md.1.mem) (md.2.2.1 793 ur)
  have writable (j : Nat) (hj : j ∈ [3, 4, 5, 7]) : (v.readU8 (a j + ABI.accIsWritableOffset) != 0) = true := by
    obtain ⟨header, away⟩ := h.headers j ((by decide : ∀ k ∈ [3, 4, 5, 7], k < 10) j hj)
    rw [readU8_outside_writes vf (inAccMem_sub header (off := ABI.accIsWritableOffset) (by decide))
      (away.sub header.2 (by decide))]
    exact h.wr j ((by decide : [3, 4, 5, 7] ⊆ [0, 1, 3, 4, 5, 7]) hj)
  have tok : Token2022.checkTokenOr2022ProgWithErr (a 8) PErr.invalidTokenProg v = .ok () v :=
    (Token2022Specs.checkTokenOr2022ProgWithErr_ok_iff ..).mpr
      ⟨rfl, (HdrEq.of_avoids vf (h.headers 8 (by decide)).1 (h.headers 8 (by decide)).2).key.symm ▸ h.token⟩
  obtain ⟨t, tr, tf, tc, table, invoke⟩ := stage_forward 736 (a 3) (a 4) (a 0) (a 5) (a 6) (a 7) (a 8) vr
  have config := (((wc.trans uc).trans mc).trans vc).trans tc
  refine ⟨t, tr, vf.trans_same (tf.weaken fun _ hn => hn.elim), config, table, ?_⟩
  obtain ⟨parse, nc⟩ := fwd_parse10_valid h.valid h.len
  have count : decide (UInt64.ofNat specs.length ≥ 10) = true := decide_eq_true (UInt64.le_iff_toNat_le.mpr
    (((UInt64.toNat_ofNat' ..).trans (Nat.mod_eq_of_lt h.valid.lenLt64)).symm ▸ h.len))
  have nd (j : Nat) (hj : j < 10) : InsuranceModule.requireNonDup (a j) s = .ok () s :=
    h.valid.requireNonDup_at (Nat.lt_of_lt_of_le hj h.len) (h.nd _ hj) _
  have poolChk : checkInsPool (a 0) (x + width) s = .ok () s := by
    unfold checkInsPool
    refine (sameKey h.poolOwn).trans ?_
    refine (bind_ok (fwd_dataLen _ _).run).trans ?_
    refine (bind_ok (require_succeeds _ _ _ (decide_eq_true h.poolLen))).trans ?_
    refine (bind_ok (fwd_loadU32 _ _ _).run).trans ?_
    exact require_succeeds _ _ _ (beq_iff_eq.mpr h.poolMagic)
  have peek : peekPoolKind i s = .ok kind s := by
    unfold peekPoolKind
    refine (bind_ok parse).trans ?_
    refine (bind_ok (fwd_dataLen _ _).run).trans ?_
    refine (congrFun (ite_eq_left ?_) _).trans ?_
    · rw [Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq]
      exact ⟨UInt64.le_trans (by decide) (of_decide_eq_true count),
        UInt64.lt_of_lt_of_le (by decide) h.poolLen⟩
    · rfl
  unfold handleWithdraw
  refine (bind_ok peek).trans ?_
  unfold handleWithdrawK
  refine (bind_ok parse).trans ?_
  refine (bind_ok (require_succeeds _ _ _ ?_)).trans ?_
  · rw [Bool.and_eq_true]
    exact ⟨count, decide_eq_true h.packet⟩
  iterate 9 refine (bind_ok (nc _ (by decide))).trans ?_
  iterate 10 refine (bind_ok (nd _ (by decide))).trans ?_
  iterate 2 refine (checked (fwd_isWritable _ _) (h.wr _ (by decide))).trans ?_
  refine (checked (fwd_isSigner _ _) h.auth).trans ?_
  refine (bind_ok poolChk).trans ?_
  refine (sameKey h.core).trans ?_
  refine (sameKey h.dex).trans ?_
  refine (sameKey h.market).trans ?_
  refine (sameKey h.mint).trans ?_
  refine h.toExitInput.check.trans ?_
  refine (bind_ok (fwd_loadU64 _ _ _).run).trans ?_
  refine minimum_read.trans ?_
  refine (bind_ok (require_succeeds _ _ _ (decide_eq_true h.pos))).trans ?_
  iterate 2 refine (bind_ok (fwd_loadU64 _ _ _).run).trans ?_
  refine (bind_ok (require_succeeds _ _ _ (decide_eq_true h.backed))).trans ?_
  refine (bind_ok (require_succeeds _ _ _ (decide_eq_true h.enough))).trans ?_
  refine (bind_ok (require_succeeds _ _ _ (decide_eq_true totalPos))).trans ?_
  refine (bind_ok (fwd_loadU64 _ _ _).run).trans ?_
  refine (cd _).trans ?_
  refine (bind_ok (fwd_loadU64 _ _ _).run).trans ?_
  rw [stackOnly_preserves_readU64 wf (inAccMem_sub h.poolMem (off := InsPoolOff.withdrawDelaySlots) (by decide))]
  refine (bind_ok cq.run).trans ?_
  refine (bind_ok (fwd_pubkeyEq _ _ _).run).trans ?_
  refine (bind_ok (fwd_dataLen _ _).run).trans ?_
  refine (bind_ok (AbstractInsuranceSpecs.marketCash_run ..)).trans ?_
  rw [ite_eq_left live, value]
  refine (bind_ok md.1.run).trans ?_
  refine (bind_ok (require_succeeds _ _ _ (decide_eq_true h.floor))).trans ?_
  refine (debit _).trans ?_
  refine (congrFun (ite_eq_left h.payable) _).trans ?_
  iterate 4 refine (checked (fwd_isWritable _ _) (writable _ (by decide))).trans ?_
  refine (bind_ok tok).trans ?_
  unfold stage at invoke
  refine (invoke _).trans ?_
  exact bind_ok (fwd_loadU8 _ _ _).run

open LeanSVM.Verify.CpiInvokeAuto LeanSVM.Verify.TxCpiFrameAuto LeanSVM.Verify.CpiCallerTransport

/-- Single caller-to-callee route table `(callerSlot, isWritable, isSigner)` for the 7 Core CPI accounts. -/
def withdrawRoute (j : Fin 7) : Fin 10 × UInt8 × UInt8 :=
  #[(3, 1, 0), (4, 1, 0), (0, 0, 1), (5, 1, 0), (6, 0, 0), (7, 1, 0), (8, 0, 0)][j.val]

local notation "callViews" => [a 3, a 4, a 0, a 5, a 6, a 7, a 8]
local notation "callEntries" => withdrawEntries (a 3) (a 4) (a 0) (a 5) (a 6) (a 7) (a 8)

private theorem callIndex : ∀ z ∈ callViews, ∃ j : Fin 7, a (withdrawRoute j).1.val = z :=
  fun _ hz => List.mem_ofFn.mp (show _ ∈ List.ofFn (fun j => a (withdrawRoute j).1.val) from hz)

private theorem Entry.callHeaders (h : Entry s i specs width) : ∀ z ∈ callViews, inAccMem z 88 := fun z hz =>
  let ⟨j, eq⟩ := callIndex z hz
  eq ▸ (h.headers _ (withdrawRoute j).1.isLt).1

variable (s i specs) in
/-- Caller accounts, signer seeds and privileges at the staged call. -/
structure CoreCaller (v : SvmState) : Prop where
  caller : ∀ z ∈ callViews, CallerAccount v z
  distinct : (List.map (accKey v) callViews).Nodup
  writable : ∀ j ∈ [3, 4, 5, 7], SplTokenSpecs.accCallerWritable v (a j) = true
  slots : ∀ e ∈ callEntries, AgaveAuto.CallerSlotConsistent v e.1 (e.2.1 != 0)
  pid : v.callerProgramId.length = 32
  pda : pdaDerive (insSeedBytes (poolTag kind) (readPubkey v (keyPtr (a 4)))
    (v.readU64 (p + InsPoolOff.cooldownSlots)) (v.readU64 (p + InsPoolOff.withdrawDelaySlots))
    (v.readU8 (p + InsPoolOff.bump))) v.callerProgramId = pubkeyToBytes (accKey v (a 0))
  curve : ConcreteIsOffCurvePda (accKey v (a 0))
  base : v.cpiBaselineMem = none

variable (s i specs) in
structure CoreReady (v : SvmState) : Prop extends CoreCaller s i specs v where
  callee : let L := withdrawLayout v.stackSp (a 3) (a 4) (a 0) (a 5) (a 6) (a 7) (a 8)
    ∀ u, u.txDataAllocated = v.txDataAllocated →
      CpiInvokeSpec v u L.call (a 9) ⟨v.stackSp - 736 + 544, 9⟩ L.entries L.views →
      memReadBytes u.mem (L.call.inv u).dataPtr 9 = [poolWithdrawOp kind] ++ u64ToLeBytes pay →
      Admitted v u L.call

/-- The handler reaches the signed call under `Ready`. With the caller, PDA and callee conditions at that
    state, the handler and opcode-2 dispatcher succeed with the exact payload and final log. -/
theorem paying_withdraw (h : Ready s i specs width) :
    ∃ v, AtCore s i specs v ∧ (CoreReady s i specs v →
      let L := withdrawLayout v.stackSp (a 3) (a 4) (a 0) (a 5) (a 6) (a 7) (a 8)
      ∃ u t post, handleWithdraw i s = .ok () post ∧
        (s.readU8 x = 2 → InsuranceModule.dispatch i s = .ok () post) ∧
        CpiForwardSpec v u t L.call (a 9) ⟨v.stackSp - 736 + 544, 9⟩ L.entries L.views 736 ∧
        memReadBytes u.mem (L.call.inv u).dataPtr 9 = [poolWithdrawOp kind] ++ u64ToLeBytes pay ∧
        u.linkedCalleeProgs = v.linkedCalleeProgs ∧
        log64 EVT_INS_WITHDRAW burn pay (total - burn) cash t = .ok () post) := by
  obtain ⟨v, reached⟩ := paying_withdraw_reaches_core h
  refine ⟨v, reached, fun core => ?_⟩
  obtain ⟨room, _, _, table, run⟩ := reached
  obtain ⟨u, t, ok, spec, bytes, programs⟩ := cpiWithdrawInsurance_exists
    (percProg := a 9) (amount := pay) (op := poolWithdrawOp kind)
    table (room.mono (by decide)) (UInt64.lt_iff_toNat_lt.mpr room.1)
    h.callHeaders core.caller core.distinct (core.writable 3 (by decide)) (core.writable 4 (by decide))
    (core.writable 5 (by decide)) (core.writable 7 (by decide)) core.slots
    (inAccMem_sub (h.headers 4 (by decide)).1 (off := ABI.accKeyOffset) (by decide))
    (inAccMem_sub h.poolMem (off := InsPoolOff.cooldownSlots) (by decide))
    (inAccMem_sub h.poolMem (off := InsPoolOff.withdrawDelaySlots) (by decide))
    core.pid core.pda core.curve core.base core.callee
  have logged := (fwd_log64 EVT_INS_WITHDRAW burn pay (total - burn) cash t).run
  have paid := run.trans ((bind_ok ok).trans logged)
  refine ⟨u, t, _, paid, fun op => ?_, spec, bytes, programs, logged⟩
  have packet := Nat.le_trans (by decide : 1 ≤ (9 : UInt64).toNat) (UInt64.le_iff_toNat_le.mp h.packet)
  have code : CheckedDispatch.OpcodeInput 2 i s := ⟨_, _, _, _, h.valid.parseIxOnly_valid, packet, op⟩
  exact (TypedCertifiedInsuranceModule.dispatch_eq_of_opcode code).trans paid

open LeanSVM.Verify.CalleeLinkDepth
open Percolator.Verify.PromiseLinkedCoreCpi Percolator.Verify.TypedChainComposition
open Percolator.Verify.AbstractInsuranceSpecs.Kit (debit)

private theorem drawOp (k : UInt8) :
    ∃ op : LiveOp, poolWithdrawOp k = op.code ∧ CashOp op (poolCashOff k) debit ∧ Payout op := by
  unfold poolWithdrawOp poolCashOff
  split
  · exact ⟨_, rfl, .draw, .insurance⟩
  · exact ⟨_, rfl, .take, .buffer⟩

variable {reg : ProgramRegistry} {d : Nat} {fb : VerifyCpiFullHandler} {linked : List (List UInt8)}
  {caller : Pubkey} {stack : List Pubkey}
local notation "pid" => accKey s (a 9)
variable {v : SvmState}
local notation "layoutV" => withdrawLayout v.stackSp (a 3) (a 4) (a 0) (a 5) (a 6) (a 7) (a 8)

variable (i specs v) in
def FundedSite : Prop :=
  ∀ u, CpiInvokeSpec v u (layoutV).call (a 9) ⟨v.stackSp - 736 + 544, 9⟩ callEntries callViews →
    CalleeFunds u.mem ((layoutV).call.inv u)

open LeanSVM.Verify.LinkedCpiAuto LeanSVM.Verify.OpContractAuto

private abbrev Survives (before after : SvmState) (z : AccountView) :=
  CpiHeader.Live after z (accOwner before z) (before.readU64 (z + ABI.accDataLenOffset)).toNat

private theorem call_geometry {u : SvmState}
    (h : Entry s i specs width) (reach : AtCore s i specs v) (core : CoreCaller s i specs v)
    (wire : CpiInvokeSpec v u (layoutV).call (a 9) ⟨v.stackSp - 736 + 544, 9⟩ callEntries callViews) :
    CpiCommitAuto.CpiSlotsGeom (expectedCpiInfosList v (layoutV).call.infosPtr callViews) callViews :=
  serialized_geometry h.valid (v := v) (views := callViews)
    (fun z hz => let ⟨j, eq⟩ := callIndex z hz
      ⟨_, Nat.lt_of_lt_of_le (withdrawRoute j).1.isLt h.len, h.nd _ (withdrawRoute j).1.isLt, eq.symm⟩)
    (fun z hz => let ⟨j, eq⟩ := callIndex z hz
      eq ▸ (HdrEq.of_avoids reach.2.1 (h.headers _ (withdrawRoute j).1.isLt).1
        (h.headers _ (withdrawRoute j).1.isLt).2).dataLen)
    core.distinct wire.infosEnd

private theorem paid_change {u t : SvmState}
    (h : Ready s i specs width) (reach : AtCore s i specs v) (core : CoreReady s i specs v)
    (funds : FundedSite i specs v)
    (regOk : reg pid = some Core.dispatch) (ne : pid ≠ splToken2022ProgId)
    (handler : v.cpiHandler = linkedCore reg (d + 1) fb (caller :: stack) linked)
    (policy : CpiPolicyAgave pid (linkedCore reg d fb (pid :: caller :: stack) linked))
    (spec : CpiForwardSpec v u t (layoutV).call (a 9) ⟨v.stackSp - 736 + 544, 9⟩ callEntries callViews 736)
    (bytes : memReadBytes u.mem ((layoutV).call.inv u).dataPtr 9 = [poolWithdrawOp kind] ++ u64ToLeBytes pay) :
    CashEffect debit (poolCashOff kind) m pay u.mem t.mem ∧ Survives s t (a 4) ∧
    (pubkeyToBytes pid ∈ u.linkedCalleeProgs → accKey s (a 8) = splTokenProgId →
      72 ≤ (s.readU64 (a 5 + ABI.accDataLenOffset)).toNat →
      (splBalance u (a 5)).toNat + (pay).toNat = (splBalance t (a 5)).toNat ∧ Survives s t (a 5)) := by
  obtain ⟨op, code, which, payout⟩ := drawOp kind
  obtain ⟨tag, amt⟩ := amount_packet bytes
  have hi := reach.1.2
  have hm := h.headers 4 (by decide)
  have hp := h.headers 9 (by decide)
  have market := HdrEq.of_avoids reach.2.1 hm.1 hm.2
  have program := (HdrEq.of_avoids reach.2.1 hp.1 hp.2).key
  have prog := (isProgInv_iff_readPubkey pid u _).mpr ((spec.wire.programKey_inAccMem hp.1 hi).trans program)
  have own : accOwner v (a 4) = accKey v (a 9) := market.owner.trans (h.active.trans program.symm)
  obtain ⟨res, nd⟩ := ordered spec.wire hi h.callHeaders rfl core.distinct
  let ip := (layoutV).call.infosPtr
  have incl : expectedCpiInfo v (ip + 56) (a 4) ∈ expectedCpiInfosList v ip callViews :=
    List.mem_cons_of_mem _ List.mem_cons_self
  obtain ⟨_, wr, owner⟩ := spec.ok.resolve_owned_view (i := 1) (w := 1) (sg := 0) spec.wire hi
    (AccWindow.of_inAccMem hm.1) (AccWindow.of_inAccMem hp.1)
    (fun z hz => AccWindow.of_inAccMem (h.callHeaders z hz)) rfl (lookup core.distinct incl)
    (by decide) (core.writable 4 (by decide)) own
  have passed : expectedCpiInfo v (ip + 56) (a 4) ∈ ((layoutV).call.inv u).infos := spec.wire.infos.symm ▸ incl
  have size : MktOff.size.toNat ≤ (v.readU64 (a 4 + ABI.accDataLenOffset)).toNat := by
    rw [market.dataLen]
    exact UInt64.le_iff_toNat_le.mp h.mktLen
  have fit : ((layoutV).call.inv u).dataPtr.toNat + 9 ≤ 2 ^ 64 := by
    rw [spec.wire.dataPtr]
    have bg : CpiScratchBudget v 736 (v.stackSp - 736) :=
      .of_room (reach.1.mono (by decide)) (UInt64.lt_iff_toNat_lt.mpr reach.1.1)
    exact Nat.le_trans (bg.fit (k := 544) (w := 9) (by decide)).2 (Nat.le_trans hi (by decide))
  have geom := call_geometry h.toEntry reach core.toCoreCaller spec.wire
  have effect := linked_core_cash_writeback which spec.ok.run (spec.wire.handler.trans handler) regOk prog ne
    (funds u spec.wire) policy spec.wire.dataLen fit (tag.trans code) res nd geom (show 1 < 7 by decide)
    passed wr owner size
  rw [show u.readU64 (((layoutV).call.inv u).dataPtr + 1) = pay from amt] at effect
  have headers := debit_headers which payout spec.ok (spec.wire.handler.trans handler) regOk prog ne
    (funds u spec.wire) policy (tag.trans code) res nd geom (show 1 < 7 by decide) passed wr owner
  have survive (j : Nat) (hj : j < 10) (live : CpiHeader.Live t (a j) (accOwner u (a j))
      (v.readU64 (a j + ABI.accDataLenOffset)).toNat) : Survives s t (a j) :=
    CpiHeader.Live.before_call (HdrEq.of_avoids reach.2.1 (h.headers j hj).1 (h.headers j hj).2)
      (h.headers j hj).1 hi spec.wire.above live
  refine ⟨effect, survive 4 (by decide) headers.1, fun member classic room => ?_⟩
  have hd := h.headers 5 (by decide)
  have token : accKey u (a 8) = splTokenProgId :=
    (keyAbove_window (AccWindow.of_inAccMem (h.headers 8 (by decide)).1)
      (fun pt hx => spec.wire.above pt (Nat.le_trans hi hx))).trans
        ((HdrEq.of_avoids reach.2.1 (h.headers 8 (by decide)).1 (h.headers 8 (by decide)).2).key.trans classic)
  have wrD := spec.ok.writable_view (i := 3) (w := 1) (sg := 0) (infoPtr := ip + 56 + 56 + 56)
    spec.wire hi (AccWindow.of_inAccMem hd.1) rfl (by decide) (core.writable 5 (by decide))
  have dst : expectedCpiInfo v (ip + 56 + 56 + 56) (a 5) ∈ ((layoutV).call.inv u).infos :=
    spec.wire.infos.symm ▸ by simp [expectedCpiInfosList, ip]
  have lenD : 72 ≤ (v.readU64 (a 5 + ABI.accDataLenOffset)).toNat :=
    (HdrEq.of_avoids reach.2.1 hd.1 hd.2).dataLen.symm ▸ room
  have tok : ∀ j : 6 < (calleeViewMetas u.mem ((layoutV).call.inv u)).length,
      ((calleeViewMetas u.mem ((layoutV).call.inv u))[6]'j).key = splTokenProgId := by
    simp only [calleeViewMetas, cpiResolved, res, Option.getD_some]
    exact fun _ => token
  have credit := linked_core_credit payout spec.ok.run (spec.wire.handler.trans handler) regOk prog ne
    (funds u spec.wire) policy spec.wire.dataLen fit (tag.trans code) res nd geom (show 3 < 7 by decide)
    dst wrD (cpiModeOf_committed prog member) lenD tok
  rw [show u.readU64 (((layoutV).call.inv u).dataPtr + 1) = pay from amt] at credit
  exact ⟨credit.2.1, survive 5 (by decide) credit.2.2⟩

open LeanSVM.Verify.TxCommitFrame

variable (s i specs) in
abbrev exitAmount := pay

variable (s i specs) in
abbrev exitKind := poolCashOff kind

/-- The registry may include other programs on the active stack. Built-ins must be external.
    This makes the nested call policy a consequence of the stack check and the fallback. -/
structure Registered (key : Pubkey) (registry : ProgramRegistry) (fallback : VerifyCpiFullHandler)
    (who : Pubkey) (rest : List Pubkey) : Prop where
  dispatch : registry key = some Core.dispatch
  not22 : key ≠ splToken2022ProgId
  covered : ∀ k, k ∉ key :: who :: rest → registry k = none
  token : splTokenProgId ∉ key :: who :: rest
  system : systemProgId ∉ key :: who :: rest
  policy : CpiPolicyAgave key fun mem inv => (fallback mem inv).1

variable (s i specs v reg d fb caller stack linked) in
/-- Check the actual seven marshalled accounts and token transfer inputs for the staged packet. -/
structure DebitInputs : Prop where
  stackOk : ((caller :: stack).contains pid && pid != caller) = false
  size : ∀ z ∈ callViews, s.readU64 (z + ABI.accDataLenOffset) ≤ MAX_ACCOUNT_DATA_LEN
  accounts : ∀ u, CpiInvokeSpec v u (layoutV).call (a 9) ⟨v.stackSp - 736 + 544, 9⟩ callEntries callViews →
    memReadBytes u.mem ((layoutV).call.inv u).dataPtr 9 = [poolWithdrawOp kind] ++ u64ToLeBytes pay →
    cpiPrivilegesValid u.mem ((layoutV).call.inv u) = true →
    PromiseCoreDebitFwd.Inputs reg d fb caller pid stack linked u.mem ((layoutV).call.inv u) kind

theorem CoreCaller.ready (h : Entry s i specs width) (reach : AtCore s i specs v)
    (core : CoreCaller s i specs v)
    (cfg : Registered pid reg fb caller stack)
    (runtime : v.cpiHandler = linkedCore reg (d + 1) fb (caller :: stack) linked)
    (inputs : DebitInputs s i specs reg d fb linked caller stack v) : CoreReady s i specs v := by
  refine ⟨core, ?_⟩
  intro L u alloc wire bytes
  unfold Admitted
  intro inv priv
  obtain ⟨res, nd⟩ := ordered wire reach.1.2 h.callHeaders rfl core.distinct
  have geom := call_geometry h reach core wire
  have hp := h.headers 9 (by decide)
  have program := (HdrEq.of_avoids reach.2.1 hp.1 hp.2).key
  have key : memReadPubkey u.mem inv.progKeyPtr = pid :=
    (wire.programKey_inAccMem hp.1 reach.1.2).trans program
  have policy := stack_policy d linked cfg.covered cfg.token cfg.system cfg.policy
  have sizes := info_sizes wire reach.1.2 h.callHeaders (by
    intro z hz
    obtain ⟨j, rfl⟩ := callIndex z hz
    obtain ⟨header, clean⟩ := h.headers _ (withdrawRoute j).1.isLt
    exact (HdrEq.of_avoids reach.2.1 header clean).dataLen ▸ inputs.size _ hz)
  obtain ⟨prop, lens, ok, commit, growth, budget⟩ := PromiseCoreDebitFwd.invoke cfg.dispatch key priv
    policy wire.dataLen (amount_packet bytes).1 res wire.infos nd geom inputs.stackOk
    (show 7 ≤ 255 by decide) sizes
    (inputs.accounts u wire bytes priv)
  refine ⟨prop, lens, ?_, fun _ => commit, ?_⟩
  · rw [runtime]
    exact ok
  · change u.txDataAllocated ≤ MAX_TX_DATA_ALLOC at budget
    rw [growth, u64_add_0, ← alloc]
    exact ⟨UInt64.le_refl _, budget⟩

private theorem record_before {u : SvmState} {base len : UInt64}
    (span : inAccMem base len.toNat) (clean : Avoids base len (moduleWrites (a 0) (a 1)))
    (reach : AtCore s i specs v)
    (wire : CpiInvokeSpec v u (layoutV).call (a 9) ⟨v.stackSp - 736 + 544, 9⟩ callEntries callViews) :
    AccMemUnchanged s u base len := by
  intro ptr within
  have pre := reach.2.1.accMemUnchanged span clean ptr within
  exact pre.trans (wire.above ptr (Nat.le_trans reach.1.2 (Nat.le_trans span.1 within.1))).symm

section Ledger

variable {c : Chain} {ms : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray} {progId : Pubkey}
  (b : TxSlotBundle c ms sg ix progId 10)
local notation "mk" => (4 : Fin 10)
local notation "runtime" => linkedCore reg (d + 1) fb (caller :: stack) linked
local notation "start" => serializeTxWithLinkedCpi c ms sg ix progId runtime linked
local notation "dest" => (5 : Fin 10)
local notation "finish" => executeChainTxnWithLinkedCpi c progId InsuranceModule.dispatch ms sg ix runtime linked
open Percolator.Verify.AbstractVaultSpecs

/-- All seven forwarded keys exist before withdrawal. -/
def CallKeys : Prop :=
  ∀ j : Fin 10, j.val ∈ [3, 4, 0, 5, 6, 7, 8] → (c.accts (b.key j)).isSome

/-- Signer seeds and executable bits are facts about the input ledger. -/
structure PoolSigner (st : SvmState) : Prop where
  derive : pdaDerive (insSeedBytes
    (poolTag (st.readU8 (dataPtr (accPtr ACC_MEM_LO b.specs 0) + InsPoolOff.poolKind))) (b.key mk)
    (st.readU64 (dataPtr (accPtr ACC_MEM_LO b.specs 0) + InsPoolOff.cooldownSlots))
    (st.readU64 (dataPtr (accPtr ACC_MEM_LO b.specs 0) + InsPoolOff.withdrawDelaySlots))
    (st.readU8 (dataPtr (accPtr ACC_MEM_LO b.specs 0) + InsPoolOff.bump))) st.callerProgramId = pubkeyToBytes (b.key 0)
  curve : ConcreteIsOffCurvePda (b.key 0)
  data : ∀ j : Fin 10, j.val ∈ [3, 4, 5, 7] → (b.acct j).executable = false

private theorem Entry.seedClean (h : Entry s i specs width) {off n : UInt64}
    (fit : off.toNat + n.toNat ≤ InsPoolOff.size.toNat)
    (sep : off.toNat + n.toNat ≤ InsPoolOff.totalShares.toNat ∨ InsPoolOff.totalShares.toNat + 8 ≤ off.toNat) :
    Avoids (p + off) n (moduleWrites (a 0) (a 1)) :=
  Avoids.spans₂ ((h.poolRegion.field fit).disjoint h.receiptRegion h.valid (by decide))
    (FrameAuto.fields_disjoint h.poolRegion.span fit (by decide) sep)

theorem PoolSigner.staged (sig : PoolSigner b start)
    (h : Entry start ACC_MEM_LO b.specs (UInt64.ofNat ix.size)) (reach : AtCore start ACC_MEM_LO b.specs v) :
    CoreCaller start ACC_MEM_LO b.specs v := by
  let slots : TxSlotBundle c ms sg ix progId 10 := ⟨b.hB, b.hLen, fun _ => true, fun k _ => h.nd k k.isLt⟩
  have inv : TxInv c ms sg ix progId runtime linked v := by
    refine ⟨b.hB, reach.1.2, reach.2.2.1, ?_⟩
    intro q hdr
    refine reach.2.1 q fun bad => ?_
    rcases bad with low | hit
    · exact Nat.not_lt_of_ge (Nat.le_trans (by decide : STACK_MEM_HI.toNat ≤ ACC_MEM_LO.toNat)
        (CpiCallerFrame.CallerHeaderByte.input_le h.valid hdr)) low
    apply CpiCallerTransport.not_callerHeaderByte_of_inDirtyDataSlots slots (dirty := [0, 1]) _ hdr
    rcases hit with rec | pool
    · exact ⟨1, by decide, rfl, rec.1, Nat.lt_of_lt_of_le rec.2 (Nat.add_le_add_left
        (Nat.le_trans (by decide) (Nat.le_add_left ..)) _)⟩
    have full : inSpan (b.dataPtr 0) InsPoolOff.size q := inSpan_sub_offset
      (Nat.lt_of_le_of_lt (Nat.add_le_add_left (by decide) _) h.poolMem.2) (by decide) pool
    exact ⟨0, by decide, rfl, full.1, Nat.lt_of_lt_of_le full.2 (Nat.add_le_add_left
      (Nat.le_trans (by decide) (Nat.le_add_left ..)) _)⟩
  have pool : accKey v (accPtr ACC_MEM_LO b.specs 0) = b.key 0 := CpiFunding.callerKey slots inv (i := 0) rfl
  refine ⟨?_, CpiFunding.callerDistinct slots inv (indices := [3,4,0,5,6,7,8]) (by decide)
    (fun _ _ => rfl), ?_, ?_, ?_, ?_, pool.symm ▸ sig.curve, inv.cfg.untracked rfl⟩
  · exact fun z hz => let ⟨j, eq⟩ := callIndex z hz
      eq ▸ CpiFunding.callerAccount slots inv (i := (withdrawRoute j).1) rfl
  · exact fun j hj => CpiFunding.callerWritable slots inv
      (i := ⟨j, (by decide : ∀ k ∈ [3, 4, 5, 7], k < 10) j hj⟩) rfl
      (h.wr j (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hj)))
  · intro e he
    obtain ⟨j, rfl⟩ := List.mem_ofFn.mp (show e ∈ List.ofFn
      (fun k => (slots.slotPtr (withdrawRoute k).1.val, (withdrawRoute k).2)) from he)
    apply CpiFunding.callerSlot slots inv (i := (withdrawRoute j).1) rfl
    by_cases write : ((withdrawRoute j).2.1 != 0) = true
    · have ex : (slots.acct (withdrawRoute j).1).executable = false :=
        sig.data _ ((by decide : ∀ k : Fin 7, ((withdrawRoute k).2.1 != 0) = true →
          (withdrawRoute k).1.val ∈ [3, 4, 5, 7]) j write)
      exact Bool.or_eq_true_iff.mpr (.inr (by simp [ex]))
    exact Bool.or_eq_true_iff.mpr (.inl (by simpa using write))
  · rw [inv.cfg.caller]
    rfl
  · have market : readPubkey v (keyPtr (accPtr ACC_MEM_LO b.specs 4)) = b.key mk :=
      CpiFunding.callerKey slots inv (i := mk) rfl
    rw [market, pool, inv.cfg.caller,
      readU64_outside_writes reach.2.1 (inAccMem_sub h.poolMem (off := InsPoolOff.cooldownSlots) (by decide))
        (h.seedClean (by decide) (by decide)),
      readU64_outside_writes reach.2.1 (inAccMem_sub h.poolMem (off := InsPoolOff.withdrawDelaySlots) (by decide))
        (h.seedClean (by decide) (by decide)),
      readU8_outside_writes reach.2.1 (inAccMem_sub h.poolMem (off := InsPoolOff.bump) (by decide))
        (h.seedClean (by decide) (by decide))]
    exact sig.derive

theorem fundedSite_of_ledger (eq : b.sPre.mem = s.mem)
    (h : Entry s ACC_MEM_LO b.specs (UInt64.ofNat ix.size))
    (reach : AtCore s ACC_MEM_LO b.specs v) (core : CoreReady s ACC_MEM_LO b.specs v)
    (funded : LedgerFunds c) (keys : CallKeys b) : FundedSite ACC_MEM_LO b.specs v := by
  intro u wire
  have res := (ordered wire reach.1.2 h.callHeaders rfl core.distinct).1
  refine (CpiFunding.callee_funds wire reach.1.2 h.callHeaders res ?_).transfer _
  intro z hz
  obtain ⟨j, rfl⟩ := callIndex z hz
  let idx := (withdrawRoute j).1
  let slots : TxSlotBundle c ms sg ix progId 10 := ⟨b.hB, b.hLen, fun _ => true, fun k _ => h.nd k k.isLt⟩
  obtain ⟨header, clean⟩ := h.headers idx.val idx.isLt
  have prior : HdrEq b.sPre s (b.slotPtr idx.val) := HdrEq.of_unchanged header fun ptr _ => congrFun eq ptr
  refine CpiFunding.FundedView.of_slot slots idx rfl funded
    (keys _ ((by decide : ∀ k : Fin 7, (withdrawRoute k).1.val ∈ [3, 4, 0, 5, 6, 7, 8]) j))
    (prior.trans (HdrEq.of_avoids reach.2.1 header clean)) ?_
  intro _ len
  have short : s.readU64 (b.slotPtr idx.val + ABI.accDataLenOffset) = 165 := prior.dataLen.trans len
  have notPool : idx.val ≠ 0 := fun e => absurd (UInt64.le_trans h.poolLen (UInt64.le_of_eq (e ▸ short))) (by decide)
  have token := record h.valid (Nat.lt_of_lt_of_le idx.isLt h.len) (h.nd idx.val idx.isLt) (UInt64.le_of_eq short.symm)
  exact fun ptr within => (congrFun eq ptr).trans (reach.2.1.accMemUnchanged token.span (Avoids.spans₂
    (token.disjoint h.receiptRegion h.valid ((by decide : ∀ k : Fin 7, (withdrawRoute k).1.val ≠ 1) j))
    (token.disjoint (h.poolRegion.field (by decide)) h.valid notPool)) ptr within)

local notation "callL" =>
  withdrawLayout v.stackSp (b.slotPtr 3) (b.slotPtr 4) (b.slotPtr 0)
    (b.slotPtr 5) (b.slotPtr 6) (b.slotPtr 7) (b.slotPtr 8)

/-- Single-table caller recovery for all 7 forwarded Core accounts (`withdrawRoute`): recovers both the
forwarded callee slot (order and privileges) and the caller's entry `AccountImage`. -/
theorem withdraw_forwarded {u t : SvmState} {calleePid : Pubkey} {inner linked' ret}
    (h : Entry start ACC_MEM_LO b.specs (UInt64.ofNat ix.size)) (reach : AtCore start ACC_MEM_LO b.specs v)
    (core : CoreCaller start ACC_MEM_LO b.specs v)
    (wire : CpiInvokeSpec v u (callL).call (b.slotPtr 9) ⟨v.stackSp - 736 + 544, 9⟩ (callL).entries (callL).views)
    (priv : cpiPrivilegesValid u.mem ((callL).call.inv u) = true)
    (run : marshalCpiCalleeStateWith calleePid u.mem ((callL).call.inv u) inner linked' ret = some t)
    (j : Fin 7) :
    let e := withdrawRoute j
    Forwarded start u t (b.slotPtr e.1.val)
      (accPtr ACC_MEM_LO (cpiCalleeAccSpecs u.mem ((callL).call.inv u)) j.val) e.2.1 e.2.2 ∧
    accKey start (b.slotPtr e.1.val) = b.key e.1 ∧ AccountImage start (b.slotPtr e.1.val) (b.acct e.1) := by
  let slots : TxSlotBundle c ms sg ix progId 10 := ⟨b.hB, b.hLen, fun _ => true, fun k _ => h.nd k k.isLt⟩
  let e := withdrawRoute j
  obtain ⟨hdr, clean⟩ := h.headers e.1.val e.1.isLt
  have memEq : (start).mem = slots.sPre.mem := rfl
  exact ⟨Forwarded.of_ordered wire reach.1.2 priv rfl h.callHeaders core.distinct run
    (Forwarded.route_entry (fun k : Fin 10 => b.slotPtr k.val) withdrawRoute rfl j)
    (HdrEq.of_avoids reach.2.1 hdr clean) core.slots,
   AccountImage.of_input slots memEq e.1 rfl⟩

variable (reg d fb linked caller stack) in
/-- Registered dispatch and the two committed record effects. -/
abbrev Payment (amount : UInt64) : Prop :=
  Registered (accKey (start) (b.slotPtr 9)) reg fb caller stack →
  ∃ post, InsuranceModule.dispatch ACC_MEM_LO start = .ok () post ∧
    (∃ acct, (finish).accts
        (b.key mk) = some acct ∧ acct.lamports ≠ 0 ∧
      MarketEffect debit (exitKind start ACC_MEM_LO b.specs) amount
        (Market.readBytes (b.acct mk).data) (Market.readBytes acct.data)) ∧
    (pubkeyToBytes (accKey (start) (b.slotPtr 9)) ∈ linked →
    accKey (start) (b.slotPtr 8) = splTokenProgId →
    b.nonDup dest = true → (b.acct dest).data.size = 165 →
    ∃ acct, (finish).accts (b.key dest) = some acct ∧ acct.lamports ≠ 0 ∧
      (b.acct dest).splAmount.toNat + amount.toNat = acct.splAmount.toNat)

variable (reg d fb linked caller stack) in
/-- A staged withdrawal needs the input ledger and the callee checks. The caller checks
    follow from the serialized transaction and the pool signer. -/
def Settlement (amount : UInt64) : Prop :=
  ∃ site, AtCore start ACC_MEM_LO b.specs site ∧
    (LedgerFunds c → CallKeys b → PoolSigner b start →
      DebitInputs start ACC_MEM_LO b.specs reg d fb linked caller stack site →
      Payment reg d fb linked caller stack b amount)

theorem Settlement.of_inputs {amount : UInt64}
    (h : Entry start ACC_MEM_LO b.specs (UInt64.ofNat ix.size))
    (reach : AtCore start ACC_MEM_LO b.specs v)
    (run : CoreReady start ACC_MEM_LO b.specs v → FundedSite ACC_MEM_LO b.specs v →
      Payment reg d fb linked caller stack b amount) :
    Settlement reg d fb linked caller stack b amount := by
  refine ⟨v, reach, fun funded keys signer inputs cfg => ?_⟩
  have core := (signer.staged b h reach).ready h reach cfg reach.2.2.1.handler inputs
  exact run core (fundedSite_of_ledger (s := start) b rfl h reach core funded keys) cfg

/-- A paid insurance or buffer withdrawal debits the committed market by exactly the capped amount.
    Under the ledger, pool signer and nested input checks, the market survives with its original owner and size.
    With Core linked, the classic SPL destination survives and receives the same amount. -/
theorem linked_withdraw
    (h : Ready start ACC_MEM_LO b.specs (UInt64.ofNat ix.size))
    (tag : (start).readU8 (afterAccsPtr ACC_MEM_LO b.specs + 8) = 2)
    (nd : b.nonDup mk = true) :
  Settlement reg d fb linked caller stack b (exitAmount start ACC_MEM_LO b.specs) := by
  obtain ⟨site, reach, run⟩ := paying_withdraw h
  refine Settlement.of_inputs b h.toEntry reach fun core funds cfg => ?_
  obtain ⟨u, t, post, _, dispatch, spec, bytes, programs, log⟩ := run core
  have ok := dispatch tag
  refine ⟨post, ok, ?_⟩
  have policy := stack_policy d linked cfg.covered cfg.token cfg.system cfg.policy
  have config := reach.2.2.1
  have change := paid_change h reach core funds cfg.dispatch cfg.not22 config.handler policy spec bytes
  unfold executeChainTxnWithLinkedCpi
  simp only [ok]
  have same : t.mem = post.mem := (SvmStep.ok.inj log).2 ▸ rfl
  refine ⟨?_, fun member classic unique size => ?_⟩
  · obtain ⟨live, own, len⟩ := CpiHeader.Live.of_slot (before := start) (j := mk) b rfl nd same change.2.1
    have before := record_before h.mktMem h.marketClean reach spec.wire
    obtain ⟨op, _, which, -⟩ := drawOp ((start).readU8 (b.dataPtr 0 + InsPoolOff.poolKind))
    obtain ⟨_, _, _, _, _, _, -, _, wr, _⟩ := b.slot_info nd
    have writable : WritableSlot b mk := ⟨nd, wr.mp (bne_iff_ne.mp (h.wr 4 (by decide)))⟩
    have fit : Market.size.toNat ≤ (b.acct mk).data.size :=
      (AccountImage.of_input b (st := start) rfl mk nd).2.size ▸ UInt64.le_iff_toNat_le.mp h.mktLen
    have after : AccMemUnchanged t post (b.dataPtr 4) Market.size := fun ptr _ => congrFun same ptr
    exact CashEffect.commit (i := mk) (s := u) (t := t) change.1 which writable live own len fit before after
  · obtain ⟨_, _, _, _, _, _, -, _, wr, _⟩ := b.slot_info unique
    have writable : WritableSlot b dest := ⟨unique, wr.mp (bne_iff_ne.mp (h.wr 5 (by decide)))⟩
    have fit : VaultTokenFields.size.toNat ≤ (b.acct dest).data.size := size ▸ by decide
    have data : (start).readU64 (b.slotPtr 5 + ABI.accDataLenOffset) = 165 :=
      (AccountImage.of_input b (st := start) rfl dest unique).2.length (n := 165) size
    have recD := record h.valid (Nat.lt_of_lt_of_le (by decide : 5 < 10) h.len) (h.nd 5 (by decide))
      (l := VaultTokenFields.size)
      (UInt64.le_trans (by decide : VaultTokenFields.size ≤ 165) (UInt64.le_of_eq data.symm))
    have clean := Avoids.spans₂ (recD.disjoint h.receiptRegion h.valid (by decide : 5 ≠ 1))
      (recD.disjoint (h.poolRegion.field (off := InsPoolOff.totalShares) (n := 8) (by decide)) h.valid (by decide))
    have before := record_before recD.span clean reach spec.wire
    have after : AccMemUnchanged t post (b.dataPtr 5) VaultTokenFields.size := fun ptr _ => congrFun same ptr
    obtain ⟨credit, alive⟩ := change.2.2 (by
      rw [programs, config.linked]
      exact member) classic
      (Nat.le_trans (by decide : 72 ≤ (165 : UInt64).toNat) (Nat.le_of_eq (congrArg UInt64.toNat data.symm)))
    obtain ⟨live, own, len⟩ := CpiHeader.Live.of_slot (before := start) (j := dest) b rfl unique same alive
    exact commitEffect (i := dest) (s := u) (t := t) (svm_codec VaultTokenFields)
      (fun pre out => pre.amount.toNat + (exitAmount start ACC_MEM_LO b.specs).toNat = out.amount.toNat)
      writable live own len fit before after credit

open LeanSVM.Verify.ConstructiveChainAuto LeanSVM.Verify.ConstructiveExitAuto
open Percolator.Verify.PromiseInsBufDelayedExitFwd Percolator.Verify.PromiseDelayedExitFwdKit

/-- Live cash priced against the cap recorded by the original request. -/
def quote (st : SvmState) (ticket : InsReceipt) : UInt64 :=
  let qty := st.readU64 (afterAccsPtr ACC_MEM_LO b.specs + 8 + 1)
  let k := st.readU8 (b.dataPtr 0 + InsPoolOff.poolKind)
  min (proRata qty (st.readU64 (b.dataPtr 4 + poolCashOff k)) (st.readU64 (b.dataPtr 0 + InsPoolOff.totalShares)))
    (proRata qty ticket.exitCap ticket.pending)

local notation "rec" => (1 : Fin 10)
private theorem ticket_ready {st : SvmState} {w : UInt64} {ticket : InsReceipt}
    (h : Entry st ACC_MEM_LO b.specs w) (read : InsReceipt.read st (b.dataPtr 1) = ticket)
    (mature : ticket.unlock ≤ st.slot) (backed : ticket.pending ≤ ticket.shares)
    (le : st.readU64 (afterAccsPtr ACC_MEM_LO b.specs + 8 + 1) ≤ ticket.pending)
    (value : quote b st ticket > 0)
    (floor : minimum st (afterAccsPtr ACC_MEM_LO b.specs + 8) w ≤ quote b st ticket) :
    Ready st ACC_MEM_LO b.specs w ∧ quote b st ticket = exitAmount st ACC_MEM_LO b.specs := by
  subst ticket
  exact ⟨⟨h, UInt64.le_trans le backed, le, mature, value, floor⟩, rfl⟩

variable {pool receipt owner market : Pubkey}

local notation "req" => requestMetas pool receipt owner market

/-- Request and wait, then redeem any positive part of the same ticket. The final quote uses
    the original request cap and the live cash. Settlement carries the linked call conditions. -/
theorem delayed_settlement {P : AgavePolicy} {request : ByteArray} {who : List Pubkey}
    (S : LocalTxSetup c req who request progId) (signed : P.Signed who) (auth : owner ∈ who)
    (funded : Funded c req) (R : RequestReady c progId pool receipt owner market request)
    (idle : (recOf c receipt).pending = 0) :
    let ticket := requested c pool market request (recOf c receipt)
    ∃ t next, ExitStep P progId InsuranceModule.dispatch S [⟨1, by simp [requestMetas]⟩] t ∧
      next = advanceSlot (commitTx c req who t) ticket.unlock ∧ c.slot.toNat ≤ next.slot.toNat ∧
      recOf next receipt = ticket ∧
      ∀ b : TxSlotBundle next ms sg ix progId 10,
      let st := serializeTxWithLinkedCpi next ms sg ix progId runtime linked
      let packet := afterAccsPtr ACC_MEM_LO b.specs + 8
      Entry st ACC_MEM_LO b.specs (UInt64.ofNat ix.size) → st.readU8 packet = 2 →
      b.key rec = receipt → b.nonDup rec = true → b.nonDup mk = true →
      st.readU64 (packet + 1) ≤ ixReq request → quote b st ticket > 0 →
      minimum st packet (UInt64.ofNat ix.size) ≤ quote b st ticket →
      Settlement reg d fb linked caller stack b (quote b st ticket) := by
  intro ticket
  obtain ⟨t, next, step, wait, later, stored, _, mature⟩ :=
    ins_buf_request_matures_after_delay S signed auth funded R idle
  refine ⟨t, next, step, wait, later, stored, ?_⟩
  intro b st packet h tag key unique nd le value floor
  rw [stored] at mature
  have saved : recOf next (b.key rec) = ticket := key.symm ▸ stored
  have read : InsReceipt.read st (b.dataPtr 1) = ticket :=
    (readSized b (st := st) (svm_codec InsReceipt) rfl unique h.record.2.1).trans saved
  obtain ⟨ready, eq⟩ := ticket_ready b h read mature R.le le value floor
  rw [eq]
  exact linked_withdraw b ready tag nd

end Ledger
end Percolator.Verify.PromiseInsBufWithdrawFwd
#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.PromiseInsBufWithdrawFwd."
