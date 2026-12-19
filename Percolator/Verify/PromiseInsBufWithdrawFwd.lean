import LeanSVM.Verify.CpiFunding
import LeanSVM.Verify.CalleeOrdered
import LeanSVM.Verify.CalleeTransfer
import LeanSVM.Verify.CalleePacket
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

private theorem clock_txAlloc {s t : SvmState} {r : UInt64}
    (h : InsuranceModule.getClockSlot s = .ok r t) : t.txDataAllocated = s.txDataAllocated := by
  unfold InsuranceModule.getClockSlot at h
  obtain ⟨_, s1, h1, h⟩ := (bind_ok_iff ..).mp h
  obtain ⟨_, s2, h2, h⟩ := (bind_ok_iff ..).mp h
  obtain ⟨_, s3, h3, h4⟩ := (bind_ok_iff ..).mp h
  cases h1
  obtain ⟨_, rfl⟩ := (require_ok_iff ..).mp h3
  obtain ⟨_, rfl⟩ := (loadU64_ok_iff ..).mp h4
  unfold sysGetClock at h2
  split at h2
  · cases h2
    rfl
  · split at h2
    · cases h2
    · cases h2
      rfl

private theorem md_txAlloc {a b d r : UInt64} {s t : SvmState}
    (h : Math.mulDiv64 a b d s = .ok r t) : t.txDataAllocated = s.txDataAllocated :=
  (MathSpecs.mulDiv64_state_eq _ _ _ _ _ _ h).elim (· ▸ rfl) (· ▸ rfl)

private theorem clock_room {s : SvmState} {n : Nat} (room : StackRoom s (n + 40))
    (positive : 0 < n) (align : s.stackSp.toNat % 8 = 0) :
    ∃ t, TxExecState (fun _ => False) InsuranceModule.getClockSlot s s.slot t ∧
      StackRoom t n ∧ t.stackSp.toNat % 8 = 0 ∧ t.txDataAllocated = s.txDataAllocated := by
  have ck := (fwd_clock_of InsuranceModule.getClockSlot) s (room.mono (by omega)) align
  have lo := room.1
  have hi := room.2
  have sp := congrArg UInt64.toNat ck.2
  have forty : (40 : UInt64).toNat = 40 := rfl
  rw [u64_sub_toNat_noWrap (by omega)] at sp
  exact ⟨_, ck.1, ⟨by omega, by omega⟩, by omega, clock_txAlloc ck.1.run⟩

/-- A matured request caps the burn using the balance and pending shares on its receipt. -/
theorem queued_cap {s : SvmState} {r : Ptr} {delay burn : UInt64} {n : Nat}
    (room : StackRoom s (n + 48)) (align : s.stackSp.toNat % 8 = 0)
    (mem : inAccMem r InsRecOff.size.toNat) (queued : delay > 0) (pos : burn > 0)
    (covered : burn ≤ s.readU64 (r + InsRecOff.pendingWithdrawShares))
    (mature : s.slot ≥ s.readU64 (r + InsRecOff.withdrawUnlockSlot)) :
    ∃ t, TxExecState (fun _ => False) (exitCapLimit r delay burn) s
        (proRata burn (s.readU64 (r + InsRecOff.exitCapPayout)) (s.readU64 (r + InsRecOff.pendingWithdrawShares))) t ∧
      StackRoom t n ∧ t.txDataAllocated = s.txDataAllocated := by
  have pend := UInt64.lt_of_lt_of_le pos covered
  obtain ⟨v, ck, left, _, vtx⟩ := clock_room (n := n + 8) room (by omega) align
  have read := stackOnly_preserves_readU64 ck.mem
    (inAccMem_sub mem (off := InsRecOff.exitCapPayout) (by decide))
  have md := fwd_md burn (s.readU64 (r + InsRecOff.exitCapPayout))
    (s.readU64 (r + InsRecOff.pendingWithdrawShares)) _ (UInt64.ne_of_lt pend).symm (fit _ covered)
      (left.mono (by omega))
  refine ⟨_, ?_, md.2.2.1 n left, (md_txAlloc md.1.run).trans vtx⟩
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
      CfgEq s u ∧ MemStackOr s u (inSpan rd InsRecOff.size) ∧ u.txDataAllocated = s.txDataAllocated := by
  have ex : ∃ t, commitExitQueue rd wait qty limit s = .ok () t ∧ t.txDataAllocated = s.txDataAllocated := by
    unfold commitExitQueue
    rw [ite_eq_left queued]
    simp only [Bind.bind, SolanaM.bind, loadU64, rawLoadU64, storeU64, rawStoreU64]
    split
    all_goals exact ⟨_, rfl, rfl⟩
  obtain ⟨t, ok, tx⟩ := ex
  have whole : (commitExitQueue rd wait qty limit >>= fun _ => pure ()) s = .ok () t :=
    (bind_ok ok).trans rfl
  obtain ⟨u, fr, st, cfg, _, tail⟩ := commitExitFrame whole
  have eq : u = t := (SvmStep.ok.inj tail).2
  subst u
  exact ⟨t, ok, Nat.le_antisymm st.2 st.1, cfg, by svm_frame_close, tx⟩

private theorem Ready.debit (h : Ready s i specs width) {u : SvmState}
    (fr : MemStackOr s u (fun _ => False)) (room : StackRoom u 793) :
    ∃ t, StackRoom t 793 ∧ CfgEq u t ∧ MemStackOr s t (moduleWrites (a 0) (a 1)) ∧
      t.txDataAllocated = u.txDataAllocated ∧ ∀ next : SolanaM Unit,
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
  obtain ⟨t, run, sp, cfg, mem, tx⟩ := queue_forward (s := y) (wait := delay) (qty := burn) (limit := cap)
    recValid room.2 h.queued
  have dst : StackRoom t 793 := by
    rw [StackRoom, sp]
    exact room
  refine ⟨t, dst, (show CfgEq u y from CfgEq.refl _).trans cfg, ?_, tx, fun _ => ?_⟩
  · have vs : v = u.writeU64 (r + InsRecOff.shares) left := rfl
    have ws : w = v.writeU64 (r + InsRecOff.minShares) low := rfl
    have ys : y = w.writeU64 (p + InsPoolOff.totalShares) (total - burn) := rfl
    unfold moduleWrites
    svm_frame_close
  · exact bind_ok run

private theorem Ready.cooled (h : Ready s i specs width) :
    ∃ v, MemStackOr s v (fun _ => False) ∧ StackRoom v 849 ∧ v.stackSp.toNat % 8 = 0 ∧ v.slot = s.slot ∧ CfgEq s v ∧
      v.txDataAllocated = s.txDataAllocated ∧
      ∀ next : SolanaM Unit, (if cool > 0 then do
        let now ← InsuranceModule.getClockSlot
        let last ← loadU64 r InsRecOff.lastDepositSlot
        let due ← checkedAdd64 last cool
        SolanaM.require (now ≥ due) IErr.cooldownActive
        next
      else next) s = next v := by
  by_cases active : cool > 0
  · obtain ⟨v, ck, room, aligned, vtx⟩ := clock_room (n := 849) h.room (by decide) h.align
    have whole : (InsuranceModule.getClockSlot >>= fun _ => pure ()) s = .ok () v := (bind_ok ck.run).trans rfl
    obtain ⟨_, cfg, _, _, tail⟩ := ins_clock (Nat.le_trans (by decide) h.room.1) whole
    refine ⟨v, ck.mem, room, aligned, ck.slotEq, (SvmStep.ok.inj tail).2 ▸ cfg, vtx, fun _ => ?_⟩
    rw [ite_eq_left active]
    refine (bind_ok ck.run).trans ?_
    refine (bind_ok (fwd_loadU64 _ _ _).run).trans ?_
    rw [stackOnly_preserves_readU64 ck.mem (inAccMem_sub h.receipt (off := InsRecOff.lastDepositSlot) (by decide))]
    have small := Nat.lt_of_le_of_lt (h.cooldown active) s.slot.toNat_lt
    refine (bind_ok (fwd_checkedAdd64 _ _ _ small).run).trans ?_
    exact bind_ok (require_succeeds _ _ _ (decide_eq_true
      (UInt64.le_iff_toNat_le.mpr (Nat.le_trans (Nat.le_of_eq (u64_add_toNat_noWrap small)) (h.cooldown active)))))
  · exact ⟨s, .refl _ _, h.room.mono (by decide), h.align, rfl, .refl s, rfl, fun _ => congrFun (ite_eq_right active) s⟩

variable (s i specs) in
/-- Exact reduction to the Core invocation after validation, pricing, burn and account staging. -/
abbrev AtCore (t : SvmState) : Prop :=
    StackRoom t 737 ∧ MemStackOr s t (moduleWrites (a 0) (a 1)) ∧
      CfgEq s t ∧ CoreAccountTable t t.stackSp (a 3) (a 4) (a 0) (a 5) (a 6) (a 7) (a 8) ∧
      handleWithdraw i s = (do
        cpiWithdrawInsurance (a 9) t.stackSp pay (keyPtr (a 4)) (p + InsPoolOff.cooldownSlots)
          (p + InsPoolOff.withdrawDelaySlots) (t.readU8 (p + InsPoolOff.bump)) (poolWithdrawOp kind) (poolTag kind)
        log64 EVT_INS_WITHDRAW burn pay (total - burn) cash) t ∧
      t.txDataAllocated = s.txDataAllocated

/-- At the CPI boundary the amount is the smaller of live cash pro rata and the queued cap pro rata.
    On any serialized transaction (`TxSlotBundle`), `distinct` is derived automatically from
    pool size ≥ 168 vs receipt size 136. -/
theorem paying_withdraw_reaches_core (h : Ready s i specs width)
    (distinct : readPubkey s (keyPtr (a 0)) ≠ readPubkey s (keyPtr (a 1))) : ∃ t, AtCore s i specs t := by
  have enough := UInt64.le_trans h.enough h.backed
  have totalPos := UInt64.lt_of_lt_of_le h.pos enough
  have pendPos := UInt64.lt_of_lt_of_le h.pos h.covered
  obtain ⟨v, ck, vr, -, vtx⟩ := clock_room (n := 849) h.room (by decide) h.align
  have whole : (InsuranceModule.getClockSlot >>= fun _ => pure ()) s = .ok () v := (bind_ok ck.run).trans rfl
  obtain ⟨_, vc0, _, _, tail⟩ := ins_clock (Nat.le_trans (by decide) h.room.1) whole
  have vc : CfgEq s v := (SvmStep.ok.inj tail).2 ▸ vc0
  let rd : WithdrawRead :=
    ⟨burn, minimum s x width, shares, total, cool, s.readU64 (r + InsRecOff.lastDepositSlot),
      delay, s.readU64 (r + InsRecOff.pendingWithdrawShares), s.readU64 (r + InsRecOff.withdrawRequestSlot),
      s.readU64 (r + InsRecOff.withdrawUnlockSlot), s.readU64 (r + InsRecOff.exitCapPayout),
      s.readU64 (r + InsRecOff.minShares), cash, s.readU8 (p + InsPoolOff.bump),
      true, true, true, true, true⟩
  let plan : WithdrawPlan := mkWithdrawPlan rd cap (proRata burn cash total)
  let mid : SvmState := AbstractInsuranceSpecs.Kit.withdrawMidState v (a 0) (a 1) plan
  have midMem : MemStackOr s mid (moduleWrites (a 0) (a 1)) := by
    intro ptr hx
    have h1 : v.mem ptr = s.mem ptr := ck.mem ptr fun hm => hx (Or.inl (hm.elim id False.elim))
    have hPSub : (p + InsPoolOff.totalShares).toNat + (8 : UInt64).toNat ≤ 2 ^ 64 := by
      have hlt := h.poolMem.2
      have hfit : InsPoolOff.totalShares.toNat + (8 : UInt64).toNat ≤ InsPoolOff.size.toNat := by decide
      rw [u64_add_toNat_noWrap (by omega)]
      omega
    have hNP : ¬ SymExec.WSpan (p + InsPoolOff.totalShares) 8 ptr := fun hm =>
      hx (Or.inr (Or.inr ((SymExec.WSpan.iff_inSpan hPSub).mp hm)))
    have hNR : ¬ SymExec.WSpan r InsRecOff.size.toNat ptr := fun hm =>
      hx (Or.inr (Or.inl ((SymExec.WSpan.iff_inSpan (Nat.le_of_lt h.receipt.2)).mp hm)))
    have notR (off : UInt64) (fit : off.toNat + 8 ≤ InsRecOff.size.toNat) : ¬ SymExec.WSpan (r + off) 8 ptr :=
      SymExec.WSpan.not_of_shift fun hm => hNR (SymExec.WSpan.mono hm fit)
    dsimp only [mid, AbstractInsuranceSpecs.Kit.withdrawMidState]
    rw [SymExec.mem_writeU64_of_not_wspan _ _ (notR InsRecOff.exitCapPayout (by decide)),
      SymExec.mem_writeU64_of_not_wspan _ _ (notR InsRecOff.withdrawUnlockSlot (by decide)),
      SymExec.mem_writeU64_of_not_wspan _ _ (notR InsRecOff.withdrawRequestSlot (by decide)),
      SymExec.mem_writeU64_of_not_wspan _ _ (notR InsRecOff.pendingWithdrawShares (by decide)),
      SymExec.mem_writeU64_of_not_wspan _ _ (notR InsRecOff.minShares (by decide)),
      SymExec.mem_writeU64_of_not_wspan _ _ (notR InsRecOff.shares (by decide)),
      SymExec.mem_writeU64_of_not_wspan _ _ hNP]
    exact h1
  have midRoom : StackRoom mid 793 := vr.mono (by decide)
  obtain ⟨t, tr, tf, tc, table, invoke⟩ := stage_forward 736 (a 3) (a 4) (a 0) (a 5) (a 6) (a 7) (a 8) midRoom
  have ttx : t.txDataAllocated = mid.txDataAllocated := by
    have step : ∀ {m0 : SvmState},
        (∀ f : Ptr → SolanaM Unit, stage (a 3) (a 4) (a 0) (a 5) (a 6) (a 7) (a 8) f m0 = f t.stackSp t) →
        t.txDataAllocated = m0.txDataAllocated := by
      intro m0 hinv
      have h0 := hinv (fun _ => pure ())
      cases h0
      rfl
    exact step invoke
  have tFrame : MemStackOr s t (moduleWrites (a 0) (a 1)) :=
    midMem.trans_same (tf.weaken fun _ hn => hn.elim)
  have bumpEq : s.readU8 (p + InsPoolOff.bump) = t.readU8 (p + InsPoolOff.bump) := by
    have bSpan : inAccMem (p + InsPoolOff.bump) 1 := inAccMem_sub h.poolMem (by decide)
    have avoidRec := h.poolRegion.disjoint h.receiptRegion h.valid (by decide)
    have avoidPool : spansDisjoint (p + InsPoolOff.bump) 1 (p + InsPoolOff.totalShares) 8 := by
      have nw := h.poolMem.2
      dsimp only [spansDisjoint]
      rw [u64_add_toNat_noWrap (by
        have : InsPoolOff.bump.toNat < InsPoolOff.size.toNat := by decide
        omega), u64_add_toNat_noWrap (by
        have : InsPoolOff.totalShares.toNat < InsPoolOff.size.toNat := by decide
        omega)]
      left
      have : InsPoolOff.bump.toNat + (1 : UInt64).toNat ≤ InsPoolOff.totalShares.toNat := by decide
      omega
    have avoid : Avoids (p + InsPoolOff.bump) 1 (moduleWrites (a 0) (a 1)) :=
      Avoids.spans₂ (spansDisjoint_sub_left (o1 := InsPoolOff.bump) (w1 := 1) h.poolMem (by decide) avoidRec) avoidPool
    exact (readU8_outside_writes tFrame bSpan avoid).symm
  have config : CfgEq s t := vc.trans tc
  have txEq : t.txDataAllocated = s.txDataAllocated := ttx.trans vtx
  refine ⟨t, tr, tFrame, config, table, ?_, txEq⟩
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
  let slot (j : WithdrawPos) : AccountView := match j with
    | .pool => a 0 | .receipt => a 1 | .owner => a 2 | .dex => a 3 | .mkt => a 4
    | .dest => a 5 | .mint => a 6 | .vault => a 7 | .token => a 8 | .core => a 9
  have hQuery : (withdrawQuery kind).run ⟨slot, ⟨x, width⟩, x + width⟩ s = .ok rd s := by
    have qBind {α β : Type} (q : Query WithdrawPos 9 α) (f : α → Query WithdrawPos 9 β)
        (qcur : Query.Cursor WithdrawPos) : (q >>= f).run qcur = (q.run qcur >>= fun val => (f val).run qcur) := rfl
    have qPure {α : Type} (val : α) (qcur : Query.Cursor WithdrawPos) :
        (Pure.pure val : Query WithdrawPos 9 α).run qcur = Pure.pure val := rfl
    have pkStep {α : Type} (p1 p2 : Ptr) (f : Bool → SolanaM α) :
        (pubkeyEq p1 p2 >>= f) s = f (decide (readPubkey s p1 = readPubkey s p2)) s :=
      bind_ok ((pubkeyEq_ok_iff p1 p2 _ s s).mpr ⟨rfl, rfl⟩)
    have reqStep {α : Type} {c : Bool} {e : UInt64} {f : Unit → SolanaM α} (hc : c = true) :
        (SolanaM.require c e >>= f) s = f () s :=
      bind_ok (require_succeeds c e s hc)
    have wrStep {α : Type} (acc : AccountView) (f : Bool → SolanaM α) :
        (AccountView.isWritable acc >>= f) s = f (s.readU8 (acc + ABI.accIsWritableOffset) != 0) s := rfl
    have sgStep {α : Type} (acc : AccountView) (f : Bool → SolanaM α) :
        (AccountView.isSigner acc >>= f) s = f (s.readU8 (acc + ABI.accIsSignerOffset) != 0) s := rfl
    have dlStep {α : Type} (acc : AccountView) (f : UInt64 → SolanaM α) :
        (AccountView.dataLen acc >>= f) s = f (s.readU64 (acc + ABI.accDataLenOffset)) s := rfl
    have l64Step {α : Type} (ptr o : Ptr) (f : UInt64 → SolanaM α) :
        (loadU64 ptr o >>= f) s = f (s.readU64 (ptr + o)) s := rfl
    have l32Step {α : Type} (ptr o : Ptr) (f : UInt32 → SolanaM α) :
        (loadU32 ptr o >>= f) s = f (s.readU32 (ptr + o)) s := rfl
    have l8Step {α : Type} (ptr o : Ptr) (f : UInt8 → SolanaM α) :
        (loadU8 ptr o >>= f) s = f (s.readU8 (ptr + o)) s := rfl
    have hNe : (!decide (readPubkey s (keyPtr (a 0)) = readPubkey s (keyPtr (a 1)))) = true :=
      congrArg (!·) (decide_eq_false distinct)
    have hRecMag : s.readU32 (r + InsRecOff.magic) = MAGIC_INS_RECPT := h.record.2.2
    dsimp only [withdrawQuery, queryIsTokenProg]
    simp only [qBind, qPure, Query.specialize, Query.check, Query.same, Query.writable, Query.signer,
      Query.size, Query.tag, Query.word, Query.byte, Query.arg, Query.ixLen, Query.argAt, Query.branch,
      Query.Key.ptr, slot, bind_assoc, pure_bind]
    rw [pkStep, reqStep hNe, wrStep, reqStep (h.wr 0 (by decide)), wrStep, reqStep (h.wr 1 (by decide)),
      sgStep, reqStep h.auth, bind_ok poolChk,
      pkStep, reqStep (decide_eq_true h.core), pkStep, reqStep (decide_eq_true h.dex),
      pkStep, reqStep (decide_eq_true h.market), pkStep, reqStep (decide_eq_true h.mint),
      pkStep, reqStep (decide_eq_true h.record.1), dlStep, reqStep (beq_iff_eq.mpr h.record.2.1),
      l32Step, reqStep (beq_iff_eq.mpr hRecMag), pkStep, reqStep (decide_eq_true h.bound),
      pkStep, reqStep (decide_eq_true h.mine), l64Step]
    have hMin : (if (width == 17) = true then loadU64 x 9 else pure 0) s = .ok (minimum s x width) s := by
      unfold minimum
      cases width == 17
      all_goals rfl
    rw [bind_ok hMin, reqStep (decide_eq_true h.pos), l64Step, l64Step,
      reqStep (decide_eq_true h.backed), reqStep (decide_eq_true h.enough), reqStep (decide_eq_true totalPos),
      l64Step, l64Step, l64Step, l64Step, l64Step, l64Step, l64Step, l64Step, l8Step, pkStep, dlStep]
    have hCond1 : (decide (readPubkey s (ownerPtr (a 4)) = readPubkey s (keyPtr (a 9))) &&
        decide (s.readU64 (a 4 + ABI.accDataLenOffset) ≥ MktOff.size)) = true := by
      rw [Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq]
      exact ⟨h.active, h.mktLen⟩
    have hCond2 : (s.readU32 (m + MktOff.magic) == MAGIC_MARKET &&
        s.readU64 (m + MktOff.marketId) == s.readU64 (p + InsPoolOff.marketId)) = true := by
      rw [Bool.and_eq_true, beq_iff_eq, beq_iff_eq]
      exact ⟨h.mktMagic, h.live⟩
    have hIns : (if (decide (readPubkey s (ownerPtr (a 4)) = readPubkey s (keyPtr (a 9))) &&
          decide (s.readU64 (a 4 + ABI.accDataLenOffset) ≥ MktOff.size)) = true then
        (do
          let t ← loadU32 m MktOff.magic
          let id1 ← loadU64 m MktOff.marketId
          let id2 ← loadU64 p InsPoolOff.marketId
          if (t == MAGIC_MARKET && id1 == id2) = true then loadU64 m (poolCashOff kind) else pure 0)
        else pure 0) s = .ok cash s := by
      rw [ite_eq_left hCond1, l32Step, l64Step, l64Step, ite_eq_left hCond2]
      rfl
    rw [bind_ok hIns, wrStep, wrStep, wrStep, wrStep,
      h.wr 3 (by decide), h.wr 4 (by decide), h.wr 5 (by decide), h.wr 7 (by decide),
      bind_ok ((Token2022Specs.keyIsSplToken_spec (keyPtr (a 8)) _ s s).mpr ⟨rfl, rfl⟩),
      bind_ok ((Token2022Specs.keyIsToken2022_spec (keyPtr (a 8)) _ s s).mpr ⟨rfl, rfl⟩)]
    have hTok : (decide (accKey s (a 8) = splTokenProgId) || decide (accKey s (a 8) = splToken2022ProgId)) = true := by
      rw [Bool.or_eq_true, decide_eq_true_eq, decide_eq_true_eq]
      exact h.token
    change SvmStep.ok { rd with tokOk :=
      (decide (accKey s (a 8) = splTokenProgId) || decide (accKey s (a 8) = splToken2022ProgId)) } s = SvmStep.ok rd s
    rw [hTok]
  have hComp : withdrawComputeEval rd s.slot = .ok plan := by
    unfold withdrawComputeEval
    simp only [Bind.bind, Except.bind, Pure.pure, Except.pure]
    have hCd : withdrawCheckCdEval rd s.slot = .ok () := by
      unfold withdrawCheckCdEval Query.Scalar.add
      by_cases hcool : cool > 0
      · have hle := h.cooldown hcool
        have hlt : (s.readU64 (r + InsRecOff.lastDepositSlot)).toNat + (cool).toNat < 2 ^ 64 :=
          Nat.lt_of_le_of_lt hle s.slot.toNat_lt
        have hge : s.slot ≥ s.readU64 (r + InsRecOff.lastDepositSlot) + cool :=
          UInt64.le_iff_toNat_le.mpr (Nat.le_trans (Nat.le_of_eq (u64_add_toNat_noWrap hlt)) hle)
        simp [rd, hcool, hlt, hge, Bind.bind, Except.bind, Pure.pure, Except.pure]
      · simp [rd, hcool, Pure.pure, Except.pure]
    have hCap : withdrawCapEval rd s.slot = .ok cap := by
      unfold withdrawCapEval Query.Scalar.mulDiv
      simp only [rd, h.queued, pendPos, h.covered, h.mature, decide_true, Bool.not_true,
        Bool.false_eq_true, ↓reduceIte]
      have hne : s.readU64 (r + InsRecOff.pendingWithdrawShares) ≠ 0 := (UInt64.ne_of_lt pendPos).symm
      have hfit : (burn).toNat * (s.readU64 (r + InsRecOff.exitCapPayout)).toNat /
          (s.readU64 (r + InsRecOff.pendingWithdrawShares)).toNat < 2 ^ 64 :=
        fit (s.readU64 (r + InsRecOff.exitCapPayout)) h.covered
      rw [ite_eq_left ⟨hne, hfit⟩]
      rfl
    have hLive : (Query.Scalar.mulDiv rd.burn rd.ins rd.totSh).eval = .ok (proRata burn cash total) := by
      dsimp only [Query.Scalar.mulDiv, rd]
      have hne : total ≠ 0 := (UInt64.ne_of_lt totalPos).symm
      have hfit : (burn).toNat * (cash).toNat / (total).toNat < 2 ^ 64 := fit cash enough
      rw [ite_eq_left ⟨hne, hfit⟩]
      rfl
    have hGates : withdrawGatesEval rd plan.payout = .ok () := by
      have hpEq : plan.payout = pay := rfl
      unfold withdrawGatesEval
      simp only [hpEq, rd, h.floor, h.payable, decide_true, Bool.not_true, Bool.false_eq_true,
        ↓reduceIte, Pure.pure, Except.pure]
    rw [hCd]
    dsimp only
    rw [hCap]
    dsimp only
    rw [hLive]
    dsimp only
    rw [hGates]
  unfold handleWithdraw
  refine (bind_ok peek).trans ?_
  unfold handleWithdrawK
  refine (bind_ok parse).trans ?_
  refine (bind_ok (require_succeeds _ _ _ count)).trans ?_
  iterate 9 refine (bind_ok (nc _ (by decide))).trans ?_
  iterate 10 refine (bind_ok (nd _ (by decide))).trans ?_
  dsimp only [withdrawAction, Query.CpiUpdate2.run]
  refine (bind_ok (require_succeeds _ _ _ (decide_eq_true h.packet))).trans ?_
  refine (bind_ok hQuery).trans ?_
  refine (bind_ok ck.run).trans ?_
  have hCompRun : (withdrawCompute rd s.slot).run v = .ok plan v := by
    rw [(withdrawCompute rd s.slot).valid v]
    change Query.result v (withdrawComputeEval rd s.slot) = .ok plan v
    rw [hComp]
    rfl
  refine (bind_ok hCompRun).trans ?_
  dsimp only [withdrawPoolWrites, withdrawReceiptWrites, LeanSVM.Writes.emit, withdrawAfter]
  have hpEq : plan.payout = pay := rfl
  have hTotEq : plan.newTotSh = total - burn := rfl
  change (if plan.payout > 0 then _ else _ : SolanaM Unit) mid = _
  rw [hpEq, ite_eq_left h.payable]
  unfold stage at invoke
  refine (invoke _).trans ?_
  rw [hTotEq, show rd.burn = burn from rfl, show rd.ins = cash from rfl,
    show rd.bump = s.readU8 (p + InsPoolOff.bump) from rfl, bumpEq]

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
theorem paying_withdraw (h : Ready s i specs width)
    (distinct : readPubkey s (keyPtr (a 0)) ≠ readPubkey s (keyPtr (a 1))) :
    ∃ v, AtCore s i specs v ∧ (CoreReady s i specs v →
      let L := withdrawLayout v.stackSp (a 3) (a 4) (a 0) (a 5) (a 6) (a 7) (a 8)
      ∃ u t post, handleWithdraw i s = .ok () post ∧
        (s.readU8 x = 2 → InsuranceModule.dispatch i s = .ok () post) ∧
        CpiForwardSpec v u t L.call (a 9) ⟨v.stackSp - 736 + 544, 9⟩ L.entries L.views 736 ∧
        memReadBytes u.mem (L.call.inv u).dataPtr 9 = [poolWithdrawOp kind] ++ u64ToLeBytes pay ∧
        u.linkedCalleeProgs = v.linkedCalleeProgs ∧
        log64 EVT_INS_WITHDRAW burn pay (total - burn) cash t = .ok () post) := by
  obtain ⟨v, reached⟩ := paying_withdraw_reaches_core h distinct
  refine ⟨v, reached, fun core => ?_⟩
  obtain ⟨room, _, _, table, run, _⟩ := reached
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

private theorem CoreCaller.ready_of_inputs (h : Entry s i specs width) (reach : AtCore s i specs v)
    (core : CoreCaller s i specs v)
    (cfg : Registered pid reg fb caller stack)
    (runtime : v.cpiHandler = linkedCore reg (d + 1) fb (caller :: stack) linked)
    (stackOk : ((caller :: stack).contains pid && pid != caller) = false)
    (size : ∀ z ∈ callViews, s.readU64 (z + ABI.accDataLenOffset) ≤ MAX_ACCOUNT_DATA_LEN)
    (accounts : ∀ u, u.txDataAllocated = v.txDataAllocated →
      CpiInvokeSpec v u (layoutV).call (a 9) ⟨v.stackSp - 736 + 544, 9⟩ callEntries callViews →
      memReadBytes u.mem ((layoutV).call.inv u).dataPtr 9 = [poolWithdrawOp kind] ++ u64ToLeBytes pay →
      cpiPrivilegesValid u.mem ((layoutV).call.inv u) = true →
      PromiseCoreDebitFwd.Inputs reg d fb caller pid stack linked u.mem ((layoutV).call.inv u) kind) :
    CoreReady s i specs v := by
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
    exact (HdrEq.of_avoids reach.2.1 header clean).dataLen ▸ size _ hz)
  obtain ⟨prop, lens, ok, commit, growth, budget⟩ := PromiseCoreDebitFwd.invoke cfg.dispatch key priv
    policy wire.dataLen (amount_packet bytes).1 res wire.infos nd geom stackOk
    (show 7 ≤ 255 by decide) sizes
    (accounts u alloc wire bytes priv)
  refine ⟨prop, lens, ?_, fun _ => commit, ?_⟩
  · rw [runtime]
    exact ok
  · change u.txDataAllocated ≤ MAX_TX_DATA_ALLOC at budget
    rw [growth, u64_add_0, ← alloc]
    exact ⟨UInt64.le_refl _, budget⟩

theorem CoreCaller.ready (h : Entry s i specs width) (reach : AtCore s i specs v)
    (core : CoreCaller s i specs v)
    (cfg : Registered pid reg fb caller stack)
    (runtime : v.cpiHandler = linkedCore reg (d + 1) fb (caller :: stack) linked)
    (inputs : DebitInputs s i specs reg d fb linked caller stack v) : CoreReady s i specs v :=
  core.ready_of_inputs h reach cfg runtime inputs.stackOk inputs.size (fun u _ => inputs.accounts u)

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

open LeanSVM.Verify.ConstructiveChainAuto LeanSVM.Verify.ConstructiveExitAuto

private theorem marshal_linked {calleePid mem inv inner linked' ret t}
    (run : marshalCpiCalleeStateWith calleePid mem inv inner linked' ret = some t) :
    t.linkedCalleeProgs = linked' := by
  unfold marshalCpiCalleeStateWith at run
  split at run
  · cases run
    rfl
  · cases run

/-- Pre-state ledger, PDA, and runtime configuration for insurance/buffer withdrawal.
    Every pool PDA, Core account, authority, balance, and classic SPL token check is stated
    directly on the pre-transaction `Chain` accounts, with no `SvmState` or marshalled callee state. -/
structure CoreLedger (stack : List Pubkey) (linked : List (List UInt8)) (amount : UInt64) : Prop where
  noReentry : b.key 9 ∉ stack
  directToken : ¬ linked.contains (pubkeyToBytes splTokenProgId)
  tokenProg : b.key 8 = splTokenProgId
  poolMax : (b.acct 0).data.size ≤ MAX_ACCOUNT_DATA_LEN.toNat
  tokenMax : (b.acct 8).data.size ≤ MAX_ACCOUNT_DATA_LEN.toNat
  poolPda : pdaDerive (insSeedBytes
    (poolTag (byteArrayRead (b.acct 0).data InsPoolOff.poolKind.toNat)) (b.key mk)
    (byteArrayReadU64 (b.acct 0).data InsPoolOff.cooldownSlots.toNat)
    (byteArrayReadU64 (b.acct 0).data InsPoolOff.withdrawDelaySlots.toNat)
    (byteArrayRead (b.acct 0).data InsPoolOff.bump.toNat)) (pubkeyToBytes progId) = pubkeyToBytes (b.key 0)
  poolCurve : ConcreteIsOffCurvePda (b.key 0)
  poolNonzero : b.key 0 ≠ Pubkey.zero
  dexOwner : (b.acct 3).owner = b.key 9
  dexNonExec : (b.acct 3).executable = false
  dexSize : (b.acct 3).data.size = Dex.size.toNat
  dexMagic : (Dex.readBytes (b.acct 3).data).magic = MAGIC_DEX
  dexMint : (Dex.readBytes (b.acct 3).data).quoteMint = b.key 6
  dexVault : (Dex.readBytes (b.acct 3).data).vaultPda = b.key 7
  dexTotal : amount ≤ if byteArrayRead (b.acct 0).data InsPoolOff.poolKind.toNat == 0
      then (Dex.readBytes (b.acct 3).data).totalInsurance else (Dex.readBytes (b.acct 3).data).totalBuffer
  dexBalance : amount ≤ (Dex.readBytes (b.acct 3).data).vaultBalance
  mktNonExec : (b.acct 4).executable = false
  mktSize : (b.acct 4).data.size = Market.size.toNat
  mktDex : (Market.readBytes (b.acct 4).data).dex = b.key 3
  authority : (if byteArrayRead (b.acct 0).data InsPoolOff.poolKind.toNat == 0
      then (Market.readBytes (b.acct 4).data).insuranceAuth else (Market.readBytes (b.acct 4).data).bufferAuth) =
    b.key 0
  transfer : SplTransferFacts (b.acct 7) (b.acct 6) (b.acct 5) (b.key 6) (b.key 7)
      amount (Dex.readBytes (b.acct 3).data).decimals
  vaultPda : pdaDerive (pda3SeedsBytes TAG_DEX_VAULT (b.key 3) (Dex.readBytes (b.acct 3).data).vaultBump)
      (pubkeyToBytes (b.key 9)) = pubkeyToBytes (b.key 7)
  vaultCurve : ConcreteIsOffCurvePda (b.key 7)

theorem CoreLedger.poolSigner {amount : UInt64} (ledger : CoreLedger b stack linked amount)
    (h : Entry start ACC_MEM_LO b.specs (UInt64.ofNat ix.size)) : PoolSigner b start := by
  let slots : TxSlotBundle c ms sg ix progId 10 := ⟨b.hB, b.hLen, fun _ => true, fun k _ => h.nd k k.isLt⟩
  have memEq : (start).mem = slots.sPre.mem := rfl
  have img := (AccountImage.of_input slots memEq 0 rfl).2
  have span := h.poolMem.spanValid (Nat.le_refl _)
  have mem : ∀ k < InsPoolOff.size.toNat, byteArrayRead (b.acct 0).data k =
      (start).mem (dataPtr (accPtr ACC_MEM_LO b.specs 0) + UInt64.ofNat k) :=
    fun k hk => img.bytes k (Nat.lt_of_lt_of_le hk (img.size ▸ UInt64.le_iff_toNat_le.mp h.poolLen))
  refine ⟨?_, ledger.poolCurve, fun j hj => ?_⟩
  · rw [← rb_u8_of_mem mem (off := InsPoolOff.poolKind) (by decide),
      ← rb_u64_of_mem mem span (off := InsPoolOff.cooldownSlots) (by decide),
      ← rb_u64_of_mem mem span (off := InsPoolOff.withdrawDelaySlots) (by decide),
      ← rb_u8_of_mem mem (off := InsPoolOff.bump) (by decide)]
    exact ledger.poolPda
  · match j with
    | ⟨3, _⟩ => exact ledger.dexNonExec
    | ⟨4, _⟩ => exact ledger.mktNonExec
    | ⟨5, _⟩ => exact ledger.transfer.dstNonExec
    | ⟨7, _⟩ => exact ledger.transfer.srcNonExec
    | ⟨0, _⟩ | ⟨1, _⟩ | ⟨2, _⟩ | ⟨6, _⟩ | ⟨8, _⟩ | ⟨9, _⟩ => simp at hj

private theorem dex_fields (ba : ByteArray) :
    (Dex.readBytes ba).magic = byteArrayReadU32 ba 0 ∧
    (Dex.readBytes ba).vaultBump = byteArrayRead ba Dex.vaultBumpOff.toNat ∧
    (Dex.readBytes ba).decimals = byteArrayRead ba Dex.decimalsOff.toNat ∧
    (Dex.readBytes ba).quoteMint = byteArrayReadPubkey ba Dex.quoteMintOff.toNat ∧
    (Dex.readBytes ba).vaultPda = byteArrayReadPubkey ba Dex.vaultPdaOff.toNat ∧
    (Dex.readBytes ba).vaultBalance = byteArrayReadU64 ba Dex.vaultBalanceOff.toNat ∧
    (Dex.readBytes ba).totalInsurance = byteArrayReadU64 ba Dex.totalInsuranceOff.toNat ∧
    (Dex.readBytes ba).totalBuffer = byteArrayReadU64 ba Dex.totalBufferOff.toNat :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

private theorem mkt_fields (ba : ByteArray) :
    (Market.readBytes ba).dex = byteArrayReadPubkey ba Market.dexOff.toNat ∧
    (Market.readBytes ba).insuranceAuth = byteArrayReadPubkey ba Market.insuranceAuthOff.toNat ∧
    (Market.readBytes ba).bufferAuth = byteArrayReadPubkey ba Market.bufferAuthOff.toNat :=
  ⟨rfl, rfl, rfl⟩

private theorem start_txAlloc : (start).txDataAllocated = 0 := rfl

private theorem debit_of_forwarded {s u t : SvmState} {views : List SerializedAccSpec}
    (ledger : CoreLedger b stack linked (exitAmount s ACC_MEM_LO b.specs))
    (h : Ready s ACC_MEM_LO b.specs (UInt64.ofNat ix.size)) (layout : CalleeEntry t views 9) (vlen : views.length = 7)
    (fwd : ∀ j : Fin 7, let e := withdrawRoute j
      Forwarded s u t (b.slotPtr e.1.val) (accPtr ACC_MEM_LO views j.val) e.2.1 e.2.2 ∧
      accKey s (b.slotPtr e.1.val) = b.key e.1 ∧ AccountImage s (b.slotPtr e.1.val) (b.acct e.1))
    (imgOf : ∀ j : Fin 7, (withdrawRoute j).1.val ≠ 0 → (withdrawRoute j).1.val ≠ 1 → ∀ {len : UInt64},
      (b.acct (withdrawRoute j).1).data.size = len.toNat →
      AccountImage t (accPtr ACC_MEM_LO views j.val) (b.acct (withdrawRoute j).1))
    (pidKey : accKey s (b.slotPtr 9) = b.key 9)
    (kindEq : s.readU8 (b.dataPtr 0 + InsPoolOff.poolKind) = byteArrayRead (b.acct 0).data InsPoolOff.poolKind.toNat)
    (amt : t.readU64 (afterAccsPtr ACC_MEM_LO views + 8 + 1) = exitAmount s ACC_MEM_LO b.specs)
    (progEq : readPubkey t (afterAccsPtr ACC_MEM_LO views + 8 + 9) = accKey s (b.slotPtr 9))
    (callerPid : t.callerProgramId = pubkeyToBytes (accKey s (b.slotPtr 9)))
    (budget : t.txDataAllocated ≤ MAX_TX_DATA_ALLOC)
    (direct : ¬ t.linkedCalleeProgs.contains (pubkeyToBytes splTokenProgId)) :
    PromiseCoreDebitFwd.Checks t views (PromiseCoreDebitFwd.bucket (s.readU8 (b.dataPtr 0 + InsPoolOff.poolKind))) ∧
      PromiseCoreDebitFwd.Payment t views := by
  have lt7 (k : Nat) (hk : k < 7) : k < views.length := vlen.symm ▸ hk
  have keyEq (j : Fin 7) : accKey t (accPtr ACC_MEM_LO views j.val) = b.key (withdrawRoute j).1 :=
    (fwd j).1.key.trans (fwd j).2.1
  have imgDex : AccountImage t (accPtr ACC_MEM_LO views 0) (b.acct 3) := imgOf 0 (by decide) (by decide) ledger.dexSize
  have imgMkt : AccountImage t (accPtr ACC_MEM_LO views 1) (b.acct 4) := imgOf 1 (by decide) (by decide) ledger.mktSize
  have imgDst : AccountImage t (accPtr ACC_MEM_LO views 3) (b.acct 5) :=
    imgOf 3 (by decide) (by decide) (len := 165) ledger.transfer.dstSize
  have imgMint : AccountImage t (accPtr ACC_MEM_LO views 4) (b.acct 6) :=
    imgOf 4 (by decide) (by decide) (len := 82) ledger.transfer.mintSize
  have imgVault : AccountImage t (accPtr ACC_MEM_LO views 5) (b.acct 7) :=
    imgOf 5 (by decide) (by decide) (len := 165) ledger.transfer.srcSize
  have imgMktPre : AccountImage s (b.slotPtr 4) (b.acct 4) := (fwd 1).2.2
  have rDex := imgDex.recordRegion layout (lt7 0 (by decide)) ledger.dexSize
  have rMkt := imgMkt.recordRegion layout (lt7 1 (by decide)) ledger.mktSize
  have df := dex_fields (b.acct 3).data
  have mf := mkt_fields (b.acct 4).data
  have tokKey : accKey t (accPtr ACC_MEM_LO views 6) = splTokenProgId := (keyEq 6).trans ledger.tokenProg
  have payLeCash : exitAmount s ACC_MEM_LO b.specs ≤
      s.readU64 (b.dataPtr 4 + poolCashOff (s.readU8 (b.dataPtr 0 + InsPoolOff.poolKind))) := by
    have le := UInt64.le_trans h.enough h.backed
    have minLe (u1 u2 : UInt64) : min u1 u2 ≤ u1 := by
      change (if u1 ≤ u2 then u1 else u2) ≤ u1
      split
      · exact UInt64.le_refl _
      · exact UInt64.le_of_lt (UInt64.not_le.mp ‹_›)
    exact UInt64.le_trans (minLe _ _) (UInt64.le_iff_toNat_le.mpr (by
      rw [proRata, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (fit _ le)]
      exact floorMulDiv_le_right _ _ _ (UInt64.le_iff_toNat_le.mp le)))
  have bucketFacts :
      readPubkey t (dataPtr (accPtr ACC_MEM_LO views 1) +
        (PromiseCoreDebitFwd.bucket (s.readU8 (b.dataPtr 0 + InsPoolOff.poolKind))).authority) = b.key 0 ∧
      t.readU64 (dataPtr (accPtr ACC_MEM_LO views 1) +
        (PromiseCoreDebitFwd.bucket (s.readU8 (b.dataPtr 0 + InsPoolOff.poolKind))).cash) =
        s.readU64 (b.dataPtr 4 + poolCashOff (s.readU8 (b.dataPtr 0 + InsPoolOff.poolKind))) ∧
      exitAmount s ACC_MEM_LO b.specs ≤ t.readU64 (dataPtr (accPtr ACC_MEM_LO views 0) +
        (PromiseCoreDebitFwd.bucket (s.readU8 (b.dataPtr 0 + InsPoolOff.poolKind))).total) := by
    have authL := ledger.authority
    have totL := ledger.dexTotal
    rw [← kindEq, mf.2.1, mf.2.2] at authL
    rw [← kindEq, df.2.2.2.2.2.2.1, df.2.2.2.2.2.2.2] at totL
    unfold PromiseCoreDebitFwd.bucket PromiseCoreDebitFwd.insurance PromiseCoreDebitFwd.buffer poolCashOff
    split
    · simp only [‹_›, ↓reduceIte] at authL totL
      refine ⟨(rb_pubkey_of_mem (imgMkt.data ledger.mktSize) rMkt.span (off := Market.insuranceAuthOff)
        (by decide)).symm.trans authL,
        (rb_u64_of_mem (imgMkt.data ledger.mktSize) rMkt.span (off := Market.insuranceOff) (by decide)).symm.trans
          (rb_u64_of_mem (imgMktPre.data ledger.mktSize) (h.mktMem.spanValid (by decide))
            (off := Market.insuranceOff) (by decide)),
        (rb_u64_of_mem (imgDex.data ledger.dexSize) rDex.span (off := Dex.totalInsuranceOff) (by decide)) ▸ totL⟩
    · simp only [‹_›] at authL totL
      refine ⟨(rb_pubkey_of_mem (imgMkt.data ledger.mktSize) rMkt.span (off := Market.bufferAuthOff)
        (by decide)).symm.trans authL,
        (rb_u64_of_mem (imgMkt.data ledger.mktSize) rMkt.span (off := Market.bufferOff) (by decide)).symm.trans
          (rb_u64_of_mem (imgMktPre.data ledger.mktSize) (h.mktMem.spanValid (by decide))
            (off := Market.bufferOff) (by decide)),
        (rb_u64_of_mem (imgDex.data ledger.dexSize) rDex.span (off := Dex.totalBufferOff) (by decide)) ▸ totL⟩
  refine ⟨⟨layout.valid, vlen ▸ Nat.le_refl _, fun j hj => layout.full j (lt7 j hj), (fwd 2).1.sign (by decide),
    fun j hj => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hj
      rcases hj with rfl | rfl | rfl | rfl
      · exact (fwd 0).1.write (by decide)
      · exact (fwd 1).1.write (by decide)
      · exact (fwd 3).1.write (by decide)
      · exact (fwd 5).1.write (by decide),
    fun j hj => match j, hj with
      | 0, _ => ((fwd 0).1.owner.trans (fwd 0).2.2.owner).trans (ledger.dexOwner.trans (pidKey.symm.trans progEq.symm))
      | 1, _ => (fwd 1).1.owner.trans (h.active.trans progEq.symm),
    imgDex.length ledger.dexSize, by
      have eq := rb_u32_of_mem (imgDex.data ledger.dexSize) rDex.span (off := 0) (by decide)
      rw [u64_add_0] at eq
      exact eq.symm.trans (df.1.symm.trans ledger.dexMagic),
    imgMkt.length ledger.mktSize, by
      have eq1 := rb_u32_of_mem (imgMkt.data ledger.mktSize) rMkt.span (off := 0) (by decide)
      have eq2 := rb_u32_of_mem (imgMktPre.data ledger.mktSize) (h.mktMem.spanValid (by decide)) (off := 0) (by decide)
      rw [u64_add_0] at eq1
      exact eq1.symm.trans (eq2.trans h.mktMagic),
    (keyEq 0).trans ((mf.1.symm.trans ledger.mktDex).symm.trans
      (rb_pubkey_of_mem (imgMkt.data ledger.mktSize) rMkt.span (off := Market.dexOff) (by decide))),
    bucketFacts.1.symm ▸ ledger.poolNonzero, (keyEq 2).trans bucketFacts.1.symm, tokKey,
    (keyEq 4).trans ((df.2.2.2.1.symm.trans ledger.dexMint).symm.trans
      (rb_pubkey_of_mem (imgDex.data ledger.dexSize) rDex.span (off := Dex.quoteMintOff) (by decide))),
    (keyEq 5).trans ((df.2.2.2.2.1.symm.trans ledger.dexVault).symm.trans
      (rb_pubkey_of_mem (imgDex.data ledger.dexSize) rDex.span (off := Dex.vaultPdaOff) (by decide))),
    imgMint.owner.trans ledger.transfer.mintOwner, imgVault.owner.trans ledger.transfer.srcOwner,
    layout.distinctKeys (lt7 3 (by decide)) (lt7 5 (by decide)) (by decide), amt ▸ h.payable,
    amt ▸ bucketFacts.2.1.symm ▸ payLeCash, amt ▸ bucketFacts.2.2,
    amt ▸ (rb_u64_of_mem (imgDex.data ledger.dexSize) rDex.span (off := Dex.vaultBalanceOff) (by decide)) ▸
      (df.2.2.2.2.2.1 ▸ ledger.dexBalance)⟩, ?_⟩
  have k0 : readPubkey t (keyPtr (accPtr ACC_MEM_LO views 0)) = b.key 3 := keyEq 0
  have k4 : accKey t (accPtr ACC_MEM_LO views 4) = b.key 6 := keyEq 4
  have k5 : accKey t (accPtr ACC_MEM_LO views 5) = b.key 7 := keyEq 5
  refine ⟨layout.transfer (lt7 6 (by decide)) (lt7 5 (by decide)) (lt7 4 (by decide)) (lt7 3 (by decide))
    (lt7 5 (by decide)) (by decide) tokKey ((fwd 5).1.write (by decide)) ((fwd 3).1.write (by decide))
    imgVault imgMint imgDst ?_ budget direct, ?_, k5.symm ▸ ledger.vaultCurve⟩
  · rw [k4, k5, amt,
      (rb_u8_of_mem (imgDex.data ledger.dexSize) (off := Dex.decimalsOff) (by decide)).symm, ← df.2.2.1]
    exact ledger.transfer
  · rw [k0, (rb_u8_of_mem (imgDex.data ledger.dexSize) (off := Dex.vaultBumpOff) (by decide)).symm,
      ← df.2.1, callerPid, pidKey, k5]
    exact ledger.vaultPda

theorem CoreLedger.coreReady (ledger : CoreLedger b stack linked (exitAmount start ACC_MEM_LO b.specs))
    (h : Ready start ACC_MEM_LO b.specs (UInt64.ofNat ix.size))
    (reach : AtCore start ACC_MEM_LO b.specs v) (core : CoreCaller start ACC_MEM_LO b.specs v)
    (cfg : Registered (accKey (start) (b.slotPtr 9)) reg fb caller stack) :
    CoreReady start ACC_MEM_LO b.specs v := by
  let slots : TxSlotBundle c ms sg ix progId 10 := ⟨b.hB, b.hLen, fun _ => true, fun k _ => h.nd k k.isLt⟩
  have memEq : (start).mem = slots.sPre.mem := rfl
  have pidKey : accKey (start) (b.slotPtr 9) = b.key 9 := (AccountImage.of_input slots memEq 9 rfl).1
  have img0 := (AccountImage.of_input slots memEq 0 rfl).2
  have kindEq : (start).readU8 (b.dataPtr 0 + InsPoolOff.poolKind) =
      byteArrayRead (b.acct 0).data InsPoolOff.poolKind.toNat :=
    (rb_u8_eq img0.bytes (Nat.le_trans (by decide : InsPoolOff.poolKind.toNat + 1 ≤ InsPoolOff.size.toNat)
      (img0.size ▸ UInt64.le_iff_toNat_le.mp h.poolLen))).symm
  refine core.ready_of_inputs h.toEntry reach cfg reach.2.2.1.handler (by
    change ((caller :: stack).contains (accKey (start) (b.slotPtr 9)) &&
      accKey (start) (b.slotPtr 9) != caller) = false
    rw [pidKey]
    simp only [Bool.and_eq_false_iff, bne_eq_false_iff_eq]
    by_cases eq : b.key 9 = caller
    · exact .inr eq
    · exact .inl (by simp [eq, ledger.noReentry])) (fun z hz => by
    obtain ⟨j, rfl⟩ := callIndex z hz
    have img : AccountImage start (accPtr ACC_MEM_LO b.specs (withdrawRoute j).1.val) (b.acct (withdrawRoute j).1) :=
      (AccountImage.of_input slots memEq (withdrawRoute j).1 rfl).2
    apply UInt64.le_iff_toNat_le.mpr
    rw [img.size]
    match j with
    | ⟨0, _⟩ => exact ledger.dexSize.symm ▸ by decide
    | ⟨1, _⟩ => exact ledger.mktSize.symm ▸ by decide
    | ⟨2, _⟩ => exact ledger.poolMax
    | ⟨3, _⟩ => exact ledger.transfer.dstSize.symm ▸ by decide
    | ⟨4, _⟩ => exact ledger.transfer.mintSize.symm ▸ by decide
    | ⟨5, _⟩ => exact ledger.transfer.srcSize.symm ▸ by decide
    | ⟨6, _⟩ => exact ledger.tokenMax) ?_
  intro u alloc wire bytes priv t run
  have layoutEq : withdrawLayout v.stackSp (accPtr ACC_MEM_LO b.specs 3) (accPtr ACC_MEM_LO b.specs 4)
      (accPtr ACC_MEM_LO b.specs 0) (accPtr ACC_MEM_LO b.specs 5) (accPtr ACC_MEM_LO b.specs 6)
      (accPtr ACC_MEM_LO b.specs 7) (accPtr ACC_MEM_LO b.specs 8) = callL := rfl
  have ptrEq (k : Nat) : accPtr ACC_MEM_LO b.specs k = b.slotPtr k := rfl
  rw [layoutEq] at wire bytes priv run ⊢
  rw [ptrEq 9] at wire run
  obtain ⟨res, nd⟩ := ordered wire reach.1.2 h.callHeaders rfl core.distinct
  have layout : CalleeEntry t (cpiCalleeAccSpecs u.mem ((callL).call.inv u)) 9 := by
    have l := CalleeEntry.of_marshal run res nd
    rw [wire.dataLen] at l
    exact l
  have vlen : (cpiCalleeAccSpecs u.mem ((callL).call.inv u)).length = 7 := by
    rw [cpiCalleeAccSpecs_length res]
    rfl
  obtain ⟨_, _, _, callerPid, txAlloc, _⟩ := marshalCpiCalleeStateWith_elim run
  exact debit_of_forwarded b ledger h layout vlen (withdraw_forwarded b h.toEntry reach core wire priv run)
    (fun j ne0 ne1 {_} sz => by
      obtain ⟨f, _, img⟩ := withdraw_forwarded b h.toEntry reach core wire priv run j
      let idx := (withdrawRoute j).1
      have region := record h.valid (Nat.lt_of_lt_of_le idx.isLt h.len) (h.nd idx.val idx.isLt)
        (UInt64.le_of_eq (img.length sz).symm)
      have clean := Avoids.spans₂ (region.disjoint h.receiptRegion h.valid ne1)
        (region.disjoint (h.poolRegion.field (off := InsPoolOff.totalShares) (n := 8) (by decide)) h.valid ne0)
      exact f.image img sz ⟨Nat.le_trans (by decide) region.span.1, region.span.2⟩
        (record_before region.span clean reach wire))
    pidKey kindEq
    (amount_packet ((marshal_packet run (n := 9) (by
      rw [wire.dataLen]
      exact (by decide : 9 ≤ (9 : UInt64).toNat))).trans bytes)).2
    (by
      have pg := marshalCpiCalleeState_progId run
      rwa [wire.dataLen] at pg)
    callerPid (by
      rw [txAlloc]
      change u.txDataAllocated ≤ MAX_TX_DATA_ALLOC
      rw [alloc, reach.2.2.2.2.2, start_txAlloc]
      decide)
    (marshal_linked run ▸ ledger.directToken)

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
/-- Committed market debit and classic SPL destination credit under pre-state ledger inputs. -/
abbrev LedgerPayment (amount : UInt64) : Prop :=
  LedgerFunds c → CallKeys b → CoreLedger b stack linked amount →
  Registered (b.key 9) reg fb caller stack →
  ∃ post, InsuranceModule.dispatch ACC_MEM_LO start = .ok () post ∧
    (∃ acct, (finish).accts (b.key mk) = some acct ∧ acct.lamports ≠ 0 ∧
      MarketEffect debit (exitKind start ACC_MEM_LO b.specs) amount
        (Market.readBytes (b.acct mk).data) (Market.readBytes acct.data)) ∧
    (pubkeyToBytes (b.key 9) ∈ linked → b.nonDup dest = true →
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

private theorem commit_withdraw {u t post : SvmState}
    (h : Ready start ACC_MEM_LO b.specs (UInt64.ofNat ix.size)) (nd : b.nonDup mk = true)
    (reach : AtCore start ACC_MEM_LO b.specs v) (core : CoreReady start ACC_MEM_LO b.specs v)
    (funds : FundedSite ACC_MEM_LO b.specs v)
    (ok : InsuranceModule.dispatch ACC_MEM_LO start = .ok () post)
    (spec : CpiForwardSpec v u t (callL).call (b.slotPtr 9) ⟨v.stackSp - 736 + 544, 9⟩
      (callL).entries (callL).views 736)
    (bytes : memReadBytes u.mem ((callL).call.inv u).dataPtr 9 =
      [poolWithdrawOp ((start).readU8 (b.dataPtr 0 + InsPoolOff.poolKind))] ++
        u64ToLeBytes (exitAmount start ACC_MEM_LO b.specs))
    (programs : u.linkedCalleeProgs = v.linkedCalleeProgs) (same : t.mem = post.mem) :
    Payment reg d fb linked caller stack b (exitAmount start ACC_MEM_LO b.specs) := by
  intro cfg
  refine ⟨post, ok, ?_⟩
  have policy := stack_policy d linked cfg.covered cfg.token cfg.system cfg.policy
  have config := reach.2.2.1
  have change := paid_change h reach core funds cfg.dispatch cfg.not22 config.handler policy spec bytes
  unfold executeChainTxnWithLinkedCpi
  simp only [ok]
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

private theorem Entry.pool_ne_rec (b : TxSlotBundle c ms sg ix progId 10)
    (h : Entry start ACC_MEM_LO b.specs (UInt64.ofNat ix.size)) :
    readPubkey start (keyPtr (b.slotPtr 0)) ≠ readPubkey start (keyPtr (b.slotPtr 1)) := by
  let slots : TxSlotBundle c ms sg ix progId 10 := ⟨b.hB, b.hLen, fun _ => true, fun k _ => h.nd k k.isLt⟩
  have memEq : (start).mem = slots.sPre.mem := rfl
  have h0 := AccountImage.of_input slots memEq 0 rfl
  have h1 := AccountImage.of_input slots memEq 1 rfl
  intro heq
  have keyEq : b.key 0 = b.key 1 := h0.1.symm.trans (heq.trans h1.1)
  have szEq : (b.acct 0).data.size = (b.acct 1).data.size :=
    congrArg (fun acct : ChainAcct => acct.data.size) (congrArg c.acctOrEmpty keyEq)
  have hge : InsPoolOff.size.toNat ≤ (b.acct 0).data.size := h0.2.size ▸ UInt64.le_iff_toNat_le.mp h.poolLen
  have heq1 : (b.acct 1).data.size = InsRecOff.size.toNat := h1.2.size.symm.trans (congrArg UInt64.toNat h.record.2.1)
  have : InsPoolOff.size.toNat = 168 := rfl
  have : InsRecOff.size.toNat = 136 := rfl
  omega

/-- A paid insurance or buffer withdrawal debits the committed market by exactly the capped amount.
    Under the ledger, pool signer and nested input checks, the market survives with its original owner and size.
    With Core linked, the classic SPL destination survives and receives the same amount. -/
theorem linked_withdraw
    (h : Ready start ACC_MEM_LO b.specs (UInt64.ofNat ix.size))
    (tag : (start).readU8 (afterAccsPtr ACC_MEM_LO b.specs + 8) = 2)
    (nd : b.nonDup mk = true) :
    Settlement reg d fb linked caller stack b (exitAmount start ACC_MEM_LO b.specs) := by
  obtain ⟨site, reach, run⟩ := paying_withdraw h (h.toEntry.pool_ne_rec b)
  refine Settlement.of_inputs b h.toEntry reach fun core funds => ?_
  obtain ⟨_, _, _, _, dispatch, spec, bytes, programs, log⟩ := run core
  exact commit_withdraw b h nd reach core funds (dispatch tag) spec bytes programs ((SvmStep.ok.inj log).2 ▸ rfl)

/-- Pre-state ledger settlement for insurance and buffer withdrawals, discharging `DebitInputs`
    and every marshalled-callee premise from `CoreLedger` via `withdraw_forwarded`. -/
theorem linked_withdraw_of_ledger
    (h : Ready start ACC_MEM_LO b.specs (UInt64.ofNat ix.size))
    (tag : (start).readU8 (afterAccsPtr ACC_MEM_LO b.specs + 8) = 2)
    (nd : b.nonDup mk = true) :
    LedgerPayment reg d fb linked caller stack b (exitAmount start ACC_MEM_LO b.specs) := by
  intro funded keys ledger cfg
  let slots : TxSlotBundle c ms sg ix progId 10 := ⟨b.hB, b.hLen, fun _ => true, fun k _ => h.nd k k.isLt⟩
  have memEq : (start).mem = slots.sPre.mem := rfl
  have pidKey : accKey (start) (b.slotPtr 9) = b.key 9 := (AccountImage.of_input slots memEq 9 rfl).1
  have tokKey : accKey (start) (b.slotPtr 8) = splTokenProgId :=
    (AccountImage.of_input slots memEq 8 rfl).1.trans ledger.tokenProg
  obtain ⟨site, reach, run⟩ := paying_withdraw h (h.toEntry.pool_ne_rec b)
  have callerC := (ledger.poolSigner b h.toEntry).staged b h.toEntry reach
  have core := ledger.coreReady b h reach callerC (pidKey.symm ▸ cfg)
  have funds := fundedSite_of_ledger (s := start) b rfl h.toEntry reach core funded keys
  obtain ⟨_, _, _, _, dispatch, spec, bytes, programs, log⟩ := run core
  obtain ⟨post, ok, mktEff, dstEff⟩ := commit_withdraw b h nd reach core funds (dispatch tag) spec bytes
    programs ((SvmStep.ok.inj log).2 ▸ rfl) (pidKey.symm ▸ cfg)
  exact ⟨post, ok, mktEff, fun member unique =>
    dstEff (pidKey.symm ▸ member) tokKey unique ledger.transfer.dstSize⟩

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

private theorem delayed_redemption {P : AgavePolicy} {request : ByteArray} {who : List Pubkey}
    (Q : ∀ {next : Chain}, TxSlotBundle next ms sg ix progId 10 → UInt64 → Prop)
    (redeem : ∀ {next : Chain} (b : TxSlotBundle next ms sg ix progId 10),
      let st := serializeTxWithLinkedCpi next ms sg ix progId runtime linked
      Ready st ACC_MEM_LO b.specs (UInt64.ofNat ix.size) →
      st.readU8 (afterAccsPtr ACC_MEM_LO b.specs + 8) = 2 → b.nonDup mk = true →
      Q b (exitAmount st ACC_MEM_LO b.specs))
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
      minimum st packet (UInt64.ofNat ix.size) ≤ quote b st ticket → Q b (quote b st ticket) := by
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
  exact eq ▸ redeem b ready tag nd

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
      Settlement reg d fb linked caller stack b (quote b st ticket) :=
  delayed_redemption (fun b => Settlement reg d fb linked caller stack b)
    (fun b => linked_withdraw b) S signed auth funded R idle

/-- Request and wait, then redeem any positive part of the same ticket directly from pre-state
    ledger assumptions (`LedgerFunds`, `CallKeys`, `CoreLedger`, `Registered`),
    with no `DebitInputs` or marshalled-callee premise. -/
theorem delayed_settlement_of_ledger {P : AgavePolicy} {request : ByteArray} {who : List Pubkey}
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
      LedgerPayment reg d fb linked caller stack b (quote b st ticket) :=
  delayed_redemption (fun b => LedgerPayment reg d fb linked caller stack b)
    (fun b => linked_withdraw_of_ledger b) S signed auth funded R idle

end Ledger
end Percolator.Verify.PromiseInsBufWithdrawFwd
#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.PromiseInsBufWithdrawFwd."
