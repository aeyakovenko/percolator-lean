import LeanSVM.Verify.ExitViewAuto
import LeanSVM.Verify.CheckedDispatch
import Percolator.Verify.TypedInsCpiForward
import LeanSVM.Verify.Token2022Specs
import Percolator.Verify.TypedCertifiedInsuranceModule

/-!
Forward execution of delayed insurance and buffer withdrawals (#200, #206).
The outer handler computes two floor quotients, burns shares, consumes the queued request and prepares
the seven-account table. The remaining obligation concerns the signed invocation at that exact state.
-/
set_option autoImplicit false
namespace Percolator.Verify.PromiseInsBufWithdrawFwd

open LeanSVM LeanSVM.Verify MathSpecs TxForward
open LeanSVM.Verify.ExitViewAuto
open Percolator.InsuranceModule Percolator.Verify.TypedInsCpiForward
open LeanSVM.Verify.CheckedDispatch (bind_ok)
open LeanSVM.AccountView (dataPtr keyPtr ownerPtr)
open Percolator.Verify.AbstractInsuranceSpecs (moduleWrites peel_accs7_alloc)
open Percolator.Verify.AbstractInsuranceSpecs.Kit (CoreAccountTable commitExitFrame)

open LeanSVM.Verify.WireAuto.CpiBufAuto

def proRata (burn cash supply : UInt64) : UInt64 :=
  UInt64.ofNat (floorMulDiv burn.toNat cash.toNat supply.toNat)

private theorem fit {burn supply : UInt64} (cash : UInt64) (le : burn ≤ supply) :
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
/-- Serialized account and instruction checks for a positive payout, including partial burns.
    The instruction must contain the burn amount and has a minimum payout only at length 17. -/
structure Ready : Prop where
  valid : ValidSerializedInput s i specs width
  packet : width ≥ 9
  len : 10 ≤ specs.length
  nd : ∀ j (hj : j < 10), (specs[j]'(Nat.lt_of_lt_of_le hj len)).isDup = false
  wr : ∀ j ∈ [0, 1, 3, 4, 5, 7], (s.readU8 (a j + ABI.accIsWritableOffset) != 0) = true
  auth : (s.readU8 (a 2 + ABI.accIsSignerOffset) != 0) = true
  poolOwn : readPubkey s (ownerPtr (a 0)) = readPubkey s (x + width)
  poolLen : s.readU64 (a 0 + ABI.accDataLenOffset) ≥ InsPoolOff.size
  poolMagic : s.readU32 (p + InsPoolOff.magic) = MAGIC_INS_POOL
  core : readPubkey s (keyPtr (a 9)) = readPubkey s (p + InsPoolOff.percolatorProg)
  dex : readPubkey s (keyPtr (a 3)) = readPubkey s (p + InsPoolOff.dex)
  market : readPubkey s (keyPtr (a 4)) = readPubkey s (p + InsPoolOff.market)
  mint : readPubkey s (keyPtr (a 6)) = readPubkey s (p + InsPoolOff.quoteMint)
  recOwn : readPubkey s (ownerPtr (a 1)) = readPubkey s (x + width)
  recLen : s.readU64 (a 1 + ABI.accDataLenOffset) = InsRecOff.size
  recMagic : s.readU32 (r + InsRecOff.magic) = MAGIC_INS_RECPT
  pool : readPubkey s (r + InsRecOff.pool) = readPubkey s (keyPtr (a 0))
  owner : readPubkey s (r + InsRecOff.owner) = readPubkey s (keyPtr (a 2))
  pos : burn > 0
  backed : shares ≤ total
  enough : burn ≤ shares
  cooldown : cool > 0 → (s.readU64 (r + InsRecOff.lastDepositSlot)).toNat + (cool).toNat ≤ s.slot.toNat
  queued : delay > 0
  covered : burn ≤ s.readU64 (r + InsRecOff.pendingWithdrawShares)
  mature : s.slot ≥ s.readU64 (r + InsRecOff.withdrawUnlockSlot)
  active : readPubkey s (ownerPtr (a 4)) = readPubkey s (keyPtr (a 9))
  mktLen : s.readU64 (a 4 + ABI.accDataLenOffset) ≥ MktOff.size
  mktMagic : s.readU32 (m + MktOff.magic) = MAGIC_MARKET
  live : s.readU64 (m + MktOff.marketId) = s.readU64 (p + InsPoolOff.marketId)
  payable : pay > 0
  floor : minimum s x width ≤ pay
  token : accKey s (a 8) = splTokenProgId ∨ accKey s (a 8) = splToken2022ProgId
  room : StackRoom s 889
  align : s.stackSp.toNat % 8 = 0
  poolMem : inAccMem p InsPoolOff.size.toNat
  mktMem : inAccMem m MktOff.size.toNat
  headers : ∀ j ∈ [0, 3, 4, 5, 6, 7, 8, 9], inAccMem (a j) 88 ∧ Avoids (a j) 88 (moduleWrites (a 0) (a 1))
  receipt : inAccMem r InsRecOff.size.toNat

private theorem checked {test : SolanaM Bool} {ok : Bool} {err : UInt64} {next : Unit → SolanaM Unit}
    (read : TxExecState (fun _ => False) test s ok s) (guard : ok = true) :
    (test >>= fun b => SolanaM.require b err >>= next) s = next () s :=
  (bind_ok read.run).trans (bind_ok (require_succeeds _ _ _ guard))

private theorem sameKey {x₁ x₂ : Ptr} {err : UInt64} {next : Unit → SolanaM Unit}
    (eq : readPubkey s x₁ = readPubkey s x₂) :
    (pubkeyEq x₁ x₂ >>= fun b => SolanaM.require b err >>= next) s = next () s :=
  checked (fwd_pubkeyEq _ _ _) (decide_eq_true eq)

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

private def stage {α : Type} (dex mkt pool dest mint vault token : AccountView) (f : Ptr → SolanaM α) : SolanaM α := do
  let tbl ← stackAlloc 56
  storeU64 tbl 0 dex
  storeU64 tbl 8 mkt
  storeU64 tbl 16 pool
  storeU64 tbl 24 dest
  storeU64 tbl 32 mint
  storeU64 tbl 40 vault
  storeU64 tbl 48 token
  f tbl

private theorem stage_forward (dex mkt pool dest mint vault token : AccountView) (room : StackRoom s 793) :
    ∃ t, StackRoom t 737 ∧ MemStackOr s t (fun _ => False) ∧
      CoreAccountTable t t.stackSp dex mkt pool dest mint vault token ∧
      ∀ f : Ptr → SolanaM Unit, stage dex mkt pool dest mint vault token f s = f t.stackSp t := by
  let act := stage dex mkt pool dest mint vault token (pure : Ptr → SolanaM Ptr)
  let t := LeanSVM.Compiler.SourceSimulation.stepState (act s)
  have ready : act s = .ok t.stackSp t := rfl
  have lo := room.1
  have hi := room.2
  obtain ⟨tbl, u, sp, _, mem, tab, tail⟩ := peel_accs7_alloc (show 56 < s.stackSp.toNat by omega) hi ready
  have eq : u = t := (SvmStep.ok.inj tail).2
  subst u
  have idx : tbl = t.stackSp := (SvmStep.ok.inj tail).1
  exact ⟨t, ⟨by omega, by omega⟩, stackOnly_of_memEqOutside mem, idx ▸ tab, fun _ => rfl⟩

private theorem queue_forward {rd : Ptr} {wait qty limit : UInt64} (valid : SpanValid rd InsRecOff.size)
    (hi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat) (queued : wait > 0) :
    ∃ u, commitExitQueue rd wait qty limit s = .ok () u ∧ u.stackSp.toNat = s.stackSp.toNat ∧
      MemStackOr s u (inSpan rd InsRecOff.size) := by
  have ex : ∃ t, commitExitQueue rd wait qty limit s = .ok () t := by
    unfold commitExitQueue
    rw [ite_eq_left queued]
    simp only [Bind.bind, SolanaM.bind, loadU64, rawLoadU64, storeU64, rawStoreU64]
    split
    all_goals exact ⟨_, rfl⟩
  obtain ⟨t, ok⟩ := ex
  have whole : (commitExitQueue rd wait qty limit >>= fun _ => pure ()) s = .ok () t :=
    (bind_ok ok).trans rfl
  obtain ⟨u, fr, st, _, _, tail⟩ := commitExitFrame whole
  have eq : u = t := (SvmStep.ok.inj tail).2
  subst u
  exact ⟨t, ok, Nat.le_antisymm st.2 st.1, by svm_frame_close⟩

private theorem Ready.debit (h : Ready s i specs width) {u : SvmState}
    (fr : MemStackOr s u (fun _ => False)) (room : StackRoom u 793) :
    ∃ t, StackRoom t 793 ∧ MemStackOr s t (moduleWrites (a 0) (a 1)) ∧ ∀ next : SolanaM Unit,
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
  obtain ⟨t, run, sp, mem⟩ := queue_forward (s := y) (wait := delay) (qty := burn) (limit := cap)
    recValid room.2 h.queued
  have dst : StackRoom t 793 := by
    rw [StackRoom, sp]
    exact room
  refine ⟨t, dst, ?_, fun _ => ?_⟩
  · have vs : v = u.writeU64 (r + InsRecOff.shares) left := rfl
    have ws : w = v.writeU64 (r + InsRecOff.minShares) low := rfl
    have ys : y = w.writeU64 (p + InsPoolOff.totalShares) (total - burn) := rfl
    unfold moduleWrites
    svm_frame_close
  · exact bind_ok run

private theorem Ready.cooled (h : Ready s i specs width) :
    ∃ v, MemStackOr s v (fun _ => False) ∧ StackRoom v 849 ∧ v.stackSp.toNat % 8 = 0 ∧ v.slot = s.slot ∧
      ∀ next : SolanaM Unit, (if cool > 0 then do
        let now ← InsuranceModule.getClockSlot
        let last ← loadU64 r InsRecOff.lastDepositSlot
        let due ← checkedAdd64 last cool
        SolanaM.require (now ≥ due) IErr.cooldownActive
        next
      else next) s = next v := by
  by_cases active : cool > 0
  · obtain ⟨v, ck, room, aligned⟩ := clock_room (n := 849) h.room (by decide) h.align
    refine ⟨v, ck.mem, room, aligned, ck.slotEq, fun _ => ?_⟩
    rw [ite_eq_left active]
    refine (bind_ok ck.run).trans ?_
    refine (bind_ok (fwd_loadU64 _ _ _).run).trans ?_
    rw [stackOnly_preserves_readU64 ck.mem (inAccMem_sub h.receipt (off := InsRecOff.lastDepositSlot) (by decide))]
    have small := Nat.lt_of_le_of_lt (h.cooldown active) s.slot.toNat_lt
    refine (bind_ok (fwd_checkedAdd64 _ _ _ small).run).trans ?_
    exact bind_ok (require_succeeds _ _ _ (decide_eq_true
      (UInt64.le_iff_toNat_le.mpr (Nat.le_trans (Nat.le_of_eq (u64_add_toNat_noWrap small)) (h.cooldown active)))))
  · exact ⟨s, .refl _ _, h.room.mono (by decide), h.align, rfl, fun _ => congrFun (ite_eq_right active) s⟩

variable (s i specs) in
/-- Exact reduction to the Core invocation after validation, pricing, burn and account staging. -/
abbrev AtCore (t : SvmState) : Prop :=
    StackRoom t 737 ∧ MemStackOr s t (moduleWrites (a 0) (a 1)) ∧
      CoreAccountTable t t.stackSp (a 3) (a 4) (a 0) (a 5) (a 6) (a 7) (a 8) ∧
      handleWithdraw i s = (do
        cpiWithdrawInsurance (a 9) t.stackSp pay (keyPtr (a 4)) (p + InsPoolOff.cooldownSlots)
          (p + InsPoolOff.withdrawDelaySlots) (t.readU8 (p + InsPoolOff.bump)) (poolWithdrawOp kind) (poolTag kind)
        log64 EVT_INS_WITHDRAW burn pay (total - burn) cash) t

/-- At the CPI boundary the amount is the smaller of live cash pro rata and the queued cap pro rata. -/
theorem paying_withdraw_reaches_core (h : Ready s i specs width) : ∃ t, AtCore s i specs t := by
  have enough := UInt64.le_trans h.enough h.backed
  have totalPos := UInt64.lt_of_lt_of_le h.pos enough
  obtain ⟨w, wf, wr, wa, slot, cd⟩ := h.cooled
  have same (off : UInt64) (ok : off.toNat + 8 ≤ InsRecOff.size.toNat) :=
    stackOnly_preserves_readU64 wf (inAccMem_sub h.receipt ok)
  have pending := same InsRecOff.pendingWithdrawShares (by decide)
  have unlock := same InsRecOff.withdrawUnlockSlot (by decide)
  obtain ⟨u, cq, ur⟩ := queued_cap (n := 801) wr wa h.receipt h.queued h.pos
    (pending.symm ▸ h.covered) (by
      rw [slot, unlock]
      exact h.mature)
  rw [same InsRecOff.exitCapPayout (by decide), pending] at cq
  have uf := wf.trans_same cq.mem
  obtain ⟨live, value⟩ := h.liveCash uf
  have md := fwd_md burn cash total u (UInt64.ne_of_lt totalPos).symm (fit _ enough) (ur.mono (by decide))
  obtain ⟨v, vr, vf, debit⟩ := h.debit (uf.trans_same md.1.mem) (md.2.2.1 793 ur)
  have writable (j : Nat) (hj : j ∈ [3, 4, 5, 7]) : (v.readU8 (a j + ABI.accIsWritableOffset) != 0) = true := by
    have sub : [3, 4, 5, 7] ⊆ [0, 3, 4, 5, 6, 7, 8, 9] := by decide
    have sub' : [3, 4, 5, 7] ⊆ [0, 1, 3, 4, 5, 7] := by decide
    obtain ⟨header, away⟩ := h.headers j (sub hj)
    rw [readU8_outside_writes vf (inAccMem_sub header (off := ABI.accIsWritableOffset) (by decide))
      (away.sub header.2 (by decide))]
    exact h.wr j (sub' hj)
  have tok : Token2022.checkTokenOr2022ProgWithErr (a 8) PErr.invalidTokenProg v = .ok () v := by
    obtain ⟨header, away⟩ := h.headers 8 (by decide)
    refine (Token2022Specs.checkTokenOr2022ProgWithErr_ok_iff ..).mpr ⟨rfl, ?_⟩
    unfold accKey keyPtr
    rw [readPubkey_outside_writes vf (inAccMem_sub header (off := ABI.accKeyOffset) (by decide))
      (away.sub header.2 (by decide))]
    exact h.token
  obtain ⟨t, tr, tf, table, invoke⟩ := stage_forward (a 3) (a 4) (a 0) (a 5) (a 6) (a 7) (a 8) vr
  refine ⟨t, tr, vf.trans_same (tf.weaken fun _ hn => hn.elim), table, ?_⟩
  obtain ⟨parse, nc⟩ := fwd_parse10_valid h.valid h.len
  have count : decide (UInt64.ofNat specs.length ≥ 10) = true := by
    apply decide_eq_true
    apply UInt64.le_iff_toNat_le.mpr
    rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt h.valid.lenLt64]
    exact h.len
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
  refine (sameKey h.recOwn).trans ?_
  refine (bind_ok (fwd_dataLen _ _).run).trans ?_
  refine (bind_ok (require_succeeds _ _ _ (beq_iff_eq.mpr h.recLen))).trans ?_
  refine (bind_ok (fwd_loadU32 _ _ _).run).trans ?_
  refine (bind_ok (require_succeeds _ _ _ (beq_iff_eq.mpr h.recMagic))).trans ?_
  refine (sameKey h.pool).trans ?_
  refine (sameKey h.owner).trans ?_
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
  refine (bind_ok (fwd_loadU32 _ _ _).run).trans ?_
  iterate 2 refine (bind_ok (fwd_loadU64 _ _ _).run).trans ?_
  refine (congrFun (ite_eq_left live) _).trans ?_
  refine (bind_ok (fwd_loadU64 _ _ _).run).trans ?_
  rw [value]
  refine (bind_ok md.1.run).trans ?_
  refine (bind_ok (require_succeeds _ _ _ (decide_eq_true h.floor))).trans ?_
  refine (debit _).trans ?_
  refine (congrFun (ite_eq_left h.payable) _).trans ?_
  iterate 4 refine (checked (fwd_isWritable _ _) (writable _ (by decide))).trans ?_
  refine (bind_ok tok).trans ?_
  unfold stage at invoke
  refine (invoke _).trans ?_
  exact bind_ok (fwd_loadU8 _ _ _).run

open LeanSVM.Verify.CpiInvokeAuto LeanSVM.Verify.TxCpiFrameAuto

local notation "callViews" => [a 3, a 4, a 0, a 5, a 6, a 7, a 8]
local notation "callEntries" => withdrawEntries (a 3) (a 4) (a 0) (a 5) (a 6) (a 7) (a 8)

variable (s i specs) in
/-- Only the nested CPI boundary remains at the state constructed by the handler. -/
structure CoreReady (v : SvmState) : Prop where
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
  callee : let L := withdrawLayout v.stackSp (a 3) (a 4) (a 0) (a 5) (a 6) (a 7) (a 8)
    ∀ u, u.txDataAllocated = v.txDataAllocated →
      CpiInvokeSpec v u L.call (a 9) ⟨v.stackSp - 736 + 544, 9⟩ L.entries L.views →
      memReadBytes u.mem (L.call.inv u).dataPtr 9 = [poolWithdrawOp kind] ++ u64ToLeBytes pay →
      let inv := L.call.inv u
      cpiPrivilegesValid u.mem inv = true →
        ∃ prop, cpiDataLensValid u.mem prop inv (cpiActiveInfos u.mem inv) = true ∧
          v.cpiHandler u.mem inv = (0, prop) ∧
          (cpiModeOf u inv == .committed → cpiCommittedWritebackOk u.mem prop inv = true) ∧
          v.txDataAllocated ≤ v.txDataAllocated + cpiTotalDataIncrease u.mem prop inv (cpiActiveInfos u.mem inv) ∧
          v.txDataAllocated + cpiTotalDataIncrease u.mem prop inv (cpiActiveInfos u.mem inv) ≤ MAX_TX_DATA_ALLOC

/-- The handler reaches the signed call under `Ready`. With the caller, PDA and callee conditions at that
    state, the handler and opcode-2 dispatcher succeed with the exact payload and final log. -/
theorem paying_withdraw (h : Ready s i specs width) :
    ∃ v, AtCore s i specs v ∧ (CoreReady s i specs v →
      let L := withdrawLayout v.stackSp (a 3) (a 4) (a 0) (a 5) (a 6) (a 7) (a 8)
      ∃ u t post, handleWithdraw i s = .ok () post ∧
        (s.readU8 x = 2 → InsuranceModule.dispatch i s = .ok () post) ∧
        CpiForwardSpec v u t L.call (a 9) ⟨v.stackSp - 736 + 544, 9⟩ L.entries L.views 736 ∧
        memReadBytes u.mem (L.call.inv u).dataPtr 9 = [poolWithdrawOp kind] ++ u64ToLeBytes pay ∧
        log64 EVT_INS_WITHDRAW burn pay (total - burn) cash t = .ok () post) := by
  obtain ⟨v, reached⟩ := paying_withdraw_reaches_core h
  refine ⟨v, reached, fun core => ?_⟩
  obtain ⟨room, _, table, run⟩ := reached
  have mem : ∀ z ∈ callViews, inAccMem z 88 := by
    intro z hz
    obtain ⟨j, jmem, rfl⟩ := List.mem_map.mp
      (show z ∈ [3, 4, 0, 5, 6, 7, 8].map (accPtr i specs) from hz)
    have sub : [3, 4, 0, 5, 6, 7, 8] ⊆ [0, 3, 4, 5, 6, 7, 8, 9] := by decide
    exact (h.headers j (sub jmem)).1
  obtain ⟨u, t, ok, spec, bytes, _⟩ := cpiWithdrawInsurance_exists
    (percProg := a 9) (amount := pay) (op := poolWithdrawOp kind)
    table (room.mono (by decide)) (UInt64.lt_iff_toNat_lt.mpr room.1)
    mem core.caller core.distinct (core.writable 3 (by decide)) (core.writable 4 (by decide))
    (core.writable 5 (by decide)) (core.writable 7 (by decide)) core.slots
    (inAccMem_sub (h.headers 4 (by decide)).1 (off := ABI.accKeyOffset) (by decide))
    (inAccMem_sub h.poolMem (off := InsPoolOff.cooldownSlots) (by decide))
    (inAccMem_sub h.poolMem (off := InsPoolOff.withdrawDelaySlots) (by decide))
    core.pid core.pda core.curve core.base core.callee
  have logged := (fwd_log64 EVT_INS_WITHDRAW burn pay (total - burn) cash t).run
  have paid := run.trans ((bind_ok ok).trans logged)
  refine ⟨u, t, _, paid, fun op => ?_, spec, bytes, logged⟩
  have packet := Nat.le_trans (by decide : 1 ≤ (9 : UInt64).toNat) (UInt64.le_iff_toNat_le.mp h.packet)
  have code : CheckedDispatch.OpcodeInput 2 i s := ⟨_, _, _, _, h.valid.parseIxOnly_valid, packet, op⟩
  exact (TypedCertifiedInsuranceModule.dispatch_eq_of_opcode code).trans paid

end Percolator.Verify.PromiseInsBufWithdrawFwd
#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.PromiseInsBufWithdrawFwd."
