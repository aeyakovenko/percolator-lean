import LeanSVM.Verify.HandlerCertified
import Percolator.Verify.InsuranceContract
import LeanSVM.Verify.ExitInput
/-
  Percolator.Verify.PromiseInsBufDelayedExitFwd (#200 G3, #203)
  Compiled forward liveness of the queued-exit flow of `InsuranceModule` for insurance (`kind = 0`) and buffer
  (`kind = 1`) pools, over any chain and `LocalTxSetup`, as committed `ConstructiveExitAuto.ExitStep`s of
  `InsuranceModule.dispatch`, using `ExitViewAuto`. Account bytes are read through the typed views
  `InsReceipt` / `InsPool` / `Market` and the handlers' own `InsRecOff` / `InsPoolOff` / `MktOff` accessors, and each
  receipt postcondition is one record equation:
    1. `ins_buf_cancel_exists`: `CancelWithdraw` commits for the receipt owner and clears any queued request.
    2. `ins_buf_request_withdraw_exists`: `RequestWithdraw` commits the request, its slots and its exit cap.
    3. `ins_buf_request_matures_after_delay`: the request's `ExitStep`, then a wait of the delay opens the timer gate.
    4. `ins_buf_cancel_and_rerequest_exists`: the cancel `ExitStep` followed by the re-request `ExitStep` (`S99`).
  Pool and market accounts may be longer than their layouts (`≥ InsPoolOff.size`, `≥ MktOff.size`).
  `PromiseInsBufWithdrawFwd.delayed_settlement` connects the committed request and wait to the linked payout.
-/
import Percolator.Verify.TypedCertifiedInsuranceModule
import Percolator.Verify.PromiseDelayedExitFwdKit

namespace Percolator.Verify.PromiseInsBufDelayedExitFwd
open LeanSVM.Verify.ExitViewAuto (Funded)

open LeanSVM LeanSVM.Verify MathSpecs TxCommitFrame TxForward
open LeanSVM.Verify.ConstructiveChainAuto LeanSVM.Verify.ConstructiveExitAuto
open Percolator.InsuranceModule Percolator.Verify.PromiseDelayedExitFwdKit
open LeanSVM.Verify.ExitViewAuto
open Percolator.Verify.TypedCertifiedInsuranceModule (dispatch_eq_of_opcode)
open LeanSVM.Verify.CheckedDispatch (OpcodeInput)

/-- The typed views cover exactly the handlers' layouts, and the pool-kind byte is the view's `kind` field. -/
theorem views_match (s : SvmState) (p : Ptr) : InsReceipt.size = InsRecOff.size ∧ InsPool.size = InsPoolOff.size ∧
    s.readU8 (p + InsPoolOff.poolKind) = (InsPool.read s p).kind := ⟨rfl, rfl, rfl⟩

/-- `navRec` of the market bytes at `m`. -/
def navOf (k : UInt8) (s : SvmState) (m : Ptr) : UInt64 := navRec k (Market.read s m)

theorem fwd_nav (k : UInt8) (m : Ptr) (s : SvmState)
    (fit : k = 0 → (s.readU64 (m + MktOff.insurance)).toNat + (s.readU64 (m + MktOff.insFronted)).toNat < 2 ^ 64) :
    TxExecState (fun _ => False) (requestNav k m) s (navOf k s m) s := by
  unfold requestNav navOf navRec
  by_cases h : k = 0
  · have fits := fit h
    subst h
    svm_fwd
  · rw [ite_eq_right (by simpa using h), ite_eq_right (by simpa using h)]
    exact fwd_loadU64 m MktOff.buffer s

view_write wr_pending InsReceipt.read InsReceipt.size InsRecOff.pendingWithdrawShares pending
  InsReceipt.set_pending_succeeds
view_write wr_unlock InsReceipt.read InsReceipt.size InsRecOff.withdrawUnlockSlot unlock InsReceipt.set_unlock_succeeds
view_write wr_start InsReceipt.read InsReceipt.size InsRecOff.startSlot startSlot InsReceipt.set_startSlot_succeeds
view_write wr_request InsReceipt.read InsReceipt.size InsRecOff.withdrawRequestSlot requestSlot
  InsReceipt.set_requestSlot_succeeds
view_write wr_cap InsReceipt.read InsReceipt.size InsRecOff.exitCapPayout exitCap InsReceipt.set_exitCap_succeeds

open LeanSVM.Verify.HandlerContract

section Runs

variable {c : Chain} {ms : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray} {pid : Pubkey} {n : Nat}
  {b : TxSlotBundle c ms sg ix pid n} {s : SvmState}

local notation "Valid" => ValidSerializedInput s ACC_MEM_LO (TxSlotBundle.specs b) (UInt64.ofNat ix.size)
local notation:max "dp" i:max => AccountView.dataPtr (TxSlotBundle.slotPtr b i)
local notation "ixp" => ByteSlice.ptr (TxBuilderAuto.ixSlice b)

theorem strict2 (hv : Valid) (h2 : 2 ≤ b.specs.length)
    (nd : ∀ k (hk : k < 2), (b.specs[k]'(Nat.lt_of_lt_of_le hk h2)).isDup = false) (err : UInt64) :
    TxExecState (fun _ => False) (Input.parseStrict2 ACC_MEM_LO err) s
      (b.slotPtr 0, b.slotPtr 1, TxBuilderAuto.ixSlice b, b.progIdPtr) s := by
  apply fwd_of_eq
  simp only [Input.parseStrict2, Bind.bind, SolanaM.bind, hv.parse2_valid h2,
    hv.requireNonDup_at (k := 0) (by omega) (nd 0 (by decide)) err,
    hv.requireNonDup_at (k := 1) (by omega) (nd 1 (by decide)) err]
  rfl

/-- A handler run is a dispatcher run once the instruction's opcode byte selects that handler. -/
theorem exec_dispatch {m : SolanaM Unit} {W : Ptr → Prop} {Q : Unit → SvmState → Prop} {op : UInt8} (hv : Valid)
    (len : 1 ≤ (TxBuilderAuto.ixSlice b).len.toNat) (tag : s.readU8 (TxBuilderAuto.ixSlice b).ptr = op)
    (route : OpcodeInput op ACC_MEM_LO s → InsuranceModule.dispatch ACC_MEM_LO s = m s)
    (h : TxExecution W m s Q) : TxExecution W (InsuranceModule.dispatch ACC_MEM_LO) s Q :=
  let ⟨r, t, st, q⟩ := h
  ⟨r, t, { st with run := (route ⟨_, _, _, _, hv.parseIxOnly_valid, len, tag⟩).trans st.run }, q⟩

theorem strict4 (hv : Valid) (h4 : 4 ≤ b.specs.length)
    (nd : ∀ k (hk : k < 4), (b.specs[k]'(Nat.lt_of_lt_of_le hk h4)).isDup = false) (err : UInt64) :
    TxExecState (fun _ => False) (Input.parseStrict4 ACC_MEM_LO err) s
      (b.slotPtr 0, b.slotPtr 1, b.slotPtr 2, b.slotPtr 3, TxBuilderAuto.ixSlice b, b.progIdPtr) s := by
  apply fwd_of_eq
  simp only [Input.parseStrict4, Bind.bind, SolanaM.bind, hv.parse4_valid h4,
    hv.requireNonDup_at (k := 0) (by omega) (nd 0 (by decide)) err,
    hv.requireNonDup_at (k := 1) (by omega) (nd 1 (by decide)) err,
    hv.requireNonDup_at (k := 2) (by omega) (nd 2 (by decide)) err,
    hv.requireNonDup_at (k := 3) (by omega) (nd 3 (by decide)) err]
  rfl

/-- A kind-indexed handler behind `peekPoolKind` runs at the kind byte of the (at least 168-byte) pool. -/
theorem peek_kind (hv : Valid) (h1 : 1 ≤ b.specs.length)
    (plen : decide (s.readU64 (b.slotPtr 0 + ABI.accDataLenOffset) ≥ InsPoolOff.size) = true) :
    peekPoolKind ACC_MEM_LO s = .ok (s.readU8 (dp 0 + InsPoolOff.poolKind)) s := by
  have peek : (decide (UInt64.ofNat b.specs.length ≥ 1) &&
      decide (s.readU64 (b.slotPtr 0 + ABI.accDataLenOffset) > InsPoolOff.poolKind)) = true := by
    rw [Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq]
    refine ⟨UInt64.le_iff_toNat_le.mpr ?_, UInt64.lt_iff_toNat_lt.mpr
      (Nat.lt_of_lt_of_le (by decide) (UInt64.le_iff_toNat_le.mp (of_decide_eq_true plen)))⟩
    rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt hv.lenLt64]
    exact h1
  unfold peekPoolKind
  svm_fwd using [fwd_of_eq hv.parseIxOnly_valid]

/-- `CancelWithdraw` runs for the receipt owner and clears the queued request, restarting the risk clock. -/
theorem cancel_exec {h0 : 0 < n} (hv : Valid) (h2 : 2 ≤ b.specs.length)
    (len : 1 ≤ (TxBuilderAuto.ixSlice b).len.toNat) (tag : s.readU8 (TxBuilderAuto.ixSlice b).ptr = 5)
    (nd : ∀ k (hk : k < 2), (b.specs[k]'(Nat.lt_of_lt_of_le hk h2)).isDup = false)
    (ws : ∀ i ∈ [(⟨0, h0⟩ : Fin n)], WritableSlot b i) (room : StackRoom s 41) (align : s.stackSp.toNat % 8 = 0)
    (wr : (s.readU8 (b.slotPtr 0 + ABI.accIsWritableOffset) != 0) = true)
    (sn : (s.readU8 (b.slotPtr 1 + ABI.accIsSignerOffset) != 0) = true)
    (ow : readPubkey s (AccountView.ownerPtr (b.slotPtr 0)) = readPubkey s b.progIdPtr)
    (dl : (s.readU64 (b.slotPtr 0 + ABI.accDataLenOffset) == InsRecOff.size) = true)
    (mg : (s.readU32 (dp 0 + InsRecOff.magic) == MAGIC_INS_RECPT) = true)
    (ro : readPubkey s (dp 0 + InsRecOff.owner) = readPubkey s (AccountView.keyPtr (b.slotPtr 1)))
    (span : SpanValid dp 0 InsReceipt.size) :
    TxExecution (dirtyData b [⟨0, h0⟩]) (InsuranceModule.dispatch ACC_MEM_LO) s fun _ t =>
      InsReceipt.read t dp 0 = { InsReceipt.read s dp 0 with
        pending := 0, unlock := 0, requestSlot := 0, exitCap := 0, startSlot := s.slot } ∧
      ∃ w, MemStackOr s w (fun _ => False) ∧ t.mem = (Contract.writeWords dp 0 w (cancelFields s.slot)).mem := by
  refine exec_dispatch (m := handleCancelWithdraw ACC_MEM_LO) hv len tag dispatch_eq_of_opcode ?_
  unfold handleCancelWithdraw
  have ck := (fwd_clock_of InsuranceModule.getClockSlot) s room align
  svm_fwd using [strict2 hv h2 nd PErr.aliasedAccounts, ck.1]
  refine ⟨(InsReceipt.read_eq_of_memStackOr span (fwd_log64 ..).mem fun _ _ h => h).trans ?_, _, ck.1.mem, rfl⟩
  simp only [wr_pending span, wr_request span, wr_unlock span, wr_cap span, wr_start span,
    InsReceipt.read_eq_of_memStackOr span ck.1.mem fun _ _ h => h]

/-- The market is the live Core instance the pool was bound to (owner, size, magic, `marketId`). -/
def liveMkt (s : SvmState) (mkt : AccountView) (core idp : Ptr) : Bool :=
  decide (readPubkey s (AccountView.ownerPtr mkt) = readPubkey s core) &&
    decide (s.readU64 (mkt + ABI.accDataLenOffset) ≥ MktOff.size) &&
    (s.readU32 (AccountView.dataPtr mkt + MktOff.magic) == MAGIC_MARKET) &&
    (s.readU64 (AccountView.dataPtr mkt + MktOff.marketId) == s.readU64 idp)

theorem request_exec {h1 : 1 < n} {pool receipt owner mkt : Pubkey}
    (R : RequestReady c pid pool receipt owner mkt ix) (idle : (recOf c receipt).pending = 0)
    (hv : Valid) (h4 : 4 ≤ b.specs.length)
    (len : decide ((TxBuilderAuto.ixSlice b).len ≥ 9) = true) (tag : s.readU8 ixp = 4)
    (nd : ∀ k (hk : k < 4), (b.specs[k]'(Nat.lt_of_lt_of_le hk h4)).isDup = false)
    (ws : ∀ i ∈ [(⟨1, h1⟩ : Fin n)], WritableSlot b i) (room : StackRoom s 49) (align : s.stackSp.toNat % 8 = 0)
    (pown : readPubkey s (AccountView.ownerPtr (b.slotPtr 0)) = readPubkey s b.progIdPtr)
    (plen : decide (s.readU64 (b.slotPtr 0 + ABI.accDataLenOffset) ≥ InsPoolOff.size) = true)
    (wr : (s.readU8 (b.slotPtr 1 + ABI.accIsWritableOffset) != 0) = true)
    (ticket : ExitInput s b.progIdPtr (b.slotPtr 0) (b.slotPtr 1) (b.slotPtr 2)
      InsRecOff.size MAGIC_INS_RECPT InsRecOff.pool InsRecOff.owner)
    (pm : readPubkey s (AccountView.keyPtr (b.slotPtr 3)) = readPubkey s (dp 0 + InsPoolOff.market))
    (live : liveMkt s (b.slotPtr 3) (dp 0 + InsPoolOff.percolatorProg) (dp 0 + InsPoolOff.marketId) = true)
    (span : SpanValid dp 1 InsReceipt.size) (slot : s.slot = c.slot)
    (eP : InsPool.read s dp 0 = poolOf c pool) (eR : InsReceipt.read s dp 1 = recOf c receipt)
    (eM : Market.read s dp 3 = mktOf c mkt) (eReq : s.readU64 (ixp + ixShares) = ixReq ix) :
    TxExecution (dirtyData b [⟨1, h1⟩]) (InsuranceModule.dispatch ACC_MEM_LO) s fun _ t =>
      InsReceipt.read t dp 1 = requested c pool mkt ix (recOf c receipt) ∧
      ∃ w, MemStackOr s w (fun _ => False) ∧ t.mem = (Contract.writeWords dp 1 w
        (requestFields (requested c pool mkt ix (recOf c receipt)))).mem := by
  obtain ⟨sn, record, rpool, ro⟩ := ticket
  obtain ⟨ow, dl, mg⟩ := record.guards
  have kE : s.readU8 ((dp 0) + InsPoolOff.poolKind) = (poolOf c pool).kind :=
    (views_match _ _).2.2.trans (congrArg InsPool.kind eP)
  have dE : s.readU64 ((dp 0) + InsPoolOff.withdrawDelaySlots) = (poolOf c pool).delay :=
    congrArg InsPool.delay eP
  have tE : s.readU64 ((dp 0) + InsPoolOff.totalShares) = (poolOf c pool).totalShares :=
    congrArg InsPool.totalShares eP
  have sE : s.readU64 ((dp 1) + InsRecOff.shares) = (recOf c receipt).shares := congrArg InsReceipt.shares eR
  have nE : navOf (poolOf c pool).kind s (dp 3) = navRec (poolOf c pool).kind (mktOf c mkt) :=
    congrArg (navRec _) eM
  have iE : s.readU64 ((dp 3) + MktOff.insurance) = (mktOf c mkt).insurance := congrArg Market.insurance eM
  have fE : s.readU64 ((dp 3) + MktOff.insFronted) = (mktOf c mkt).insFronted :=
    congrArg Market.insFronted eM
  have pmg : (s.readU32 ((dp 0) + InsPoolOff.magic) == MAGIC_INS_POOL) = true :=
    beq_iff_eq.mpr ((congrArg InsPool.magic eP).trans R.poolMagic)
  have idl : (s.readU64 ((dp 1) + InsRecOff.pendingWithdrawShares) == 0) = true :=
    beq_iff_eq.mpr ((congrArg InsReceipt.pending eR).trans idle)
  have pos : decide (s.readU64 (ixp + ixShares) > 0) = true :=
    dec_of (p := (0 < ·)) eReq R.pos
  have dly : decide (s.readU64 ((dp 0) + InsPoolOff.withdrawDelaySlots) > 0) = true :=
    dec_of (p := (0 < ·)) dE R.delay
  have tot : decide (s.readU64 ((dp 0) + InsPoolOff.totalShares) > 0) = true :=
    dec_of (p := (0 < ·)) tE R.total
  have le : decide (s.readU64 (ixp + ixShares) ≤
      s.readU64 ((dp 1) + InsRecOff.shares)) = true := by
    rw [eReq, sE]
    exact decide_eq_true R.le
  have navFit : (poolOf c pool).kind = 0 → (s.readU64 ((dp 3) + MktOff.insurance)).toNat +
      (s.readU64 ((dp 3) + MktOff.insFronted)).toNat < 2 ^ 64 := by
    rw [iE, fE]
    exact R.navFit
  have capFit : floorMulDiv (s.readU64 (ixp + ixShares)).toNat
      (navOf (poolOf c pool).kind s (dp 3)).toNat
      (s.readU64 ((dp 0) + InsPoolOff.totalShares)).toNat < 2 ^ 64 := by
    rw [eReq, nE, tE]
    exact R.capFit
  have slotFit : s.slot.toNat + (s.readU64 ((dp 0) + InsPoolOff.withdrawDelaySlots)).toNat < 2 ^ 64 := by
    rw [dE, slot]
    exact R.slotFit
  have md := fwd_md (s.readU64 (ixp + ixShares)) (navOf (poolOf c pool).kind s (dp 3))
    (s.readU64 (dp 0 + InsPoolOff.totalShares)) s
    (fun h => absurd (h ▸ tot) (by decide)) capFit (room.mono (by decide))
  have ck := (fwd_clock_of InsuranceModule.getClockSlot) _ (md.2.2.1 41 room) (md.2.2.2 align)
  rw [← md.2.1] at slotFit
  unfold liveMkt at live
  refine exec_dispatch hv (Nat.le_trans (by decide) (UInt64.le_iff_toNat_le.mp (of_decide_eq_true len))) tag
    (m := handleRequestWithdrawK (poolOf c pool).kind ACC_MEM_LO) (fun h => ?_) ?_
  · have run := peek_kind hv (Nat.le_trans (by decide) h4) plen
    rw [kE] at run
    exact (dispatch_eq_of_opcode h).trans
      (LeanSVM.Verify.CheckedDispatch.bind_ok (f := fun v => handleRequestWithdrawK v ACC_MEM_LO) run)
  unfold handleRequestWithdrawK
  svm_fwd using [strict4 hv h4 nd PErr.aliasedAccounts, fwd_nav (poolOf c pool).kind (dp 3) s navFit, md.1, ck.1]
  refine ⟨(InsReceipt.read_eq_of_memStackOr span (fwd_log64 ..).mem fun _ _ h => h).trans ?_, _,
    .stack_then md.1.mem ck.1.mem, ?_⟩
  · simp only [wr_cap span, wr_unlock span, wr_request span, wr_pending span, md.2.1,
      InsReceipt.read_eq_of_memStackOr span ck.1.mem fun _ _ h => h,
      InsReceipt.read_eq_of_memStackOr span md.1.mem fun _ _ h => h]
    rw [eR, eReq, dE, tE, nE, slot]
    rfl
  rw [md.2.1, eReq, dE, tE, nE, slot]
  rfl

end Runs

variable {P : AgavePolicy} {pid pool receipt owner mkt : Pubkey} {c : Chain} {ix : ByteArray} {sg : List Pubkey}

local macro "slot!" : term => `(by simp [cancelMetas])

section Cancellation
open LeanSVM.Verify.DoStep LeanSVM.Input
open Percolator.Verify.AbstractInsuranceSpecs (ins_clock)

local notation "cm" => cancelMetas receipt owner
local notation "cs" => Scope.mk pid (cancelMetas receipt owner) sg
local notation "en" => Contract.Enabled (fun _ _ => False) (cancelContract c receipt owner) cs (Chain.acctOrEmpty c)

private theorem cancel_input (S : LocalTxSetup c cm sg ix pid) (tag : byteArrayRead ix 0 = 5) :
    ∃ h2 : 2 ≤ S.slots.specs.length,
      (∀ k (hk : k < 2), (S.slots.specs[k]'(Nat.lt_of_lt_of_le hk h2)).isDup = false) ∧
      1 ≤ (TxBuilderAuto.ixSlice S.slots).len.toNat ∧ S.slots.sPre.readU8 (TxBuilderAuto.ixSlice S.slots).ptr = 5 := by
  have packet : 0 < ix.size := Decidable.byContradiction fun h => absurd ((dite_eq_right h).symm.trans tag) (by decide)
  have h2 : 2 ≤ S.slots.specs.length := Nat.le_of_eq (txAccSpecs_length c cm sg).symm
  have nd : ∀ k (hk : k < 2), (S.slots.specs[k]'(Nat.lt_of_lt_of_le hk h2)).isDup = false :=
    fun k hk => S.slots.hNonDup ⟨k, hk⟩ rfl
  have len : 1 ≤ (TxBuilderAuto.ixSlice S.slots).len.toNat := S.ixLen ▸ packet
  exact ⟨h2, nd, len, ((congrArg _ (u64_add_0 _).symm).trans (S.ixByte 0 packet)).trans tag⟩

open Contract (stack8 stack32 stack64 stackKey)

private abbrev entry (S : LocalTxSetup c cm sg ix pid) (sp : UInt64) : SvmState :=
  { S.slots.sPre with stackSp := sp }

private theorem cancel_required (S : LocalTxSetup c cm sg ix pid)
    (tag : byteArrayRead ix 0 = 5) {sp : UInt64} (room : StackRoom (entry S sp) 41) {t : SvmState}
    (run : InsuranceModule.dispatch ACC_MEM_LO (entry S sp) = .ok () t) : en := by
  obtain ⟨h2, nd, len, tg⟩ := cancel_input S tag
  have hv := Contract.stack_input sp S.slots.validInput
  have op : OpcodeInput 5 ACC_MEM_LO (entry S sp) := ⟨_, _, _, _, hv.parseIxOnly_valid, len, tg⟩
  have h : handleCancelWithdraw ACC_MEM_LO (entry S sp) = .ok () t := (dispatch_eq_of_opcode op).symm.trans run
  have hSpLo : 40 < (entry S sp).stackSp.toNat := room.1
  have hSpHi := room.2
  unfold handleCancelWithdraw at h
  svm_symexec h using [ins_clock]
  rw [(strict2 hv h2 nd PErr.aliasedAccounts).run] at hparse
  cases hparse
  have f := S.facts 0 slot!
  have fo := S.facts 1 slot!
  simp only [entry, stack8, stack32, stack64, stackKey] at hreq_1 hreq_2 hreq_3 hreq_4 hreq_5
  have size := congrArg UInt64.toNat (f.dataLen.symm.trans hreq_3)
  have bound := f.fits
  rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)] at size
  have pre := f.readStruct (svm_codec InsReceipt) (Nat.le_of_eq size.symm)
  exact cancel_enabled.mpr ⟨fo.signer.mp hreq_1, f.owner.symm.trans (hreq_2.trans S.slots.lift_progId),
    size, (congrArg InsReceipt.magic pre.symm).trans hreq_4,
    (congrArg InsReceipt.owner pre.symm).trans (hreq_5.trans fo.key)⟩

private theorem cancel_forward (S : LocalTxSetup c cm sg ix pid)
    (tag : byteArrayRead ix 0 = 5) {sp : UInt64} (room : StackRoom (entry S sp) 41)
    (align : sp.toNat % 8 = 0) (ok : en) :
    TxExecution (dirtyData S.slots [⟨0, slot!⟩]) (InsuranceModule.dispatch ACC_MEM_LO) (entry S sp) fun _ t =>
      InsReceipt.read t (S.slots.dataPtr 0) = { recOf c receipt with
        pending := 0, unlock := 0, requestSlot := 0, exitCap := 0, startSlot := c.slot } ∧
      Contract.Encodes c cs ((cancelContract c receipt owner).apply c.acctOrEmpty) t := by
  obtain ⟨auth, own, size, magic, mine⟩ := cancel_enabled.mp ok
  obtain ⟨h2, nd, len, tg⟩ := cancel_input S tag
  have f := S.facts 0 slot!
  have fo := S.facts 1 slot!
  have ae := S.acct_eq ⟨0, slot!⟩ receipt
  have fit : InsReceipt.size.toNat ≤ (S.slots.acct ⟨0, slot!⟩).data.size :=
    Nat.le_of_eq ((congrArg (·.data.size) ae).trans size).symm
  have pre : InsReceipt.read S.slots.sPre (AccountView.dataPtr (S.slots.slotPtr 0)) = recOf c receipt :=
    pre_view S ⟨0, slot!⟩ receipt (svm_codec InsReceipt) (Nat.le_of_eq size.symm)
  have ws : ∀ i ∈ [(⟨0, slot!⟩ : Fin (cancelMetas receipt owner).length)], WritableSlot S.slots i :=
    fun i hi => List.mem_singleton.mp hi ▸ S.writableSlot (S.metaWritable ⟨0, slot!⟩ rfl)
  have wr := bne_iff_ne.mpr (f.writable_ne (S.metaWritable ⟨0, slot!⟩ rfl))
  have sn := bne_iff_ne.mpr (fo.signer_ne auth)
  have record : OwnedRecord S.slots.sPre S.slots.progIdPtr InsRecOff.size MAGIC_INS_RECPT (S.slots.slotPtr 0) :=
    ⟨f.owned (ae ▸ own), f.dataLen.trans (congrArg UInt64.ofNat ((congrArg (·.data.size) ae).trans size)),
      (congrArg InsReceipt.magic pre).trans magic⟩
  have ⟨ow, dl, mg⟩ := record.guards
  have ro : readPubkey S.slots.sPre (AccountView.dataPtr (S.slots.slotPtr 0) + InsRecOff.owner) =
      readPubkey S.slots.sPre (AccountView.keyPtr (S.slots.slotPtr 1)) :=
    ((congrArg InsReceipt.owner pre).trans mine).trans fo.key.symm
  refine Contract.execute_words_at sp (s := cs) (b := S.slots) (i := ⟨0, slot!⟩)
    (fields := cancelFields c.slot) (fun _ => rfl) ?_ ?_
  · change Contract.Fits (c.acctOrEmpty receipt).data.size _
    rw [size]
    simp [Contract.Fits, cancelFields, queueFields]
    decide
  have run := cancel_exec (h0 := slot!) (Contract.stack_input sp S.slots.validInput) h2 len tg nd ws room align
  simp only [stack8, stack32, stack64, stackKey] at run
  have span := f.spanValid (w := InsReceipt.size) fit
  obtain ⟨u, t, cert, view, writes⟩ := run wr sn ow dl mg ro span
  have frame : MemStackOr S.slots.sPre (entry S sp) (fun _ => False) := fun _ _ => rfl
  have eq := InsReceipt.read_eq_of_memStackOr span frame fun _ _ h => h
  rw [eq, pre] at view
  exact ⟨u, t, cert, view, writes⟩

theorem validate_cancel (S : LocalTxSetup c cm sg ix pid) (tag : byteArrayRead ix 0 = 5)
    {sp : UInt64} (room : StackRoom (entry S sp) 41) (align : sp.toNat % 8 = 0) :
    (cancelContract c receipt owner).Validates (fun _ _ => False) cs c
      (InsuranceModule.dispatch ACC_MEM_LO (entry S sp)) := by
  refine Contract.Validates.of_runs (fun _ => cancel_required S tag room) fun ok => ?_
  obtain ⟨⟨⟩, _, cert, _, bytes⟩ := cancel_forward S tag room align ok
  exact ⟨_, cert.run, bytes⟩

theorem cancel_refines (S : LocalTxSetup c cm sg ix pid) (tag : byteArrayRead ix 0 = 5) :
    (cancelContract c receipt owner).Outcome (fun _ _ => False) cs c
      (Contract.succeeded (InsuranceModule.dispatch ACC_MEM_LO S.slots.sPre))
      (executeChainTxn c pid InsuranceModule.dispatch cm sg ix).accts :=
  Contract.refines (prog := InsuranceModule.dispatch) (ix := ix)
    (validate_cancel S tag (sp := STACK_MEM_HI) (S.room (by decide)) (stack_aligned S))

open LeanSVM.Compiler LeanSVM.Compiler.LowerObservation LeanSVM.Compiler.CertifiedAdmissibility
open LeanSVM.Compiler.ProgramMachine LeanSVM.Verify.CertifiedProgramAuto
open LeanSVM.Verify.CheckedDispatch Percolator.Verify.TypedCertifiedInsuranceModule

/-- The pinned insurance binary commits the contract or returns a nonzero code and rolls back.
    Validation uses the runtime stack directly. No cross-stack agreement is assumed. -/
theorem cancel_checked (S : LocalTxSetup c cm sg ix pid) (tag : byteArrayRead ix 0 = 5)
    (art : CheckedArtifact expectedElfSize expectedSha256Hex) {lowerPriv : Input → Ptr → Prop}
    {x : Input} {sp : UInt64} (ptr : x.ptr = ACC_MEM_LO)
    (obs : CheckedCursorRuntimeObligations art InsuranceModule.dispatch lowerPriv x (serializeTxSp c cm sg ix pid sp))
    (room : 41 ≤ sp.toNat ∧ sp.toNat ≤ STACK_MEM_HI.toNat) (align : sp.toNat % 8 = 0) :
    Contract.CheckedResult art x (cancelContract c receipt owner) (fun _ _ => False) cs c ∧
    ∀ z, MachineHalts art.result.insns art.result.optProg.rodata x z →
      (z.retCode == 0) = Contract.succeeded (InsuranceModule.dispatch ACC_MEM_LO S.slots.sPre) ∧
      Contract.machineAccounts c cs z = (executeChainTxn c pid InsuranceModule.dispatch cm sg ix).accts := by
  have checked : Contract.CheckedResult art x (cancelContract c receipt owner) (fun _ _ => False) cs c := by
    refine Contract.Validates.checked_result art (.inl obs) S.slots.hB ?_
    rw [ptr]
    exact validate_cancel S tag (sp := sp) room align
  exact ⟨checked, fun _ halt => checked.agrees (cancel_refines S tag) halt⟩

/-- **CancelWithdraw liveness**: for the receipt owner, compiled `dispatch` commits and clears the queued request
    (pending shares, request slot, unlock slot, exit cap) and restarts the risk clock at the current slot. -/
theorem ins_buf_cancel_exists (S : LocalTxSetup c (cancelMetas receipt owner) sg ix pid) (signed : P.Signed sg)
    (funded : Funded c (cancelMetas receipt owner))
    (auth : owner ∈ sg) (tag : byteArrayRead ix 0 = 5) (own : (c.acctOrEmpty receipt).owner = pid)
    (size : (c.acctOrEmpty receipt).data.size = InsReceipt.size.toNat)
    (magic : (recOf c receipt).magic = MAGIC_INS_RECPT) (mine : (recOf c receipt).owner = owner) :
    ∃ t, ExitStep P pid InsuranceModule.dispatch S [⟨0, slot!⟩] t ∧
      recOf (commitTx c (cancelMetas receipt owner) sg t) receipt = { recOf c receipt with
        pending := 0, unlock := 0, requestSlot := 0, exitCap := 0, startSlot := c.slot } := by
  have ok : en := cancel_enabled.mpr ⟨auth, own, size, magic, mine⟩
  have ex := cancel_forward S tag (sp := STACK_MEM_HI) (S.room (by decide)) (stack_aligned S) ok
  obtain ⟨t, p, q⟩ := exists_exit_step_of_txExecution (P := P) S signed (W := dirtyData S.slots [⟨0, slot!⟩])
    ex (fun _ h => h) (by svm_slots_writable) funded
  exact ⟨t, p, (post_view p ⟨0, slot!⟩ receipt (svm_codec InsReceipt) (Nat.le_of_eq size.symm)).trans
    q.1⟩

end Cancellation

local macro "rslot!" : term => `(by simp [requestMetas])
local notation "σ" S:max => TxSlotBundle.sPre (LocalTxSetup.slots S)
local notation "dp" S:max i:max => AccountView.dataPtr (TxSlotBundle.slotPtr (LocalTxSetup.slots S) i)
local notation "RM" => requestMetas pool receipt owner mkt

local notation "rs" => Scope.mk pid (requestMetas pool receipt owner mkt) sg
local notation "rc" => requestContract c pool receipt owner mkt ix

private theorem request_forward (S : LocalTxSetup c RM sg ix pid)
    (R : RequestReady c pid pool receipt owner mkt ix) (auth : owner ∈ sg) (idle : (recOf c receipt).pending = 0) :
    TxExecution (dirtyData S.slots [⟨1, rslot!⟩]) (InsuranceModule.dispatch ACC_MEM_LO) S.slots.sPre fun _ t =>
      InsReceipt.read t (S.slots.dataPtr 1) = requested c pool mkt ix (recOf c receipt) ∧
      Contract.Encodes c rs ((rc).apply c.acctOrEmpty) t := by
  have f0 := S.facts 0 rslot!
  have f1 := S.facts 1 rslot!
  have f2 := S.facts 2 rslot!
  have f3 := S.facts 3 rslot!
  have a0 := S.acct_eq ⟨0, rslot!⟩ pool
  have a1 := S.acct_eq ⟨1, rslot!⟩ receipt
  have a3 := S.acct_eq ⟨3, rslot!⟩ mkt
  have z0 : InsPool.size.toNat ≤ (S.slots.acct ⟨0, rslot!⟩).data.size := a0 ▸ R.poolSize
  have z1 : (S.slots.acct ⟨1, rslot!⟩).data.size = InsReceipt.size.toNat := (congrArg (·.data.size) a1).trans R.recSize
  have z3 : Market.size.toNat ≤ (S.slots.acct ⟨3, rslot!⟩).data.size := a3 ▸ R.mktSize
  have eP : InsPool.read S.slots.sPre (AccountView.dataPtr (S.slots.slotPtr 0)) = poolOf c pool :=
    pre_view S ⟨0, rslot!⟩ pool (svm_codec InsPool) R.poolSize
  have eR : InsReceipt.read S.slots.sPre (AccountView.dataPtr (S.slots.slotPtr 1)) = recOf c receipt :=
    pre_view S ⟨1, rslot!⟩ receipt (svm_codec InsReceipt) (Nat.le_of_eq R.recSize.symm)
  have eM : Market.read S.slots.sPre (AccountView.dataPtr (S.slots.slotPtr 3)) = mktOf c mkt :=
    pre_view S ⟨3, rslot!⟩ mkt (svm_codec Market) R.mktSize
  have eReq : S.slots.sPre.readU64 ((TxBuilderAuto.ixSlice S.slots).ptr + ixShares) = ixReq ix :=
    S.ixWord ixShares R.len
  have packet : 0 < ix.size := Nat.lt_of_lt_of_le (by decide) R.len
  have h4 : 4 ≤ S.slots.specs.length := Nat.le_of_eq (txAccSpecs_length c RM sg).symm
  have ticket : ExitInput (σ S) S.slots.progIdPtr (S.slots.slotPtr 0) (S.slots.slotPtr 1) (S.slots.slotPtr 2)
      InsRecOff.size MAGIC_INS_RECPT InsRecOff.pool InsRecOff.owner :=
    ⟨bne_iff_ne.mpr (f2.signer_ne auth),
      ⟨f1.owned (a1 ▸ R.recOwn), f1.dataLen.trans (congrArg UInt64.ofNat z1), (congrArg InsReceipt.magic eR).trans
        R.recMagic⟩, ((congrArg InsReceipt.pool eR).trans R.bound).trans f0.key.symm,
      ((congrArg InsReceipt.owner eR).trans R.mine).trans f2.key.symm⟩
  have pm : readPubkey (σ S) (AccountView.keyPtr (S.slots.slotPtr 3)) =
      readPubkey (σ S) ((dp S 0) + InsPoolOff.market) :=
    f3.key.trans ((congrArg InsPool.market eP).trans R.market).symm
  have live : liveMkt (σ S) (S.slots.slotPtr 3) ((dp S 0) + InsPoolOff.percolatorProg)
      ((dp S 0) + InsPoolOff.marketId) = true := by
    have o : readPubkey (σ S) (AccountView.ownerPtr (S.slots.slotPtr 3)) =
        readPubkey (σ S) ((dp S 0) + InsPoolOff.percolatorProg) :=
      (f3.owner.trans ((congrArg ChainAcct.owner a3).trans R.mktOwn)).trans (congrArg InsPool.core eP).symm
    have m : (σ S).readU32 ((dp S 3) + MktOff.magic) = MAGIC_MARKET := (congrArg Market.magic eM).trans R.mktMagic
    have i : (σ S).readU64 ((dp S 3) + MktOff.marketId) = (σ S).readU64 ((dp S 0) + InsPoolOff.marketId) :=
      ((congrArg Market.marketId eM).trans R.mktId).trans (congrArg InsPool.marketId eP).symm
    unfold liveMkt
    rw [o, m, i, len_ge f3 z3, decide_eq_true rfl, beq_self_eq_true, beq_self_eq_true]
    rfl
  have len : decide ((TxBuilderAuto.ixSlice S.slots).len ≥ 9) = true :=
    decide_eq_true (UInt64.le_iff_toNat_le.mpr (S.ixLen ▸ R.len))
  have tg : (σ S).readU8 (TxBuilderAuto.ixSlice S.slots).ptr = 4 :=
    ((congrArg _ (u64_add_0 _).symm).trans (S.ixByte 0 packet)).trans R.tag
  refine Contract.execute_words (s := rs) (b := S.slots) (i := ⟨1, rslot!⟩)
    (fields := requestFields (requested c pool mkt ix (recOf c receipt))) (fun _ => rfl) ?_ ?_
  · change Contract.Fits (c.acctOrEmpty receipt).data.size _
    rw [R.recSize]
    simp [Contract.Fits, requestFields, queueFields]
    decide
  exact request_exec (h1 := rslot!) R idle S.slots.validInput h4 len tg (fun k hk => S.slots.hNonDup ⟨k, hk⟩ rfl)
    (fun i hi => List.mem_singleton.mp hi ▸ S.writableSlot (S.metaWritable ⟨1, rslot!⟩ rfl))
    (S.room (by decide)) (stack_aligned S) (f0.owned (a0 ▸ R.poolOwn)) (len_ge f0 z0)
    (bne_iff_ne.mpr (f1.writable_ne (S.metaWritable ⟨1, rslot!⟩ rfl))) ticket pm live
    (f1.spanValid (Nat.le_of_eq z1.symm)) rfl eP eR eM eReq

theorem validate_request (S : LocalTxSetup c RM sg ix pid) (R : RequestReady c pid pool receipt owner mkt ix) :
    (rc).Validates (fun _ _ => False) rs c (InsuranceModule.dispatch ACC_MEM_LO (σ S)) := by
  refine Contract.Validates.of_runs (fun t success => (request_enabled R).mpr ?_) fun ok => ?_
  · have packet : 0 < ix.size := Nat.lt_of_lt_of_le (by decide) R.len
    have op : OpcodeInput 4 ACC_MEM_LO (σ S) := ⟨_, _, _, _, S.slots.validInput.parseIxOnly_valid,
      Nat.le_trans packet (Nat.le_of_eq S.ixLen.symm),
      ((congrArg _ (u64_add_0 _).symm).trans (S.ixByte 0 packet)).trans R.tag⟩
    have h4 : 4 ≤ S.slots.specs.length := Nat.le_of_eq (txAccSpecs_length c RM sg).symm
    have size : InsPool.size.toNat ≤ (S.slots.acct ⟨0, rslot!⟩).data.size := S.acct_eq ⟨0, rslot!⟩ pool ▸ R.poolSize
    have pk := peek_kind S.slots.validInput (Nat.le_trans (by decide) h4) (len_ge (S.facts 0 rslot!) size)
    have room := S.room (k := 49) (by decide)
    obtain ⟨_, _, _, _, _, _, parsed, auth, idle, _⟩ :=
      AbstractInsuranceSpecs.compiled_requestWithdraw_live_binds_marketId room.1 room.2 pk
        ((dispatch_eq_of_opcode op).symm.trans success)
    rw [(strict4 S.slots.validInput h4 (fun k hk => S.slots.hNonDup ⟨k, hk⟩ rfl) PErr.aliasedAccounts).run] at parsed
    cases parsed
    have pre := pre_view S ⟨1, rslot!⟩ receipt (svm_codec InsReceipt) (Nat.le_of_eq R.recSize.symm)
    exact ⟨(S.facts 2 rslot!).signer.mp auth, (congrArg InsReceipt.pending pre.symm).trans idle⟩
  · obtain ⟨auth, idle⟩ := (request_enabled R).mp ok
    obtain ⟨⟨⟩, _, cert, _, bytes⟩ := request_forward S R auth idle
    exact ⟨_, cert.run, bytes⟩

theorem request_refines (S : LocalTxSetup c RM sg ix pid) (R : RequestReady c pid pool receipt owner mkt ix) :
    (rc).Outcome (fun _ _ => False) rs c (Contract.succeeded (InsuranceModule.dispatch ACC_MEM_LO (σ S)))
      (executeChainTxn c pid InsuranceModule.dispatch RM sg ix).accts :=
  Contract.refines (prog := InsuranceModule.dispatch) (ix := ix) (validate_request S R)

/-- **RequestWithdraw liveness** (insurance and buffer pools): for the receipt owner with no pending request and
    `0 < req ≤ shares`, compiled `dispatch` commits the request, its request slot, unlock slot and exit cap. -/
theorem ins_buf_request_withdraw_exists (S : LocalTxSetup c RM sg ix pid) (signed : P.Signed sg) (auth : owner ∈ sg)
    (funded : Funded c RM)
    (R : RequestReady c pid pool receipt owner mkt ix) (idle : (recOf c receipt).pending = 0) :
    ∃ t, ExitStep P pid InsuranceModule.dispatch S [⟨1, rslot!⟩] t ∧
      recOf (commitTx c RM sg t) receipt = requested c pool mkt ix (recOf c receipt) := by
  obtain ⟨t, p, q⟩ := exists_exit_step_of_txExecution (P := P) S signed (W := dirtyData S.slots [⟨1, rslot!⟩])
    (request_forward S R auth idle) (fun _ h => h) (by svm_slots_writable) funded
  exact ⟨t, p, (post_view p ⟨1, rslot!⟩ receipt (svm_codec InsReceipt) (Nat.le_of_eq R.recSize.symm)).trans q.1⟩

/-- **A queued request matures by waiting**: the request's `ExitStep`, then a slot advance of `withdrawDelaySlots`
    (a legal wait), leaves the pending shares at an unlock slot the clock has reached (`Withdraw`'s timer gate). -/
theorem ins_buf_request_matures_after_delay (S : LocalTxSetup c RM sg ix pid) (signed : P.Signed sg) (auth : owner ∈ sg)
    (funded : Funded c RM)
    (R : RequestReady c pid pool receipt owner mkt ix) (idle : (recOf c receipt).pending = 0) :
    ∃ t c', ExitStep P pid InsuranceModule.dispatch S [⟨1, rslot!⟩] t ∧
      c' = advanceSlot (commitTx c RM sg t) (c.slot + (poolOf c pool).delay) ∧ c.slot.toNat ≤ c'.slot.toNat ∧
      recOf c' receipt = requested c pool mkt ix (recOf c receipt) ∧
      0 < (recOf c' receipt).pending ∧ (recOf c' receipt).unlock ≤ c'.slot := by
  obtain ⟨t, p, q⟩ := ins_buf_request_withdraw_exists (P := P) S signed auth funded R idle
  have q' : recOf (advanceSlot (commitTx c RM sg t) (c.slot + (poolOf c pool).delay)) receipt =
      requested c pool mkt ix (recOf c receipt) := q
  exact ⟨t, _, p, rfl, wait_of_delay R.slotFit, q', q' ▸ R.pos, q' ▸ UInt64.le_refl _⟩

/-- **Cancel and re-request liveness** (`S99`): whatever request is pending, the receipt owner's `CancelWithdraw`
    commits and clears it (`ExitStep` at `S₁`), after which a fresh `RequestWithdraw` commits from the cancelled
    chain in the same slot (`ExitStep` at the transported setup `S₂'`). -/
theorem ins_buf_cancel_and_rerequest_exists {ix₁ : ByteArray}
    (S₁ : LocalTxSetup c (cancelMetas receipt owner) sg ix₁ pid) (S₂ : LocalTxSetup c RM sg ix pid)
    (fc : Funded c (cancelMetas receipt owner)) (fr : Funded c RM)
    (signed : P.Signed sg) (auth : owner ∈ sg) (tag : byteArrayRead ix₁ 0 = 5)
    (R : RequestReady c pid pool receipt owner mkt ix) :
    ∃ t₁ t₂, ExitStep P pid InsuranceModule.dispatch S₁ [⟨0, slot!⟩] t₁ ∧
      ∃ S₂' : LocalTxSetup (commitTx c (cancelMetas receipt owner) sg t₁) RM sg ix pid,
        ExitStep P pid InsuranceModule.dispatch S₂' [⟨1, rslot!⟩] t₂ ∧
        recOf (commitTx (commitTx c (cancelMetas receipt owner) sg t₁) RM sg t₂) receipt =
          requested c pool mkt ix { recOf c receipt with
            pending := 0, unlock := 0, requestSlot := 0, exitCap := 0, startSlot := c.slot } := by
  obtain ⟨t₁, p₁, q₁⟩ := ins_buf_cancel_exists (P := P) S₁ signed fc auth tag R.recOwn R.recSize R.recMagic R.mine
  have nP : pool ≠ receipt := S₂.key_ne (i := ⟨0, rslot!⟩) (j := ⟨1, rslot!⟩) (Fin.ne_of_val_ne Nat.zero_ne_one)
  have nM : mkt ≠ receipt :=
    S₂.key_ne (i := ⟨3, rslot!⟩) (j := ⟨1, rslot!⟩) (Fin.ne_of_val_ne (by decide : (3 : Nat) ≠ 1))
  have vP := p₁.view pool fun h => nP (List.mem_singleton.mp h)
  have vM := p₁.view mkt fun h => nM (List.mem_singleton.mp h)
  have sh := p₁.shape receipt
  have R₁ : RequestReady (commitTx c (cancelMetas receipt owner) sg t₁) pid pool receipt owner mkt ix := by
    cases R
    constructor
    all_goals try simp only [poolOf, mktOf, vP, vM, q₁, sh.owner, sh.size]
    all_goals assumption
  obtain ⟨t₂, p₂, q₂⟩ := ins_buf_request_withdraw_exists (P := P) (p₁.chain.setup S₂) signed auth
    (fr.after p₁.toLocalStepPost) R₁ (by rw [q₁])
  refine ⟨t₁, t₂, p₁, _, p₂, q₂.trans ?_⟩
  rw [q₁]
  unfold requested poolOf mktOf
  rw [vP, vM]
  rfl

open Lean Elab Command in
#eval show CommandElabM Unit from
  liftTermElabM (LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.PromiseInsBufDelayedExitFwd.")

end Percolator.Verify.PromiseInsBufDelayedExitFwd
