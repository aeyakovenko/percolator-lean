/-
  Percolator.Verify.PromiseVaultDelayedExitFwd (#200 G3, #203)
  Compiled forward liveness of the `PercolatorVault` exit queue over any chain and `LocalTxSetup`, as committed
  `ConstructiveExitAuto.ExitStep`s of `PercolatorVault.dispatch`, built on `PromiseDelayedExitFwdKit`. Account bytes
  are read through the typed views `PvVault` / `PvRec` / `PortfolioHeader` and the handlers' own `PvOff` / `PvRecOff` /
  `PflOff` accessors, and each postcondition is one record equation on the receipt and one on the vault:
    1. `vault_request_withdraw_exists`: `RequestWithdrawVault` on an OPEN vault portfolio (any legs, any `totalIm`, any
       trailing markets) queues the request and snapshots the exit cap `floor(req * (capital + totalLockedMm) /
       totalShares)`, the most the delayed withdrawal can pay for those shares.
    2. `vault_request_matures_after_delay`: that step, then a wait of the delay, opens `WithdrawVault`'s timer gate.
    3. `vault_cancel_withdraw_exists` (`S99`) and `vault_cancel_and_rerequest_exists`: cancel, then a fresh request.
  `PortfolioReady` records account facts for each active nonflat leg and the sum of active positive PnL.
  `reqFresh_of_ready` runs the scan from those facts. Cancellation preserves them by the account frame.
  A positive payout requires Core's collateral CPI, which the default handler rejects. The backward theorem
  `PromiseCompBackwardSafety.handleWithdrawVault_payout_le_spot_equity` bounds any successful payout.
-/
import Percolator.PercolatorVault
import Percolator.Verify.TypedEwmaAndOcoSpecs
import Percolator.Verify.PromiseDelayedExitFwdKit

import Percolator.Verify.PromiseCoreKernelFwd
import Percolator.Verify.PromiseCoreKernelFootprints
import LeanSVM.Verify.MonadPres

namespace Percolator.Verify.PromiseVaultDelayedExitFwd
open LeanSVM LeanSVM.Verify MathSpecs TxCommitFrame
open LeanSVM.Verify.ConstructiveChainAuto LeanSVM.Verify.ConstructiveExitAuto
open Percolator.PercolatorVault Percolator.Verify.PromiseDelayedExitFwdKit
/-- Typed view of the `PercolatorVault` fields the exit queue reads (`PvOff`). -/
svm_struct PvVault where
  | magic : u32 @ 0
  | percProg : pubkey @ 8
  | portfolio : pubkey @ 72
  | totalShares : u64 @ 152
  | delay : u64 @ 264
  | totalPending : u64 @ 296
/-- Typed view of the `VaultReceipt` account (`PvRecOff`). -/
svm_struct PvRec where
  | magic : u32 @ 0
  | vault : pubkey @ 8
  | owner : pubkey @ 40
  | shares : u64 @ 72
  | lastDeposit : u64 @ 80
  | pending : u64 @ 88
  | unlock : u64 @ 96
  | startSlot : u64 @ 104
  | requestSlot : u64 @ 112
  | exitCap : u64 @ 120
  | minShares : u64 @ 128
  | cum : u64 @ 136
  | lastAccrual : u64 @ 144
view_write wr_total PvVault.read PvVault.size PvOff.totalPendingShares totalPending PvVault.set_totalPending_succeeds
view_write wr_pending PvRec.read PvRec.size PvRecOff.pendingWithdrawShares pending PvRec.set_pending_succeeds
view_write wr_unlock PvRec.read PvRec.size PvRecOff.withdrawUnlockSlot unlock PvRec.set_unlock_succeeds
view_write wr_start PvRec.read PvRec.size PvRecOff.startSlot startSlot PvRec.set_startSlot_succeeds
view_write wr_request PvRec.read PvRec.size PvRecOff.withdrawRequestSlot requestSlot PvRec.set_requestSlot_succeeds
view_write wr_cap PvRec.read PvRec.size PvRecOff.exitCapPayout exitCap PvRec.set_exitCap_succeeds
view_write wr_cum PvRec.read PvRec.size PvRecOff.cumShareSlots cum PvRec.set_cum_succeeds
view_write wr_last PvRec.read PvRec.size PvRecOff.lastAccrualSlot lastAccrual PvRec.set_lastAccrual_succeeds
variable {P : AgavePolicy} {pid vault receipt owner pfl perc : Pubkey} {ow : Bool} {tail mkts ms : List TxAccMeta}
  {c : Chain} {ix : ByteArray} {sg : List Pubkey}
/-- Exit-queue accounts: `vault (W)`, `receipt (W)`, `owner (S, writable iff `ow`)`, then the handler's tail. -/
def exitMetas (vault receipt owner : Pubkey) (ow : Bool) (tail : List TxAccMeta) : List TxAccMeta :=
  ⟨vault, true⟩ :: ⟨receipt, true⟩ :: ⟨owner, ow⟩ :: tail
local macro "slot!" : term => `(by simp [exitMetas])
local notation "σ" S:max => TxSlotBundle.sPre (LocalTxSetup.slots S)
local notation "sp" S:max i:max => TxSlotBundle.slotPtr (LocalTxSetup.slots S) i
local notation "pd" S:max i:max => AccountView.dataPtr (TxSlotBundle.slotPtr (LocalTxSetup.slots S) i)
local notation "vd" S:max => AccountView.dataPtr (TxSlotBundle.slotPtr (LocalTxSetup.slots S) 0)
local notation "rd" S:max => AccountView.dataPtr (TxSlotBundle.slotPtr (LocalTxSetup.slots S) 1)
/-- `RequestWithdrawVault` accounts: the exit-queue head, the vault portfolio, Core, then the legs' markets. -/
local notation "RM" => exitMetas vault receipt owner false (TxAccMeta.mk pfl false :: TxAccMeta.mk perc false :: mkts)
/-- The slots an exit-queue transaction writes: vault and receipt. -/
abbrev exitD {vault receipt owner : Pubkey} {ow : Bool} {tail : List TxAccMeta} :
    List (Fin (exitMetas vault receipt owner ow tail).length) := [⟨0, slot!⟩, ⟨1, slot!⟩]
/-- The decoded vault, receipt and portfolio header of an account. -/
abbrev vaultOf (c : Chain) (k : Pubkey) : PvVault := PvVault.readBytes (c.acctOrEmpty k).data
abbrev recOf (c : Chain) (k : Pubkey) : PvRec := PvRec.readBytes (c.acctOrEmpty k).data
abbrev pflOf (c : Chain) (k : Pubkey) : PortfolioHeader := PortfolioHeader.readBytes (c.acctOrEmpty k).data
/-- An initialized vault and a live receipt of `owner` on it, both owned by the vault program. -/
structure Bound (pid vault receipt owner : Pubkey) (c : Chain) : Prop where
  vOwner : (c.acctOrEmpty vault).owner = pid
  vSize : (c.acctOrEmpty vault).data.size = PvVault.size.toNat
  vMagic : (vaultOf c vault).magic = MAGIC_PVAULT
  rOwner : (c.acctOrEmpty receipt).owner = pid
  rSize : (c.acctOrEmpty receipt).data.size = PvRec.size.toNat
  rMagic : (recOf c receipt).magic = MAGIC_PVREC
  rVault : (recOf c receipt).vault = vault
  rMine : (recOf c receipt).owner = owner
/-- The vault's pinned portfolio on chain data: owned by the Core program `perc` the vault names, initialized, with a
    realized equity that fits. Its legs, `totalIm` and unclaimed PnL are unconstrained: the portfolio may be open. -/
structure Pinned (vault pfl perc : Pubkey) (c : Chain) : Prop where
  percKey : (vaultOf c vault).percProg = perc
  pflKey : (vaultOf c vault).portfolio = pfl
  owner : (c.acctOrEmpty pfl).owner = perc
  size : (c.acctOrEmpty pfl).data.size = PflOff.size.toNat
  magic : (pflOf c pfl).magic = MAGIC_PORTFOLIO
  fits : (pflOf c pfl).capital.toNat + (pflOf c pfl).totalLockedMm.toNat < 2 ^ 64
/-- Realized equity a queued exit is priced at: free `capital` plus the legs' `totalLockedMm`. -/
def equity (h : PortfolioHeader) : UInt64 := h.capital + h.totalLockedMm
/-- The receipt after `accruePvReceipt` at `slot`: active share-slots accrued and the accrual slot stamped. -/
def accrued (r : PvRec) (slot : UInt64) : PvRec :=
  { r with
    cum := PercolatorVault.satAdd64 r.cum (PercolatorVault.satMul64
      (if r.shares ≥ r.pending then r.shares - r.pending else 0)
      (if slot > r.lastAccrual then slot - r.lastAccrual else 0)),
    lastAccrual := slot }
/-- The receipt after a queued request of `ix`'s shares at `c`'s slot, vault and portfolio equity. -/
def requested (c : Chain) (vault pfl : Pubkey) (ix : ByteArray) (r : PvRec) : PvRec :=
  { accrued r c.slot with
    pending := ixReq ix, requestSlot := c.slot, unlock := c.slot + (vaultOf c vault).delay,
    exitCap := UInt64.ofNat (floorMulDiv (ixReq ix).toNat (equity (pflOf c pfl)).toNat
      (vaultOf c vault).totalShares.toNat) }
/-- The receipt after a cancel at `slot`: the request cleared and the risk clock restarted. -/
def cancelled (r : PvRec) (slot : UInt64) : PvRec :=
  { accrued r slot with pending := 0, requestSlot := 0, unlock := 0, exitCap := 0, startSlot := slot }
/-- The account cursor steps from slot `i` to slot `j` at state `s`. -/
abbrev Cur (S : LocalTxSetup c ms sg ix pid) (s : SvmState) (i j : Nat) :=
  TxForward.TxExecState (fun _ => False) (AccountView.nextCursor (sp S i)) s (sp S j) s
/-- The serialized header of a slot is a valid span. -/
theorem hdrSpan {n k : Nat} {hk : k < n} {b : TxSlotBundle c ms sg ix pid n} (f : SlotFacts b k hk) :
    SpanValid (b.slotPtr k) ABI.accDataOffset := by
  have ⟨hf, ha⟩ : _ ∧ _ := ⟨f.fits, f.above⟩
  change _ ≤ _ ∧ _ + 88 < _
  omega
/-- The trailing-market cursor `RequestWithdrawVault` takes after its clock read: the slot after `percProg` when
    markets follow (`k > 0`), else `0`. -/
theorem fwd_mktStart (S : LocalTxSetup c ms sg ix pid) {i : Nat} (hi : i < ms.length) {w : SvmState}
    (acc : MemStackOr (σ S) w (fun _ => False)) (k : UInt64) :
    TxForward.TxExecState (fun _ => False) (if k > 0 then AccountView.nextCursor (sp S i) else pure 0) w
      (if k > 0 then sp S (i + 1) else 0) w := by
  have f := S.facts i hi
  have run := S.slots.nextCursor_at hi
  have e1 := u64_add_0 (sp S i) ▸ acc.readU8_outside (hdrSpan f) (off := 0) (by decide) (fun h => h)
  have e2 := acc.readU64_outside (hdrSpan f) (off := ABI.accDataLenOffset) (by decide) (fun _ _ h => h)
  split
  · apply TxForward.fwd_of_eq
    unfold AccountView.nextCursor at run ⊢
    by_cases hm : ((σ S).readU8 (sp S i) == ABI.nonDupMarker) = true
    · simp only [Bind.bind, SolanaM.bind, rawLoadU8, e1, hm, ↓reduceIte, rawLoadU64, e2] at run ⊢
      injection run with h1
      exact h1 ▸ rfl
    · simp only [Bind.bind, SolanaM.bind, rawLoadU8, e1, hm] at run ⊢
      injection run with h1
      exact h1 ▸ rfl
  · exact TxForward.fwd_pure w 0
variable (S : LocalTxSetup c (exitMetas vault receipt owner ow tail) [owner] ix pid)
/-- Serialized-state facts every exit-queue handler checks on `vault`, `receipt` and `owner`, with both typed
    views. `svm_fwd_step` reads them from the context: `i0`/`i1` are never named, yet its dirty-span search times
    out without them. -/
structure Entry : Prop where
  rW : ((σ S).readU8 (sp S 1 + ABI.accIsWritableOffset) != 0) = true
  vW : ((σ S).readU8 (sp S 0 + ABI.accIsWritableOffset) != 0) = true
  oS : ((σ S).readU8 (sp S 2 + ABI.accIsSignerOffset) != 0) = true
  vO : readPubkey (σ S) (AccountView.ownerPtr (sp S 0)) = readPubkey (σ S) S.slots.progIdPtr
  rO : readPubkey (σ S) (AccountView.ownerPtr (sp S 1)) = readPubkey (σ S) S.slots.progIdPtr
  vL : ((σ S).readU64 (sp S 0 + ABI.accDataLenOffset) == PvOff.size) = true
  rL : ((σ S).readU64 (sp S 1 + ABI.accDataLenOffset) == PvRecOff.size) = true
  vM : ((σ S).readU32 (vd S + PvOff.magic) == MAGIC_PVAULT) = true
  rM : ((σ S).readU32 (rd S + PvRecOff.magic) == MAGIC_PVREC) = true
  rV : decide (readPubkey (σ S) (rd S + PvRecOff.vault) = readPubkey (σ S) (AccountView.keyPtr (sp S 0))) = true
  rK : decide (readPubkey (σ S) (rd S + PvRecOff.owner) = readPubkey (σ S) (AccountView.keyPtr (sp S 2))) = true
  vSpan : SpanValid (vd S) PvVault.size
  rSpan : SpanValid (rd S) PvRec.size
  i0 : 0 < (exitMetas vault receipt owner ow tail).length
  i1 : 1 < (exitMetas vault receipt owner ow tail).length
  room : StackRoom (σ S) 41
  align : (σ S).stackSp.toNat % 8 = 0
  cross : ∀ x, inSpan (rd S) PvRec.size x → ¬ inSpan (vd S) PvVault.size x
  vPad : ∀ off : UInt64, off.toNat + 8 ≤ PvVault.size.toNat → ∀ x, inSpan (vd S + off) 8 x → dirtyData S.slots exitD x
  pad : ∀ off : UInt64, off.toNat + 8 ≤ PvRec.size.toNat → ∀ x, inSpan (rd S + off) 8 x → dirtyData S.slots exitD x
  eV : PvVault.read (σ S) (vd S) = vaultOf c vault
  eR : PvRec.read (σ S) (rd S) = recOf c receipt
/-- The guard facts hold on any bound receipt. -/
theorem entry (R : Bound pid vault receipt owner c) : Entry S := by
  have ⟨fv, fr, fo⟩ : _ ∧ _ ∧ _ := ⟨S.facts 0 slot!, S.facts 1 slot!, S.facts 2 slot!⟩
  have ⟨vfit, rfit⟩ : PvVault.size.toNat ≤ (S.slots.acct ⟨0, slot!⟩).data.size ∧
      PvRec.size.toNat ≤ (S.slots.acct ⟨1, slot!⟩).data.size := ⟨Nat.le_of_eq R.vSize.symm, Nat.le_of_eq R.rSize.symm⟩
  have eV := pre_view S ⟨0, slot!⟩ vault (svm_codec PvVault) vfit
  have eR := pre_view S ⟨1, slot!⟩ receipt (svm_codec PvRec) rfit
  have d : spansDisjoint (rd S + 0) PvRec.size (vd S + 0) PvVault.size := S.dataDisjoint (i := ⟨1, slot!⟩)
    (j := ⟨0, slot!⟩) (Fin.ne_of_val_ne Nat.one_ne_zero) (Nat.le_trans rfit (Nat.le_add_right _ _))
    (Nat.le_trans vfit (Nat.le_add_right _ _))
  rw [u64_add_0, u64_add_0] at d
  exact ⟨bne_iff_ne.mpr (fr.writable_ne (S.metaWritable ⟨1, slot!⟩ rfl)),
    bne_iff_ne.mpr (fv.writable_ne (S.metaWritable ⟨0, slot!⟩ rfl)),
    bne_iff_ne.mpr (fo.signer_ne (List.mem_singleton_self _)), fv.owned R.vOwner, fr.owned R.rOwner,
    beq_iff_eq.mpr (fv.dataLen.trans (congrArg UInt64.ofNat R.vSize)),
    beq_iff_eq.mpr (fr.dataLen.trans (congrArg UInt64.ofNat R.rSize)),
    beq_iff_eq.mpr ((congrArg PvVault.magic eV).trans R.vMagic),
    beq_iff_eq.mpr ((congrArg PvRec.magic eR).trans R.rMagic),
    decide_eq_true (((congrArg PvRec.vault eR).trans R.rVault).trans fv.key.symm),
    decide_eq_true (((congrArg PvRec.owner eR).trans R.rMine).trans fo.key.symm),
    fv.spanValid vfit, fr.spanValid rfit, slot!, slot!, S.room (by decide), stack_aligned S,
    fun _ => not_inSpan_of_spansDisjoint (spansDisjoint_symm d),
    fun off h _ => WireAuto.in_dirtyData_padded (i := ⟨0, slot!⟩) (by simp) rfl (Nat.le_trans h (Nat.le_trans vfit
      (Nat.le_add_right _ _))), fun off h _ => WireAuto.in_dirtyData_padded (i := ⟨1, slot!⟩) (by simp) rfl
      (Nat.le_trans h (Nat.le_trans rfit (Nat.le_add_right _ _))), eV, eR⟩
variable {S}
/-- A write inside the vault's data keeps the receipt view. -/
theorem rec_keep (E : Entry S) (s : SvmState) (off v : UInt64) (h : off.toNat + 8 ≤ PvVault.size.toNat) :
    PvRec.read (s.writeU64 (vd S + off) v) (rd S) = PvRec.read s (rd S) :=
  have f := E.vSpan.field_noWrap (off := off) (w := 8) h
  PvRec.read_eq_of_memStackOr E.rSpan (TxForward.fwd_storeU64 (vd S) off v s f.2.1).mem fun x hr hv => E.cross x hr
    ⟨Nat.le_trans (f.1 ▸ Nat.le_add_right _ _) hv.1,
      Nat.lt_of_lt_of_le hv.2 (f.1 ▸ Nat.add_assoc (vd S).toNat off.toNat 8 ▸ Nat.add_le_add_left h _)⟩
/-- A write inside the receipt's data keeps the vault view. -/
theorem vault_keep (E : Entry S) (s : SvmState) (off v : UInt64) (h : off.toNat + 8 ≤ PvRec.size.toNat) :
    PvVault.read (s.writeU64 (rd S + off) v) (vd S) = PvVault.read s (vd S) :=
  have f := E.rSpan.field_noWrap (off := off) (w := 8) h
  PvVault.read_eq_of_memStackOr E.vSpan (TxForward.fwd_storeU64 (rd S) off v s f.2.1).mem fun x hv hr => E.cross x
    ⟨Nat.le_trans (f.1 ▸ Nat.le_add_right _ _) hr.1,
      Nat.lt_of_lt_of_le hr.2 (f.1 ▸ Nat.add_assoc (rd S).toNat off.toNat 8 ▸ Nat.add_le_add_left h _)⟩ hv
variable (S)
/-- `dispatch` on a serialized transaction runs the queue handler its opcode byte selects. -/
theorem dispatch_sel {ms : List TxAccMeta} (S : LocalTxSetup c ms sg ix pid) (packet : 0 < ix.size) :
    (byteArrayRead ix 0 = 5 → PercolatorVault.dispatch ACC_MEM_LO (σ S) =
      handleRequestWithdrawVault ACC_MEM_LO (σ S)) ∧
    (byteArrayRead ix 0 = 6 → PercolatorVault.dispatch ACC_MEM_LO (σ S) =
      handleCancelWithdrawVault ACC_MEM_LO (σ S)) := by
  have len : decide ((TxBuilderAuto.ixSlice S.slots).len ≥ 1) = true :=
    decide_eq_true (UInt64.le_iff_toNat_le.mpr (S.ixLen ▸ packet))
  have byte : (σ S).readU8 ((TxBuilderAuto.ixSlice S.slots).ptr + 0) = byteArrayRead ix 0 := S.ixByte 0 packet
  unfold PercolatorVault.dispatch
  simp only [Bind.bind, SolanaM.bind, TxBuilderAuto.parseIxOnly_ok S.slots, SolanaM.require, len, loadU8, rawLoadU8,
    ↓reduceIte, SolanaM.pure, byte]
  refine ⟨fun tag => ?_, fun tag => ?_⟩
  all_goals
    rw [tag]
    rfl
/-- Commit a handler run over the vault and receipt data as an `ExitStep` of `dispatch`. -/
theorem commitStep {h : Ptr → SolanaM Unit} {Q : SvmState → Prop} (signed : P.Signed [owner])
    (sel : PercolatorVault.dispatch ACC_MEM_LO (σ S) = h ACC_MEM_LO (σ S))
    (exec : TxForward.TxExecution (dirtyData S.slots exitD) (h ACC_MEM_LO) (σ S) fun _ t => Q t) :
    ∃ t, ExitStep P pid PercolatorVault.dispatch S exitD t ∧ Q t :=
  let ⟨⟨⟩, t, cert, post⟩ := exec
  ⟨t, ⟨constructive_local_step S signed (sel.trans cert.run) cert.mem (by svm_slots_writable),
    sel.trans cert.run⟩, post⟩
/-- The handlers' 24-byte stack market context `[mktStart, percProg key pointer, nMkts]`, at state `t`. -/
def CtxAt (t : SvmState) (m start key k : UInt64) : Prop :=
  t.readU64 (m + 0) = start ∧ t.readU64 (m + 8) = key ∧ t.readU64 (m + 16) = k
/-- **Fresh legs**, the open-portfolio premise: at this chain state and slot, the handler's own leg scan of the
    portfolio in slot `ip` (freshness `mode`, market context `[start, key, k]` at the stack top) passes from every
    state that differs from the serialized one on the stack only, returns the unclaimed PnL `pnl`, and leaves the
    stack word the payout division needs. `fresh_of_idle` discharges it when no leg is active. -/
def Fresh (S : LocalTxSetup c ms sg ix pid) (ip : Nat) (mode : UInt8) (start key k pnl : UInt64) : Prop :=
  ∀ (t : SvmState) (m : Ptr), MemStackOr (σ S) t (fun _ => False) → t.stackSp = m → CtxAt t m start key k →
    StackRoom t 200 → TxForward.TxExecution (fun _ => False) (scanPvPflPosPnlLoop (pd S ip) m c.slot 0 0 mode) t
      fun r u => r = pnl ∧ StackRoom u 8
/-- The `active` byte of leg `i` of a portfolio account (`PflOff`, `LegOff`). -/
def legActive (i : Nat) : UInt64 := PflOff.headerSize + UInt64.ofNat i * PflOff.legStride + LegOff.active
/-- A portfolio with no active leg scans to its accumulator, at any state. -/
theorem scan_idle {f m slot : UInt64} {mode : UInt8} {t : SvmState}
    (idle : ∀ i : UInt64, i < MAX_LEGS →
      t.readU8 (f + PflOff.headerSize + i * PflOff.legStride + LegOff.active) = 0) :
    ∀ (k : Nat) (i acc : UInt64), i.toNat + k = 8 → scanPvPflPosPnlLoop f m slot i acc mode t = .ok acc t := by
  intro k
  induction k with
  | zero =>
    intro i acc h
    rw [scanPvPflPosPnlLoop, dite_eq_right fun lt => absurd (UInt64.lt_iff_toNat_lt.mp lt) (by
      change ¬ i.toNat < 8
      omega)]
    rfl
  | succ k ih =>
    intro i acc h
    have lt : i < MAX_LEGS := UInt64.lt_iff_toNat_lt.mpr (by
      change i.toNat < 8
      omega)
    have h1 : (1 : UInt64).toNat = 1 := rfl
    have next : (i + 1).toNat + k = 8 := by
      rw [u64_add_toNat_noWrap (h1 ▸ by omega), h1]
      omega
    rw [scanPvPflPosPnlLoop, dite_eq_left lt]
    simp only [Bind.bind, SolanaM.bind, loadU8, rawLoadU8, idle i lt]
    exact ih (i + 1) acc next
/-- **A leg-free portfolio is fresh**, in every mode and under any market context, with no unclaimed PnL. -/
theorem fresh_of_idle (S : LocalTxSetup c ms sg ix pid) {ip : Nat} (hp : ip < ms.length)
    (size : (S.slots.acct ⟨ip, hp⟩).data.size = PflOff.size.toNat)
    (idle : ∀ i : Fin MAX_LEGS.toNat, byteArrayRead (S.slots.acct ⟨ip, hp⟩).data (legActive i).toNat = 0)
    (mode : UInt8) (start key k : UInt64) : Fresh S ip mode start key k 0 := by
  intro t m acc _ _ room
  have fp := S.facts ip hp
  have span := fp.spanValid (w := PflOff.size) (Nat.le_of_eq size.symm)
  refine ⟨0, t, TxForward.fwd_of_eq (scan_idle (fun i lt => ?_) 8 0 0 rfl), rfl, room.mono (by decide)⟩
  have hlt := UInt64.lt_iff_toNat_lt.mp lt
  have e := idle ⟨i.toNat, hlt⟩
  have b := (by decide : ∀ j : Fin MAX_LEGS.toNat, (legActive j).toNat + 1 ≤ PflOff.size.toNat) ⟨i.toNat, hlt⟩
  simp only [legActive, UInt64.ofNat_toNat] at e b
  rw [show pd S ip + PflOff.headerSize + i * PflOff.legStride + LegOff.active =
    pd S ip + (PflOff.headerSize + i * PflOff.legStride + LegOff.active) from by simp only [UInt64.add_assoc],
    acc.readU8_outside span b (fun h => h), fp.readU8 _ (size ▸ b)]
  exact e
/-- **Fresh NAV**: where the vault still pins the portfolio and its legs are `Fresh`, `loadFreshPvNav` returns the
    realized equity `capital + totalLockedMm` (and the NAV with the unclaimed PnL), touching only the stack. -/
theorem fwd_nav {ms : List TxAccMeta} (S : LocalTxSetup c ms sg ix pid) {iv ip iq : Nat} (hv : iv < ms.length)
    (hp : ip < ms.length) (hq : iq < ms.length) (kv : S.slots.key ⟨iv, hv⟩ = vault)
    (kp : S.slots.key ⟨ip, hp⟩ = pfl) (kq : S.slots.key ⟨iq, hq⟩ = perc) (N : Pinned vault pfl perc c)
    (vfit : PvVault.size.toNat ≤ (c.acctOrEmpty vault).data.size) {mode : UInt8} {start key k pnl : UInt64}
    (F : Fresh S ip mode start key k pnl) (navFit : (equity (pflOf c pfl)).toNat + pnl.toNat < 2 ^ 64)
    {t : SvmState} {m : Ptr} (acc : MemStackOr (σ S) t (fun _ => False)) (top : t.stackSp = m)
    (ctx : CtxAt t m start key k) (room : StackRoom t 200) :
    TxForward.TxExecution (fun _ => False) (loadFreshPvNav (pd S iv) (sp S ip) (sp S iq) m c.slot mode) t
      fun r u => r = (equity (pflOf c pfl), equity (pflOf c pfl) + pnl) ∧ StackRoom u 8 := by
  subst kv kp kq
  have ⟨fv, fp, fq⟩ : _ ∧ _ ∧ _ := ⟨S.facts iv hv, S.facts ip hp, S.facts iq hq⟩
  have pfit : PortfolioHeader.size.toNat ≤ (S.slots.acct ⟨ip, hp⟩).data.size :=
    Nat.le_trans (by decide) (Nat.le_of_eq N.size.symm)
  have eV := pre_view S ⟨iv, hv⟩ _ (svm_codec PvVault) vfit
  have eP := pre_view S ⟨ip, hp⟩ _ (svm_codec PortfolioHeader) pfit
  have pSpan := fp.spanValid pfit
  have keyT : decide (readPubkey t (AccountView.keyPtr (sp S ip)) = readPubkey t (pd S iv + PvOff.vaultPortfolio)) =
      true := decide_eq_true (((acc.readPubkey_outside (hdrSpan fp) (off := ABI.accKeyOffset) (by decide)
    fun _ _ h => h).trans fp.key).trans (((acc.readPubkey_outside (fv.spanValid vfit) (off := PvOff.vaultPortfolio)
    (by decide) fun _ _ h => h).trans ((congrArg PvVault.portfolio eV).trans N.pflKey)).symm))
  have ownT : decide (readPubkey t (AccountView.ownerPtr (sp S ip)) = readPubkey t (AccountView.keyPtr (sp S iq))) =
      true := decide_eq_true (((acc.readPubkey_outside (hdrSpan fp) (off := ABI.accOwnerOffset) (by decide)
    fun _ _ h => h).trans (fp.owner.trans N.owner)).trans ((acc.readPubkey_outside (hdrSpan fq)
    (off := ABI.accKeyOffset) (by decide) fun _ _ h => h).trans fq.key).symm)
  have lenT : (t.readU64 (sp S ip + ABI.accDataLenOffset) == PflOff.size) = true := beq_iff_eq.mpr
    ((acc.readU64_outside (hdrSpan fp) (off := ABI.accDataLenOffset) (by decide) (fun _ _ h => h)).trans
      (fp.dataLen.trans (congrArg UInt64.ofNat N.size)))
  have magT : (t.readU32 (pd S ip + PflOff.magic) == MAGIC_PORTFOLIO) = true := beq_iff_eq.mpr
    ((acc.readU32_outside pSpan (off := PflOff.magic) (by decide) (fun _ _ h => h)).trans
      ((congrArg PortfolioHeader.magic eP).trans N.magic))
  unfold loadFreshPvNav
  show TxForward.TxExecution _ _ _ _
  repeat svm_fwd_step
  svm_fwd_step using [F t m acc top ctx room]
  rename_i pnl' u _ _ hr room8 fS
  subst hr
  have accU := acc.trans_same fS
  have capU := (accU.readU64_outside pSpan (off := PflOff.capital) (by decide) (fun _ _ h => h)).trans
    (congrArg PortfolioHeader.capital eP)
  have lockU := (accU.readU64_outside pSpan (off := PflOff.totalLockedMm) (by decide) (fun _ _ h => h)).trans
    (congrArg PortfolioHeader.totalLockedMm eP)
  have ⟨sum, nav⟩ : (u.readU64 (pd S ip + PflOff.capital)).toNat + (u.readU64 (pd S ip + PflOff.totalLockedMm)).toNat <
      2 ^ 64 ∧ (u.readU64 (pd S ip + PflOff.capital) + u.readU64 (pd S ip + PflOff.totalLockedMm)).toNat +
      pnl'.toNat < 2 ^ 64 := ⟨capU ▸ lockU ▸ N.fits, capU ▸ lockU ▸ navFit⟩
  show TxForward.TxExecution _ _ _ _
  iterate 4 svm_fwd_step
  exact ⟨_, u, TxForward.fwd_pure u _, by rw [capU, lockU, equity], room8⟩
/-- `Fresh` as `RequestWithdrawVault` runs the scan: portfolio in slot 3, active-market-strict mode, and the
    market context of the accounts trailing Core (slot 4). -/
abbrev ReqFresh (S : LocalTxSetup c ms sg ix pid) (pnl : UInt64) : Prop :=
  Fresh S 3 2 (if UInt64.ofNat ms.length - 5 > 0 then sp S 5 else 0) (AccountView.keyPtr (sp S 4))
    (UInt64.ofNat ms.length - 5) pnl
section
open SymExec Percolator.Core.Kernels Percolator.Core.Kernels.Specs
open PromiseCoreKernelFwd PromiseCoreKernelFootprints TypedChainComposition

/-- Live maintenance margin and the two checked bounds in its computation. -/
def MarginReady (L : Leg) (M : Market) : Prop :=
  (effNat L M * M.markPrice.toNat + 1000000 - 1) / 1000000 < 2 ^ 64 ∧
  marginReqNat (effNat L M) M.markPrice.toNat M.mmBps.toNat +
    adlDustNat (effNat L M) (oiOf L M).toNat (rawOf L M).toNat < 2 ^ 64 ∧
  L.cachedMm.toNat = newMarginNat L M M.mmBps

/-- Active markets require a current oracle. Every current oracle requires a post-oracle leg. -/
def MarketReady (slot : UInt64) (L : Leg) (M : Market) : Prop :=
  M.magic = MAGIC_MARKET ∧ L.entryK = Specs.kSideOf M L.side ∧
  (M.status = STATUS_ACTIVE → M.lastOracleSlot = slot) ∧
  (M.lastOracleSlot = slot → L.postOracle = 1) ∧ MarginReady L M

def OpenLegReady (c : Chain) (ms : List TxAccMeta) (perc : Pubkey) (L : Leg) : Prop :=
  let a := c.acctOrEmpty L.market
  L.lastRefreshSlot = c.slot ∧ L.bankruptMark = 0 ∧
  (∃ j, ∃ hj : j < ms.length, 5 ≤ j ∧ (ms[j]'hj).key = L.market) ∧
  a.owner = perc ∧ a.data.size = Market.size.toNat ∧ MarketReady c.slot L (Market.readBytes a.data)

/-- The active-leg PnL fits, including flat legs. Only active nonflat legs need a market. -/
def PortfolioReady (c : Chain) (ms : List TxAccMeta) (pfl perc : Pubkey) (pnl : UInt64) : Prop :=
  let a := c.acctOrEmpty pfl
  pnl.toNat = TypedChainComposition.legSum Leg.posPnl a ∧
  ∀ i < 8, let L := legOf a i
           L.active ≠ 0 → L.side ≠ SIDE_FLAT → OpenLegReady c ms perc L

/-- Only the stack below the entry pointer may change. Sequential checks add stack bounds. -/
private structure Cost (s t : SvmState) (n : Nat) : Prop where
  fr : SymFrame (fun _ => False) s t
  step : StackStep s t n
  unix : t.unixTimestamp = s.unixTimestamp
  epoch : t.epoch = s.epoch
private theorem Cost.refl (s : SvmState) (n : Nat) : Cost s s n :=
  ⟨.refl _ _, .refl _ _, rfl, rfl⟩
private theorem Cost.trans {s u t : SvmState} {n k : Nat} (a : Cost s u n) (b : Cost u t k) :
    Cost s t (n + k) :=
  ⟨a.fr.trans_same b.fr, a.step.trans b.step, b.unix.trans a.unix, b.epoch.trans a.epoch⟩
private theorem Cost.of_meta {s t : SvmState} {m : SolanaM UInt64} {v : UInt64} {n : Nat}
    (h : m s = .ok v t) (fr : SymFrame (fun _ => False) s t ∧ StackStep s t n)
    (pm : SvmMetaPres m) : Cost s t n :=
  ⟨fr.1, fr.2, (pm _ _ _ h).2.2.2.2.1, (pm _ _ _ h).2.2.1⟩

private theorem pvMargin (e oi raw mark bps lo : UInt64) :
    pvComputeMarginWithAdlFloor e oi raw mark bps lo = computeMarginWithAdlFloor e oi raw mark bps lo := by
  unfold pvComputeMarginWithAdlFloor computeMarginWithAdlFloor computeMarginReq
  split
  · rfl
  · simp only [bind_assoc]
    rfl

private theorem margin_run {L : Leg} {M : Market} {s : SvmState}
    (side : L.side ≠ SIDE_FLAT) (ok : MarginReady L M) (room : StackRoom s 24) :
    ∃ e a r t, effQtyCeil L.rawBasis (oiOf L M) (rawOf L M) s = .ok e a ∧
      pvComputeMarginWithAdlFloor e (oiOf L M) (rawOf L M) M.markPrice M.mmBps M.minMm a = .ok r t ∧
      L.cachedMm = (if L.rawBasis > 0 && r < M.minMm then M.minMm else r) ∧ Cost s t 24 := by
  obtain ⟨e, a, he⟩ := effQtyCeil_ok L.rawBasis (oiOf L M) (rawOf L M) (room.mono (by decide))
  obtain ⟨ve, se⟩ := effQtyCeil_spec (room.mono (by decide)) he
  have eq : e.toNat = effNat L M := by
    rw [ve, effNat]
    by_cases h : L.rawBasis = 0
    · simp [h]
      grind [UInt64.pos_iff_ne_zero]
    · rw [ite_eq_right (not_or.mpr ⟨side, h⟩)]
  have ra := se.1.room_after (need := 16) room
  obtain ⟨r, t, hr⟩ := marginAdlFloor_ok e (oiOf L M) (rawOf L M) M.markPrice M.mmBps M.minMm ra
    (eq ▸ ok.1) (eq ▸ ok.2.1)
  have vr := (computeMarginWithAdlFloor_spec ra hr).1
  refine ⟨e, a, r, t, he, by rw [pvMargin, hr], ?_, ?_⟩
  · apply UInt64.toNat_inj.mp
    exact ok.2.2.trans (newMargin_toNat eq vr (by simp [side])).symm
  · refine Cost.trans (Cost.of_meta he (effQty_foot (act := true) (room.mono (show 8 ≤ 24 by decide)).1 he) ?_)
      (Cost.of_meta hr (computeMarginWithAdlFloor_foot ra.1 hr) ?_)
    · exact SvmMetaPres.ite _ (.pure _) (.ite _ (.pure _) (.mdc _ _ _))
    · unfold computeMarginWithAdlFloor computeMarginReq
      exact SvmMetaPres.ite _ (.pure _) (.bind (.ite _ (.pure _) (.bind (.mdc _ _ _) (fun _ => .mdc _ _ _)))
        (fun _ => .bind (.cadd _ _) (fun _ => .pure _)))

private theorem bind_ok {α β : Type} {m : SolanaM α} {f : α → SolanaM β} {a : α} {s t : SvmState}
    (h : m s = .ok a t) : (m >>= f) s = f a t := by simp only [Bind.bind, SolanaM.bind, h]

private theorem nonDup_ok {p : Ptr} {s : SvmState} (nd : s.readU8 p = ABI.nonDupMarker) :
    PercolatorVault.requireNonDup p s = .ok () s := by
  simp [PercolatorVault.requireNonDup, Bind.bind, SolanaM.bind, rawLoadU8, nd, SolanaM.require, SolanaM.pure]

private theorem checkEq {α β : Type} [BEq α] [LawfulBEq α] {x y : α} {s : SvmState}
    {f : Unit → SolanaM β} {err : UInt64} (h : x = y) : (SolanaM.require (x == y) err >>= f) s = f () s :=
  bind_ok ((require_ok_iff _ _ () _ _).mpr ⟨beq_iff_eq.mpr h, rfl⟩)

private theorem hit {s : SvmState} {lp p key slot rem : UInt64} (room : StackRoom s 24)
    (v : SpanValid lp Leg.size) (nd : s.readU8 p = ABI.nonDupMarker) (pos : rem > 0)
    (eq : readPubkey s (AccountView.keyPtr p) = readPubkey s (lp + LegOff.market))
    (ow : readPubkey s (AccountView.ownerPtr p) = readPubkey s key)
    (dl : s.readU64 (p + ABI.accDataLenOffset) = MktOff.size)
    (side : (Leg.read s lp).side ≠ SIDE_FLAT)
    (ready : MarketReady slot (Leg.read s lp) (Market.read s (AccountView.dataPtr p))) :
    ∃ t, verifyLegMarketEntryKLoop p lp key slot rem 2 s = .ok () t ∧ Cost s t 24 := by
  obtain ⟨magic, entry, oracle, post, hm⟩ := ready
  obtain ⟨e, a, r, t, he, hr, cache, cost⟩ := margin_run side hm room
  refine ⟨t, ?_, cost⟩
  rw [verifyLegMarketEntryKLoop, dite_eq_left pos, bind_ok (nonDup_ok nd),
    bind_ok ((pubkeyEq_ok_iff ..).mpr ⟨(decide_eq_true eq).symm, rfl⟩), ite_eq_left rfl,
    bind_ok ((pubkeyEq_ok_iff ..).mpr ⟨(decide_eq_true ow).symm, rfl⟩)]
  erw [bind_ok (rfl : SolanaM.require true _ s = .ok () s),
    bind_ok (rfl : AccountView.dataLen p s = _), checkEq dl, bind_ok (rfl : loadU32 _ _ s = _), checkEq magic,
    bind_ok (rfl : loadU8 _ _ s = _), bind_ok (rfl : loadU64 _ _ s = _), bind_ok (rfl : loadU64 _ _ s = _)]
  let L := Leg.read s lp
  let d := AccountView.dataPtr p
  let M := Market.read s d
  have pick (x y : UInt64) :
      s.readU64 (d + if (s.readU8 (lp + LegOff.side) == SIDE_LONG) then x else y) =
      if L.side = SIDE_LONG then s.readU64 (d + x) else s.readU64 (d + y) := by
    change s.readU64 (d + if L.side == SIDE_LONG then x else y) = _
    simp only [beq_iff_eq]
    exact apply_ite (fun o => s.readU64 (d + o)) _ _ _
  rw [pick]
  simp only [Specs.kSideOf, beq_iff_eq] at entry
  erw [checkEq entry, bind_ok (rfl : loadU64 _ _ s = _), bind_ok (rfl : loadU8 _ _ s = _)]
  simp only [← TypedEwmaAndOcoSpecs.ite_bind_solana]
  split
  case' isTrue h =>
    have k := oracle (beq_iff_eq.mp h)
    erw [checkEq k, bind_ok (rfl : loadU8 _ _ s = _), checkEq (post k)]
  case' isFalse =>
    have k : (M.lastOracleSlot != slot || L.postOracle == 1) = true := by
      simp only [Bool.or_eq_true, bne_iff_ne, beq_iff_eq]
      exact (Classical.em _).elim (fun h => Or.inr (post h)) Or.inl
    erw [bind_ok (rfl : loadU8 _ _ s = _), bind_ok ((require_ok_iff _ _ () _ _).mpr ⟨k, rfl⟩)]
  all_goals
    repeat rw [bind_ok (rfl : loadU64 _ _ s = _)]
    rw [pick, pick]
    have cp := (cost.fr.to_memStackOr room.2).readU64_outside v (off := LegOff.cachedMm)
      (by decide) (fun _ _ h => h)
    erw [bind_ok he, bind_ok hr, bind_ok (rfl : loadU64 _ _ t = _), cp, checkEq cache]
    rfl

private theorem search (S : LocalTxSetup c ms sg ix pid) (hn : 5 ≤ ms.length)
    {s : SvmState} {lp : Ptr} (room : StackRoom s 24)
    (acc : MemStackOr (σ S) s (fun _ => False)) (v : SpanValid lp Leg.size)
    (side : (Leg.read s lp).side ≠ SIDE_FLAT)
    (ready : OpenLegReady c ms (ms[4]'(by omega)).key (Leg.read s lp)) :
    let k := UInt64.ofNat ms.length - 5
    ∃ t, verifyLegMarketEntryKLoop (if k > 0 then sp S 5 else 0) lp
      (AccountView.keyPtr (sp S 4)) c.slot k 2 s = .ok () t ∧ Cost s t 24 := by
  have v0 : (0 : UInt64).toNat = 0 := rfl
  have v1 : (1 : UInt64).toNat = 1 := rfl
  obtain ⟨_, _, ⟨j, hj, lo, target⟩, owner, sz, market⟩ := ready
  have keyAt (i : Nat) (hi : i < ms.length) : readPubkey s (AccountView.keyPtr (sp S i)) = (ms[i]'hi).key :=
    have f := S.facts i hi
    (acc.readPubkey_outside (hdrSpan f) (off := ABI.accKeyOffset) (by decide) (fun _ _ h => h)).trans f.key
  have len : (UInt64.ofNat ms.length - 5).toNat + 5 = ms.length := by
    have v5 : (5 : UInt64).toNat = 5 := rfl
    have e : (UInt64.ofNat ms.length).toNat = ms.length :=
      Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt S.count (by decide))
    rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by omega)), e]
    omega
  dsimp only
  rw [ite_eq_left (show UInt64.ofNat ms.length - 5 > 0 from UInt64.lt_iff_toNat_lt.mpr (by omega))]
  suffices ∀ (n i : Nat) (k : UInt64), i + n = j → k.toNat + i = ms.length →
      ∃ t, verifyLegMarketEntryKLoop (sp S i) lp (AccountView.keyPtr (sp S 4)) c.slot k 2 s =
        .ok () t ∧ Cost s t 24 from this (j - 5) 5 _ (by omega) len
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro i k dist count
    have hi : i < ms.length := by omega
    have pos : k > 0 := UInt64.lt_iff_toNat_lt.mpr (by omega)
    have f := S.facts i hi
    have nd := u64_add_0 (sp S i) ▸ acc.readU8_outside (hdrSpan f) (off := 0) (by decide) (fun h => h)
    have marker : s.readU8 (sp S i) = ABI.nonDupMarker := nd.trans f.marker
    have key := keyAt i hi
    by_cases matchKey : (ms[i]'hi).key = (Leg.read s lp).market
    · have a := S.acct_eq ⟨i, hi⟩ _ matchKey
      have size : (S.slots.acct ⟨i, hi⟩).data.size = Market.size.toNat := a ▸ sz
      have fit := Nat.le_of_eq size.symm
      refine hit room v marker pos (key.trans matchKey) ?_ ?_ side ?_
      · rw [← a] at owner
        exact ((acc.readPubkey_outside (hdrSpan f) (off := ABI.accOwnerOffset) (by decide)
          (fun _ _ h => h)).trans f.owner).trans (owner.trans (keyAt 4 (by omega)).symm)
      · exact ((acc.readU64_outside (hdrSpan f) (off := ABI.accDataLenOffset) (by decide)
          (fun _ _ h => h)).trans f.dataLen).trans (congrArg UInt64.ofNat size)
      · have m : Market.read s (pd S i) = Market.readBytes (S.slots.acct ⟨i, hi⟩).data :=
          (Market.read_eq_of_memStackOr (f.spanValid fit) acc (fun _ _ h => h)).trans
            (f.readStruct (svm_codec Market) fit)
        rw [m, a]
        exact market
    have ne : i ≠ j := fun e => matchKey (e ▸ target)
    have miss : readPubkey s (AccountView.keyPtr (sp S i)) ≠ readPubkey s (lp + LegOff.market) :=
      fun h => matchKey (key.symm.trans h)
    obtain ⟨t, run, cost⟩ := ih (n - 1) (by omega) (i + 1) (k - 1) (by omega) (by
      rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by omega))]
      omega)
    have nxt : AccountView.nextCursor (sp S i) s = .ok (sp S (i + 1)) s :=
      (fwd_mktStart S hi acc 1).run
    refine ⟨t, ?_, cost⟩
    rw [verifyLegMarketEntryKLoop, dite_eq_left pos, bind_ok (nonDup_ok marker),
      bind_ok ((pubkeyEq_ok_iff ..).mpr ⟨(decide_eq_false miss).symm, rfl⟩),
      ite_eq_right (by decide), bind_ok nxt, run]

private theorem keepCtx {s t : SvmState} {m start key k : Ptr} {n : Nat}
    (cost : Cost s t n) (spLe : s.stackSp.toNat ≤ m.toNat) (hi : m.toNat ≤ STACK_MEM_HI.toNat)
    (ctx : CtxAt s m start key k) : CtxAt t m start key k := by
  have keep (o : UInt64) (h : o.toNat ≤ 16) : t.readU64 (m + o) = s.readU64 (m + o) := by
    have max : m.toNat + 24 < 2 ^ 64 := Nat.lt_of_le_of_lt (Nat.add_le_add_right hi 24) (by decide)
    have add : (m + o).toNat = m.toNat + o.toNat := u64_add_toNat_noWrap (by omega)
    exact cost.fr.readU64_preserved (by omega) (by omega) (fun _ _ h => h)
  exact ⟨(keep 0 (by decide)).trans ctx.1, (keep 8 (by decide)).trans ctx.2.1,
    (keep 16 (by decide)).trans ctx.2.2⟩

/-- Chain-data conditions discharge the request scan for arbitrary mixtures of open and flat legs. -/
theorem reqFresh_of_ready (S : LocalTxSetup c ms sg ix pid) (hn : 5 ≤ ms.length)
    {pnl : UInt64} (size : (c.acctOrEmpty (ms[3]'(by omega)).key).data.size = PflOff.size.toNat)
    (ready : PortfolioReady c ms (ms[3]'(by omega)).key (ms[4]'(by omega)).key pnl) : ReqFresh S pnl := by
  intro t m mem spEq context room
  let a := c.acctOrEmpty (ms[3]'(by omega)).key
  let due (i : Nat) := if (legOf a i).active = 0 then 0 else (legOf a i).posPnl.toNat
  let k := UInt64.ofNat ms.length - 5
  have hi : m.toNat ≤ STACK_MEM_HI.toNat := spEq ▸ room.2
  -- Each leg spends at most 24 bytes, with eight more reserved for the payout division.
  have step (n : Nat) (s : SvmState) (i b : UInt64) (count : i.toNat + n = 8)
      (acc : MemStackOr (σ S) s (fun _ => False)) (le : s.stackSp.toNat ≤ m.toNat)
      (ctx : CtxAt s m (if k > 0 then sp S 5 else 0) (AccountView.keyPtr (sp S 4)) k) (space : StackRoom s (8 + n * 24))
      (sum : b.toNat + ((List.range' i.toNat n).map due).sum = pnl.toNat) :
      ∃ u, scanPvPflPosPnlLoop (pd S 3) m c.slot i b 2 s = .ok pnl u ∧ Cost s u (n * 24) := by
    induction n generalizing s i b with
    | zero =>
      have eq : b = pnl := UInt64.toNat_inj.mp (by simpa using sum)
      refine ⟨s, ?_, Cost.refl ..⟩
      rw [scanPvPflPosPnlLoop, dite_eq_right (fun h => absurd (UInt64.lt_iff_toNat_lt.mp h)
        (show ¬ i.toNat < 8 by omega)), eq]
      rfl
    | succ n ih =>
      have ht : i.toNat < 8 := by omega
      have lt : i < MAX_LEGS := UInt64.lt_iff_toNat_lt.mpr ht
      have next : (i + 1).toNat = i.toNat + 1 := u64_add_toNat_noWrap (show i.toNat + 1 < 2 ^ 64 by omega)
      have slot : 3 < ms.length := by omega
      have fit : portfolioLayout.totalSize.toNat ≤ (S.slots.acct ⟨3, slot⟩).data.size := Nat.le_of_eq size.symm
      let lp := legPtrAt (pd S 3) i
      let L := legOf a i.toNat
      have valid : SpanValid lp Leg.size := portfolioLayout.slot_spanValid
        (portfolioLayout.frame_of_spanValid ((S.facts 3 slot).spanValid fit)) ht
      have view : Leg.read s lp = L := by
        have e := (portfolioLayout.readBytes_pre S.slots (i := ⟨3, slot⟩) rfl fit).2.1 i.toNat ht
        rw [UInt64.ofNat_toNat] at e
        exact (Leg.read_eq_of_memStackOr valid acc (fun _ _ h => h)).trans e.symm
      simp only [List.range', List.map_cons, List.sum_cons] at sum
      suffices ∃ u d, Cost s u 24 ∧ d.toNat = b.toNat + due i.toNat ∧
          scanPvPflPosPnlLoop (pd S 3) m c.slot i b 2 s =
            scanPvPflPosPnlLoop (pd S 3) m c.slot (i + 1) d 2 u by
        obtain ⟨u, d, cost, subtotal, run⟩ := this
        obtain ⟨w, tail, rest⟩ := ih u (i + 1) d (by omega)
          (acc.trans_same (cost.fr.to_memStackOr space.2)) (Nat.le_trans cost.fr.spLe le)
          (keepCtx cost le hi ctx) (cost.step.room_after (space.mono (by omega)))
          (by rw [subtotal, next, Nat.add_assoc, sum])
        exact ⟨w, run.trans tail, (show 24 + n * 24 = (n + 1) * 24 by omega) ▸ cost.trans rest⟩
      rw [scanPvPflPosPnlLoop, dite_eq_left lt, bind_ok (rfl : loadU8 _ _ s = _)]
      by_cases act : L.active = 0
      · refine ⟨s, b, Cost.refl .., by simp [due, show (legOf a i.toNat).active = 0 from act], ?_⟩
        erw [ite_eq_right (mt bne_iff_ne.mp (fun h => h ((congrArg Leg.active view).trans act)))]
      have value : due i.toNat = L.posPnl.toNat := ite_eq_right act
      have fitP : b.toNat + L.posPnl.toNat < 2 ^ 64 := Nat.lt_of_le_of_lt (by omega) pnl.toNat_lt
      have active := bne_iff_ne.mpr (show (Leg.read s lp).active ≠ 0 by simpa only [view] using act)
      erw [ite_eq_left active, bind_ok (rfl : loadU8 _ _ s = _)]
      have total : (b + L.posPnl).toNat = b.toNat + due i.toNat := value ▸ u64_add_toNat_noWrap fitP
      have pay (u : SvmState) (cost : Cost s u 24) :
          (loadU64 lp LegOff.posPnl >>= fun p => checkedAdd64 b p >>= fun d =>
            scanPvPflPosPnlLoop (pd S 3) m c.slot (i + 1) d 2) u =
          scanPvPflPosPnlLoop (pd S 3) m c.slot (i + 1) (b + L.posPnl) 2 u := by
        have read := (cost.fr.to_memStackOr space.2).readU64_outside valid (off := LegOff.posPnl)
          (by decide) (fun _ _ h => h)
        rw [bind_ok (rfl : loadU64 _ _ u = _), read.trans (congrArg Leg.posPnl view),
          bind_ok (checkedAdd64_succeeds _ _ u fitP)]
      by_cases flat : (Leg.read s lp).side = SIDE_FLAT
      · refine ⟨s, b + L.posPnl, Cost.refl .., total, ?_⟩
        erw [ite_eq_right (fun h => bne_iff_ne.mp h flat)]
        exact pay s (Cost.refl ..)
      have openLeg := ready.2 i.toNat ht act (show L.side ≠ SIDE_FLAT from view ▸ flat)
      have ok : OpenLegReady c ms (ms[4]'(by omega)).key (Leg.read s lp) := view ▸ openLeg
      obtain ⟨u, check, cost⟩ := search S hn (space.mono (by omega)) acc valid flat ok
      refine ⟨u, b + L.posPnl, cost, total, ?_⟩
      erw [ite_eq_left (bne_iff_ne.mpr flat), bind_ok (rfl : loadU64 _ _ s = _),
        checkEq ok.1, bind_ok (rfl : loadU8 _ _ s = _), checkEq ok.2.1]
      repeat rw [bind_ok (rfl : loadU64 _ _ s = _)]
      erw [ctx.1, ctx.2.1, ctx.2.2, bind_ok check]
      exact pay u cost
  have sum := ready.1
  rw [TypedChainComposition.legSum, List.range_eq_range'] at sum
  obtain ⟨u, run, cost⟩ := step 8 t 0 0 rfl mem (Nat.le_of_eq (congrArg UInt64.toNat spEq)) context room
    ((Nat.zero_add _).trans sum.symm)
  exact ⟨pnl, u, ⟨run, cost.fr.to_memStackOr room.2, cost.fr.spLe, cost.fr.slotEq, cost.unix, cost.epoch⟩,
    rfl, cost.step.room_after room⟩

/-- Cancel writes only the vault and receipt. The portfolio and every supplied market remain fresh. -/
theorem PortfolioReady.after_cancel {c' : Chain} (S : LocalTxSetup c' ms sg ix pid) (hn : 5 ≤ ms.length)
    {pnl : UInt64}
    (ready : PortfolioReady c ms (ms[3]'(by omega)).key (ms[4]'(by omega)).key pnl)
    (slot : c'.slot = c.slot)
    (same : ∀ k ∉ [(ms[0]'(by omega)).key, (ms[1]'(by omega)).key], c'.acctOrEmpty k = c.acctOrEmpty k) :
    PortfolioReady c' ms (ms[3]'(by omega)).key (ms[4]'(by omega)).key pnl := by
  have keep (j : Nat) (hj : j < ms.length) (lo : 3 ≤ j) :
      c'.acctOrEmpty (ms[j]'hj).key = c.acctOrEmpty (ms[j]'hj).key := by
    apply same
    simp
    exact ⟨S.key_ne (i := ⟨j, hj⟩) (j := ⟨0, by omega⟩) (Fin.ne_of_val_ne (show j ≠ 0 by omega)),
      S.key_ne (i := ⟨j, hj⟩) (j := ⟨1, by omega⟩) (Fin.ne_of_val_ne (show j ≠ 1 by omega))⟩
  have h := keep 3 (by omega) (by decide)
  rw [PortfolioReady, h]
  refine ⟨ready.1, ?_⟩
  intro i hi L act side
  have ok := ready.2 i hi act side
  obtain ⟨j, hj, lo, e⟩ := ok.2.2.1
  have market : c'.acctOrEmpty L.market = c.acctOrEmpty L.market := e ▸ keep j hj (by omega)
  rw [OpenLegReady, market, slot]
  exact ok
end

/-- A store below `STACK_MEM_HI` has an empty account footprint. -/
theorem fwd_stackStore (p off v : UInt64) (s : SvmState) (h : (p + off).toNat + 8 ≤ STACK_MEM_HI.toNat) :
    TxForward.TxExecState (fun _ => False) (storeU64 p off v) s () (s.writeU64 (p + off) v) :=
  let c := TxForward.fwd_storeU64 p off v s (Nat.le_trans h (by decide))
  { c with mem := WireAuto.MemStackOr.weaken_stack (fun _ hx => .inl (Nat.lt_of_lt_of_le hx.2 h)) c.mem }
/-- **Market context**: after the clock read (`w.stackSp = s₀.stackSp - 40`), the 24-byte allocation and its three
    stores touch no account memory, and leave the context at the stack top with room for the leg scan. -/
theorem fwd_ctx {α : Type} {W : Ptr → Prop} {Q : α → SvmState → Prop} {k : Ptr → SolanaM α} {s₀ w : SvmState}
    {x y z : UInt64} (room : StackRoom s₀ 264) (ha : w.stackSp = s₀.stackSp - 40)
    (next : ∀ m t, MemStackOr w t (fun _ => False) → t.stackSp = m → CtxAt t m x y z → StackRoom t 200 →
      TxForward.TxExecution W (k m) t Q) :
    TxForward.TxExecution W (stackAlloc 24 >>= fun m => storeU64 m 0 x >>= fun _ => storeU64 m 8 y >>= fun _ =>
      storeU64 m 16 z >>= fun _ => k m) w Q := by
  have ⟨lo, hi⟩ := room
  have top : STACK_MEM_HI.toNat < 2 ^ 64 := by decide
  have aN : w.stackSp.toNat = s₀.stackSp.toNat - 40 := ha ▸ u64_sub_toNat_noWrap (Nat.le_trans (by decide) lo)
  have h24 : (24 + 7 &&& 18446744073709551608 : UInt64).toNat = 24 := rfl
  have mN : (w.stackSp - (24 + 7 &&& 18446744073709551608)).toNat = s₀.stackSp.toNat - 64 := by
    rw [u64_sub_toNat_noWrap (aN ▸ h24 ▸ (by omega : 24 ≤ s₀.stackSp.toNat - 40)), aN, h24]
    omega
  have roomW : StackRoom w (24 + 7 &&& 18446744073709551608 : UInt64).toNat :=
    ⟨h24 ▸ (by omega : 24 ≤ w.stackSp.toNat), by omega⟩
  have dj {a b : UInt64} (h : a.toNat + 8 ≤ b.toNat) : spansDisjoint b 8 a 8 := .inr h
  show TxForward.TxExecution _ _ _ _
  svm_fwd_step
  rename_i fA
  generalize w.stackSp - (24 + 7 &&& 18446744073709551608) = m at *
  have ⟨n0, n8, n16⟩ : (m + 0).toNat = m.toNat ∧ (m + 8).toNat = m.toNat + 8 ∧ (m + 16).toNat = m.toNat + 16 :=
    ⟨congrArg UInt64.toNat (u64_add_0 m), u64_add_toNat_noWrap (show m.toNat + 8 < 2 ^ 64 from by omega),
      u64_add_toNat_noWrap (show m.toNat + 16 < 2 ^ 64 from by omega)⟩
  have ⟨k0, k8, k16⟩ : (m + 0).toNat + 8 ≤ STACK_MEM_HI.toNat ∧ (m + 8).toNat + 8 ≤ STACK_MEM_HI.toNat ∧
      (m + 16).toNat + 8 ≤ STACK_MEM_HI.toNat := ⟨by omega, by omega, by omega⟩
  show TxForward.TxExecution _ _ _ _
  svm_fwd_step using [fwd_stackStore]
  rename_i fS0
  svm_fwd_step using [fwd_stackStore]
  rename_i fS1
  svm_fwd_step using [fwd_stackStore]
  rename_i fS2
  refine next m _ (((fA.trans_same fS0).trans_same fS1).trans_same fS2) rfl ⟨?_, ?_, ?_⟩
    ⟨show 200 ≤ m.toNat from by omega, show m.toNat ≤ STACK_MEM_HI.toNat from by omega⟩
  · rw [readU64_writeU64_disjoint_span _ _ _ _ (by omega) (by omega) (dj (by omega)),
      readU64_writeU64_disjoint_span _ _ _ _ (by omega) (by omega) (dj (by omega)), SvmState.readU64_writeU64_same]
  · rw [readU64_writeU64_disjoint_span _ _ _ _ (by omega) (by omega) (dj (by omega)), SvmState.readU64_writeU64_same]
  · exact SvmState.readU64_writeU64_same _ _ _
section ExitWrites
variable {S}
private theorem bindExit {α β : Type} {m : SolanaM α} {f : α → SolanaM β} {s t u : SvmState} {a : α} {b : β}
    (h1 : TxForward.TxExecState (dirtyData S.slots exitD) m s a t)
    (h2 : TxForward.TxExecState (dirtyData S.slots exitD) (f a) t b u) :
    TxForward.TxExecState (dirtyData S.slots exitD) (m >>= f) s b u :=
  (TxForward.fwd_bind h1 h2).weaken fun _ hx => hx.elim id id
private theorem fwd_recStore (E : Entry S) (s : SvmState) (off v : UInt64) (h : off.toNat + 8 ≤ PvRec.size.toNat) :
    TxForward.TxExecState (dirtyData S.slots exitD) (storeU64 (rd S) off v) s () (s.writeU64 (rd S + off) v) :=
  (TxForward.fwd_storeU64 (rd S) off v s (E.rSpan.field_noWrap h).2.1).weaken (E.pad off h)
private theorem fwd_setPendAndAccrue (E : Entry S) (s : SvmState) (tot slot p reqSlot unlock cap : UInt64) :
    TxForward.TxExecution (dirtyData S.slots exitD) (((((storeU64 (vd S) PvOff.totalPendingShares tot >>=
      fun _ => accruePvReceipt (rd S) slot) >>= fun _ => storeU64 (rd S) PvRecOff.pendingWithdrawShares p) >>=
      fun _ => storeU64 (rd S) PvRecOff.withdrawRequestSlot reqSlot) >>= fun _ =>
      storeU64 (rd S) PvRecOff.withdrawUnlockSlot unlock) >>= fun _ => storeU64 (rd S) PvRecOff.exitCapPayout cap)
      s fun _ t => PvRec.read t (rd S) = { accrued (PvRec.read s (rd S)) slot with
        pending := p, requestSlot := reqSlot, unlock := unlock, exitCap := cap } ∧
      PvVault.read t (vd S) = { PvVault.read s (vd S) with totalPending := tot } := by
  have pv := (TxForward.fwd_storeU64 (vd S) PvOff.totalPendingShares tot s
    (E.vSpan.field_noWrap (by decide)).2.1).weaken (E.vPad PvOff.totalPendingShares (by decide))
  let sV := s.writeU64 (vd S + PvOff.totalPendingShares) tot
  have ⟨⟨⟩, s0, c0, hc0⟩ : TxForward.TxExecution (dirtyData S.slots exitD) (accruePvReceipt (rd S) slot) sV fun _ t =>
      PvRec.read t (rd S) = accrued (PvRec.read sV (rd S)) slot ∧ PvVault.read t (vd S) = PvVault.read sV (vd S) := by
    unfold accruePvReceipt
    show TxForward.TxExecution _ _ _ _
    iterate 4 svm_fwd_step
    svm_fwd_step using [fwd_recStore E _ PvRecOff.cumShareSlots _ (by decide)]
    exact ⟨(), _, fwd_recStore E _ PvRecOff.lastAccrualSlot slot (by decide), by
      rw [wr_last E.rSpan, wr_cum E.rSpan]
      rfl, by rw [vault_keep E _ PvRecOff.lastAccrualSlot _ (by decide),
      vault_keep E _ PvRecOff.cumShareSlots _ (by decide)]⟩
  exact ⟨(), _, bindExit (bindExit (bindExit (bindExit (bindExit pv c0)
    (fwd_recStore E s0 PvRecOff.pendingWithdrawShares p (by decide)))
    (fwd_recStore E _ PvRecOff.withdrawRequestSlot reqSlot (by decide)))
    (fwd_recStore E _ PvRecOff.withdrawUnlockSlot unlock (by decide)))
    (fwd_recStore E _ PvRecOff.exitCapPayout cap (by decide)),
    by rw [wr_cap E.rSpan, wr_unlock E.rSpan, wr_request E.rSpan, wr_pending E.rSpan, hc0.1,
      rec_keep E s PvOff.totalPendingShares tot (by decide)],
    by rw [vault_keep E _ PvRecOff.exitCapPayout _ (by decide),
      vault_keep E _ PvRecOff.withdrawUnlockSlot _ (by decide),
      vault_keep E _ PvRecOff.withdrawRequestSlot _ (by decide),
      vault_keep E _ PvRecOff.pendingWithdrawShares _ (by decide), hc0.2, wr_total E.vSpan]⟩
end ExitWrites
/-- **`RequestWithdrawVault` exists on an open portfolio**: for the receipt owner with `0 < req ≤ shares ≤
    totalShares`, no pending request and `PortfolioReady`, `dispatch` commits. The receipt queues `req` with its
    request slot, unlock slot `c.slot + withdrawDelaySlots` and the exit cap `floor(req * (capital + totalLockedMm) /
    totalShares)` (`requested`), and the vault's pending total grows by `req`. -/
theorem vault_request_withdraw_exists (S : LocalTxSetup c RM [owner] ix pid) (signed : P.Signed [owner])
    (R : Bound pid vault receipt owner c) (N : Pinned vault pfl perc c) {pnl : UInt64}
    (F : PortfolioReady c RM pfl perc pnl)
    (navFit : (equity (pflOf c pfl)).toNat + pnl.toNat < 2 ^ 64) (tag : byteArrayRead ix 0 = 5) (len : 9 ≤ ix.size)
    (pos : 0 < ixReq ix) (le : ixReq ix ≤ (recOf c receipt).shares)
    (tot : (recOf c receipt).shares ≤ (vaultOf c vault).totalShares)
    (dead : DEAD_PV_SHARES ≤ (vaultOf c vault).totalShares - ixReq ix) (idle : (recOf c receipt).pending = 0)
    (due : c.slot.toNat + (vaultOf c vault).delay.toNat < 2 ^ 64)
    (fitPend : (vaultOf c vault).totalPending.toNat + (ixReq ix).toNat < 2 ^ 64) :
    ∃ t, ExitStep P pid PercolatorVault.dispatch S exitD t ∧
      recOf (commitTx c RM [owner] t) receipt = requested c vault pfl ix (recOf c receipt) ∧
      vaultOf (commitTx c RM [owner] t) vault =
        { vaultOf c vault with totalPending := (vaultOf c vault).totalPending + ixReq ix } := by
  obtain ⟨t, p, q, qv⟩ := commitStep (P := P) S (Q := fun t =>
      PvRec.read t (rd S) = requested c vault pfl ix (recOf c receipt) ∧ PvVault.read t (vd S) =
        { vaultOf c vault with totalPending := (vaultOf c vault).totalPending + ixReq ix }) signed
      ((dispatch_sel S (Nat.lt_of_lt_of_le (by decide) len)).1 tag) (by
    have E := entry S R
    have ⟨rW, vW, oS, vO, rO, vL, rL, vM, rM, rV, rK, vSpan, rSpan, i0, i1, room, align, _, _, _, eV, eR⟩ := E
    have hp := TxForward.fwd_parseIxOnly S.slots
    have ⟨c1, c2, c3, c4⟩ : Cur S (σ S) 0 1 ∧ Cur S (σ S) 1 2 ∧ Cur S (σ S) 2 3 ∧ Cur S (σ S) 3 4 :=
      ⟨TxForward.fwd_nextCursor S.slots (i := 0) slot!, TxForward.fwd_nextCursor S.slots (i := 1) slot!,
       TxForward.fwd_nextCursor S.slots (i := 2) slot!, TxForward.fwd_nextCursor S.slots (i := 3) slot!⟩
    have g0 : (decide (UInt64.ofNat (RM).length ≥ 5) && decide ((TxBuilderAuto.ixSlice S.slots).len ≥ 9)) = true :=
      Bool.and_eq_true_iff.mpr ⟨decide_eq_true (UInt64.le_iff_toNat_le.mpr (by
        rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt S.count (by decide))]
        exact (slot! : 5 ≤ (RM).length))), decide_eq_true (UInt64.le_iff_toNat_le.mpr (S.ixLen ▸ len))⟩
    have m0 : ((σ S).readU8 (sp S 0) == ABI.nonDupMarker) = true := beq_iff_eq.mpr (S.facts 0 slot!).marker
    have m1 : ((σ S).readU8 (sp S 1) == ABI.nonDupMarker) = true := beq_iff_eq.mpr (S.facts 1 slot!).marker
    have m2 : ((σ S).readU8 (sp S 2) == ABI.nonDupMarker) = true := beq_iff_eq.mpr (S.facts 2 slot!).marker
    have m3 : ((σ S).readU8 (sp S 3) == ABI.nonDupMarker) = true := beq_iff_eq.mpr (S.facts 3 slot!).marker
    have m4 : ((σ S).readU8 (sp S 4) == ABI.nonDupMarker) = true := beq_iff_eq.mpr (S.facts 4 slot!).marker
    have pkey : decide (readPubkey (σ S) (AccountView.keyPtr (sp S 4)) =
        readPubkey (σ S) (vd S + PvOff.percProg)) = true :=
      decide_eq_true ((S.facts 4 slot!).key.trans ((congrArg PvVault.percProg eV).trans N.percKey).symm)
    have ⟨xw, ra, rb, rpend, rdl⟩ : (σ S).readU64 ((TxBuilderAuto.ixSlice S.slots).ptr + ixShares) = ixReq ix ∧
        (σ S).readU64 (rd S + PvRecOff.shares) = (recOf c receipt).shares ∧
        (σ S).readU64 (vd S + PvOff.totalShares) = (vaultOf c vault).totalShares ∧
        (σ S).readU64 (vd S + PvOff.totalPendingShares) = (vaultOf c vault).totalPending ∧
        (σ S).readU64 (vd S + PvOff.withdrawDelaySlots) = (vaultOf c vault).delay :=
      ⟨S.ixWord ixShares len, congrArg PvRec.shares eR, congrArg PvVault.totalShares eV,
        congrArg PvVault.totalPending eV, congrArg PvVault.delay eV⟩
    have hle := UInt64.le_iff_toNat_le.mp (UInt64.le_trans le tot)
    have hd : (σ S).readU64 (vd S + PvOff.totalShares) ≠ 0 := fun h =>
      Nat.lt_irrefl _ (Nat.lt_of_lt_of_le (UInt64.lt_iff_toNat_lt.mp pos) ((rb ▸ h) ▸ hle))
    have hq : floorMulDiv ((σ S).readU64 ((TxBuilderAuto.ixSlice S.slots).ptr + ixShares)).toNat
        (equity (pflOf c pfl)).toNat ((σ S).readU64 (vd S + PvOff.totalShares)).toNat < 2 ^ 64 := by
      rw [xw, rb]
      exact Nat.lt_of_le_of_lt (Nat.div_le_of_le_mul (Nat.mul_le_mul_right _ hle)) (UInt64.toNat_lt _)
    have guard : (decide ((σ S).readU64 ((TxBuilderAuto.ixSlice S.slots).ptr + ixShares) > 0) &&
        decide ((σ S).readU64 ((TxBuilderAuto.ixSlice S.slots).ptr + ixShares) ≤ (σ S).readU64 (rd S +
          PvRecOff.shares)) &&
        decide ((σ S).readU64 (rd S + PvRecOff.shares) ≤ (σ S).readU64 (vd S + PvOff.totalShares)) &&
        decide ((σ S).readU64 (vd S + PvOff.totalShares) - (σ S).readU64
          ((TxBuilderAuto.ixSlice S.slots).ptr + ixShares) ≥ DEAD_PV_SHARES)) = true := by
      simp only [xw, ra, rb, Bool.and_eq_true, decide_eq_true_eq]
      exact ⟨⟨⟨pos, le⟩, tot⟩, dead⟩
    have noPend : ((σ S).readU64 (rd S + PvRecOff.pendingWithdrawShares) == 0) = true :=
      beq_iff_eq.mpr ((congrArg PvRec.pending eR).trans idle)
    have room64 : StackRoom (σ S) 264 := S.room (by decide)
    have ck : TxForward.TxExecState (fun _ => False) PercolatorVault.getClockSlot (σ S) c.slot
        (Compiler.SourceSimulation.stepState (PercolatorVault.getClockSlot (σ S))) ∧ _ :=
      (fwd_clock_of PercolatorVault.getClockSlot) (σ S) room align
    have mkS (w : SvmState) (acc : MemStackOr (σ S) w (fun _ => False)) :=
      fwd_mktStart S (i := 4) slot! acc (UInt64.ofNat (RM).length - 5)
    have nav (t : SvmState) (m : Ptr) (acc : MemStackOr (σ S) t (fun _ => False)) (top : t.stackSp = m)
        (ctx : CtxAt t m _ _ _) (room : StackRoom t 200) := fwd_nav S (iv := 0) (ip := 3) (iq := 4)
      slot! slot! slot! rfl rfl rfl N (Nat.le_of_eq R.vSize.symm)
      (reqFresh_of_ready S slot! N.size F) navFit acc top ctx room
    unfold Cur at *
    unfold handleRequestWithdrawVault PercolatorVault.requireNonDup checkPvVault
    generalize TxSlotBundle.sPre S.slots = sPre at *
    generalize TxBuilderAuto.ixSlice S.slots = ixs at *
    show TxForward.TxExecution _ _ _ _
    svm_fwd_step using [hp]
    svm_fwd_step
    svm_fwd_step using [c1]
    svm_fwd_step using [c2]
    svm_fwd_step using [c3]
    svm_fwd_step using [c4]
    iterate 28 svm_fwd_step
    svm_fwd_step using [ck.1]
    generalize Compiler.SourceSimulation.stepState (PercolatorVault.getClockSlot sPre) = w at *
    have hmem := ck.1.mem
    have dW := (hmem.readU64_outside vSpan (off := PvOff.withdrawDelaySlots) (by decide) (fun _ _ h => h)).trans rdl
    have dueW : c.slot.toNat + (w.readU64 (vd S + PvOff.withdrawDelaySlots)).toNat < 2 ^ 64 := dW ▸ due
    show TxForward.TxExecution _ _ _ _
    iterate 2 svm_fwd_step
    simp only [← TypedEwmaAndOcoSpecs.ite_bind_solana]
    show TxForward.TxExecution _ _ _ _
    svm_fwd_step using [mkS w hmem]
    refine fwd_ctx room64 ck.2 fun m s5 fS top ctx room5 => ?_
    have acc5 := hmem.trans_same fS
    show TxForward.TxExecution _ _ _ _
    svm_fwd_step using [nav s5 m acc5 top ctx room5]
    rename_i r u _ _ hr room8 fN
    subst hr
    dsimp only
    show TxForward.TxExecution _ _ _ _
    svm_fwd_step using [fwd_payout _ _ _ u hd hq room8]
    rename_i payout mS _ _ hpay _ _ fM
    subst hpay
    have accM := (acc5.trans_same fN).trans_same fM
    have ⟨vwM, pM⟩ : (mS.readU8 (sp S 0 + ABI.accIsWritableOffset) != 0) = true ∧
        mS.readU64 (vd S + PvOff.totalPendingShares) = (vaultOf c vault).totalPending :=
      ⟨(accM.readU8_outside (hdrSpan (S.facts 0 slot!)) (off := ABI.accIsWritableOffset) (by decide) fun h => h) ▸ vW,
       (accM.readU64_outside vSpan (off := PvOff.totalPendingShares) (by decide) (fun _ _ h => h)).trans rpend⟩
    have addM : (mS.readU64 (vd S + PvOff.totalPendingShares)).toNat + (sPre.readU64 (ixs.ptr + ixShares)).toNat <
        2 ^ 64 := pM ▸ xw ▸ fitPend
    show TxForward.TxExecution _ _ _ _
    iterate 4 svm_fwd_step
    simp only [← bind_assoc]
    obtain ⟨⟨⟩, t0, cert, hr, hv⟩ := fwd_setPendAndAccrue E mS (mS.readU64 (vd S + PvOff.totalPendingShares) +
      sPre.readU64 (ixs.ptr + ixShares)) c.slot (sPre.readU64 (ixs.ptr + ixShares)) c.slot (c.slot + w.readU64 (vd S +
      PvOff.withdrawDelaySlots)) (UInt64.ofNat (floorMulDiv (sPre.readU64 (ixs.ptr + ixShares)).toNat (equity (pflOf c
      pfl)).toNat (sPre.readU64 (vd S + PvOff.totalShares)).toNat))
    exact ⟨(), t0, cert, by
      rw [hr, PvRec.read_eq_of_memStackOr rSpan accM (fun _ _ h => h), eR, dW, xw, rb]
      rfl, by rw [hv, PvVault.read_eq_of_memStackOr vSpan accM (fun _ _ h => h), eV, pM, xw]⟩)
  exact ⟨t, p, (post_view p ⟨1, slot!⟩ receipt (svm_codec PvRec) (Nat.le_of_eq R.rSize.symm)).trans q,
    (post_view p ⟨0, slot!⟩ vault (svm_codec PvVault) (Nat.le_of_eq R.vSize.symm)).trans qv⟩
/-- **A queued request matures by waiting**: the request's `ExitStep`, then a slot advance of `withdrawDelaySlots`
    (a legal wait), leaves the pending shares at an unlock slot the clock has reached (`WithdrawVault`'s timer gate),
    priced at the exit cap `requested` snapshots. -/
theorem vault_request_matures_after_delay (S : LocalTxSetup c RM [owner] ix pid) (signed : P.Signed [owner])
    (R : Bound pid vault receipt owner c) (N : Pinned vault pfl perc c) {pnl : UInt64}
    (F : PortfolioReady c RM pfl perc pnl)
    (navFit : (equity (pflOf c pfl)).toNat + pnl.toNat < 2 ^ 64) (tag : byteArrayRead ix 0 = 5) (len : 9 ≤ ix.size)
    (pos : 0 < ixReq ix) (le : ixReq ix ≤ (recOf c receipt).shares)
    (tot : (recOf c receipt).shares ≤ (vaultOf c vault).totalShares)
    (dead : DEAD_PV_SHARES ≤ (vaultOf c vault).totalShares - ixReq ix) (idle : (recOf c receipt).pending = 0)
    (due : c.slot.toNat + (vaultOf c vault).delay.toNat < 2 ^ 64)
    (fitPend : (vaultOf c vault).totalPending.toNat + (ixReq ix).toNat < 2 ^ 64) :
    ∃ t c', ExitStep P pid PercolatorVault.dispatch S exitD t ∧
      c' = advanceSlot (commitTx c RM [owner] t) (c.slot + (vaultOf c vault).delay) ∧
      c.slot.toNat ≤ c'.slot.toNat ∧ recOf c' receipt = requested c vault pfl ix (recOf c receipt) ∧
      0 < (recOf c' receipt).pending ∧ (recOf c' receipt).unlock ≤ c'.slot :=
  let ⟨t, p, q, _⟩ := vault_request_withdraw_exists (P := P) S signed R N F navFit tag len pos le tot dead idle due
    fitPend
  ⟨t, _, p, rfl, wait_of_delay due, q, q ▸ pos, q ▸ UInt64.le_refl _⟩
/-- **`CancelWithdrawVault` exists** (`S99`): for the receipt owner, compiled `dispatch` commits on any chain whose
    vault pending total covers the receipt's request, whatever the portfolio holds. It clears the request, restarts
    the risk clock (`cancelled`) and subtracts the receipt's pending shares from `totalPending`. -/
theorem vault_cancel_withdraw_exists (S : LocalTxSetup c (exitMetas vault receipt owner ow tail) [owner] ix pid)
    (signed : P.Signed [owner]) (R : Bound pid vault receipt owner c) (tag : byteArrayRead ix 0 = 6)
    (packet : 0 < ix.size) (pend : (recOf c receipt).pending ≤ (vaultOf c vault).totalPending) :
    ∃ t, ExitStep P pid PercolatorVault.dispatch S exitD t ∧
      recOf (commitTx c (exitMetas vault receipt owner ow tail) [owner] t) receipt =
        cancelled (recOf c receipt) c.slot ∧
      vaultOf (commitTx c (exitMetas vault receipt owner ow tail) [owner] t) vault = { vaultOf c vault with
        totalPending := (vaultOf c vault).totalPending - (recOf c receipt).pending } := by
  obtain ⟨t, p, q, qv⟩ := commitStep (P := P) S (Q := fun t =>
      PvRec.read t (rd S) = cancelled (recOf c receipt) c.slot ∧ PvVault.read t (vd S) = { vaultOf c vault with
        totalPending := (vaultOf c vault).totalPending - (recOf c receipt).pending }) signed
      ((dispatch_sel S packet).2 tag) (by
    have E := entry S R
    have ⟨rW, vW, oS, vO, rO, vL, rL, vM, rM, rV, rK, vSpan, rSpan, i0, i1, room, align, _, _, _, eV, eR⟩ := E
    have hp := TxForward.fwd_parseStrict3 S.slots PErr.aliasedAccounts slot! (fun j _ => S.nonDup j)
    have ⟨rp, vp⟩ : (σ S).readU64 (rd S + PvRecOff.pendingWithdrawShares) = (recOf c receipt).pending ∧
        (σ S).readU64 (vd S + PvOff.totalPendingShares) = (vaultOf c vault).totalPending :=
      ⟨congrArg PvRec.pending eR, congrArg PvVault.totalPending eV⟩
    have ck := (fwd_clock_of PercolatorVault.getClockSlot) (σ S) room align
    have hSlot : (σ S).slot = c.slot := rfl
    unfold handleCancelWithdrawVault checkPvVault
    generalize TxSlotBundle.sPre S.slots = sPre at *
    show TxForward.TxExecution _ _ _ _
    svm_fwd_step using [hp]
    iterate 15 svm_fwd_step
    svm_fwd_step using [ck.1]
    generalize Compiler.SourceSimulation.stepState (PercolatorVault.getClockSlot sPre) = w at *
    have hmem := ck.1.mem
    have ⟨rpW, vpW⟩ : _ ∧ _ := ⟨(hmem.readU64_outside rSpan (off := PvRecOff.pendingWithdrawShares) (by decide)
      (fun _ _ h => h)).trans rp, (hmem.readU64_outside vSpan (off := PvOff.totalPendingShares) (by decide)
      (fun _ _ h => h)).trans vp⟩
    have sub : (w.readU64 (rd S + PvRecOff.pendingWithdrawShares)).toNat ≤ (w.readU64 (vd S +
        PvOff.totalPendingShares)).toNat := rpW ▸ vpW ▸ UInt64.le_iff_toNat_le.mp pend
    have vwM : (w.readU8 (sp S 0 + ABI.accIsWritableOffset) != 0) = true :=
      (hmem.readU8_outside (hdrSpan (S.facts 0 slot!)) (off := ABI.accIsWritableOffset) (by decide) fun h => h) ▸ vW
    show TxForward.TxExecution _ _ _ _
    iterate 5 svm_fwd_step
    simp only [← bind_assoc]
    obtain ⟨⟨⟩, s2, cert, hr, hv⟩ := fwd_setPendAndAccrue E w (w.readU64 (vd S + PvOff.totalPendingShares) -
      w.readU64 (rd S + PvRecOff.pendingWithdrawShares)) sPre.slot 0 0 0 0
    refine ⟨(), _, bindExit cert (fwd_recStore E s2 PvRecOff.startSlot sPre.slot (by decide)), ?_,
      by rw [vault_keep E _ PvRecOff.startSlot _ (by decide), hv, PvVault.read_eq_of_memStackOr vSpan hmem
        (fun _ _ h => h), eV, vpW, rpW]⟩
    rw [wr_start E.rSpan, hr, PvRec.read_eq_of_memStackOr rSpan hmem (fun _ _ h => h), hSlot, eR]
    rfl)
  exact ⟨t, p, (post_view p ⟨1, slot!⟩ receipt (svm_codec PvRec) (Nat.le_of_eq R.rSize.symm)).trans q,
    (post_view p ⟨0, slot!⟩ vault (svm_codec PvVault) (Nat.le_of_eq R.vSize.symm)).trans qv⟩
/-- **Cancel, then re-request on an open portfolio** (`S99`): the owner's cancel commits (`ExitStep` at `S₁`), and
    a fresh `RequestWithdrawVault` commits from the cancelled chain in the same slot (`ExitStep` at the transported
    setup). The original portfolio and market data suffice for both steps.
    The receipt ends queuing exactly the new request at its new exit cap. -/
theorem vault_cancel_and_rerequest_exists {ix₂ : ByteArray}
    (S₁ : LocalTxSetup c (exitMetas vault receipt owner false []) [owner] ix pid)
    (S₂ : LocalTxSetup c RM [owner] ix₂ pid) (signed : P.Signed [owner]) (R : Bound pid vault receipt owner c)
    (N : Pinned vault pfl perc c) {pnl : UInt64}
    (F : PortfolioReady c RM pfl perc pnl)
    (navFit : (equity (pflOf c pfl)).toNat + pnl.toNat < 2 ^ 64) (tag₁ : byteArrayRead ix 0 = 6)
    (packet : 0 < ix.size) (pend : (recOf c receipt).pending ≤ (vaultOf c vault).totalPending)
    (tag₂ : byteArrayRead ix₂ 0 = 5) (len : 9 ≤ ix₂.size) (pos : 0 < ixReq ix₂)
    (le : ixReq ix₂ ≤ (recOf c receipt).shares) (tot : (recOf c receipt).shares ≤ (vaultOf c vault).totalShares)
    (dead : DEAD_PV_SHARES ≤ (vaultOf c vault).totalShares - ixReq ix₂)
    (due : c.slot.toNat + (vaultOf c vault).delay.toNat < 2 ^ 64)
    (fitPend : ((vaultOf c vault).totalPending - (recOf c receipt).pending).toNat + (ixReq ix₂).toNat < 2 ^ 64) :
    ∃ t₁ t₂, ExitStep P pid PercolatorVault.dispatch S₁ exitD t₁ ∧
      ∃ S₂' : LocalTxSetup (commitTx c (exitMetas vault receipt owner false []) [owner] t₁) RM [owner] ix₂ pid,
        ExitStep P pid PercolatorVault.dispatch S₂' exitD t₂ ∧
        recOf (commitTx (commitTx c (exitMetas vault receipt owner false []) [owner] t₁) RM [owner] t₂) receipt =
          requested c vault pfl ix₂ (cancelled (recOf c receipt) c.slot) ∧
        vaultOf (commitTx (commitTx c (exitMetas vault receipt owner false []) [owner] t₁) RM [owner] t₂) vault =
          { vaultOf c vault with
            totalPending := (vaultOf c vault).totalPending - (recOf c receipt).pending + ixReq ix₂ } := by
  obtain ⟨t₁, p₁, q₁, v₁⟩ := vault_cancel_withdraw_exists (P := P) S₁ signed R tag₁ packet pend
  have ⟨nv, nr⟩ : pfl ≠ vault ∧ pfl ≠ receipt := ⟨S₂.key_ne (i := ⟨3, slot!⟩) (j := ⟨0, slot!⟩)
    (Fin.ne_of_val_ne (show 3 ≠ 0 by decide)), S₂.key_ne (i := ⟨3, slot!⟩) (j := ⟨1, slot!⟩)
      (Fin.ne_of_val_ne (show 3 ≠ 1 by decide))⟩
  have hp := p₁.view pfl (show pfl ∉ [vault, receipt] by simp [nv, nr])
  have hP : pflOf (commitTx c (exitMetas vault receipt owner false []) [owner] t₁) pfl = pflOf c pfl :=
    congrArg (fun a : ChainAcct => PortfolioHeader.readBytes a.data) hp
  obtain ⟨t₂, p₂, q₂, v₂⟩ := vault_request_withdraw_exists (P := P) (p₁.chain.setup S₂) signed ⟨(p₁.shape
    vault).owner.trans R.vOwner, (p₁.shape vault).size.trans R.vSize, v₁ ▸ R.vMagic, (p₁.shape receipt).owner.trans
    R.rOwner, (p₁.shape receipt).size.trans R.rSize, q₁ ▸ R.rMagic, q₁ ▸ R.rVault, q₁ ▸ R.rMine⟩ ⟨v₁ ▸ N.percKey,
    v₁ ▸ N.pflKey, hp ▸ N.owner, hp ▸ N.size, hP ▸ N.magic, hP ▸ N.fits⟩
    (F.after_cancel (p₁.chain.setup S₂) slot! rfl fun k hk => p₁.view k hk)
    (hP ▸ navFit) tag₂ len pos (q₁ ▸ le) (q₁ ▸ v₁ ▸ tot) (v₁ ▸ dead) (q₁ ▸ rfl) (v₁ ▸ due) (v₁ ▸ fitPend)
  refine ⟨t₁, t₂, p₁, _, p₂, q₂.trans ?_, v₂.trans (by rw [v₁])⟩
  unfold requested
  rw [q₁, v₁, hP]
  rfl
/-- **Payout of a matured request** (`WithdrawVault`'s queue gate): with a delay set, a pending request covering
    `burn` and the unlock slot reached, `pvQueuedPayout` returns exactly `min(live, floor(burn * exitCap /
    pending))`, the live pro-rata share capped by the request-time snapshot (`exitCap` itself when `burn = pending`).
    The handler sends this amount through Core's `WithdrawCollateral` CPI, a step this file does not prove. -/
theorem fwd_queuedPayout {rData : Ptr} {s : SvmState} {delay burn live slot : UInt64} (hd : 0 < delay)
    (pos : 0 < s.readU64 (rData + PvRecOff.pendingWithdrawShares))
    (le : burn ≤ s.readU64 (rData + PvRecOff.pendingWithdrawShares))
    (due : s.readU64 (rData + PvRecOff.withdrawUnlockSlot) ≤ slot) (room : StackRoom s 8) :
    TxForward.TxExecution (fun _ => False) (pvQueuedPayout rData delay burn live slot) s fun r _ =>
      r = min live (UInt64.ofNat (floorMulDiv burn.toNat (s.readU64 (rData + PvRecOff.exitCapPayout)).toNat
        (s.readU64 (rData + PvRecOff.pendingWithdrawShares)).toNat)) := by
  have md := fwd_md burn (s.readU64 (rData + PvRecOff.exitCapPayout)) (s.readU64 (rData +
      PvRecOff.pendingWithdrawShares)) s (fun h => UInt64.lt_irrefl 0 (h ▸ pos)) (Nat.lt_of_le_of_lt
    (Nat.div_le_of_le_mul (Nat.mul_le_mul_right _ (UInt64.le_iff_toNat_le.mp le))) (UInt64.toNat_lt _)) room
  have ⟨g1, g2, g3⟩ : decide (s.readU64 (rData + PvRecOff.pendingWithdrawShares) > 0) = true ∧ decide (burn ≤
      s.readU64 (rData + PvRecOff.pendingWithdrawShares)) = true ∧ decide (slot ≥ s.readU64 (rData +
      PvRecOff.withdrawUnlockSlot)) = true := ⟨decide_eq_true pos, decide_eq_true le, decide_eq_true due⟩
  unfold pvQueuedPayout pvExitCapLimit
  rw [ite_eq_left hd]
  show TxForward.TxExecution _ _ _ _
  iterate 6 svm_fwd_step
  exact ⟨_, _, (TxForward.fwd_bind md.1 (TxForward.fwd_pure _ (if live ≤ _ then live else _))).weaken
    fun _ hx => hx.elim id id, rfl⟩
open Lean Elab Command in
#eval show CommandElabM Unit from
  liftTermElabM (LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.PromiseVaultDelayedExitFwd.")
end Percolator.Verify.PromiseVaultDelayedExitFwd
