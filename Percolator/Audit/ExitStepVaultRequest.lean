import Percolator.Audit.ExitStepQueueInstances

/-!
# Percolator.Audit.ExitStepVaultRequest

Vault Op 5 (`RequestWithdrawVault`) as an `ExitStepIff` instance. Its handler scans the trailing market
accounts before the queue update, so the setup `PvRequestPre` reads them from the `Scope`.
-/

set_option autoImplicit false

namespace Percolator.Audit

open LeanSVM LeanSVM.Verify LeanSVM.Verify.Query LeanSVM.Verify.HandlerContract
open LeanSVM.Verify.ConstructiveChainAuto LeanSVM.Verify.ConstructiveExitAuto LeanSVM.Verify.ExitViewAuto
open LeanSVM.Verify.DslLiveness LeanSVM.Verify.TxForward
open LeanSVM.Verify.CheckedDispatch (bind_ok)
open LeanSVM.Verify.VerifiedHandler (prefixIndex)

section Vault
open Percolator.PercolatorVault Percolator.Verify.PromiseVaultDelayedExitFwd
open Percolator.Verify.PromiseDelayedExitFwdKit
open Percolator.Verify Percolator.Vault.Proofs
open Percolator.Core.Kernels Percolator.Verify.TypedChainComposition SymExec
open LeanSVM.Verify.MathSpecs

def pvReqPos : RequestPos → Fin 5 | .vault => 0 | .receipt => 1 | .owner => 2 | .vaultPfl => 3 | .percProg => 4

/-- No leg of the portfolio account `a` is active. -/
def PvIdle (a : ChainAcct) : Prop := ∀ i : Fin MAX_LEGS.toNat, byteArrayRead a.data (legActive i).toNat = 0

/-- Op 5 setup. The vault portfolio is `PortfolioReady` (any mix of open and flat legs, with the trailing
    accounts in `s.metas` holding the markets of the open legs) and its NAV fits. The leg scan is derived for
    a `LocalTxSetup` transaction (all keys distinct, Agave size limits), or when no leg is active. -/
def PvRequestPre (x : Query.Inputs (Fin 5)) (s : Scope) (c : Chain) : Prop :=
  ∃ pnl, PortfolioReady c s.metas (x.key 3) (x.key 4) pnl ∧
    (equity (pflOf c (x.key 3))).toNat + pnl.toNat < 2 ^ 64 ∧
    (LocalTxSetup c s.metas s.signers x.ix s.program ∨ PvIdle (c.acctOrEmpty (x.key 3)))

/-- The typed `active` field of leg `i` is the byte at `legActive i`. -/
private theorem legOf_idle (a : ChainAcct) (i : Nat) (hi : i < 8)
    (idle : byteArrayRead a.data (legActive i).toNat = 0) : (legOf a i).active = 0 := by
  have off : (legActive i).toNat = portfolioLayout.slotOffNat i + Leg.activeOff.toNat :=
    (by decide : ∀ x : Fin 8, (legActive x.val).toNat = portfolioLayout.slotOffNat x.val + Leg.activeOff.toNat)
      ⟨i, hi⟩
  rw [show legOf a i = Leg.readBytes (sliceBytes a.data (portfolioLayout.slotOffNat i) Leg.size.toNat) from rfl]
  dsimp only [Leg.readBytes]
  rw [byteArrayRead_sliceBytes _ _ _ _ (by decide), ← off]
  exact idle

/-- A portfolio with no active leg needs no further setup. -/
theorem PvRequestPre.of_idle {x : Query.Inputs (Fin 5)} {s : Scope} {c : Chain}
    (idle : PvIdle (c.acctOrEmpty (x.key 3))) : PvRequestPre x s c := by
  have off : ∀ i < 8, (legOf (c.acctOrEmpty (x.key 3)) i).active = 0 := fun i hi =>
    legOf_idle (c.acctOrEmpty (x.key 3)) i hi (idle ⟨i, hi⟩)
  have zero : legSum Leg.posPnl (c.acctOrEmpty (x.key 3)) = 0 := by
    unfold legSum
    rw [show List.range MAX_LEGS.toNat = [0, 1, 2, 3, 4, 5, 6, 7] from rfl]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, off 0 (by decide), off 1 (by decide),
      off 2 (by decide), off 3 (by decide), off 4 (by decide), off 5 (by decide), off 6 (by decide),
      off 7 (by decide), ↓reduceIte, Nat.add_zero]
  have ready : PortfolioReady c s.metas (x.key 3) (x.key 4) 0 := by
    unfold PortfolioReady
    refine And.intro ?_ ?_
    · rw [zero]
      exact UInt64.toNat_zero
    · intro i hi L act _
      exact absurd (off i hi) act
  have fit : (equity (pflOf c (x.key 3))).toNat + (0 : UInt64).toNat < 2 ^ 64 := by
    rw [show (0 : UInt64).toNat = 0 from rfl, Nat.add_zero]
    exact UInt64.toNat_lt _
  exact ⟨0, ready, fit, .inr idle⟩

/-- Exact Op 5 guard. -/
def PvRequestEnabled (x : Query.Inputs (Fin 5)) (c : Chain) : Prop :=
  ∃ fs, PercolatorVault.requestAction.eval (reIdx pvReqPos x) c.slot = .ok fs

/-- The clock-and-NAV prefix of Op 5 succeeds on a flat, pinned portfolio. -/
private theorem flat_clock {c : Chain} {ms : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray} {pid : Pubkey}
    (S : StrictInput.Prefix 5 c ms sg ix pid) (h5 : 5 ≤ ms.length) {vault pfl perc : Pubkey}
    (kv : S.slots.key ⟨0, by omega⟩ = vault) (kp : S.slots.key ⟨3, by omega⟩ = pfl)
    (kq : S.slots.key ⟨4, by omega⟩ = perc) (N : Pinned vault pfl perc c)
    (vfit : PvVault.size.toNat ≤ (c.acctOrEmpty vault).data.size) (idle : ∀ i : Fin MAX_LEGS.toNat,
      byteArrayRead (S.slots.acct ⟨3, by omega⟩).data (legActive i).toNat = 0) :
    TxExecution (fun _ => False)
      (requestClock (UInt64.ofNat ms.length) (S.slots.slotPtr 0) (S.slots.slotPtr 3) (S.slots.slotPtr 4))
      S.slots.sPre fun r _ => r = c.slot := by
  have f (i : Nat) (h : i < 5) := S.facts i (by omega) h
  have ck := (fwd_clock_of PercolatorVault.getClockSlot) S.slots.sPre (S.room (by decide)) (by
    change STACK_MEM_HI.toNat % 8 = 0
    decide)
  have room64 := S.room (by decide : 264 ≤ STACK_MEM_HI.toNat)
  unfold requestClock
  show TxExecution _ _ _ _
  svm_fwd_step using [ck.1]
  have hmem := ck.1.mem
  simp only [← TypedEwmaAndOcoSpecs.ite_bind_solana]
  show TxExecution _ _ _ _
  svm_fwd_step using [fwd_mktStart_of S.slots (i := 4) (by omega) (f 4 (by decide)) hmem
    (UInt64.ofNat ms.length - 5)]
  refine fwd_ctx room64 ck.2 fun m s5 fS top ctx room5 => ?_
  have acc5 := hmem.trans_same fS
  have size : (S.slots.acct ⟨3, by omega⟩).data.size = PflOff.size.toNat := by
    have e : S.slots.acct ⟨3, by omega⟩ = c.acctOrEmpty pfl := kp ▸ rfl
    rw [e]
    exact N.size
  have fresh := fresh_of_idle_on S.slots (ip := 3) (by omega) (f 3 (by decide)) size idle 2
    (if (UInt64.ofNat ms.length - 5) > 0 then S.slots.slotPtr 5 else 0) (AccountView.keyPtr (S.slots.slotPtr 4))
    (UInt64.ofNat ms.length - 5)
  have navFit : (equity (pflOf c pfl)).toNat + (0 : UInt64).toNat < 2 ^ 64 := UInt64.toNat_lt _
  show TxExecution _ _ _ _
  svm_fwd_step using [fwd_nav_on S.slots (iv := 0) (ip := 3) (iq := 4) (by omega) (by omega) (by omega)
    (f 0 (by decide)) (f 3 (by decide)) (f 4 (by decide)) (fun _ => rfl) kv kp kq N vfit fresh navFit
    acc5 top ctx room5]
  exact ⟨c.slot, _, TxForward.fwd_pure _ c.slot, rfl⟩

/-- A successful run of Op 5's query update has executed the clock prefix at the chain slot. -/
private theorem clock_of_run {c : Chain} {ms : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray} {pid : Pubkey}
    (S : StrictInput.Prefix 5 c ms sg ix pid) (h5 : 5 ≤ ms.length) {t : SvmState} {u : Unit}
    (h : PercolatorVault.requestAction.run
      (requestClock (UInt64.ofNat ms.length) (S.slots.slotPtr 0) (S.slots.slotPtr 3) (S.slots.slotPtr 4))
      (Query.slotCursor S.slots fun i => prefixIndex 5 h5 (pvReqPos i)) S.slots.sPre = .ok u t) :
    ∃ wClk, TxExecState (fun _ => False)
      (requestClock (UInt64.ofNat ms.length) (S.slots.slotPtr 0) (S.slots.slotPtr 3) (S.slots.slotPtr 4))
      S.slots.sPre c.slot wClk := by
  let index : RequestPos → Fin ms.length := fun i => prefixIndex 5 h5 (pvReqPos i)
  unfold Query.Update2.run at h
  obtain ⟨_, wReq, hReq, h⟩ := (bind_ok_iff ..).mp h
  have len : 9 ≤ ix.size ∧ wReq = S.slots.sPre := by
    simp only [SolanaM.require] at hReq
    split at hReq
    · rename_i hG
      obtain ⟨_, hW⟩ := SvmStep.ok.inj hReq
      have lt : ix.size < 2 ^ 64 := by
        have := S.bounds.2.2
        omega
      simp only [ge_iff_le, UInt64.le_iff_toNat_le, Query.slotCursor, TxBuilderAuto.ixSlice,
        UInt64.toNat_ofNat', Nat.mod_eq_of_lt lt] at hG
      exact ⟨of_decide_eq_true hG, hW.symm⟩
    · cases hReq
  obtain ⟨len, rfl⟩ := len
  obtain ⟨_, _, hQ, h⟩ := (bind_ok_iff ..).mp h
  have dec := Query.decodeSlots S.slots index (fun i => S.full _ (pvReqPos i).isLt)
    (MemStackOr.refl S.slots.sPre _) len
  have run := PercolatorVault.requestAction.read.valid dec
    (requestWithdrawVault_bounded (Query.inputs c ms sg ix pid index) len)
  rw [run] at hQ
  cases hE : PercolatorVault.requestAction.read.eval (Query.inputs c ms sg ix pid index) with
  | error e => simp [hE, Query.result] at hQ
  | ok a =>
    simp only [hE, Query.result, SvmStep.ok.injEq] at hQ
    obtain ⟨_, rfl⟩ := hQ
    obtain ⟨slot, wClk, hClk, _⟩ := (bind_ok_iff ..).mp h
    have ck := (fwd_clock_of PercolatorVault.getClockSlot) S.slots.sPre (S.room (by decide)) (by
      change STACK_MEM_HI.toNat % 8 = 0
      decide)
    have mkt := fwd_mktStart_of S.slots (i := 4) (by omega) (S.facts 4 (by omega) (by decide)) ck.1.mem
      (UInt64.ofNat ms.length - 5)
    have room : 320 ≤ STACK_MEM_HI.toNat := (S.room (k := 320) (by decide)).1
    obtain ⟨_, time⟩ := requestClock_step_ok rfl room ck.1 ck.2 mkt hClk
    exact ⟨_, time⟩

private theorem take_pv_marker {α : Type} {p : AccountView} {f : Unit → SolanaM α} {s t : SvmState} {r : α}
    (h : (PercolatorVault.requireNonDup p >>= f) s = .ok r t) : s.mem p = ABI.nonDupMarker ∧ f () s = .ok r t := by
  obtain ⟨_, _, h0, h⟩ := (bind_ok_iff ..).mp h
  unfold PercolatorVault.requireNonDup at h0
  obtain ⟨b, _, hl, hr⟩ := (bind_ok_iff ..).mp h0
  obtain ⟨rfl, rfl⟩ := SvmStep.ok.inj hl
  simp only [SolanaM.require] at hr
  split at hr
  · rename_i hm
    exact ⟨beq_iff_eq.mp hm, (SvmStep.ok.inj hr).2 ▸ h⟩
  · cases hr

/-- A successful Op 5 has checked the marker of each of its five accounts. -/
private theorem request_markers {c : Chain} {ms : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray}
    {pid : Pubkey} (hB : AgaveTxBounds c ms sg ix) (h5 : 5 ≤ ms.length) {t : SvmState} {u : Unit}
    (h : handleRequestWithdrawVault ACC_MEM_LO (serializeTx c ms sg ix pid) = .ok u t) :
    ∀ k < 5, (serializeTx c ms sg ix pid).mem (accPtr ACC_MEM_LO (txAccSpecs c ms sg) k) = ABI.nonDupMarker := by
  let b := canonical hB pid
  change handleRequestWithdrawVault ACC_MEM_LO b.sPre = .ok u t at h
  unfold handleRequestWithdrawVault at h
  rw [bind_ok (TxBuilderAuto.parseIxOnly_ok b)] at h
  dsimp only at h
  obtain ⟨_, _, hReq, h⟩ := (bind_ok_iff ..).mp h
  simp only [SolanaM.require] at hReq
  split at hReq
  rotate_left
  · cases hReq
  obtain ⟨_, rfl⟩ := SvmStep.ok.inj hReq
  rw [bind_ok (b.nextCursor_at (by omega)), bind_ok (b.nextCursor_at (by omega)),
    bind_ok (b.nextCursor_at (by omega)), bind_ok (b.nextCursor_at (by omega))] at h
  obtain ⟨m0, h⟩ := take_pv_marker h
  obtain ⟨m1, h⟩ := take_pv_marker h
  obtain ⟨m2, h⟩ := take_pv_marker h
  obtain ⟨m3, h⟩ := take_pv_marker h
  obtain ⟨m4, h⟩ := take_pv_marker h
  exact fun
    | 0, _ => m0 | 1, _ => m1 | 2, _ => m2 | 3, _ => m3 | 4, _ => m4 | k + 5, hk => absurd hk (by omega)

/-- The clock-and-NAV prefix of Op 5 succeeds on a pinned, `PortfolioReady` portfolio with open legs. -/
private theorem open_clock {c : Chain} {ms : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray} {pid : Pubkey}
    (L : LocalTxSetup c ms sg ix pid) (h5 : 5 ≤ ms.length) {vault pfl perc : Pubkey}
    (kv : L.slots.key ⟨0, by omega⟩ = vault) (kp : L.slots.key ⟨3, by omega⟩ = pfl)
    (kq : L.slots.key ⟨4, by omega⟩ = perc) (N : Pinned vault pfl perc c)
    (vfit : PvVault.size.toNat ≤ (c.acctOrEmpty vault).data.size) {pnl : UInt64}
    (size : (c.acctOrEmpty (ms[3]'(by omega)).key).data.size = PflOff.size.toNat)
    (ready : PortfolioReady c ms (ms[3]'(by omega)).key (ms[4]'(by omega)).key pnl)
    (navFit : (equity (pflOf c pfl)).toNat + pnl.toNat < 2 ^ 64) :
    TxExecution (fun _ => False)
      (requestClock (UInt64.ofNat ms.length) (L.slots.slotPtr 0) (L.slots.slotPtr 3) (L.slots.slotPtr 4))
      L.slots.sPre fun r _ => r = c.slot := by
  have ck := (fwd_clock_of PercolatorVault.getClockSlot) L.slots.sPre (L.room (by decide)) (stack_aligned L)
  have room64 : StackRoom L.slots.sPre 264 := L.room (by decide)
  unfold requestClock
  show TxExecution _ _ _ _
  svm_fwd_step using [ck.1]
  have hmem := ck.1.mem
  simp only [← TypedEwmaAndOcoSpecs.ite_bind_solana]
  show TxExecution _ _ _ _
  svm_fwd_step using [fwd_mktStart L (i := 4) (by omega) hmem (UInt64.ofNat ms.length - 5)]
  refine fwd_ctx room64 ck.2 fun m s5 fS top ctx room5 => ?_
  have acc5 := hmem.trans_same fS
  show TxExecution _ _ _ _
  svm_fwd_step using [fwd_nav L (iv := 0) (ip := 3) (iq := 4) (by omega) (by omega) (by omega) kv kp kq N
    vfit (reqFresh_of_ready L h5 size ready) navFit acc5 top ctx room5]
  exact ⟨c.slot, _, TxForward.fwd_pure _ c.slot, rfl⟩

/-- Op 5 rejects fewer than five accounts. -/
private theorem request_short {c : Chain} {ms : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray} {pid : Pubkey}
    (hB : AgaveTxBounds c ms sg ix) (short : ms.length < 5) :
    Contract.succeeded (handleRequestWithdrawVault ACC_MEM_LO (serializeTx c ms sg ix pid)) = false := by
  cases hr : handleRequestWithdrawVault ACC_MEM_LO (serializeTx c ms sg ix pid) with
  | err e t => rfl
  | ok u t =>
    let b := canonical hB pid
    change handleRequestWithdrawVault ACC_MEM_LO b.sPre = .ok u t at hr
    unfold handleRequestWithdrawVault at hr
    rw [bind_ok (TxBuilderAuto.parseIxOnly_ok b)] at hr
    dsimp only at hr
    obtain ⟨_, _, hReq, _⟩ := (bind_ok_iff ..).mp hr
    have no : decide (UInt64.ofNat ms.length ≥ 5) = false := by
      rw [decide_eq_false_iff_not, ge_iff_le, UInt64.le_iff_toNat_le, UInt64.toNat_ofNat',
        Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt hB.1 (by decide))]
      change ¬ 5 ≤ ms.length
      omega
    simp only [SolanaM.require, no, Bool.false_eq_true, ↓reduceIte] at hReq
    cases hReq

/-- **Vault Op 5** `RequestWithdrawVault`, on open or flat portfolios. -/
theorem pvRequest_exitStep : ExitStepIff pvDispatch 5 (fun _ : Fin 5 => .distinct) PvRequestPre
      (fun x _ c => PvRequestEnabled x c) none
      (fun x s c => (PercolatorVault.requestAction.model (reIdx pvReqPos x) c.slot).commit s c) := by
  refine exitStep_of_queue _ _ _ _ _ (fun c pid ms sg ix S hLen hPos hOp => ?_)
    (fun c pid ms sg ix hB hPos hOp hLen hAl => ?_) (fun c pid ms sg ix hB hPos hOp short => ?_)
  · intro x ⟨pnl, ready, navSum, scan⟩
    let index : RequestPos → Fin ms.length := fun i => prefixIndex 5 hLen (pvReqPos i)
    let run := PercolatorVault.requestAction.run
      (requestClock (UInt64.ofNat ms.length) (S.slots.slotPtr 0) (S.slots.slotPtr 3) (S.slots.slotPtr 4))
      (Query.slotCursor S.slots index)
    have op := StrictInput.opcode S.bounds hOp (by decide) pid STACK_MEM_HI
    have msNat : (UInt64.ofNat ms.length).toNat = ms.length := by
      rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt S.bounds.1 (by decide))]
    have route : PercolatorVault.dispatch ACC_MEM_LO S.slots.sPre = run S.slots.sPre := by
      refine (TypedCertifiedPercolatorVault.dispatch_eq_of_opcode op).trans ?_
      change handleRequestWithdrawVault ACC_MEM_LO S.slots.sPre = _
      unfold handleRequestWithdrawVault
      rw [bind_ok (TxBuilderAuto.parseIxOnly_ok S.slots)]
      dsimp only
      have req : (SolanaM.require (decide (UInt64.ofNat ms.length ≥ 5)) Err.invalidInstructionData)
          S.slots.sPre = .ok () S.slots.sPre := by
        have ge : decide (UInt64.ofNat ms.length ≥ 5) = true :=
          decide_eq_true (UInt64.le_iff_toNat_le.mpr (msNat.symm ▸ hLen))
        simp only [SolanaM.require, ge, ↓reduceIte]
        rfl
      rw [bind_ok req, bind_ok (S.slots.nextCursor_at (by omega)), bind_ok (S.slots.nextCursor_at (by omega)),
        bind_ok (S.slots.nextCursor_at (by omega)), bind_ok (S.slots.nextCursor_at (by omega))]
      have nd : ∀ k (hk : k < ms.length), k < 5 →
          PercolatorVault.requireNonDup (S.slots.slotPtr k) S.slots.sPre = .ok () S.slots.sPre := by
        intro k hk h
        unfold PercolatorVault.requireNonDup
        change (rawLoadU8 (S.slots.slotPtr k) >>= fun b =>
          SolanaM.require (b == ABI.nonDupMarker) PErr.aliasedAccounts) S.slots.sPre = .ok () S.slots.sPre
        have load : rawLoadU8 (S.slots.slotPtr k) S.slots.sPre = .ok ABI.nonDupMarker S.slots.sPre := by
          simp only [rawLoadU8, SvmState.readU8]
          rw [(S.facts k hk h).marker]
        rw [bind_ok load]
        simp only [BEq.rfl, SolanaM.require, ↓reduceIte]
        rfl
      rw [bind_ok (nd 0 (by omega) (by decide)), bind_ok (nd 1 (by omega) (by decide)),
        bind_ok (nd 2 (by omega) (by decide)), bind_ok (nd 3 (by omega) (by decide)),
        bind_ok (nd 4 (by omega) (by decide))]
      exact congrArg (fun cur => PercolatorVault.requestAction.run
          (requestClock (UInt64.ofNat ms.length) (S.slots.slotPtr 0) (S.slots.slotPtr 3) (S.slots.slotPtr 4))
          cur S.slots.sPre) (by
        congr 1
        funext i
        cases i
        all_goals rfl)
    have verified : ∀ wClk, TxExecState (fun _ => False)
        (requestClock (UInt64.ofNat ms.length) (S.slots.slotPtr 0) (S.slots.slotPtr 3) (S.slots.slotPtr 4))
        S.slots.sPre c.slot wClk →
        (Contract.succeeded (PercolatorVault.dispatch ACC_MEM_LO (serializeTx c ms sg ix pid)) = true ↔
          PvRequestEnabled x c) ∧
        (Contract.succeeded (PercolatorVault.dispatch ACC_MEM_LO (serializeTx c ms sg ix pid)) = true →
          (executeChainTxn c pid PercolatorVault.dispatch ms sg ix).accts =
            (PercolatorVault.requestAction.model (reIdx pvReqPos x) c.slot).commit ⟨pid, ms, sg⟩ c) := by
      intro wClk time
      have ver := Query.Update2.verifySlots PercolatorVault.requestAction requestWithdrawVault_safe
        requestWithdrawVault_bounded S.slots index (fun i => S.full _ (pvReqPos i).isLt) STACK_MEM_HI
        c.slot time route
      exact of_outcome (Contract.refines (prog := PercolatorVault.dispatch) (ix := ix) ver.valid)
        (PercolatorVault.requestAction.enabled requestWithdrawVault_safe index c.slot)
    have clock : PvRequestEnabled x c ∨ Contract.succeeded (PercolatorVault.dispatch ACC_MEM_LO S.slots.sPre) = true →
        ∃ wClk, TxExecState (fun _ => False)
          (requestClock (UInt64.ofNat ms.length) (S.slots.slotPtr 0) (S.slots.slotPtr 3) (S.slots.slotPtr 4))
          S.slots.sPre c.slot wClk := by
      rintro (⟨fs, hEval⟩ | hOk)
      · obtain ⟨_, a, read, b, comp, _, _⟩ := (Query.Update2.eval_ok ..).mp hEval
        svm_query_ok [PercolatorVault.requestAction, requestQuery] at read
        obtain ⟨_, _, _, _, ⟨_, vsz, _⟩, percK, _, _, _, _, _, _, _, pflK, pflOwn, pflSz, pflMag, hA⟩ := read
        subst hA
        have sizeEq : ∀ (k : Fin 5) (w : UInt64), UInt64.ofNat (x.acct k).data.size = w →
            (x.acct k).data.size = w.toNat := by
          intro k w h
          have lt : (x.acct k).data.size < 2 ^ 64 := Nat.lt_of_le_of_lt (Nat.le_add_right _ _)
            (S.bounds.2.1 _ (List.getElem_mem (Nat.lt_of_lt_of_le k.isLt hLen)))
          rw [← h, UInt64.toNat_ofNat', Nat.mod_eq_of_lt lt]
        have fits : (pflOf c (x.key 3)).capital.toNat + (pflOf c (x.key 3)).totalLockedMm.toNat < 2 ^ 64 := by
          simp only [PercolatorVault.requestAction, requestCompute, requestComputeSpec,
            Query.Scalar.eval_ok_bind, Query.Scalar.add, Query.succeeds_test] at comp
          obtain ⟨_, _, _, tot, _⟩ := comp
          exact tot.1
        have N : Pinned (x.key 0) (x.key 3) (x.key 4) c :=
          ⟨(of_decide_eq_true percK).symm, (of_decide_eq_true pflK).symm, of_decide_eq_true pflOwn,
            sizeEq 3 _ pflSz, pflMag, fits⟩
        have vfit : PvVault.size.toNat ≤ (c.acctOrEmpty (x.key 0)).data.size := Nat.le_of_eq (sizeEq 0 _ vsz).symm
        rcases scan with L | idle
        · have size : (c.acctOrEmpty (x.key 3)).data.size = PflOff.size.toNat := N.size
          obtain ⟨_, w, time, rfl⟩ := open_clock L hLen rfl rfl rfl N vfit size ready navSum
          exact ⟨w, time⟩
        · obtain ⟨_, w, time, rfl⟩ := flat_clock S hLen rfl rfl rfl N vfit idle
          exact ⟨w, time⟩
      · rw [route] at hOk
        cases hr : run S.slots.sPre with
        | err e t =>
          rw [hr] at hOk
          cases hOk
        | ok u t => exact clock_of_run S hLen hr
    refine ⟨⟨fun h => ?_, fun h => ?_⟩, fun h => ?_⟩
    · obtain ⟨w, time⟩ := clock (.inr h)
      exact (verified w time).1.mp h
    · obtain ⟨w, time⟩ := clock (.inl h)
      exact (verified w time).1.mpr h
    · obtain ⟨w, time⟩ := clock (.inr h)
      exact (verified w time).2 h
  · have op := StrictInput.opcode hB hOp (by decide) pid STACK_MEM_HI
    rw [show PercolatorVault.dispatch ACC_MEM_LO (serializeTx c ms sg ix pid) =
      handleRequestWithdrawVault ACC_MEM_LO (serializeTx c ms sg ix pid) from
      TypedCertifiedPercolatorVault.dispatch_eq_of_opcode op]
    cases hr : handleRequestWithdrawVault ACC_MEM_LO (serializeTx c ms sg ix pid) with
    | err e t => rfl
    | ok u t => exact absurd hAl (not_aliased_of_markers hB hLen (request_markers hB hLen hr))
  · have op := StrictInput.opcode hB hOp (by decide) pid STACK_MEM_HI
    rw [show PercolatorVault.dispatch ACC_MEM_LO (serializeTx c ms sg ix pid) =
      handleRequestWithdrawVault ACC_MEM_LO (serializeTx c ms sg ix pid) from
      TypedCertifiedPercolatorVault.dispatch_eq_of_opcode op]
    exact request_short hB short

end Vault

end Percolator.Audit
