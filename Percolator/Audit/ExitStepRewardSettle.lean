import Percolator.Audit.ExitStepRewardCommit
import Percolator.Reward.Proofs.RewardFwdUtil
import Percolator.Verify.TypedCertifiedRewardModule

/-!
# Percolator.Audit.ExitStepRewardSettle

Both directions of Reward Op 3 `SettleEpoch` on an epoch with no bids, over the real dispatcher and any account
list whose first six keys are distinct: success iff `RwSettleZeroEnabled`, with the exact committed accounts.
-/

set_option autoImplicit false

namespace Percolator.Audit

open LeanSVM LeanSVM.Verify LeanSVM.Verify.Query LeanSVM.Verify.HandlerContract
open LeanSVM.Verify.ConstructiveChainAuto LeanSVM.Verify.TxForward
open LeanSVM.Verify.TxCommitFrame LeanSVM.Verify.VerifiedHandler LeanSVM.Verify.DoStep
open LeanSVM.Verify.CheckedDispatch (bind_ok)
open LeanSVM.AccountView (dataPtr keyPtr ownerPtr)
open LeanSVM.Verify.HandlerContract.Contract (Words words writeWords)
open Percolator.RewardModule Percolator.Reward.Audit
open Percolator.Verify.TypedCertifiedRewardModule (dispatch_eq_of_opcode)

variable {c : Chain} {ms : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray} {pid : Pubkey}

theorem rw_settle_zero_run (S : StrictInput.Prefix 6 c ms sg ix pid) (hLen : 6 ≤ ms.length)
    (_ : 0 < ix.size) (hOp : byteArrayRead ix 0 = 3) :
    let x := Query.inputs c ms sg ix pid (prefixIndex 6 hLen)
    epTotalBids (x.acct 1).data = 0 →
    (Contract.succeeded (RewardModule.dispatch ACC_MEM_LO (serializeTx c ms sg ix pid)) = true ↔
      RwSettleZeroEnabled x c) ∧
    (Contract.succeeded (RewardModule.dispatch ACC_MEM_LO (serializeTx c ms sg ix pid)) = true →
      (executeChainTxn c pid RewardModule.dispatch ms sg ix).accts =
        (rwSettleZeroContract x).commit ⟨pid, ms, sg⟩ c) := by
  intro x hTot
  let b := canonical S.bounds pid
  have f0 := S.facts 0 (by omega) (by decide)
  have f1 := S.facts 1 (by omega) (by decide)
  have f3 := S.facts 3 (by omega) (by decide)
  have f4 := S.facts 4 (by omega) (by decide)
  have f5 := S.facts 5 (by omega) (by decide)
  have nd (k : Nat) (hk : k < 6) : requireNonDup (b.slotPtr k) b.sPre = .ok () b.sPre :=
    (AccountView.requireNonDup_ok_iff ..).mpr ⟨(S.facts k (by omega) hk).marker, rfl⟩
  have cur (k : Nat) (hk : k < ms.length) :
      AccountView.nextCursor (b.slotPtr k) b.sPre = .ok (b.slotPtr (k + 1)) b.sPre := b.nextCursor_at hk
  have route := dispatch_eq_of_opcode (StrictInput.opcode S.bounds hOp (by decide) pid STACK_MEM_HI)
  change RewardModule.dispatch ACC_MEM_LO b.sPre = handleSettleEpoch ACC_MEM_LO b.sPre at route
  change (Contract.succeeded (RewardModule.dispatch ACC_MEM_LO b.sPre) = true ↔ _) ∧
    (Contract.succeeded (RewardModule.dispatch ACC_MEM_LO b.sPre) = true →
      (executeChainTxn c pid RewardModule.dispatch ms sg ix).accts = _)
  unfold executeChainTxn
  change _ ∧ (_ → (match RewardModule.dispatch ACC_MEM_LO b.sPre with
    | .ok () t => commitTx c ms sg t
    | .err _ _ => c).accts = _)
  rw [route]
  obtain ⟨w, hSlot, _, hW, _⟩ := Percolator.Reward.Proofs.fwd_getSlot_plain b.sPre rfl
  have sz0 (h : (x.acct 0).data.size = 408) (off : Nat) (hoff : off ≤ 408) : off ≤ (b.acct ⟨0, by omega⟩).data.size :=
    Nat.le_trans hoff (Nat.le_of_eq h.symm)
  have sz1 (h : (x.acct 1).data.size = 112) (off : Nat) (hoff : off ≤ 112) : off ≤ (b.acct ⟨1, by omega⟩).data.size :=
    Nat.le_trans hoff (Nat.le_of_eq h.symm)
  let p0 := dataPtr (b.slotPtr 0)
  let p1 := dataPtr (b.slotPtr 1)
  let post := writeWords p0 (writeWords p1 (w.writeU8 (p1 + EpochOff.settled) 1) [(EpochOff.quotePaid, 0)])
    (rwZeroCfgWords (x.acct 0).data (x.acct 1).data)
  have len0 : b.sPre.readU64 (b.slotPtr 0 + ABI.accDataLenOffset) = RewOff.size ↔ (x.acct 0).data.size = 408 := by
    have lim : (b.slotPtr 0).toNat + 88 + (x.acct 0).data.size + ABI.maxPermittedDataIncrease.toNat < 2 ^ 64 := f0.fits
    rw [f0.dataLen]
    change UInt64.ofNat (x.acct 0).data.size = 408 ↔ _
    constructor
    · intro h
      have := congrArg UInt64.toNat h
      rwa [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)] at this
    · intro h
      rw [h]
      rfl
  have len1 : b.sPre.readU64 (b.slotPtr 1 + ABI.accDataLenOffset) = EpochOff.size ↔ (x.acct 1).data.size = 112 := by
    have lim : (b.slotPtr 1).toNat + 88 + (x.acct 1).data.size + ABI.maxPermittedDataIncrease.toNat < 2 ^ 64 := f1.fits
    rw [f1.dataLen]
    change UInt64.ofNat (x.acct 1).data.size = 112 ↔ _
    constructor
    · intro h
      have := congrArg UInt64.toNat h
      rwa [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)] at this
    · intro h
      rw [h]
      rfl
  have main : ∀ t, handleSettleEpoch ACC_MEM_LO b.sPre = .ok () t ↔ RwSettleZeroEnabled x c ∧
      log64 EVT_SETTLE_EPOCH (byteArrayReadU64 (x.acct 1).data EpochOff.epochId.toNat) 0 0
        (rwZeroRate (byteArrayReadU64 (x.acct 0).data RewOff.reserveRateE6.toNat)) post = .ok () t := by
    intro t
    have nc (k : Nat) (hk : k < 5) :
        AccountView.nextCursor (b.slotPtr k) b.sPre = .ok (b.slotPtr (k + 1)) b.sPre := cur k (by omega)
    unfold handleSettleEpoch
    rw [bind_ok (TxBuilderAuto.parseIxOnly_ok b)]
    dsimp only
    rw [do_require_bind_ok, bind_ok (nc 0 (by decide)), bind_ok (nc 1 (by decide)), bind_ok (nc 2 (by decide)),
      bind_ok (nc 3 (by decide)), bind_ok (nc 4 (by decide)), bind_ok (nd 0 (by decide)),
      bind_ok (nd 1 (by decide)), bind_ok (nd 2 (by decide)), bind_ok (nd 3 (by decide)),
      bind_ok (nd 4 (by decide)), bind_ok (nd 5 (by decide)), bind_ok (fwd_isWritable _ _).run,
      do_require_bind_ok, bind_ok (fwd_isWritable _ _).run, do_require_bind_ok]
    simp only [checkRewardCfg, checkEpochAcc, rw_bind_assoc]
    rw [bind_ok (fwd_pubkeyEq _ _ _).run, do_require_bind_ok, bind_ok (fwd_dataLen _ _).run, do_require_bind_ok,
      bind_ok (fwd_loadU32 _ _ _).run, do_require_bind_ok, bind_ok (fwd_pubkeyEq _ _ _).run, do_require_bind_ok,
      bind_ok (fwd_dataLen _ _).run, do_require_bind_ok, bind_ok (fwd_loadU32 _ _ _).run, do_require_bind_ok,
      bind_ok (fwd_pubkeyEq _ _ _).run, do_require_bind_ok, bind_ok (fwd_loadU64 _ _ _).run, do_require_bind_ok,
      bind_ok (fwd_pubkeyEq _ _ _).run, do_require_bind_ok, bind_ok (fwd_loadU8 _ _ _).run, do_require_bind_ok,
      bind_ok hSlot, bind_ok (fwd_loadU64 _ _ _).run, do_require_bind_ok, bind_ok (fwd_pubkeyEq _ _ _).run,
      do_require_bind_ok, bind_ok (fwd_pubkeyEq _ _ _).run, do_require_bind_ok,
      bind_ok (fwd_pubkeyEq _ _ _).run, do_require_bind_ok]
    iterate 4 rw [bind_ok (fwd_loadU64 _ _ _).run]
    iterate 2 rw [bind_ok (fwd_loadU8 _ _ _).run]
    have cnt : decide (UInt64.ofNat ms.length ≥ 6) = true := by
      have h : ms.length ≤ 255 := S.bounds.1
      refine decide_eq_true (UInt64.le_iff_toNat_le.mpr ?_)
      rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
      exact hLen
    by_cases size : (x.acct 0).data.size = 408 ∧ (x.acct 1).data.size = 112
    rotate_left
    · refine iff_of_false (fun h => size ?_) (fun h => size ⟨h.1.2.2.2.1, h.1.2.2.2.2.2.2.1⟩)
      exact ⟨len0.mp (beq_iff_eq.mp h.2.2.2.2.1), len1.mp (beq_iff_eq.mp h.2.2.2.2.2.2.2.1)⟩
    obtain ⟨hs0, hs1⟩ := size
    have span0 : SpanValid p0 408 := f0.spanValid (w := 408) (Nat.le_of_eq hs0.symm)
    have span1 : SpanValid p1 112 := f1.spanValid (w := 112) (Nat.le_of_eq hs1.symm)
    have frameW {base sz off : UInt64} (hv : SpanValid base sz) (fit : off.toNat + 8 ≤ sz.toNat) :
        w.readU64 (base + off) = b.sPre.readU64 (base + off) :=
      hW.readU64_outside hv fit (fun _ _ h => h)
    have r64_0 (off : UInt64) (fit : off.toNat + 8 ≤ 408) :
        w.readU64 (p0 + off) = byteArrayReadU64 (x.acct 0).data off.toNat :=
      (frameW span0 fit).trans (f0.readU64 off (Nat.le_trans fit (Nat.le_of_eq hs0.symm)))
    have r64_1 (off : UInt64) (fit : off.toNat + 8 ≤ 112) :
        w.readU64 (p1 + off) = byteArrayReadU64 (x.acct 1).data off.toNat :=
      (frameW span1 fit).trans (f1.readU64 off (Nat.le_trans fit (Nat.le_of_eq hs1.symm)))
    have r8_0 (off : UInt64) (fit : off.toNat + 1 ≤ 408) :
        w.readU8 (p0 + off) = byteArrayRead (x.acct 0).data off.toNat :=
      (hW.readU8_outside span0 fit (fun h => h)).trans (f0.readU8 off (Nat.le_trans fit (Nat.le_of_eq hs0.symm)))
    have kw0 (off : UInt64) (fit : off.toNat + 32 ≤ 408) :
        readPubkey w (p0 + off) = byteArrayReadPubkey (x.acct 0).data off.toNat :=
      (hW.readPubkey_outside span0 fit (fun _ _ h => h)).trans
        (f0.readPubkey off (Nat.le_trans fit (Nat.le_of_eq hs0.symm)))
    have kSlot (k : Fin 6) (h : SlotFacts S.slots k.val (Nat.lt_of_lt_of_le k.isLt hLen)) :
        readPubkey w (keyPtr (b.slotPtr k.val)) = x.key k := by
      have frame := hW.readPubkey_outside (base := keyPtr (b.slotPtr k.val)) (off := 0) h.keySpan (by decide)
        (fun _ _ h => h)
      rw [UInt64.add_zero] at frame
      exact frame.trans h.key
    have zero : w.readU64 (p1 + EpochOff.totalBids) = 0 := (r64_1 _ (by decide)).trans hTot
    rw [ite_eq_right (show ¬ w.readU64 (dataPtr (b.slotPtr (0 + 1)) + EpochOff.totalBids) > 0 by
      rw [show w.readU64 (dataPtr (b.slotPtr (0 + 1)) + EpochOff.totalBids) = 0 from zero]
      decide)]
    have own0 : readPubkey b.sPre (ownerPtr (b.slotPtr 0)) = readPubkey b.sPre b.progIdPtr ↔
        (x.acct 0).owner = pid := by
      rw [b.lift_progId, show readPubkey b.sPre (ownerPtr (b.slotPtr 0)) = (x.acct 0).owner from f0.owner]
    have own1 : readPubkey b.sPre (ownerPtr (b.slotPtr (0 + 1))) = readPubkey b.sPre b.progIdPtr ↔
        (x.acct 1).owner = pid := by
      rw [b.lift_progId, show readPubkey b.sPre (ownerPtr (b.slotPtr (0 + 1))) = (x.acct 1).owner from f1.owner]
    have wr0 : (b.sPre.readU8 (b.slotPtr 0 + ABI.accIsWritableOffset) != 0) = true ↔ x.writable 0 = true :=
      bne_iff_ne.trans f0.writable
    have wr1 : (b.sPre.readU8 (b.slotPtr (0 + 1) + ABI.accIsWritableOffset) != 0) = true ↔ x.writable 1 = true :=
      bne_iff_ne.trans f1.writable
    have mg0 : b.sPre.readU32 (p0 + RewOff.magic) = rewMagic (x.acct 0).data :=
      f0.readU32 RewOff.magic (Nat.le_trans (show 0 + 4 ≤ 408 by decide) (Nat.le_of_eq hs0.symm))
    have mg1 : b.sPre.readU32 (p1 + EpochOff.magic) = epMagic (x.acct 1).data :=
      f1.readU32 EpochOff.magic (Nat.le_trans (show 0 + 4 ≤ 112 by decide) (Nat.le_of_eq hs1.symm))
    have cfgKey : readPubkey b.sPre (p1 + EpochOff.cfg) = epCfg (x.acct 1).data :=
      f1.readPubkey EpochOff.cfg (Nat.le_trans (show 8 + 32 ≤ 112 by decide) (Nat.le_of_eq hs1.symm))
    have key0 : readPubkey b.sPre (keyPtr (b.slotPtr 0)) = x.key 0 := f0.key
    have key1 : readPubkey b.sPre (keyPtr (b.slotPtr (0 + 1))) = x.key 1 := f1.key
    have act : b.sPre.readU64 (p0 + RewOff.activeQuote) = rewActiveQuote (x.acct 0).data :=
      f0.readU64 RewOff.activeQuote (Nat.le_trans (show 360 + 8 ≤ 408 by decide) (Nat.le_of_eq hs0.symm))
    have actEp : readPubkey b.sPre (p0 + RewOff.activeEpochAcc) = rewActiveEpochAcc (x.acct 0).data :=
      f0.readPubkey RewOff.activeEpochAcc (Nat.le_trans (show 296 + 32 ≤ 408 by decide) (Nat.le_of_eq hs0.symm))
    have settled : b.sPre.readU8 (p1 + EpochOff.settled) = epSettled (x.acct 1).data :=
      f1.readU8 EpochOff.settled (Nat.le_trans (show 4 + 1 ≤ 112 by decide) (Nat.le_of_eq hs1.symm))
    have endSlot : w.readU64 (p1 + EpochOff.endSlot) = epEndSlot (x.acct 1).data := r64_1 _ (by decide)
    have tEsc : readPubkey w (keyPtr (b.slotPtr (2 + 1))) = x.key 3 := kSlot 3 f3
    have tMint : readPubkey w (keyPtr (b.slotPtr (3 + 1))) = x.key 4 := kSlot 4 f4
    have tProg : readPubkey w (keyPtr (b.slotPtr (4 + 1))) = x.key 5 := kSlot 5 f5
    have cEsc : readPubkey w (p0 + RewOff.targetEscrow) = rewTargetEscrow (x.acct 0).data := kw0 _ (by decide)
    have cMint : readPubkey w (p0 + RewOff.targetMint) = rewTargetMint (x.acct 0).data := kw0 _ (by decide)
    have cProg : readPubkey w (p0 + RewOff.targetTokProg) = rewTargetTokProg (x.acct 0).data := kw0 _ (by decide)
    have qpot : w.readU64 (p1 + EpochOff.quotePot) = epQuotePot (x.acct 1).data := r64_1 _ (by decide)
    have epid : w.readU64 (p1 + EpochOff.epochId) =
        byteArrayReadU64 (x.acct 1).data EpochOff.epochId.toNat := r64_1 _ (by decide)
    have rate : w.readU64 (p0 + RewOff.reserveRateE6) =
        byteArrayReadU64 (x.acct 0).data RewOff.reserveRateE6.toNat := r64_0 _ (by decide)
    have fld0 (off : UInt64) (fit : off.toNat + 8 ≤ 408) :=
      f0.field (off := off) (w := 8) (Nat.le_trans fit (Nat.le_of_eq hs0.symm))
    have fld1 (off : UInt64) (n : Nat) (fit : off.toNat + n ≤ 112) :=
      f1.field (off := off) (w := n) (Nat.le_trans fit (Nat.le_of_eq hs1.symm))
    have sub : checkedSub64 (epQuotePot (x.acct 1).data) 0 Err.arithmeticOverflow w =
        .ok (epQuotePot (x.acct 1).data) w := by
      have h := (fwd_checkedSub64 (epQuotePot (x.acct 1).data) 0 Err.arithmeticOverflow w (Nat.zero_le _)).run
      rwa [UInt64.sub_zero] at h
    let w1 := w.writeU8 (p1 + EpochOff.settled) 1
    let w2 := w1.writeU64 (p1 + EpochOff.quotePaid) 0
    let w3 := w2.writeU64 (p0 + RewOff.activeQuote) 0
    have e1 := (fwd_storeU8 p1 EpochOff.settled 1 w).run
    have e2 := (fwd_storeU64 p1 EpochOff.quotePaid 0 w1 (fld1 _ 8 (by decide)).2.1).run
    have e3 := (fwd_storeU64 p0 RewOff.activeQuote 0 w2 (fld0 _ (by decide)).2.1).run
    have disj : p0.toNat + 408 ≤ p1.toNat ∨ p1.toNat + 112 ≤ p0.toNat := by
      have ne : (⟨0, by omega⟩ : Fin ms.length) ≠ ⟨1, by omega⟩ := fun h => by
        simpa using congrArg Fin.val h
      have d := slotDisjoint (b := b) ne (S.full _ (by simp)) (S.full _ (by simp))
      unfold SlotDisjoint at d
      have h0 : (b.acct ⟨0, by omega⟩).data.size = 408 := hs0
      have h1 : (b.acct ⟨1, by omega⟩).data.size = 112 := hs1
      have a0 : p0.toNat = (b.slotPtr 0).toNat + 88 := u64_add_toNat_noWrap (by
        have : (b.slotPtr 0).toNat + 88 + (b.acct ⟨0, by omega⟩).data.size +
            ABI.maxPermittedDataIncrease.toNat < 2 ^ 64 := f0.fits
        change _ + 88 < _
        omega)
      have a1 : p1.toNat = (b.slotPtr 1).toNat + 88 := u64_add_toNat_noWrap (by
        have : (b.slotPtr 1).toNat + 88 + (b.acct ⟨1, by omega⟩).data.size +
            ABI.maxPermittedDataIncrease.toNat < 2 ^ 64 := f1.fits
        change _ + 88 < _
        omega)
      have d' : (b.slotPtr 0).toNat + 88 + 408 + ABI.maxPermittedDataIncrease.toNat ≤ (b.slotPtr 1).toNat ∨
          (b.slotPtr 1).toNat + 88 + 112 + ABI.maxPermittedDataIncrease.toNat ≤ (b.slotPtr 0).toNat := by
        rwa [h0, h1] at d
      omega
    have off3 (off : UInt64) (fit : off.toNat + 8 ≤ 408) (away : off.toNat + 8 ≤ 360 ∨ 368 ≤ off.toNat) :
        w3.readU64 (p0 + off) = byteArrayReadU64 (x.acct 0).data off.toNat := by
      let W : Ptr → Prop := fun y => inSpan (p1 + EpochOff.settled) 1 y ∨ inSpan (p1 + EpochOff.quotePaid) 8 y ∨
        inSpan (p0 + RewOff.activeQuote) 8 y
      have m1 : MemStackOr w w1 W := (fwd_storeU8 p1 EpochOff.settled 1 w).mem.weaken fun _ h => .inl h
      have m2 : MemStackOr w1 w2 W :=
        (fwd_storeU64 p1 EpochOff.quotePaid 0 w1 (fld1 _ 8 (by decide)).2.1).mem.weaken fun _ h => .inr (.inl h)
      have m3 : MemStackOr w2 w3 W :=
        (fwd_storeU64 p0 RewOff.activeQuote 0 w2 (fld0 _ (by decide)).2.1).mem.weaken fun _ h => .inr (.inr h)
      have out : ∀ y, inSpan (p0 + off) 8 y → ¬ W y := by
        intro y hy hW'
        have o : (p0 + off).toNat = p0.toNat + off.toNat := (fld0 off fit).1
        have q4 : (p1 + EpochOff.settled).toNat = p1.toNat + 4 := (fld1 EpochOff.settled 1 (by decide)).1
        have q72 : (p1 + EpochOff.quotePaid).toNat = p1.toNat + 72 := (fld1 EpochOff.quotePaid 8 (by decide)).1
        have q360 : (p0 + RewOff.activeQuote).toNat = p0.toNat + 360 := (fld0 RewOff.activeQuote (by decide)).1
        unfold W inSpan at *
        have one : (1 : UInt64).toNat = 1 := rfl
        have eight : (8 : UInt64).toNat = 8 := rfl
        omega
      exact ((((hW.weaken fun _ h => h.elim).trans_same m1).trans_same m2).trans_same m3).readU64_outside
        span0 fit out |>.trans (f0.readU64 off (Nat.le_trans fit (Nat.le_of_eq hs0.symm)))
    rw [show w.readU64 (dataPtr (b.slotPtr (0 + 1)) + EpochOff.quotePot) = epQuotePot (x.acct 1).data from qpot,
      show w.readU64 (dataPtr (b.slotPtr (0 + 1)) + EpochOff.totalBids) = 0 from zero]
    rw [bind_ok sub, bind_ok (fwd_loadU64 _ _ _).run, bind_ok (rw_zero_rate _ _ _ _), bind_ok e1, bind_ok e2,
      bind_ok e3, bind_ok (fwd_loadU64 _ _ _).run]
    rw [show w3.readU64 (dataPtr (b.slotPtr 0) + RewOff.rolloverQuote) = rewRolloverQuote (x.acct 0).data from
      off3 _ (by decide) (by decide),
      show w.readU64 (dataPtr (b.slotPtr 0) + RewOff.reserveRateE6) =
        byteArrayReadU64 (x.acct 0).data RewOff.reserveRateE6.toNat from rate]
    by_cases ov : (rewRolloverQuote (x.acct 0).data).toNat + (epQuotePot (x.acct 1).data).toNat < 2 ^ 64
    rotate_left
    · refine iff_of_false (fun h => ov ?_) (fun h => ov h.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2)
      have tail := h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
      obtain ⟨_, _, add, _⟩ := (bind_ok_iff ..).mp tail
      exact ((checkedAdd64_ok_iff ..).mp add).1
    have pendAdd : checkedAdd64 (rewPendingClaims (x.acct 0).data) 0 w3 =
        .ok (rewPendingClaims (x.acct 0).data) w3 := by
      have h := (fwd_checkedAdd64 (rewPendingClaims (x.acct 0).data) 0 w3 (UInt64.toNat_lt _)).run
      rwa [UInt64.add_zero] at h
    rw [bind_ok (fwd_checkedAdd64 _ _ _ ov).run, bind_ok (fwd_loadU64 _ _ _).run,
      show w3.readU64 (dataPtr (b.slotPtr 0) + RewOff.pendingClaims) = rewPendingClaims (x.acct 0).data from
        off3 _ (by decide) (by decide), bind_ok pendAdd, bind_ok (fwd_loadU64 _ _ _).run,
      bind_ok (fwd_loadU64 _ _ _).run,
      show w3.readU64 (dataPtr (b.slotPtr 0) + RewOff.totalQuoteSpent) =
        byteArrayReadU64 (x.acct 0).data RewOff.totalQuoteSpent.toNat from off3 _ (by decide) (by decide),
      show w3.readU64 (dataPtr (b.slotPtr 0) + RewOff.totalTargetBurned) =
        byteArrayReadU64 (x.acct 0).data RewOff.totalTargetBurned.toNat from off3 _ (by decide) (by decide)]
    have sat (a : UInt64) : RewardModule.satAdd64 a 0 = a := by
      unfold RewardModule.satAdd64
      simp
    have st (off v : UInt64) (fit : off.toNat + 8 ≤ 408) (u : SvmState) :
        storeU64 (dataPtr (b.slotPtr 0)) off v u = .ok () (u.writeU64 (p0 + off) v) :=
      (fwd_storeU64 p0 off v u (fld0 off fit).2.1).run
    rw [sat, sat, bind_ok (st _ _ (by decide) _), bind_ok (st _ _ (by decide) _),
      bind_ok (st _ _ (by decide) _), bind_ok (st _ _ (by decide) _), bind_ok (st _ _ (by decide) _),
      show w.readU64 (dataPtr (b.slotPtr (0 + 1)) + EpochOff.epochId) =
        byteArrayReadU64 (x.acct 1).data EpochOff.epochId.toNat from epid]
    have l0 := len0.mpr hs0
    have l1 := len1.mpr hs1
    simp only [beq_iff_eq, decide_eq_true_eq, own0, own1]
    rw [wr0, wr1, show b.sPre.readU64 (b.slotPtr (0 + 1) + ABI.accDataLenOffset) = EpochOff.size from l1,
      l0, show b.sPre.readU32 (dataPtr (b.slotPtr 0) + RewOff.magic) = rewMagic (x.acct 0).data from mg0,
      show b.sPre.readU32 (dataPtr (b.slotPtr (0 + 1)) + EpochOff.magic) = epMagic (x.acct 1).data from mg1,
      show readPubkey b.sPre (dataPtr (b.slotPtr (0 + 1)) + EpochOff.cfg) = epCfg (x.acct 1).data from cfgKey,
      key0, show readPubkey b.sPre (keyPtr (b.slotPtr (0 + 1))) = x.key 1 from key1,
      show b.sPre.readU64 (dataPtr (b.slotPtr 0) + RewOff.activeQuote) = rewActiveQuote (x.acct 0).data from act,
      show readPubkey b.sPre (dataPtr (b.slotPtr 0) + RewOff.activeEpochAcc) =
        rewActiveEpochAcc (x.acct 0).data from actEp,
      show b.sPre.readU8 (dataPtr (b.slotPtr (0 + 1)) + EpochOff.settled) = epSettled (x.acct 1).data from settled,
      show w.readU64 (dataPtr (b.slotPtr (0 + 1)) + EpochOff.endSlot) = epEndSlot (x.acct 1).data from endSlot,
      tEsc, tMint, tProg,
      show readPubkey w (dataPtr (b.slotPtr 0) + RewOff.targetEscrow) = rewTargetEscrow (x.acct 0).data from cEsc,
      show readPubkey w (dataPtr (b.slotPtr 0) + RewOff.targetMint) = rewTargetMint (x.acct 0).data from cMint,
      show readPubkey w (dataPtr (b.slotPtr 0) + RewOff.targetTokProg) =
        rewTargetTokProg (x.acct 0).data from cProg]
    change _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ epEndSlot (x.acct 1).data ≤ c.slot ∧
      _ ∧ _ ∧ _ ∧ log64 _ _ _ _ _ post = _ ↔ _
    unfold RwSettleZeroEnabled
    simp only [hs0, hs1, ov, true_and, and_true, and_assoc]
    exact and_iff_right (of_decide_eq_true cnt)
  obtain ⟨logged, logCert, logMem⟩ : ∃ l, TxForward.TxExecState (fun _ => False)
      (log64 EVT_SETTLE_EPOCH (byteArrayReadU64 (x.acct 1).data EpochOff.epochId.toNat) 0 0
        (rwZeroRate (byteArrayReadU64 (x.acct 0).data RewOff.reserveRateE6.toNat))) post () l ∧ l.mem = post.mem :=
    ⟨_, fwd_log64 _ _ _ _ _ post, rfl⟩
  have runs (en : RwSettleZeroEnabled x c) : handleSettleEpoch ACC_MEM_LO b.sPre = .ok () logged :=
    (main logged).mpr ⟨en, logCert.run⟩
  have key : Contract.succeeded (handleSettleEpoch ACC_MEM_LO b.sPre) = true ↔ RwSettleZeroEnabled x c := by
    constructor
    · intro h
      cases hr : handleSettleEpoch ACC_MEM_LO b.sPre with
      | ok u t => exact ((main t).mp hr).1
      | err e t =>
        rw [hr] at h
        cases h
    · intro en
      rw [runs en]
      rfl
  refine ⟨key, fun ok => ?_⟩
  have en := key.mp ok
  rw [runs en]
  refine Contract.commit_eq (c := c) (s := ⟨pid, ms, sg⟩) ?_
  have hs0 : (b.acct ⟨0, by omega⟩).data.size = 408 := en.2.2.2.1
  have hs1 : (b.acct ⟨1, by omega⟩).data.size = 112 := en.2.2.2.2.2.2.1
  have nd0 : b.nonDup ⟨0, by omega⟩ = true := S.full _ (by simp)
  have nd1 : b.nonDup ⟨1, by omega⟩ = true := S.full _ (by simp)
  have span (k : Fin ms.length) (nd : b.nonDup k = true) :
      STACK_MEM_HI.toNat ≤ (b.dataPtr k).toNat ∧ (b.dataPtr k).toNat + (b.acct k).data.size < 2 ^ 64 := by
    have lim := (b.slot_info nd).2.1
    have sp := (b.slot_spanValid nd).1
    unfold SpanValid at sp
    rwa [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)] at sp
  have sp0 := span _ nd0
  have sp1 := span _ nd1
  rw [hs0] at sp0
  rw [hs1] at sp1
  let w1 := w.writeU8 (p1 + EpochOff.settled) 1
  let w2 := writeWords p1 w1 [(EpochOff.quotePaid, 0)]
  have fit1 : Contract.Fits 112 [(EpochOff.quotePaid, (0 : UInt64))] := fun f hf => by
    rw [List.mem_singleton.mp hf]
    decide
  have fit0 : Contract.Fits 408 (rwZeroCfgWords (x.acct 0).data (x.acct 1).data) := fun f hf => by
    simp only [rwZeroCfgWords, List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl | rfl
    all_goals
      dsimp only
      decide
  have m8 : MemStackOr w w1 (dirtyData b [⟨0, by omega⟩, ⟨1, by omega⟩]) :=
    (fwd_storeU8 p1 EpochOff.settled 1 w).mem.weaken fun _ h =>
      in_dirtyData (off := EpochOff.settled) (size := 1) (i := ⟨1, by omega⟩) (by simp) nd1
        (Nat.le_trans (show 4 + 1 ≤ 112 by decide) (Nat.le_of_eq hs1.symm)) h
  have run1 := Contract.run_stores (b := b) (i := ⟨1, by omega⟩) (st := w1) nd1 (hs1.symm ▸ fit1)
    (fwd_pure w2 ())
  have run0 := Contract.run_stores (b := b) (i := ⟨0, by omega⟩) (st := w2) nd0 (hs0.symm ▸ fit0)
    (fwd_pure post ())
  have mem : MemStackOr b.sPre logged (dirtyData b [⟨0, by omega⟩, ⟨1, by omega⟩]) := by
    have m1 := run1.mem.weaken (w2 := dirtyData b [⟨0, by omega⟩, ⟨1, by omega⟩]) fun _ h => by
      obtain ⟨k, hk, rest⟩ := h
      exact ⟨k, by simp_all, rest⟩
    have m0 := run0.mem.weaken (w2 := dirtyData b [⟨0, by omega⟩, ⟨1, by omega⟩]) fun _ h => by
      obtain ⟨k, hk, rest⟩ := h
      exact ⟨k, by simp_all, rest⟩
    exact ((((hW.weaken fun _ h => h.elim).trans_same m8).trans_same m1).trans_same m0).trans_same
      (logCert.mem.weaken fun _ h => h.elim)
  have data0 : readByteArray w (b.dataPtr 0) 408 = (x.acct 0).data ∧
      readByteArray w (b.dataPtr 1) 112 = (x.acct 1).data := by
    have pre (k : Fin ms.length) (nd : b.nonDup k = true) (n : Nat) (hn : (b.acct k).data.size = n) :
        readByteArray w (b.dataPtr k) n = (b.acct k).data := by
      subst hn
      apply byteArray_ext_of_read_eq (readByteArray_size _ _ _)
      intro j hj
      rw [readByteArray_size] at hj
      rw [byteArrayRead_readByteArray _ _ _ _ hj, ← (b.slot_info nd).2.2.2.2.2.2.2.2.2 j hj]
      have := span k nd
      refine hW _ (fun h => h.elim (fun hlt => ?_) (fun h => h.elim))
      rw [u64_add_ofNat_toNat_noWrap (by omega)] at hlt
      change (b.dataPtr k).toNat + j < STACK_MEM_HI.toNat at hlt
      omega
    exact ⟨pre _ nd0 408 hs0, pre _ nd1 112 hs1⟩
  have d := slotDisjoint (b := b) (i := ⟨0, by omega⟩) (j := ⟨1, by omega⟩)
    (fun h => by simpa using congrArg Fin.val h) nd0 nd1
  unfold SlotDisjoint at d
  rw [hs0, hs1] at d
  have dp (k : Fin ms.length) (nd : b.nonDup k = true) : (b.dataPtr k).toNat = (b.slotPtr k).toNat + 88 := by
    have lim := (b.slot_info nd).2.1
    exact u64_add_toNat_noWrap (by change _ + 88 < _
                                   omega)
  have a0 : (b.dataPtr 0).toNat = (b.slotPtr 0).toNat + 88 := dp ⟨0, by omega⟩ nd0
  have a1 : (b.dataPtr 1).toNat = (b.slotPtr 1).toNat + 88 := dp ⟨1, by omega⟩ nd1
  have a0' := dp ⟨0, by omega⟩ nd0
  have a1' := dp ⟨1, by omega⟩ nd1
  have s0 : (b.slotPtr ((⟨0, by omega⟩ : Fin ms.length).val)).toNat = (b.slotPtr 0).toNat := rfl
  have s1 : (b.slotPtr ((⟨1, by omega⟩ : Fin ms.length).val)).toNat = (b.slotPtr 1).toNat := rfl
  have apart : (b.slotPtr 0).toNat + 88 + 408 + ABI.maxPermittedDataIncrease.toNat ≤ (b.slotPtr 1).toNat ∨
      (b.slotPtr 1).toNat + 88 + 112 + ABI.maxPermittedDataIncrease.toNat ≤ (b.slotPtr 0).toNat := d
  have keep {s t : SvmState} {q : UInt64} {m : Nat} {W : Ptr → Prop} (h : MemStackOr s t W)
      (sp : STACK_MEM_HI.toNat ≤ q.toNat ∧ q.toNat + m < 2 ^ 64) (out : ∀ y, W y → ¬ (q.toNat ≤ y.toNat ∧
        y.toNat < q.toNat + m)) : readByteArray t q m = readByteArray s q m := by
    apply byteArray_ext_of_read_eq (by rw [readByteArray_size, readByteArray_size])
    intro j hj
    rw [readByteArray_size] at hj
    rw [byteArrayRead_readByteArray _ _ _ _ hj, byteArrayRead_readByteArray _ _ _ _ hj]
    have at_j : (q + UInt64.ofNat j).toNat = q.toNat + j := u64_add_ofNat_toNat_noWrap (by omega)
    exact h _ (fun hit => hit.elim (fun hlt => by omega) (fun hw => out _ hw (by omega)))
  have data1 : readByteArray post (b.dataPtr 1) 112 =
      rwPatchWords (patch (x.acct 1).data EpochOff.settled.toNat [1]) [(EpochOff.quotePaid, 0)] := by
    have far : readByteArray post (b.dataPtr 1) 112 = readByteArray w2 (b.dataPtr 1) 112 := by
      refine keep run0.mem sp1 fun y hy range => ?_
      obtain ⟨k, hk, _, inside⟩ := hy
      have ek : k = ⟨0, by omega⟩ := Fin.ext (by simpa using hk)
      subst ek
      unfold inSpanNat at inside
      rw [hs0] at inside
      omega
    have byte : readByteArray w1 (b.dataPtr 1) 112 =
        patch (x.acct 1).data EpochOff.settled.toNat [1] := by
      have at4 : (b.dataPtr 1 + EpochOff.settled).toNat = (b.dataPtr 1).toNat + 4 :=
        u64_add_toNat_noWrap (by change _ + 4 < _
                                 omega)
      have out := HandlerContract.patch_eq (pre := w) (post := w1) (data := (x.acct 1).data)
        (p := b.dataPtr 1) (off := EpochOff.settled) (width := 1) (bytes := [1])
        (show _ ∧ _ + (b.acct ⟨1, by omega⟩).data.size < _ by rwa [hs1])
        (show 4 + 1 ≤ (b.acct ⟨1, by omega⟩).data.size by rw [hs1]
                                                          decide)
        (fun j hj => by
          rw [← data0.2, byteArrayRead_readByteArray]
          rwa [show (x.acct 1).data.size = 112 from hs1] at hj)
        (fwd_storeU8 p1 EpochOff.settled 1 w).mem
        (by simp [memReadBytes, w1, mem_writeU8_same, p1, TxSlotBundle.dataPtr])
      rwa [show (x.acct 1).data.size = 112 from hs1] at out
    rw [far]
    exact (rw_data_words sp1 _ fit1 w1).trans (congrArg (rwPatchWords · _) byte)
  have data00 : readByteArray post (b.dataPtr 0) 408 =
      rwPatchWords (x.acct 0).data (rwZeroCfgWords (x.acct 0).data (x.acct 1).data) := by
    have far : readByteArray w2 (b.dataPtr 0) 408 = (x.acct 0).data := by
      have one : readByteArray w1 (b.dataPtr 0) 408 = readByteArray w (b.dataPtr 0) 408 := by
        refine keep (fwd_storeU8 p1 EpochOff.settled 1 w).mem sp0 fun y hy range => ?_
        have at4 : (p1 + EpochOff.settled).toNat = (b.dataPtr 1).toNat + 4 :=
          (f1.field (off := EpochOff.settled) (w := 1)
            (Nat.le_trans (show 4 + 1 ≤ 112 by decide) (Nat.le_of_eq hs1.symm))).1
        unfold inSpan at hy
        rw [at4, show (1 : UInt64).toNat = 1 from rfl] at hy
        omega
      have two : readByteArray w2 (b.dataPtr 0) 408 = readByteArray w1 (b.dataPtr 0) 408 := by
        refine keep run1.mem sp0 fun y hy range => ?_
        obtain ⟨k, hk, _, inside⟩ := hy
        have ek : k = ⟨1, by omega⟩ := Fin.ext (by simpa using hk)
        subst ek
        unfold inSpanNat at inside
        rw [hs1] at inside
        omega
      exact two.trans (one.trans data0.1)
    exact (rw_data_words (p := b.dataPtr 0) sp0 (rwZeroCfgWords (x.acct 0).data (x.acct 1).data) fit0 w2).trans
      (congrArg (fun d => rwPatchWords d (rwZeroCfgWords (x.acct 0).data (x.acct 1).data)) far)
  have shape : (rwSettleZeroContract x).apply c.acctOrEmpty =
      replaceData (replaceData c.acctOrEmpty (b.key ⟨1, by omega⟩)
        (rwPatchWords (patch (x.acct 1).data EpochOff.settled.toNat [1]) [(EpochOff.quotePaid, 0)]))
        (b.key ⟨0, by omega⟩) (rwPatchWords (x.acct 0).data (rwZeroCfgWords (x.acct 0).data (x.acct 1).data)) := by
    have keys : b.key ⟨0, by omega⟩ ≠ b.key ⟨1, by omega⟩ := fun h => by
      have := txAccSpecs_nonDup_unique c ms sg (i := 0) (j := 1) (by omega) (by omega) (b.hNonDup _ nd0)
        (b.hNonDup _ nd1) h
      omega
    change (words (b.key ⟨0, by omega⟩) (rwZeroCfgWords (x.acct 0).data (x.acct 1).data)).apply
      ((words (b.key ⟨1, by omega⟩) [(EpochOff.quotePaid, 0)]).apply
        ((Contract.store (b.key ⟨1, by omega⟩) EpochOff.settled.toNat [1]).apply c.acctOrEmpty)) = _
    rw [rw_words_apply, rw_words_apply, rw_store_apply]
    have e1 : (x.acct 1) = c.acctOrEmpty (b.key ⟨1, by omega⟩) := rfl
    have e0 : (x.acct 0) = c.acctOrEmpty (b.key ⟨0, by omega⟩) := rfl
    have look (db : Pubkey → ChainAcct) (k : Pubkey) (d : ByteArray) : (replaceData db k d k).data = d := by
      simp [replaceData]
    have other (db : Pubkey → ChainAcct) (d : ByteArray) :
        replaceData db (b.key ⟨1, by omega⟩) d (b.key ⟨0, by omega⟩) = db (b.key ⟨0, by omega⟩) := by
      simp [replaceData, keys]
    rw [e0, e1, look, rw_replace_replace, other]
  have sameData (q : UInt64) (n : Nat) : readByteArray logged q n = readByteArray post q n := by
    unfold readByteArray
    rw [logMem]
  change Contract.Encodes c ⟨pid, ms, sg⟩ ((rwSettleZeroContract x).apply c.acctOrEmpty) logged
  rw [shape]
  refine rw_encode_two nd1 nd0 (fun h => by simpa using congrArg Fin.val h)
    (mem.weaken fun _ h => by
      obtain ⟨k, hk, rest⟩ := h
      exact ⟨k, by simpa [or_comm] using hk, rest⟩) ?_ ?_
  · rw [hs1]
    exact (sameData _ _).trans data1
  · rw [hs0]
    exact (sameData _ _).trans data00

open Lean Elab Command in
#eval show CommandElabM Unit from
  liftTermElabM (LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Audit.")

end Percolator.Audit
