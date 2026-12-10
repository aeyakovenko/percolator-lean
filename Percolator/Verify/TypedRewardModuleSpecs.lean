import LeanSVM.Verify
import Percolator.RewardModule
open LeanSVM.AccountView (dataPtr keyPtr ownerPtr nextCursor)

open LeanSVM LeanSVM.Input LeanSVM.CPI LeanSVM.Verify LeanSVM.Verify.DoStep LeanSVM.Verify.SvmPeel

open Percolator Percolator.RewardModule

namespace Percolator.Verify.TypedRewardModuleSpecs

instance (a : AccountView) : PureOp (RewardModule.requireNonDup a) :=
  inferInstanceAs (PureOp (LeanSVM.requireNonDup a PErr.aliasedAccounts))
instance (m : AccountView) : PureOp (isNativeMint m) := by
  unfold isNativeMint
  infer_instance
instance (a b c d : AccountView) : PureOp (checkInitializedTokAcc a b c d) := by
  unfold checkInitializedTokAcc
  dsimp only
  repeat' (first | intro _ | infer_instance | refine @PureOp.instBind _ _ _ _ ?_ ?_)

instance (tm len : UInt64) (ty : UInt16) : PureOp (rejectMintExt tm len ty) := by
  unfold rejectMintExt
  repeat' (first | intro _ | infer_instance | refine @PureOp.instBind _ _ _ _ ?_ ?_)

instance (tm len : UInt64) : PureOp (checkToken2022MintTlv tm len) := by
  unfold checkToken2022MintTlv
  repeat' (first | intro _ | infer_instance | refine @PureOp.instBind _ _ _ _ ?_ ?_)

private theorem verify_acc_mem (cfg pda : AccountView) (bump : UInt8) (progId : Ptr)
    (s s' : SvmState) (hSp : 144 ≤ s.stackSp.toNat) (hHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (h : verifyRewAuthPda cfg pda bump progId s = .ok () s') :
    ∀ x, ACC_MEM_LO.toNat ≤ x.toNat → s'.mem x = s.mem x := by
  unfold verifyRewAuthPda at h
  svm_symexec h
  have hmem : MemStackOr s s₁₇ (fun _ => False) := by svm_pres_close
  have top : buf.toNat + 144 ≤ STACK_MEM_HI.toNat := by omega
  have ordered : STACK_MEM_HI.toNat ≤ ACC_MEM_LO.toNat := by decide
  obtain ⟨_, _, call, h⟩ := SymExec.step_bind h
  unfold sysSha256 at call
  split at call
  · cases call
  cases call
  svm_peel_all h
  obtain ⟨-, rfl⟩ := (require_ok_iff ..).mp h
  intro x hx
  apply Eq.trans (writeBytes_stack_preserves_acc_mem _ _ _ _ ?_ hx) (hmem x (by
    rintro (stack | impossible) <;> omega))
  simp only [Sha256.hash_length, UInt64.toNat_add, UInt64.reduceToNat]
  omega

theorem rewardModule_deposit_claim_conserved
    (input : Ptr) (s sBid sClaim sDisp : SvmState) :
    (handleSubmitBid input s = .ok () sBid →
      ∃ bidder cfg epochAcc bidReceipt,
        nextCursor cfg s = .ok epochAcc s ∧ nextCursor epochAcc s = .ok bidReceipt s ∧
        nextCursor bidReceipt s = .ok bidder s ∧ s.readU8 (bidder + ABI.accIsSignerOffset) ≠ 0 ∧
        s.readU32 (dataPtr cfg + RewOff.magic) = MAGIC_REWARD ∧ 0 < s.readU64 (dataPtr cfg + RewOff.activeQuote) ∧
        s.readU8 (dataPtr epochAcc + EpochOff.settled) = 0 ∧
        readPubkey s (keyPtr epochAcc) = readPubkey s (dataPtr cfg + RewOff.activeEpochAcc)) ∧
    (handleClaimQuote input s = .ok () sClaim →
      ∃ bidder cfg epochAcc bidReceipt quoteVault,
        s.readU8 (bidder + ABI.accIsSignerOffset) ≠ 0 ∧ s.readU8 (dataPtr epochAcc + EpochOff.settled) = 1 ∧
        s.readU32 (dataPtr bidReceipt + BidOff.magic) = MAGIC_BID ∧
        readPubkey s (dataPtr bidReceipt + BidOff.bidder) = readPubkey s (keyPtr bidder) ∧
        readPubkey s (keyPtr quoteVault) = readPubkey s (dataPtr cfg + RewOff.quoteVault) ∧
        s.readU32 (dataPtr cfg + RewOff.magic) = MAGIC_REWARD) ∧
    (dispatch input s = .ok () sDisp →
      ∃ ix : LeanSVM.ByteSlice, s.readU8 ix.ptr = 0 ∨ s.readU8 ix.ptr = 1 ∨ s.readU8 ix.ptr = 2 ∨
            s.readU8 ix.ptr = 3 ∨ s.readU8 ix.ptr = 4) ∧ (∀ Q B Bv, epochQuotePaidNat Q B Bv ≤ Q ∧
      epochQuotePaidNat Q B Bv + epochRolloverNat Q B Bv = Q) ∧ (∀ Q Bv (bids : List Nat),
      (bids.map (fun b => batchPayoutNat Q b bids.sum Bv)).sum ≤ epochQuotePaidNat Q bids.sum Bv ∧
      epochQuotePaidNat Q bids.sum Bv ≤ Q) ∧ (spansDisjoint RewOff.percProg 32 RewOff.pendingClaims 8 ∧
     spansDisjoint RewOff.dex 32 RewOff.pendingClaims 8 ∧ spansDisjoint RewOff.market 32 RewOff.pendingClaims 8 ∧
     spansDisjoint RewOff.percProg 32 RewOff.activeQuote 8 ∧ spansDisjoint RewOff.dex 32 RewOff.rolloverQuote 8 ∧
     spansDisjoint RewOff.market 32 RewOff.totalQuoteSpent 8 ∧
     spansDisjoint RewOff.market 32 RewOff.totalTargetBurned 8 ∧
     spansDisjoint RewOff.percProg 32 RewOff.activeEpochId 8) := by
  refine ⟨?_, ?_, ?_, epochQuotePaid_le_pot, batch_solvency_all_bidders_claimable, by
    unfold spansDisjoint
    decide⟩
  · intro h
    unfold handleSubmitBid checkRewardCfg checkEpochAcc at h
    simp only [bind_assoc] at h
    svm_symexec h
    exact ⟨bidder, v.2.1, epochAcc, bidReceipt, hcursor, hcursor_1, hcursor_2,
      by assumption, by assumption, by assumption, by assumption, by assumption⟩
  · intro h
    unfold handleClaimQuote checkRewardCfg checkEpochAcc at h
    simp only [bind_assoc] at h
    svm_symexec h
    exact ⟨bidder, v.2.1, epochAcc, bidReceipt, quoteVault, by assumption, by assumption,
      by assumption, by assumption, by assumption, by assumption⟩
  · intro h
    unfold dispatch at h
    svm_symexec +split h
    all_goals first
      | exact (do_fail_ne_ok _ _ _ _ h).elim
      | exact ⟨ix, by simp_all only [UInt64.add_zero, true_or, or_true]⟩

private abbrev Stamp (c progKey dexKey marketKey : Ptr) (bump : UInt8) (s s' : SvmState) : Prop :=
   s'.readU32 (c + RewOff.magic) = MAGIC_REWARD ∧ s'.readU8 (c + RewOff.pdaBump) = bump ∧
   readPubkey s' (c + RewOff.percProg) = readPubkey s progKey ∧
   readPubkey s' (c + RewOff.dex) = readPubkey s dexKey ∧
   readPubkey s' (c + RewOff.market) = readPubkey s marketKey ∧ s'.readU64 (c + RewOff.activeEpochId) = 0 ∧
   s'.readU64 (c + RewOff.activeQuote) = 0 ∧ s'.readU64 (c + RewOff.rolloverQuote) = 0 ∧
   s'.readU64 (c + RewOff.pendingClaims) = 0 ∧ s'.readU64 (c + RewOff.totalQuoteSpent) = 0 ∧
   s'.readU64 (c + RewOff.totalTargetBurned) = 0

abbrev InitStamp (s s' : SvmState) (cfg dex mkt percProg rewAuthPda quoteMint : AccountView)
    (ix : LeanSVM.ByteSlice) : Prop := readPubkey s (ownerPtr dex) = readPubkey s (keyPtr percProg) ∧
  s.readU64 (dex + ABI.accDataLenOffset) = DexOff.size ∧ s.readU32 (dataPtr dex + DexOff.magic) = MAGIC_DEX ∧
  readPubkey s (ownerPtr mkt) = readPubkey s (keyPtr percProg) ∧
  s.readU64 (mkt + ABI.accDataLenOffset) = MktOff.size ∧ s.readU32 (dataPtr mkt + MktOff.magic) = MAGIC_MARKET ∧
  readPubkey s (keyPtr dex) = readPubkey s (dataPtr mkt + MktOff.dex) ∧
  readPubkey s (keyPtr quoteMint) = readPubkey s (dataPtr dex + DexOff.quoteMint) ∧
  readPubkey s (keyPtr rewAuthPda) = readPubkey s (dataPtr mkt + MktOff.rewardRecipient) ∧
  ((dataPtr cfg).toNat + 400 < 2 ^ 64 →
   spansDisjoint (dataPtr cfg) 400 (keyPtr percProg) 32 →
   spansDisjoint (dataPtr cfg) 400 (keyPtr dex) 32 →
   spansDisjoint (dataPtr cfg) 400 (keyPtr mkt) 32 →
   ACC_MEM_LO.toNat ≤ (keyPtr percProg).toNat → ACC_MEM_LO.toNat ≤ (keyPtr dex).toNat →
   ACC_MEM_LO.toNat ≤ (keyPtr mkt).toNat →
   (keyPtr percProg).toNat + 32 ≤ 2 ^ 64 → (keyPtr dex).toNat + 32 ≤ 2 ^ 64 →
   (keyPtr mkt).toNat + 32 ≤ 2 ^ 64 →
   Stamp cfg.dataPtr percProg.keyPtr dex.keyPtr mkt.keyPtr (s.readU8 (ix.ptr + 1)) s s')

private theorem keeps {c : Ptr} {q v tm esc tp rawTp pda : AccountView} {mode : UInt8} {n slots batch rate : UInt64}
    {u t : SvmState} (room : c.toNat + 400 < 2^64)
    (h : (do
      pubkeyCopy (c + RewOff.quoteMint)     (keyPtr q)
      pubkeyCopy (c + RewOff.quoteVault)    (keyPtr v)
      pubkeyCopy (c + RewOff.targetMint)    (keyPtr tm)
      pubkeyCopy (c + RewOff.targetEscrow)  (keyPtr esc)
      pubkeyCopy (c + RewOff.targetTokProg) (keyPtr tp)
      if mode == 1 then
        SolanaM.require (n >= 13) Err.notEnoughAccountKeys
        let burnSinkTok ← nextCursor rawTp
        RewardModule.requireNonDup burnSinkTok
        checkInitializedTokAcc burnSinkTok tp tm pda
        SolanaM.require (!(← pubkeyEq (keyPtr burnSinkTok) esc.keyPtr)) PErr.aliasedAccounts
        SolanaM.require (!(← pubkeyEq (keyPtr burnSinkTok) v.keyPtr)) PErr.aliasedAccounts
        pubkeyCopy (c + RewOff.burnSinkTok) (keyPtr burnSinkTok)
      storeU64 c RewOff.epochSlots slots
      storeU64 c RewOff.minBatchQuote batch
      storeU64 c RewOff.reserveRateE6 rate) u = .ok () t) :
    memEqOutside t.mem u.mem (fun x => c.toNat + 104 ≤ x.toNat ∧ x.toNat < c.toNat + 352) := by
  svm_symexec +split h
  all_goals intro x hx
  all_goals svm_frame_close

private theorem stamp_ok {c progKey dexKey marketKey : Ptr} {bump mode qDec tDec : UInt8}
    {tail : SolanaM Unit} {pre s t : SvmState} (room : c.toNat + 400 < 2 ^ 64) (dp : spansDisjoint c 400 progKey 32)
    (dd : spansDisjoint c 400 dexKey 32) (dm : spansDisjoint c 400 marketKey 32)
    (ap : ACC_MEM_LO.toNat ≤ progKey.toNat) (ad : ACC_MEM_LO.toNat ≤ dexKey.toNat)
    (am : ACC_MEM_LO.toNat ≤ marketKey.toNat) (np : progKey.toNat + 32 ≤ 2 ^ 64)
    (nd : dexKey.toNat + 32 ≤ 2 ^ 64) (nm : marketKey.toNat + 32 ≤ 2 ^ 64)
    (mem : ∀ x, ACC_MEM_LO.toNat ≤ x.toNat → s.mem x = pre.mem x)
    (h : (do
      zeroWords c 0 (RewOff.size >>> 3)
      storeU32 c RewOff.magic MAGIC_REWARD
      storeU8  c RewOff.pdaBump bump
      storeU8  c RewOff.burnMode mode
      storeU8  c RewOff.quoteDecimals qDec
      storeU8  c RewOff.targetDecimals tDec
      pubkeyCopy (c + RewOff.percProg)      progKey
      pubkeyCopy (c + RewOff.dex)           dexKey
      pubkeyCopy (c + RewOff.market)        marketKey
      tail) s = .ok () t) (keeps : ∀ u, tail u = .ok () t →
      memEqOutside t.mem u.mem (fun x => c.toNat + 104 ≤ x.toNat ∧ x.toNat < c.toNat + 352)) :
    Stamp c progKey dexKey marketKey bump pre t := by
  have key {p : Ptr} (fits : p.toNat + 32 ≤ 2 ^ 64) (live : ACC_MEM_LO.toNat ≤ p.toNat) :=
    readPubkey_eq_of_memEqRange (s1 := s) (s2 := pre) fits (fun x hx => mem x (Nat.le_trans live hx.1))
  unfold Stamp
  rw [← key np ap, ← key nd ad, ← key nm am]
  svm_symexec h
  have frame := keeps _ h
  have zeroed := (zeroWords_exact c 0 50 _ _ (show c.toNat + 0 + 50 * 8 < 2^64 by omega) hzero).2.1
  have zero (off : UInt64) (lo : 352 ≤ off.toNat) (hi : off.toNat + 8 ≤ 400) : t.readU64 (c + off) = 0 := by
    have addr := u64_add_toNat_noWrap (a := c) (b := off) (by omega)
    have preserved : t.readU64 (c + off) = s₁.readU64 (c + off) := by svm_frame_close
    rw [preserved]
    exact readU64_of_mem_zero _ _ (by omega) fun x hx hy =>
      zeroed x (show c.toNat + 0 ≤ x.toNat by omega) (show x.toNat < c.toNat + 0 + 50 * 8 by omega)
  repeat' first | apply And.intro | exact zero _ (by decide) (by decide) | svm_pres_close

/-- A guarded read-only prefix can be discarded when both arms reach the same continuation. -/
private theorem skipChecks {a b : SolanaM Unit} {c : Prop} [Decidable c] {s t : SvmState}
    (h : (if c then a else b) s = .ok () t) (resume : a s = .ok () t → b s = .ok () t) : b s = .ok () t :=
  (do_ite_ok_iff ..).mp h |>.elim (fun arm => resume arm.2) And.right

theorem rewardModule_init_pins_authorities
    (input : Ptr) (s s' : SvmState) (hSp : 144 ≤ s.stackSp.toNat) (hHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (h : handleInitReward input s = .ok () s') :
    ∃ (n : UInt64) (cfg dex mkt percProg rewAuthPda quoteMint : AccountView) (progId : Ptr) (ix : LeanSVM.ByteSlice),
      Input.parseIxOnly input s = .ok (n, cfg, ix, progId) s ∧ s.readU8 (cfg + ABI.accIsSignerOffset) ≠ 0 ∧
      readPubkey s (ownerPtr cfg) = readPubkey s progId ∧ s.readU64 (cfg + ABI.accDataLenOffset) = RewOff.size ∧
      s.readU32 (dataPtr cfg + 0) = 0 ∧ InitStamp s s' cfg dex mkt percProg rewAuthPda quoteMint ix := by
  unfold handleInitReward at h
  obtain ⟨⟨n, cfg, ix, progId⟩, hparse, h⟩ := SymExec.step_parseIxOnly h
  svm_symexec h
  repeat first
    | svm_peel_fast_step h
    | obtain ⟨_, h⟩ := ite_jp_require_ok h
    | obtain ⟨_, h⟩ := ite_jp_pureM_ok h
    | obtain ⟨_, _, h⟩ := SvmPeel.bind_pureM_ok h
  replace h := skipChecks h (by
    intro run
    repeat' first | exact run | svm_peel_fast_step run | obtain ⟨_, _, run⟩ := SvmPeel.bind_pureM_ok run)
  repeat first | svm_peel_fast_step h | obtain ⟨_, _, h⟩ := SvmPeel.bind_pureM_ok h
  obtain ⟨_, sV, verified, h⟩ := SymExec.step_bind h
  have hmem := verify_acc_mem _ _ _ _ s sV hSp hHi verified
  repeat first | svm_peel_fast_step h | obtain ⟨_, _, h⟩ := SvmPeel.bind_pureM_ok h
  replace h := skipChecks h (by
    intro run
    repeat' first | exact run | svm_peel_fast_step run | obtain ⟨_, _, run⟩ := SvmPeel.bind_pureM_ok run)
  svm_peel_fast h
  refine ⟨n, cfg, dex, mkt, percProg, rewAuthPda, quoteMint, progId, ix, hparse, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_, ?_, ?_⟩
  iterate 13 with_reducible assumption
  exact fun room dp dd dm ap ad am np nd nm => stamp_ok room dp dd dm ap ad am np nd nm hmem h (fun _ => keeps room)

end Percolator.Verify.TypedRewardModuleSpecs
