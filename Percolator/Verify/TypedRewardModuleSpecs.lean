/-
  Specs for the compiled reward-module handlers in `Percolator/RewardModule.lean`.

  Init (`handleInitReward`) stamps `MAGIC_REWARD`, copies the percolator program, dex, and
  market, stores the reward-authority bump, and leaves the six share/reward totals at zero.
  Deposit/stake (`handleSubmitBid`) and claim (`handleClaimQuote`) require the bidder
  signature and the pinned config. There is no withdraw: `dispatch` succeeds only for
  opcodes 0–4. Quote-pot conservation is the module's `xy = k` identity, and the
  authority pubkey slots sit apart from the mutable u64 buckets.
-/
import LeanSVM.Verify
import LeanSVM.Verify.Pure
import LeanSVM.Verify.Specs
import LeanSVM.Verify.SvmPeel
import LeanSVM.Verify.Memory
import Percolator.RewardModule

open LeanSVM LeanSVM.Input LeanSVM.CPI LeanSVM.Verify.DoStep
open LeanSVM.Verify hiding bind_rawLoadU8_ok bind_rawLoadU16_ok bind_rawLoadU32_ok
  bind_rawLoadU64_ok bind_loadU8_ok bind_loadU16_ok bind_loadU32_ok bind_loadU64_ok
  bind_storeU8_ok bind_storeU64_ok bind_require_ok bind_pureM_ok bind_checkedAdd64_ok
  bind_checkedSub64_ok
open LeanSVM.Verify.SvmPeel

open Percolator Percolator.RewardModule

namespace Percolator.Verify.TypedRewardModuleSpecs

instance (input : Ptr) : PureOp (parseIxOnly input) := ⟨PureM.parseIxOnly input⟩
instance (a : AccountView) (e : UInt64) : PureOp (AccountView.requireNonDup a e) :=
  inferInstanceAs (PureOp (LeanSVM.requireNonDup a e))
instance (a : AccountView) : PureOp (RewardModule.requireNonDup a) :=
  inferInstanceAs (PureOp (LeanSVM.requireNonDup a PErr.aliasedAccounts))
instance (a : AccountView) : PureOp (checkTokenProg a) := by
  unfold checkTokenProg
  infer_instance
instance (a : AccountView) : PureOp (checkTokenOr2022Prog a) := by
  unfold checkTokenOr2022Prog
  infer_instance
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


private theorem after_sha {buf : UInt64} {pre s' : SvmState} {f : UInt64 → SolanaM Unit}
    {origin : UInt64 → UInt8}
    (hmem : ∀ x, ACC_MEM_LO.toNat ≤ x.toNat → pre.mem x = origin x)
    (hTop : buf.toNat + 144 ≤ STACK_MEM_HI.toNat)
    (h : (sysSha256 (buf + 32) 5 (buf + 112) >>= f) pre = .ok () s') :
    ∃ s2, (∀ x, ACC_MEM_LO.toNat ≤ x.toNat → s2.mem x = origin x) ∧ f 0 s2 = .ok () s' := by
  obtain ⟨rc, post, call, tail⟩ := SymExec.step_bind h
  unfold sysSha256 at call
  split at call
  · cases call
  cases call
  refine ⟨_, fun x hx => Eq.trans ?_ (hmem x hx), tail⟩
  apply writeBytes_stack_preserves_acc_mem _ _ _ _ _ hx
  simp only [Sha256.hash_length, UInt64.toNat_add, UInt64.reduceToNat]
  omega

/-- `verifyRewAuthPda` writes only its 144-byte stack frame, then hashes that frame. -/
private theorem verify_acc_mem (cfg pda : AccountView) (bump : UInt8) (progId : Ptr)
    (s s' : SvmState) (hSp : 144 ≤ s.stackSp.toNat) (hHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (h : verifyRewAuthPda cfg pda bump progId s = .ok () s') :
    ∀ x, ACC_MEM_LO.toNat ≤ x.toNat → s'.mem x = s.mem x := by
  unfold verifyRewAuthPda at h
  svm_symexec h
  have hmem : MemStackOr s s₁₇ (fun _ => False) := by svm_pres_close
  have hTop : buf.toNat + 144 ≤ STACK_MEM_HI.toNat := by omega
  have hAcc : STACK_MEM_HI.toNat ≤ ACC_MEM_LO.toNat := by decide
  obtain ⟨sH, hmem', h⟩ := after_sha (fun x hx => hmem x (fun hor => hor.elim (fun hlt => by omega) False.elim))
    hTop h
  svm_peel_all h
  obtain ⟨-, rfl⟩ := (require_ok_iff _ _ () _ _).mp h
  exact hmem'

/-- Deposit (`handleSubmitBid`) and claim (`handleClaimQuote`) require the bidder signature
    and the pinned reward config. Dispatch accepts only opcodes 0–4, so a withdraw cannot
    succeed. `epochQuotePaidNat + epochRolloverNat = Q`, every finite bid list is solvent,
    and the authority pubkey slots are disjoint from the mutable quote buckets. -/
theorem rewardModule_deposit_claim_conserved
    (input : Ptr) (s sBid sClaim sDisp : SvmState) :
    (handleSubmitBid input s = .ok () sBid →
      ∃ bidder cfg epochAcc bidReceipt,
        AccountView.nextCursor cfg s = .ok epochAcc s ∧
        AccountView.nextCursor epochAcc s = .ok bidReceipt s ∧
        AccountView.nextCursor bidReceipt s = .ok bidder s ∧
        s.readU8 (bidder + ABI.accIsSignerOffset) ≠ 0 ∧
        s.readU32 (AccountView.dataPtr cfg + RewOff.magic) = MAGIC_REWARD ∧
        0 < s.readU64 (AccountView.dataPtr cfg + RewOff.activeQuote) ∧
        s.readU8 (AccountView.dataPtr epochAcc + EpochOff.settled) = 0 ∧
        readPubkey s (AccountView.keyPtr epochAcc) =
          readPubkey s (AccountView.dataPtr cfg + RewOff.activeEpochAcc)) ∧
    (handleClaimQuote input s = .ok () sClaim →
      ∃ bidder cfg epochAcc bidReceipt quoteVault,
        s.readU8 (bidder + ABI.accIsSignerOffset) ≠ 0 ∧
        s.readU8 (AccountView.dataPtr epochAcc + EpochOff.settled) = 1 ∧
        s.readU32 (AccountView.dataPtr bidReceipt + BidOff.magic) = MAGIC_BID ∧
        readPubkey s (AccountView.dataPtr bidReceipt + BidOff.bidder) =
          readPubkey s (AccountView.keyPtr bidder) ∧
        readPubkey s (AccountView.keyPtr quoteVault) =
          readPubkey s (AccountView.dataPtr cfg + RewOff.quoteVault) ∧
        s.readU32 (AccountView.dataPtr cfg + RewOff.magic) = MAGIC_REWARD) ∧
    (dispatch input s = .ok () sDisp →
      ∃ ix : LeanSVM.ByteSlice, s.readU8 ix.ptr = 0 ∨ s.readU8 ix.ptr = 1 ∨ s.readU8 ix.ptr = 2 ∨
            s.readU8 ix.ptr = 3 ∨ s.readU8 ix.ptr = 4) ∧
    (∀ Q B Bv, epochQuotePaidNat Q B Bv ≤ Q ∧
      epochQuotePaidNat Q B Bv + epochRolloverNat Q B Bv = Q) ∧
    (∀ Q Bv (bids : List Nat),
      (bids.map (fun b => batchPayoutNat Q b bids.sum Bv)).sum ≤
        epochQuotePaidNat Q bids.sum Bv ∧
      epochQuotePaidNat Q bids.sum Bv ≤ Q) ∧
    (spansDisjoint RewOff.percProg 32 RewOff.pendingClaims 8 ∧
     spansDisjoint RewOff.dex 32 RewOff.pendingClaims 8 ∧
     spansDisjoint RewOff.market 32 RewOff.pendingClaims 8 ∧
     spansDisjoint RewOff.percProg 32 RewOff.activeQuote 8 ∧
     spansDisjoint RewOff.dex 32 RewOff.rolloverQuote 8 ∧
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
   s'.readU32 (c + RewOff.magic) = MAGIC_REWARD ∧
   s'.readU8 (c + RewOff.pdaBump) = bump ∧
   readPubkey s' (c + RewOff.percProg) = readPubkey s progKey ∧
   readPubkey s' (c + RewOff.dex) = readPubkey s dexKey ∧
   readPubkey s' (c + RewOff.market) = readPubkey s marketKey ∧
   s'.readU64 (c + RewOff.activeEpochId) = 0 ∧
   s'.readU64 (c + RewOff.activeQuote) = 0 ∧
   s'.readU64 (c + RewOff.rolloverQuote) = 0 ∧
   s'.readU64 (c + RewOff.pendingClaims) = 0 ∧
   s'.readU64 (c + RewOff.totalQuoteSpent) = 0 ∧
   s'.readU64 (c + RewOff.totalTargetBurned) = 0

/-- Dex and market pins recorded before `verifyRewAuthPda`, plus the post-stamp
    under the layout side conditions (config span in range, authority keys outside
    that span and inside account memory). -/
abbrev InitStamp (s s' : SvmState) (cfg dex mkt percProg rewAuthPda quoteMint : AccountView)
    (ix : LeanSVM.ByteSlice) : Prop :=
  readPubkey s (AccountView.ownerPtr dex) = readPubkey s (AccountView.keyPtr percProg) ∧
  s.readU64 (dex + ABI.accDataLenOffset) = DexOff.size ∧
  s.readU32 (AccountView.dataPtr dex + DexOff.magic) = MAGIC_DEX ∧
  readPubkey s (AccountView.ownerPtr mkt) = readPubkey s (AccountView.keyPtr percProg) ∧
  s.readU64 (mkt + ABI.accDataLenOffset) = MktOff.size ∧
  s.readU32 (AccountView.dataPtr mkt + MktOff.magic) = MAGIC_MARKET ∧
  readPubkey s (AccountView.keyPtr dex) =
    readPubkey s (AccountView.dataPtr mkt + MktOff.dex) ∧
  readPubkey s (AccountView.keyPtr quoteMint) =
    readPubkey s (AccountView.dataPtr dex + DexOff.quoteMint) ∧
  readPubkey s (AccountView.keyPtr rewAuthPda) =
    readPubkey s (AccountView.dataPtr mkt + MktOff.rewardRecipient) ∧
  ((AccountView.dataPtr cfg).toNat + 400 < 2 ^ 64 →
   spansDisjoint (AccountView.dataPtr cfg) 400 (AccountView.keyPtr percProg) 32 →
   spansDisjoint (AccountView.dataPtr cfg) 400 (AccountView.keyPtr dex) 32 →
   spansDisjoint (AccountView.dataPtr cfg) 400 (AccountView.keyPtr mkt) 32 →
   ACC_MEM_LO.toNat ≤ (AccountView.keyPtr percProg).toNat →
   ACC_MEM_LO.toNat ≤ (AccountView.keyPtr dex).toNat →
   ACC_MEM_LO.toNat ≤ (AccountView.keyPtr mkt).toNat →
   (AccountView.keyPtr percProg).toNat + 32 ≤ 2 ^ 64 →
   (AccountView.keyPtr dex).toNat + 32 ≤ 2 ^ 64 →
   (AccountView.keyPtr mkt).toNat + 32 ≤ 2 ^ 64 →
   Stamp cfg.dataPtr percProg.keyPtr dex.keyPtr mkt.keyPtr (s.readU8 (ix.ptr + 1)) s s')

private def stampTail (c : Ptr) (quoteMint quoteVault effTargetMint targetEscrow effTargetTokProg targetTokProg
    rewAuthPda : AccountView) (burnMode : UInt8) (n epochSlots minBatchQuote initReserveRateE6 : UInt64) :
    SolanaM Unit := do
  pubkeyCopy (c + RewOff.quoteMint)     (AccountView.keyPtr quoteMint)
  pubkeyCopy (c + RewOff.quoteVault)    (AccountView.keyPtr quoteVault)
  pubkeyCopy (c + RewOff.targetMint)    (AccountView.keyPtr effTargetMint)
  pubkeyCopy (c + RewOff.targetEscrow)  (AccountView.keyPtr targetEscrow)
  pubkeyCopy (c + RewOff.targetTokProg) (AccountView.keyPtr effTargetTokProg)

  if burnMode == 1 then
    SolanaM.require (n >= 13) Err.notEnoughAccountKeys
    let burnSinkTok ← AccountView.nextCursor targetTokProg
    RewardModule.requireNonDup burnSinkTok
    checkInitializedTokAcc burnSinkTok effTargetTokProg effTargetMint rewAuthPda
    SolanaM.require (!(← pubkeyEq (AccountView.keyPtr burnSinkTok) targetEscrow.keyPtr)) PErr.aliasedAccounts
    SolanaM.require (!(← pubkeyEq (AccountView.keyPtr burnSinkTok) quoteVault.keyPtr)) PErr.aliasedAccounts
    pubkeyCopy (c + RewOff.burnSinkTok) (AccountView.keyPtr burnSinkTok)

  storeU64 c RewOff.epochSlots epochSlots
  storeU64 c RewOff.minBatchQuote minBatchQuote
  storeU64 c RewOff.reserveRateE6 initReserveRateE6

private theorem keeps {c : Ptr} {q v tm esc tp rawTp pda : AccountView} {mode : UInt8} {n slots batch rate : UInt64}
    {u t : SvmState} (h : stampTail c q v tm esc tp rawTp pda mode n slots batch rate u = .ok () t) :
    AccMemUnchanged u t c 104 ∧ AccMemUnchanged u t (c + 352) 48 := by
  unfold stampTail at h
  svm_symexec +split h
  all_goals svm_pres_close

private def stamp (c progKey dexKey marketKey : Ptr)
    (quoteMint quoteVault effTargetMint targetEscrow effTargetTokProg targetTokProg rewAuthPda : AccountView)
    (bump burnMode quoteDec targetDec : UInt8) (n epochSlots minBatchQuote initReserveRateE6 : UInt64) :
    SolanaM Unit := do
  zeroWords c 0 (RewOff.size >>> 3)
  storeU32 c RewOff.magic MAGIC_REWARD
  storeU8  c RewOff.pdaBump bump
  storeU8  c RewOff.burnMode burnMode
  storeU8  c RewOff.quoteDecimals quoteDec
  storeU8  c RewOff.targetDecimals targetDec
  pubkeyCopy (c + RewOff.percProg)      progKey
  pubkeyCopy (c + RewOff.dex)           dexKey
  pubkeyCopy (c + RewOff.market)        marketKey
  stampTail c quoteMint quoteVault effTargetMint targetEscrow effTargetTokProg targetTokProg rewAuthPda
    burnMode n epochSlots minBatchQuote initReserveRateE6

private theorem sub_span {s1 s2 : SvmState} {c len o w : UInt64} (hRoom : c.toNat + 400 < 2 ^ 64)
    (hl : len.toNat ≤ 400) (ho : o.toNat + w.toNat ≤ len.toNat) (h : AccMemUnchanged s1 s2 c len) :
    (c + o).toNat + w.toNat ≤ 2 ^ 64 ∧ memEqRange s1.mem s2.mem (c + o) w := by
  have hc : (c + o).toNat = c.toNat + o.toNat := u64_add_toNat_noWrap (by omega)
  refine ⟨by omega, fun x hx => h x ?_⟩
  unfold inSpan at hx ⊢
  omega

private theorem stamp_ok {c progKey dexKey marketKey : Ptr} {q v tm escrow tp rawTp pda : AccountView}
    {bump mode qDec tDec : UInt8} {n slots batch rate : UInt64} {pre s t : SvmState}
    (room : c.toNat + 400 < 2 ^ 64) (dp : spansDisjoint c 400 progKey 32)
    (dd : spansDisjoint c 400 dexKey 32) (dm : spansDisjoint c 400 marketKey 32)
    (ap : ACC_MEM_LO.toNat ≤ progKey.toNat) (ad : ACC_MEM_LO.toNat ≤ dexKey.toNat)
    (am : ACC_MEM_LO.toNat ≤ marketKey.toNat) (np : progKey.toNat + 32 ≤ 2 ^ 64)
    (nd : dexKey.toNat + 32 ≤ 2 ^ 64) (nm : marketKey.toNat + 32 ≤ 2 ^ 64)
    (mem : ∀ x, ACC_MEM_LO.toNat ≤ x.toNat → s.mem x = pre.mem x)
    (h : stamp c progKey dexKey marketKey q v tm escrow tp rawTp pda bump mode qDec tDec n slots batch rate s =
      .ok () t) : Stamp c progKey dexKey marketKey bump pre t := by
  have key {p : Ptr} (fits : p.toNat + 32 ≤ 2 ^ 64) (live : ACC_MEM_LO.toNat ≤ p.toNat) :=
    readPubkey_eq_of_memEqRange (s1 := s) (s2 := pre) fits (fun x hx => mem x (Nat.le_trans live hx.1))
  unfold Stamp
  rw [← key np ap, ← key nd ad, ← key nm am]
  unfold stamp at h
  svm_symexec h
  have initial : s₉.readU32 (c + RewOff.magic) = MAGIC_REWARD ∧ s₉.readU8 (c + RewOff.pdaBump) = bump ∧
      readPubkey s₉ (c + RewOff.percProg) = readPubkey s progKey ∧
      readPubkey s₉ (c + RewOff.dex) = readPubkey s dexKey ∧
      readPubkey s₉ (c + RewOff.market) = readPubkey s marketKey ∧ AccMemUnchanged s₁ s₉ (c + 352) 48 := by
    svm_pres_close
  obtain ⟨magicSet, bumpSet, progSet, dexSet, marketSet, pre⟩ := initial
  obtain ⟨head, tail⟩ := keeps h
  have zeroed := (CPI.zeroWords_exact _ _ _ _ _ (show c.toNat + 0 + 50 * 8 < 2 ^ 64 by omega) hzero).2.1
  have zero (off : UInt64) (lo : 352 ≤ off.toNat) (hi : off.toNat + 8 ≤ 400) : t.readU64 (c + off) = 0 := by
    have addr := u64_add_toNat_noWrap (a := c) (b := off) (by omega)
    have start : (c + 352).toNat = c.toNat + 352 := u64_add_toNat_noWrap (show c.toNat + 352 < _ by omega)
    change ∀ x : UInt64, c.toNat + 0 ≤ x.toNat → x.toNat < c.toNat + 0 + 50 * 8 → _ at zeroed
    refine readU64_of_mem_zero _ _ (by omega) fun x a b => ?_
    have inside : inSpan (c + 352) 48 x := by
      change (c + 352).toNat ≤ x.toNat ∧ x.toNat < (c + 352).toNat + 48
      omega
    exact (tail x inside).symm.trans ((pre x inside).symm.trans (zeroed x (by omega) (by omega)))
  have field (off w : UInt64) (fits : off.toNat + w.toNat ≤ 104) :=
    sub_span (len := 104) (s1 := s₉) (s2 := t) (o := off) (w := w) room (by decide) fits head
  have keyAt (off src : UInt64) (fits : off.toNat + 32 ≤ 104) (pin : readPubkey s₉ (c + off) = readPubkey s src) :=
    (readPubkey_eq_of_memEqRange (field off 32 fits).1 (field off 32 fits).2).symm.trans pin
  have magic := field RewOff.magic 4 (by decide)
  have bumpSlot := field RewOff.pdaBump 1 (by decide)
  refine ⟨(readU32_eq_of_memEqRange magic.1 magic.2).symm.trans magicSet,
    (readU8_eq_of_memEqRange bumpSlot.2).symm.trans bumpSet,
    keyAt RewOff.percProg progKey (by decide) progSet,
    keyAt RewOff.dex dexKey (by decide) dexSet,
    keyAt RewOff.market marketKey (by decide) marketSet, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals exact zero _ (by decide) (by decide)

/-- `handleInitReward` requires the config signer, pins the config to this program,
    a fresh zero magic, and genuine percolator dex/market authorities, then stamps
    `MAGIC_REWARD`, the reward-authority bump, and the perc/dex/market pubkeys, and
    leaves the six share and reward totals at zero. -/
theorem rewardModule_init_pins_authorities
    (input : Ptr) (s s' : SvmState)
    (hSp : 144 ≤ s.stackSp.toNat) (hHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (h : handleInitReward input s = .ok () s') :
    ∃ (n : UInt64) (cfg dex mkt percProg rewAuthPda quoteMint : AccountView) (progId : Ptr) (ix : LeanSVM.ByteSlice),
      Input.parseIxOnly input s = .ok (n, cfg, ix, progId) s ∧
      s.readU8 (cfg + ABI.accIsSignerOffset) ≠ 0 ∧
      readPubkey s (AccountView.ownerPtr cfg) = readPubkey s progId ∧
      s.readU64 (cfg + ABI.accDataLenOffset) = RewOff.size ∧
      s.readU32 (AccountView.dataPtr cfg + 0) = 0 ∧
      InitStamp s s' cfg dex mkt percProg rewAuthPda quoteMint ix := by
  unfold handleInitReward at h
  obtain ⟨⟨n, cfg, ix, progId⟩, hparse, h⟩ := SymExec.step_parseIxOnly h
  svm_symexec h
  repeat first
    | svm_peel_fast_step h
    | obtain ⟨_, h⟩ := ite_jp_require_ok h
    | obtain ⟨_, h⟩ := ite_jp_pureM_ok h
    | obtain ⟨_, _, h⟩ := bind_pureM_ok h
  rcases (do_ite_ok_iff _ _ _ _ _ _).mp h with ⟨_, h⟩ | ⟨_, h⟩
  all_goals
    repeat first | svm_peel_fast_step h | obtain ⟨_, _, h⟩ := bind_pureM_ok h
  all_goals
    obtain ⟨_, sV, verified, h⟩ := SymExec.step_bind h
    have hmem := verify_acc_mem _ _ _ _ s sV hSp hHi verified
    generalize s.readU8 (ix.ptr + 2) = burnMode at h
    by_cases hB0 : (burnMode == 0) = true
  all_goals simp only [hB0, Bool.false_eq_true, ↓reduceIte] at h
  all_goals
    repeat first | svm_peel_fast_step h | obtain ⟨_, _, h⟩ := bind_pureM_ok h
  all_goals
    refine ⟨n, cfg, dex, mkt, percProg, rewAuthPda, quoteMint, progId, ix, hparse, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
      ?_, ?_, ?_, ?_, ?_, ?_⟩
    iterate 13 with_reducible assumption
    intro hRoom hDp hDd hDm hAp hAd hAm hPp hPd hPm
    exact stamp_ok hRoom hDp hDd hDm hAp hAd hAm hPp hPd hPm hmem h

end Percolator.Verify.TypedRewardModuleSpecs
