/-
  Specs for the compiled reward-module handlers in `Percolator/RewardModule.lean`.

  Init (`handleInitReward`) stamps `MAGIC_REWARD`, copies the percolator program, dex, and
  market, stores the reward-authority bump, and leaves the six share/reward totals at zero.
  Deposit/stake (`handleSubmitBid`) and claim (`handleClaimQuote`) require the bidder
  signature and the pinned config. There is no withdraw: `dispatch` succeeds only for
  opcodes 0–4. Quote-pot conservation is the module's `xy = k` identity, and the
  authority pubkey slots sit apart from the mutable u64 buckets.
-/
import LeanSVM.Verify.DoStep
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

open Lean Elab Tactic Meta in
/-- Head-dispatched peel of `h : (m >>= f) s = .ok r s'` (or a one-armed `if`/`let` prefix); guard
facts are named `hg`. Cheaper than the generic `svm_peel_step`, which tries every lemma. -/
elab "pk " h:ident : tactic => withMainContext do
  let ty ← instantiateMVars (← getLocalDeclFromUserName h.getId).type
  let some (_, lhs, _) := ty.eq? | throwError "pk: expected an equation"
  let a := lhs.appFn!.headBeta
  let hg := mkIdent `hg
  let pre := `LeanSVM.Verify.SvmPeel
  if a.isAppOf ``ite then
    evalTactic (← `(tactic| first
      | (replace $h:ident := ite_jp_require_ok $h; obtain ⟨$hg:ident, $h:ident⟩ := $h; svm_norm_guard $hg)
      | (replace $h:ident := ite_jp_pureM_ok $h; obtain ⟨$hg:ident, $h:ident⟩ := $h)))
    evalTactic (← `(tactic| svm_clean $h))
    return
  unless a.isAppOf ``Bind.bind && a.getAppArgs.size ≥ 5 do
    evalTactic (← `(tactic| dsimp only at $h:ident)); return
  let head := a.getAppArgs[4]!.getAppFn.constName?.getD .anonymous
  let guards : List (Name × Name) := [(``LeanSVM.SolanaM.require, `bind_require_ok),
    (``LeanSVM.checkedAdd64, `bind_checkedAdd64_ok), (``LeanSVM.checkedSub64, `bind_checkedSub64_ok)]
  let plain : List (Name × Name) := [(``LeanSVM.loadU8, `bind_loadU8_ok),
    (``LeanSVM.loadU16, `bind_loadU16_ok), (``LeanSVM.loadU32, `bind_loadU32_ok),
    (``LeanSVM.loadU64, `bind_loadU64_ok), (``LeanSVM.rawLoadU8, `bind_rawLoadU8_ok),
    (``LeanSVM.storeU8, `bind_storeU8_ok), (``LeanSVM.storeU32, `bind_storeU32_ok),
    (``LeanSVM.storeU64, `bind_storeU64_ok), (``LeanSVM.AccountView.dataLen, `bind_dataLen_ok),
    (``LeanSVM.AccountView.isSigner, `bind_isSigner_ok),
    (``LeanSVM.AccountView.isWritable, `bind_isWritable_ok), (``LeanSVM.pubkeyEq, `bind_pubkeyEq_ok)]
  if let some (_, n) := guards.find? (·.1 == head) then
    let l := mkIdent (pre ++ n)
    evalTactic (← `(tactic| (replace $h:ident := $l $h; obtain ⟨$hg:ident, $h:ident⟩ := $h)))
    if n == `bind_require_ok then evalTactic (← `(tactic| svm_norm_guard $hg))
    evalTactic (← `(tactic| svm_clean $h))
  else if let some (_, n) := plain.find? (·.1 == head) then
    let l := mkIdent (pre ++ n)
    evalTactic (← `(tactic| (replace $h:ident := $l $h; svm_clean $h)))
  else
    evalTactic (← `(tactic| (replace $h:ident := bind_pureM_ok $h; obtain ⟨_, -, $h:ident⟩ := $h)))
    evalTactic (← `(tactic| svm_clean $h))

/-- Peel every leading step `pk` understands. -/
macro "pks " h:ident : tactic => `(tactic| repeat pk $h)

instance (input : Ptr) : PureOp (parseIxOnly input) := ⟨PureM.parseIxOnly input⟩
instance (a : AccountView) (e : UInt64) : PureOp (AccountView.requireNonDup a e) :=
  inferInstanceAs (PureOp (LeanSVM.requireNonDup a e))
instance (a : AccountView) : PureOp (RewardModule.requireNonDup a) :=
  inferInstanceAs (PureOp (LeanSVM.requireNonDup a PErr.aliasedAccounts))
instance (a : AccountView) : PureOp (checkTokenProg a) := by unfold checkTokenProg; infer_instance
instance (a : AccountView) : PureOp (checkTokenOr2022Prog a) := by
  unfold checkTokenOr2022Prog; infer_instance
instance (m : AccountView) : PureOp (isNativeMint m) := by unfold isNativeMint; infer_instance
instance (a b c d : AccountView) : PureOp (checkInitializedTokAcc a b c d) := by
  unfold checkInitializedTokAcc; dsimp only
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
  rcases (do_bind_ok_iff (sysSha256 (buf + 32) 5 (buf + 112)) f () pre s').mp h with ⟨rc, s2, hsha, hk⟩
  have hnot :
      ¬ ((buf + 112) = 0 ∨
          ((5 : UInt64) ≠ 0 ∧ ((buf + 32) = 0 ∨ (buf + 32).toNat % 8 ≠ 0)) ∨
          (5 : UInt64) > 20000) := by
    intro hbad
    have herr := (sysSha256_spec (buf + 32) 5 (buf + 112) pre).1 hbad
    rw [herr] at hsha
    cases hsha
  have h5ne : (5 : UInt64) ≠ 0 := by decide
  have h5le : (5 : UInt64) ≤ 20000 := by decide
  have hout0 : buf + 112 ≠ 0 := fun h0 => hnot (Or.inl h0)
  have hvec0 : buf + 32 ≠ 0 := fun h0 => hnot (Or.inr (Or.inl ⟨h5ne, Or.inl h0⟩))
  have halign : (buf + 32).toNat % 8 = 0 := by
    by_cases hmod : (buf + 32).toNat % 8 = 0
    · exact hmod
    · exact False.elim (hnot (Or.inr (Or.inl ⟨h5ne, Or.inr hmod⟩)))
  have h112 : (112 : UInt64).toNat = 112 := by decide
  have hb112 : (buf + 112).toNat = buf.toNat + 112 := by
    rw [u64_add_toNat_noWrap (by
      have hS : STACK_MEM_HI.toNat < 2 ^ 64 := by decide
      omega), h112]
  have hnw : (buf + 112).toNat + 32 ≤ 2 ^ 64 := by
    rw [hb112]
    have hLe : STACK_MEM_HI.toNat ≤ 2 ^ 64 := by decide
    omega
  obtain ⟨sH, hok, _, hmemH⟩ :=
    (sysSha256_spec (buf + 32) 5 (buf + 112) pre).2 hout0 (Or.inr ⟨hvec0, halign⟩) h5le hnw
  refine ⟨s2, ?_, ?_⟩
  · intro x hx
    have hcut : (buf + 112).toNat + 32 ≤ x.toNat := by
      rw [hb112]
      have hA : STACK_MEM_HI.toNat ≤ ACC_MEM_LO.toNat := by decide
      omega
    have hsame := hsha.symm.trans hok
    cases hsame
    rw [hmemH x (Or.inr hcut), hmem x hx]
  · have hsame := hsha.symm.trans hok
    cases hsame
    exact hk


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
  pks h
  obtain ⟨-, rfl⟩ := (require_ok_iff _ _ () _ _).mp h
  exact hmem'

private theorem stamp_head {c pSrc dSrc mSrc : Ptr} {bump burnMode quoteDec targetDec : UInt8}
    {f : Unit → SolanaM Unit} {sV s' : SvmState} (hRoom : c.toNat + 400 < 2 ^ 64)
    (hDp : spansDisjoint c 400 pSrc 32) (hDd : spansDisjoint c 400 dSrc 32) (hDm : spansDisjoint c 400 mSrc 32)
    (hPp : pSrc.toNat + 32 ≤ 2 ^ 64) (hPd : dSrc.toNat + 32 ≤ 2 ^ 64) (hPm : mSrc.toNat + 32 ≤ 2 ^ 64)
    (h : (zeroWords c 0 (RewOff.size >>> 3) >>= fun _ =>
          storeU32 c RewOff.magic MAGIC_REWARD >>= fun _ =>
          storeU8 c RewOff.pdaBump bump >>= fun _ =>
          storeU8 c RewOff.burnMode burnMode >>= fun _ =>
          storeU8 c RewOff.quoteDecimals quoteDec >>= fun _ =>
          storeU8 c RewOff.targetDecimals targetDec >>= fun _ =>
          pubkeyCopy (c + RewOff.percProg) pSrc >>= fun _ =>
          pubkeyCopy (c + RewOff.dex) dSrc >>= fun _ =>
          pubkeyCopy (c + RewOff.market) mSrc >>= f) sV = .ok () s') :
    ∃ sK, sK.readU32 (c + RewOff.magic) = MAGIC_REWARD ∧ sK.readU8 (c + RewOff.pdaBump) = bump ∧
      readPubkey sK (c + RewOff.percProg) = readPubkey sV pSrc ∧ readPubkey sK (c + RewOff.dex) = readPubkey sV dSrc ∧
      readPubkey sK (c + RewOff.market) = readPubkey sV mSrc ∧
      (∀ x, c.toNat + 352 ≤ x.toNat → x.toNat < c.toNat + 400 → sK.mem x = 0) ∧ f () sK = .ok () s' := by
  svm_symexec h
  have hz := CPI.zeroWords_exact _ _ _ _ _ (by
    have : (RewOff.size >>> 3).toNat = 50 := by unfold RewOff.size; decide
    rw [this]
    have : (0 : UInt64).toNat = 0 := rfl
    omega) hzero
  have hall : sV₉.readU32 (c + RewOff.magic) = MAGIC_REWARD ∧ sV₉.readU8 (c + RewOff.pdaBump) = bump ∧
      readPubkey sV₉ (c + RewOff.percProg) = readPubkey sV pSrc ∧
      readPubkey sV₉ (c + RewOff.dex) = readPubkey sV dSrc ∧
      readPubkey sV₉ (c + RewOff.market) = readPubkey sV mSrc ∧ AccMemUnchanged sV₁ sV₉ (c + 352) 48 := by
    svm_pres_close
  obtain ⟨hM, hB, hP, hD, hK, hU⟩ := hall
  refine ⟨sV₉, hM, hB, hP, hD, hK, fun x h1 h2 => ?_, h⟩
  have h50 : (RewOff.size >>> 3).toNat = 50 := by unfold RewOff.size; decide
  have n : (352 : UInt64).toNat = 352 ∧ (48 : UInt64).toNat = 48 ∧ (0 : UInt64).toNat = 0 := ⟨rfl, rfl, rfl⟩
  have h352 : (c + 352).toNat = c.toNat + 352 := u64_add_toNat_noWrap (by omega)
  have hin : inSpan (c + 352) 48 x := by
    unfold inSpan
    omega
  exact (hU x hin).symm.trans (hz.2.1 x (by omega) (by omega))

private theorem authority_slots_disjoint :
    spansDisjoint RewOff.percProg 32 RewOff.pendingClaims 8 ∧
    spansDisjoint RewOff.dex 32 RewOff.pendingClaims 8 ∧
    spansDisjoint RewOff.market 32 RewOff.pendingClaims 8 ∧
    spansDisjoint RewOff.percProg 32 RewOff.activeQuote 8 ∧
    spansDisjoint RewOff.dex 32 RewOff.rolloverQuote 8 ∧
    spansDisjoint RewOff.market 32 RewOff.totalQuoteSpent 8 ∧
    spansDisjoint RewOff.market 32 RewOff.totalTargetBurned 8 ∧
    spansDisjoint RewOff.percProg 32 RewOff.activeEpochId 8 := by
  unfold spansDisjoint RewOff.percProg RewOff.dex RewOff.market RewOff.pendingClaims
    RewOff.activeQuote RewOff.rolloverQuote RewOff.totalQuoteSpent RewOff.totalTargetBurned
    RewOff.activeEpochId
  decide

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
  refine ⟨?_, ?_, ?_, ?_, ?_, authority_slots_disjoint⟩
  · intro h
    unfold handleSubmitBid checkRewardCfg checkEpochAcc at h
    simp only [bind_assoc] at h
    obtain ⟨⟨n, cfg, ix, progId⟩, -, h⟩ := bind_pureM_ok h
    pk h
    obtain ⟨epochAcc, hEpC, h⟩ := bind_pureM_ok h
    obtain ⟨bidReceipt, hRecC, h⟩ := bind_pureM_ok h
    obtain ⟨bidder, hBidC, h⟩ := bind_pureM_ok h
    pks h
    exact ⟨bidder, cfg, epochAcc, bidReceipt, hEpC, hRecC, hBidC, by assumption, by assumption,
      by assumption, by assumption, by assumption⟩
  · intro h
    unfold handleClaimQuote checkRewardCfg checkEpochAcc at h
    simp only [bind_assoc] at h
    obtain ⟨⟨n, cfg, ix, progId⟩, -, h⟩ := bind_pureM_ok h
    pk h
    obtain ⟨epochAcc, -, h⟩ := bind_pureM_ok h
    obtain ⟨bidReceipt, -, h⟩ := bind_pureM_ok h
    obtain ⟨bidder, -, h⟩ := bind_pureM_ok h
    obtain ⟨rewAuthPda, -, h⟩ := bind_pureM_ok h
    obtain ⟨quoteVault, -, h⟩ := bind_pureM_ok h
    pks h
    exact ⟨bidder, cfg, epochAcc, bidReceipt, quoteVault, by assumption, by assumption,
      by assumption, by assumption, by assumption, by assumption⟩
  · intro h
    unfold dispatch at h
    obtain ⟨⟨n, cfg, ix, progId⟩, -, h⟩ := bind_pureM_ok h
    pks h
    have hop : s.readU8 (ix.ptr + 0) = s.readU8 ix.ptr := by
      have : ix.ptr + 0 = ix.ptr := by
        apply UInt64.toBitVec_inj.mp; exact BitVec.add_zero _
      rw [this]
    rw [hop] at h
    rcases (do_ite_ok_iff _ _ _ _ _ _).mp h with ⟨he, _⟩ | ⟨_, h⟩
    · exact ⟨ix, Or.inl (beq_iff_eq.mp he)⟩
    rcases (do_ite_ok_iff _ _ _ _ _ _).mp h with ⟨he, _⟩ | ⟨_, h⟩
    · exact ⟨ix, Or.inr (Or.inl (beq_iff_eq.mp he))⟩
    rcases (do_ite_ok_iff _ _ _ _ _ _).mp h with ⟨he, _⟩ | ⟨_, h⟩
    · exact ⟨ix, Or.inr (Or.inr (Or.inl (beq_iff_eq.mp he)))⟩
    rcases (do_ite_ok_iff _ _ _ _ _ _).mp h with ⟨he, _⟩ | ⟨_, h⟩
    · exact ⟨ix, Or.inr (Or.inr (Or.inr (Or.inl (beq_iff_eq.mp he))))⟩
    rcases (do_ite_ok_iff _ _ _ _ _ _).mp h with ⟨he, _⟩ | ⟨_, h⟩
    · exact ⟨ix, Or.inr (Or.inr (Or.inr (Or.inr (beq_iff_eq.mp he))))⟩
    · exact (do_fail_ok_iff PErr.invalidInstruction () s sDisp).mp h |>.elim
  · intro Q B Bv; exact epochQuotePaid_le_pot Q B Bv
  · intro Q Bv bids; simpa using batch_solvency_all_bidders_claimable Q Bv bids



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
   s'.readU32 (AccountView.dataPtr cfg + RewOff.magic) = MAGIC_REWARD ∧
   s'.readU8 (AccountView.dataPtr cfg + RewOff.pdaBump) = s.readU8 (ix.ptr + 1) ∧
   readPubkey s' (AccountView.dataPtr cfg + RewOff.percProg) =
     readPubkey s (AccountView.keyPtr percProg) ∧
   readPubkey s' (AccountView.dataPtr cfg + RewOff.dex) = readPubkey s (AccountView.keyPtr dex) ∧
   readPubkey s' (AccountView.dataPtr cfg + RewOff.market) =
     readPubkey s (AccountView.keyPtr mkt) ∧
   s'.readU64 (AccountView.dataPtr cfg + RewOff.activeEpochId) = 0 ∧
   s'.readU64 (AccountView.dataPtr cfg + RewOff.activeQuote) = 0 ∧
   s'.readU64 (AccountView.dataPtr cfg + RewOff.rolloverQuote) = 0 ∧
   s'.readU64 (AccountView.dataPtr cfg + RewOff.pendingClaims) = 0 ∧
   s'.readU64 (AccountView.dataPtr cfg + RewOff.totalQuoteSpent) = 0 ∧
   s'.readU64 (AccountView.dataPtr cfg + RewOff.totalTargetBurned) = 0)

private theorem rest_keeps (cfg quoteMint quoteVault targetEscrow effTargetMint effTargetTokProg targetTokProg
      rewAuthPda : AccountView) (burnMode : UInt8) (epochSlots minBatchQuote rate n : UInt64) (sK s' : SvmState)
    (h : (do
        pubkeyCopy (AccountView.dataPtr cfg + RewOff.quoteMint) (AccountView.keyPtr quoteMint)
        pubkeyCopy (AccountView.dataPtr cfg + RewOff.quoteVault) (AccountView.keyPtr quoteVault)
        pubkeyCopy (AccountView.dataPtr cfg + RewOff.targetMint) (AccountView.keyPtr effTargetMint)
        pubkeyCopy (AccountView.dataPtr cfg + RewOff.targetEscrow) (AccountView.keyPtr targetEscrow)
        pubkeyCopy (AccountView.dataPtr cfg + RewOff.targetTokProg) (AccountView.keyPtr effTargetTokProg)
        if burnMode == 1 then
          SolanaM.require (n >= 13) Err.notEnoughAccountKeys
          let burnSinkTok ← AccountView.nextCursor targetTokProg
          RewardModule.requireNonDup burnSinkTok
          checkInitializedTokAcc burnSinkTok effTargetTokProg effTargetMint rewAuthPda
          SolanaM.require (!(← pubkeyEq (AccountView.keyPtr burnSinkTok)
            (AccountView.keyPtr targetEscrow))) PErr.aliasedAccounts
          SolanaM.require (!(← pubkeyEq (AccountView.keyPtr burnSinkTok)
            (AccountView.keyPtr quoteVault))) PErr.aliasedAccounts
          pubkeyCopy (AccountView.dataPtr cfg + RewOff.burnSinkTok) (AccountView.keyPtr burnSinkTok)
        storeU64 (AccountView.dataPtr cfg) RewOff.epochSlots epochSlots
        storeU64 (AccountView.dataPtr cfg) RewOff.minBatchQuote minBatchQuote
        storeU64 (AccountView.dataPtr cfg) RewOff.reserveRateE6 rate) sK = .ok () s') :
    AccMemUnchanged sK s' (AccountView.dataPtr cfg) 104 ∧
      AccMemUnchanged sK s' (AccountView.dataPtr cfg + 352) 48 := by
  by_cases hb : (burnMode == 1) = true
  all_goals simp only [hb, Bool.false_eq_true, ↓reduceIte] at h
  all_goals
    svm_symexec h
    try
      pks h
      svm_symexec h
    svm_pres_close

private theorem sub_span {s1 s2 : SvmState} {c len o w : UInt64} (hRoom : c.toNat + 400 < 2 ^ 64)
    (hl : len.toNat ≤ 400) (ho : o.toNat + w.toNat ≤ len.toNat) (h : AccMemUnchanged s1 s2 c len) :
    (c + o).toNat + w.toNat ≤ 2 ^ 64 ∧ memEqRange s1.mem s2.mem (c + o) w := by
  have hc : (c + o).toNat = c.toNat + o.toNat := u64_add_toNat_noWrap (by omega)
  refine ⟨by omega, fun x hx => h x ?_⟩
  unfold inSpan at hx ⊢
  omega

private theorem verify_bind {cfg pda : AccountView} {bump : UInt8} {progId : Ptr} {f : Unit → SolanaM Unit}
    {s s' : SvmState} (hSp : 144 ≤ s.stackSp.toNat) (hHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (h : (verifyRewAuthPda cfg pda bump progId >>= f) s = .ok () s') :
    ∃ sV, (∀ x, ACC_MEM_LO.toNat ≤ x.toNat → sV.mem x = s.mem x) ∧ f () sV = .ok () s' := by
  rcases (do_bind_ok_iff _ f () s s').mp h with ⟨⟨⟩, sV, hv, hk⟩
  exact ⟨sV, verify_acc_mem _ _ _ _ s sV hSp hHi hv, hk⟩

private theorem stamp_final {cfg : AccountView} {pSrc dSrc mSrc : Ptr} {bump : UInt8} {s sV sK s' : SvmState}
    (hmem : ∀ x, ACC_MEM_LO.toNat ≤ x.toNat → sV.mem x = s.mem x)
    (hRoom : (AccountView.dataPtr cfg).toNat + 400 < 2 ^ 64)
    (hAp : ACC_MEM_LO.toNat ≤ pSrc.toNat) (hAd : ACC_MEM_LO.toNat ≤ dSrc.toNat)
    (hAm : ACC_MEM_LO.toNat ≤ mSrc.toNat) (hPp : pSrc.toNat + 32 ≤ 2 ^ 64) (hPd : dSrc.toNat + 32 ≤ 2 ^ 64)
    (hPm : mSrc.toNat + 32 ≤ 2 ^ 64)
    (hM : sK.readU32 (AccountView.dataPtr cfg + RewOff.magic) = MAGIC_REWARD)
    (hB : sK.readU8 (AccountView.dataPtr cfg + RewOff.pdaBump) = bump)
    (hP : readPubkey sK (AccountView.dataPtr cfg + RewOff.percProg) = readPubkey sV pSrc)
    (hD : readPubkey sK (AccountView.dataPtr cfg + RewOff.dex) = readPubkey sV dSrc)
    (hK : readPubkey sK (AccountView.dataPtr cfg + RewOff.market) = readPubkey sV mSrc)
    (hZ : ∀ x, (AccountView.dataPtr cfg).toNat + 352 ≤ x.toNat → x.toNat < (AccountView.dataPtr cfg).toNat + 400 →
      sK.mem x = 0)
    (hU1 : AccMemUnchanged sK s' (AccountView.dataPtr cfg) 104)
    (hU2 : AccMemUnchanged sK s' (AccountView.dataPtr cfg + 352) 48) :
    s'.readU32 (AccountView.dataPtr cfg + RewOff.magic) = MAGIC_REWARD ∧
    s'.readU8 (AccountView.dataPtr cfg + RewOff.pdaBump) = bump ∧
    readPubkey s' (AccountView.dataPtr cfg + RewOff.percProg) = readPubkey s pSrc ∧
    readPubkey s' (AccountView.dataPtr cfg + RewOff.dex) = readPubkey s dSrc ∧
    readPubkey s' (AccountView.dataPtr cfg + RewOff.market) = readPubkey s mSrc ∧
    s'.readU64 (AccountView.dataPtr cfg + RewOff.activeEpochId) = 0 ∧
    s'.readU64 (AccountView.dataPtr cfg + RewOff.activeQuote) = 0 ∧
    s'.readU64 (AccountView.dataPtr cfg + RewOff.rolloverQuote) = 0 ∧
    s'.readU64 (AccountView.dataPtr cfg + RewOff.pendingClaims) = 0 ∧
    s'.readU64 (AccountView.dataPtr cfg + RewOff.totalQuoteSpent) = 0 ∧
    s'.readU64 (AccountView.dataPtr cfg + RewOff.totalTargetBurned) = 0 := by
  have key (src : Ptr) (hs : src.toNat + 32 ≤ 2 ^ 64) (hA : ACC_MEM_LO.toNat ≤ src.toNat) :
      readPubkey sV src = readPubkey s src :=
    readPubkey_eq_of_memEqRange hs fun x hx => hmem x (by
      unfold inSpan at hx
      omega)
  have keyAt (o src : UInt64) (hs : src.toNat + 32 ≤ 2 ^ 64) (hA : ACC_MEM_LO.toNat ≤ src.toNat)
      (ho : o.toNat + 32 ≤ 104) (hK : readPubkey sK (AccountView.dataPtr cfg + o) = readPubkey sV src) :
      readPubkey s' (AccountView.dataPtr cfg + o) = readPubkey s src := by
    obtain ⟨hn, hm⟩ := sub_span (w := 32) hRoom (by decide) ho hU1
    exact ((readPubkey_eq_of_memEqRange hn hm).symm.trans hK).trans (key src hs hA)
  have n352 : (352 : UInt64).toNat = 352 ∧ (48 : UInt64).toNat = 48 := ⟨rfl, rfl⟩
  have hc352 : (AccountView.dataPtr cfg + 352).toNat = (AccountView.dataPtr cfg).toNat + 352 :=
    u64_add_toNat_noWrap (by omega)
  have zero (o : UInt64) (h1 : 352 ≤ o.toNat) (h2 : o.toNat + 8 ≤ 400) :
      s'.readU64 (AccountView.dataPtr cfg + o) = 0 := by
    have hc : (AccountView.dataPtr cfg + o).toNat = (AccountView.dataPtr cfg).toNat + o.toNat :=
      u64_add_toNat_noWrap (by omega)
    refine readU64_of_mem_zero s' _ (by omega) fun x a b => ?_
    refine (hU2 x ?_).symm.trans (hZ x (by omega) (by omega))
    unfold inSpan
    omega
  obtain ⟨hn1, hm1⟩ := sub_span (w := 4) hRoom (len := 104) (o := RewOff.magic) (by decide) (by decide) hU1
  obtain ⟨hn2, hm2⟩ := sub_span (w := 1) hRoom (len := 104) (o := RewOff.pdaBump) (by decide) (by decide) hU1
  exact ⟨(readU32_eq_of_memEqRange hn1 hm1).symm.trans hM, (readU8_eq_of_memEqRange hm2).symm.trans hB,
    keyAt _ _ hPp hAp (by decide) hP, keyAt _ _ hPd hAd (by decide) hD, keyAt _ _ hPm hAm (by decide) hK,
    zero _ (by decide) (by decide), zero _ (by decide) (by decide), zero _ (by decide) (by decide),
    zero _ (by decide) (by decide), zero _ (by decide) (by decide), zero _ (by decide) (by decide)⟩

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
  replace h := bind_pureM_ok h
  obtain ⟨⟨n, cfg, ix, progId⟩, hParse, h⟩ := h
  pk h
  pk h
  replace h := bind_pureM_ok h
  obtain ⟨_mktAdmin, -, h⟩ := h
  replace h := bind_pureM_ok h
  obtain ⟨percProg, -, h⟩ := h
  replace h := bind_pureM_ok h
  obtain ⟨dex, -, h⟩ := h
  replace h := bind_pureM_ok h
  obtain ⟨mkt, -, h⟩ := h
  replace h := bind_pureM_ok h
  obtain ⟨rewAuthPda, -, h⟩ := h
  replace h := bind_pureM_ok h
  obtain ⟨quoteMint, -, h⟩ := h
  replace h := bind_pureM_ok h
  obtain ⟨quoteVault, -, h⟩ := h
  replace h := bind_pureM_ok h
  obtain ⟨quoteTokProg, -, h⟩ := h
  replace h := bind_pureM_ok h
  obtain ⟨targetMint, -, h⟩ := h
  replace h := bind_pureM_ok h
  obtain ⟨targetEscrow, -, h⟩ := h
  replace h := bind_pureM_ok h
  obtain ⟨targetTokProg, -, h⟩ := h
  iterate 18 pk h
  pks h
  rcases (do_ite_ok_iff _ _ _ _ _ _).mp h with ⟨_, h⟩ | ⟨_, h⟩ <;> pks h
  all_goals
    obtain ⟨sV, hmem, h⟩ := verify_bind hSp hHi h
    generalize s.readU8 (ix.ptr + 2) = burnMode at h
    by_cases hB0 : (burnMode == 0) = true
  all_goals simp only [hB0, Bool.false_eq_true, ↓reduceIte] at h
  all_goals pks h
  all_goals
    refine ⟨n, cfg, dex, mkt, percProg, rewAuthPda, quoteMint, progId, ix, hParse, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
      ?_, ?_, ?_, ?_, ?_, ?_⟩
    iterate 13 with_reducible assumption
    intro hRoom hDp hDd hDm hAp hAd hAm hPp hPd hPm
    obtain ⟨sK, hM, hB, hP, hD, hK, hZ, h⟩ := stamp_head hRoom hDp hDd hDm hPp hPd hPm h
    obtain ⟨hU1, hU2⟩ := rest_keeps _ _ _ _ _ _ _ _ _ _ _ _ _ sK s' h
    exact stamp_final hmem hRoom hAp hAd hAm hPp hPd hPm hM hB hP hD hK hZ hU1 hU2

#print axioms rewardModule_init_pins_authorities
#print axioms rewardModule_deposit_claim_conserved

end Percolator.Verify.TypedRewardModuleSpecs
