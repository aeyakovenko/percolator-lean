import Percolator.Core.SimpleOps
import Percolator.OracleAdapter
import Percolator.Verify.TypedCoreExactRules
import Percolator.Verify.TypedKernelSpecs
import LeanSVM.Verify
open LeanSVM LeanSVM.Verify LeanSVM.Math LeanSVM.Verify.SymExec
open Percolator Percolator.Core.SimpleOps Percolator.TypedAccounts Percolator.OracleAdapter
namespace Percolator.Verify.TypedOracleAdapterSpecs
private theorem unpack_pure (input : Ptr) : PureM (Lifecycle.UpdateOracleAccs.unpack input) := by
  unfold Lifecycle.UpdateOracleAccs.unpack
  exact PureM.bind (PeelFrameAuto.instUnpack2 input _).pureM fun _ => PureM.pure _
private theorem shr1_le (x : UInt64) : x >>> 1 ≤ x := by
  apply UInt64.le_iff_toNat_le.mpr
  rw [UInt64.toNat_shiftRight, Nat.shiftRight_eq_div_pow]
  exact Nat.div_le_self _ _
private theorem pay_rule {m d : UInt64} {w : Bool} {s s' : SvmState} (hSp : MathSpecs.StackRoom s 24)
    (h : applySidePay m w d s = .ok () s') :
    SymFrame (fun x => WSpan (m + Market.kLongOff) 8 x ∨ WSpan (m + Market.kShortOff) 8 x) s s' := by
  by_cases hZ : d = 0
  · simp only [applySidePay, hZ, beq_self_eq_true, ↓reduceIte] at h
    cases h
    exact SymFrame.refl _ _
  unfold applySidePay at h
  cases w
  · svm_symexec +split h using [winnerGainK]
    all_goals exact hframe.weaken fun _ => Or.symm
  · svm_symexec +split h using [winnerGainK]
    all_goals exact hframe
private abbrev MktPost (pre post : Market) (np cs : UInt64) : Prop :=
  post.markPrice = np ∧ post.lastOracleSlot = cs ∧ post.realizedPool = pre.realizedPool ∧
    post.insurance = pre.insurance ∧ post.totalPosPnl = pre.totalPosPnl ∧ post.buffer = pre.buffer ∧
    post.rewardAccrued = pre.rewardAccrued ∧ post.insFronted = pre.insFronted ∧ post.oracleAuth = pre.oracleAuth ∧
    post.dex = pre.dex ∧ post.insuranceAuth = pre.insuranceAuth ∧ post.bufferAuth = pre.bufferAuth ∧
    post.rewardRecipient = pre.rewardRecipient
private theorem post_of_frame {m a np cs : UInt64} {s u t s' : SvmState}
    (h8 : s' = u.writeU64 (m + Market.lastOracleSlotOff) cs) (h7 : u = t.writeU64 (m + Market.markPriceOff) np)
    (f : SymFrame (fun x => ((WSpan a 40 x ∨ WSpan (m + Market.kLongOff) 8 x ∨ WSpan (m + Market.kShortOff) 8 x) ∨
      WSpan (m + Market.markPriceOff) 8 x) ∨ WSpan (m + Market.lastOracleSlotOff) 8 x) s s')
    (hv : SpanValid m Market.size) (ha : a.toNat + 40 ≤ STACK_MEM_HI.toNat)
    (hs : s.stackSp.toNat ≤ STACK_MEM_HI.toNat) :
    MktPost (Market.read s m) (Market.read s' m) np cs := by
  dsimp only [MktPost, Market.read]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> svm_frame_close
theorem core_op4_oracle_auth_and_clamp (input : Ptr) (s s' : SvmState)
    (hLo : 400 ≤ s.stackSp.toNat) (hHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat) (hNe : s.stackSp - 40 ≠ 0)
    (h : handleUpdateOracle input s = .ok () s') : ∃ mkt oracleAuth ix progId,
    Lifecycle.UpdateOracleAccs.unpack input s = .ok (mkt, oracleAuth, ix, progId) s ∧
    s.readU8 (oracleAuth + ABI.accIsSignerOffset) ≠ 0 ∧ (Market.read s (AccountView.dataPtr mkt)).oracleAuth =
    readPubkey s (AccountView.keyPtr oracleAuth) ∧ (SpanValid (AccountView.dataPtr mkt) Market.size →
        let mData := AccountView.dataPtr mkt
        let pre := Market.read s mData
        let post := Market.read s' mData
        ∃ newPrice eff,
          post.lastOracleSlot = s.slot ∧
          pre.lastOracleSlot < s.slot ∧
          post.markPrice = newPrice ∧
          0 < newPrice ∧ newPrice ≤ MAX_PRICE ∧
          eff ≤ pre.maxMoveBps ∧
          eff = (if s.slot == pre.lastOracleSlot + 1 ∧ pre.maxMoveBps > 1
                 then pre.maxMoveBps >>> 1 else pre.maxMoveBps) ∧
          ((pre.oiLong = 0 ∧ pre.oiShort = 0 ∧ pre.rawBasisLong = 0 ∧ pre.rawBasisShort = 0) ∨
            (let diff := if newPrice ≥ pre.markPrice then newPrice - pre.markPrice
                         else pre.markPrice - newPrice
             diff.toNat ≤ (pre.markPrice.toNat * eff.toNat) / BPS_DEN.toNat)) ∧
          post.realizedPool = pre.realizedPool ∧
          post.insurance = pre.insurance ∧
          post.totalPosPnl = pre.totalPosPnl ∧
          post.buffer = pre.buffer ∧
          post.rewardAccrued = pre.rewardAccrued ∧
          post.insFronted = pre.insFronted ∧
          post.oracleAuth = pre.oracleAuth ∧
          post.dex = pre.dex ∧
          post.insuranceAuth = pre.insuranceAuth ∧
          post.bufferAuth = pre.bufferAuth ∧
          post.rewardRecipient = pre.rewardRecipient) := by
  unfold handleUpdateOracle at h
  rcases bind_pureM_ok (unpack_pure input) h with ⟨⟨mkt, oracleAuth, ix, progId⟩, hUn, h⟩
  rcases bind_pureM_unit_ok (PureM.require (decide (ix.len ≥ 18)) _) h with ⟨_, h⟩
  simp only [Market.get_status, Market.require_oracleAuth] at h
  svm_peel_ext_all h
  refine ⟨mkt, oracleAuth, ix, progId, hUn, by assumption, by simpa [Market.read] using hg, fun hv => ?_⟩
  have hSp : MathSpecs.StackRoom s 400 := ⟨hLo, hHi⟩
  svm_symexec h using [Percolator.Core.Kernels.getClockSlot]
  have hsl : s₂.readU64 (a + 0) = s.slot := by
    rcases hclock_1 with ⟨ha0, -⟩ | ⟨-, -, -, -, h5, -⟩
    · exact absurd (ha.symm.trans ha0) hNe
    · rw [UInt64.add_zero, h5, hs₁]
      rfl
  have hp : Market.read s₂ (AccountView.dataPtr mkt) = Market.read s (AccountView.dataPtr mkt) := by
    svm_frame_close
  have ha : a.toNat + 40 ≤ STACK_MEM_HI.toNat := by omega
  have hgt : (Market.read s (AccountView.dataPtr mkt)).lastOracleSlot < s.slot := by
    rw [← hp, ← hsl]
    exact hreq_1
  have g : MktPost (Market.read s (AccountView.dataPtr mkt)) (Market.read s' (AccountView.dataPtr mkt))
      (s₂.readU64 (ix.ptr + 1)) (s₂.readU64 (a + 0)) := by
    have h' := h
    svm_symexec +split h' using [pay_rule]
    all_goals first
      | exact post_of_frame ‹_› ‹_› hframe hv ha hHi
      | exact post_of_frame ‹_› ‹_› (hframe.weaken fun _ => Or.imp_left (Or.imp_left Or.inl)) hv ha hHi
  dsimp only
  refine ⟨s₂.readU64 (ix.ptr + 1), _, g.2.1.trans hsl, hgt, g.1, hreq_2.1, hreq_2.2, ?_, rfl, ?_, g.2.2⟩
  · split
    · exact shr1_le _
    · exact UInt64.le_iff_toNat_le.mpr (Nat.le_refl _)
  rcases TypedTradeAndLiqSpecs.ifRun h with ⟨hE, -⟩ | ⟨-, h⟩
  · left
    rw [← hp]
    simp only [Bool.and_eq_true, beq_iff_eq] at hE
    exact ⟨hE.1.1.1, hE.1.1.2, hE.1.2, hE.2⟩
  right
  svm_symexec h
  rw [← hp, ← hsl]
  have hd := UInt64.le_iff_toNat_le.mp hreq_3
  rw [hmulDiv_2] at hd
  dsimp only [Market.read]
  simp only [beq_iff_eq]
  exact Nat.le_trans hd (Nat.le_of_eq (by congr 1))
theorem oracleAdapter_crank_respects_pin_and_auth (input : Ptr) (s s' : SvmState)
    (h : handleCrank input s = .ok () s') :
    ∃ n adp ix progId mkt feed orac perc aData curSlot curTs s1 feedType flags,
    Input.parseIxOnly input s = .ok (n, adp, ix, progId) s ∧ AccountView.nextCursor adp s = .ok mkt s ∧
    AccountView.nextCursor mkt s = .ok feed s ∧ AccountView.nextCursor feed s = .ok orac s ∧
    AccountView.nextCursor orac s = .ok perc s ∧ aData = AccountView.dataPtr adp ∧
    readPubkey s (AccountView.keyPtr perc) = readPubkey s (aData + AdpOff.percProg) ∧
    readPubkey s (AccountView.keyPtr mkt) = readPubkey s (aData + AdpOff.market) ∧
    getClockSlotAndTs s = .ok (curSlot, curTs) s1 ∧ feedType = s1.readU8 (aData + AdpOff.feedType) ∧
    flags = s1.readU8 (aData + AdpOff.flags) ∧
    (feedType = FEED_PYTH_V2 → (flags &&& FLAG_PIN_FID) ≠ 0 →
    readPubkey s1 (AccountView.dataPtr feed + PythOff.feedId) = readPubkey s1 (aData + AdpOff.feedId)) := by
  unfold handleCrank at h
  obtain ⟨⟨n, adp, ix, progId⟩, hParse, h⟩ := step_parseIxOnly h
  svm_symexec h
  obtain ⟨⟨curSlot, curTs⟩, s1, hClk, h⟩ := step_bind h
  svm_symexec h
  obtain ⟨pr, _, hP, _⟩ := step_bind h
  refine ⟨n, adp, ix, progId, mkt, feed, oracAuthPda, percProg, AccountView.dataPtr adp, curSlot, curTs, s1, _, _,
    hParse, hcursor, hcursor_1, hcursor_2, hcursor_3, rfl, by assumption, by assumption, hClk, rfl, rfl,
    fun hty hnz => ?_⟩
  rw [hty, (bne_iff_ne).mpr hnz] at hP
  unfold parseOracleFeed at hP
  svm_symexec +split hP
  all_goals first | assumption | exact absurd hc (by decide)
private def initCommit (flags pdaBump feedType qFeedType : UInt8) (aData : Ptr) (percProg mkt feed : AccountView)
    (maxFeedAge maxConfBps fundBpsStep : UInt64) : SolanaM Unit := do
  storeU32 aData AdpOff.magic MAGIC_ADAPTER
  storeU8  aData AdpOff.pdaBump pdaBump
  storeU8  aData AdpOff.feedType feedType
  storeU8  aData AdpOff.quoteFeedType qFeedType
  storeU8  aData AdpOff.flags flags
  pubkeyCopy (aData + AdpOff.percProg)    (AccountView.keyPtr percProg)
  pubkeyCopy (aData + AdpOff.market)      (AccountView.keyPtr mkt)
  pubkeyCopy (aData + AdpOff.feedAccount) (AccountView.keyPtr feed)
  pubkeyCopy (aData + AdpOff.feedOwner)   (AccountView.ownerPtr feed)
  storeU64 aData AdpOff.maxFeedAge        maxFeedAge
  storeU64 aData AdpOff.maxConfBps        maxConfBps
  storeU64 aData AdpOff.fundingBpsPerStep fundBpsStep
private theorem or_pin_stable (f o : UInt8) (ho : (o &&& FLAG_PIN_FID) = 0) :
    ((f ||| o) &&& FLAG_PIN_FID) = (f &&& FLAG_PIN_FID) := by
  apply UInt8.toBitVec_inj.mp
  have hb := congrArg UInt8.toBitVec ho
  simp only [UInt8.toBitVec_and, UInt8.toBitVec_or] at hb ⊢
  rw [BitVec.and_or_distrib_right, hb]
  exact BitVec.or_zero
private abbrev Out (aData pK mK : Ptr) (ft fl : UInt8) (s s' : SvmState) : Prop :=
  s'.readU32 (aData + AdpOff.magic) = MAGIC_ADAPTER ∧ s'.readU8 (aData + AdpOff.feedType) = ft ∧
    readPubkey s' (aData + AdpOff.percProg) = readPubkey s pK ∧
    readPubkey s' (aData + AdpOff.market) = readPubkey s mK ∧
    (s'.readU8 (aData + AdpOff.flags) &&& FLAG_PIN_FID) = (fl &&& FLAG_PIN_FID) ∧
    readPubkey s' (aData + AdpOff.feedId) = readPubkey s (aData + AdpOff.feedId)
private theorem Out.pre {aData pK mK : Ptr} {ft fl fl' : UInt8} {s s1 s' : SvmState} (o : Out aData pK mK ft fl' s1 s')
    (hp : readPubkey s1 pK = readPubkey s pK) (hm : readPubkey s1 mK = readPubkey s mK)
    (hf : readPubkey s1 (aData + AdpOff.feedId) = readPubkey s (aData + AdpOff.feedId))
    (hfl : (fl' &&& FLAG_PIN_FID) = (fl &&& FLAG_PIN_FID)) : Out aData pK mK ft fl s s' :=
  ⟨o.1, o.2.1, o.2.2.1.trans hp, o.2.2.2.1.trans hm, o.2.2.2.2.1.trans hfl, o.2.2.2.2.2.trans hf⟩
section
variable {aData : Ptr} {percProg mkt feed : AccountView} {pdaBump feedType qFeedType : UInt8}
  {maxFeedAge maxConfBps fundBpsStep adpLen : UInt64} {s s' : SvmState} (hv : SpanValid aData AdpOff.hybridSize)
  (hDP : spansDisjoint aData AdpOff.hybridSize (AccountView.keyPtr percProg) 32)
  (hDM : spansDisjoint aData AdpOff.hybridSize (AccountView.keyPtr mkt) 32)
  (hNP : (AccountView.keyPtr percProg).toNat + 32 ≤ 2 ^ 64) (hNM : (AccountView.keyPtr mkt).toNat + 32 ≤ 2 ^ 64)
include hv hDP hDM hNP hNM
private theorem commit_ok {fl : UInt8} (h : initCommit fl pdaBump feedType qFeedType aData percProg mkt feed
    maxFeedAge maxConfBps fundBpsStep s = .ok () s') :
    Out aData (AccountView.keyPtr percProg) (AccountView.keyPtr mkt) feedType fl s s' := by
  unfold initCommit at h
  svm_symexec h
  refine ⟨by svm_frame_close, by svm_frame_close, by svm_frame_close, by svm_frame_close, ?_, by svm_frame_close⟩
  rw [show s'.readU8 (aData + AdpOff.flags) = fl by svm_frame_close]
end
private theorem pin_after_zero {k : Unit → UInt8 → SolanaM Unit} {d prog market src n : Ptr}
    {ty : UInt8} {s t : SvmState} {c : Prop} [Decidable c]
    (hv : SpanValid d AdpOff.hybridSize) (dp : spansDisjoint d AdpOff.hybridSize prog 32)
    (dm : spansDisjoint d AdpOff.hybridSize market 32) (df : spansDisjoint d AdpOff.hybridSize src 32)
    (np : prog.toNat + 32 ≤ 2 ^ 64) (nm : market.toNat + 32 ≤ 2 ^ 64) (nf : src.toNat + 32 ≤ 2 ^ 64)
    (words : n.toNat * 8 ≤ AdpOff.hybridSize.toNat)
    (quoted : ∀ {fl u}, k () fl u = .ok () t → Out d prog market ty fl u t)
    (h : (CPI.zeroWords d 0 n >>= fun _ => if c then
      pubkeyCopy (d + AdpOff.feedId) src >>= fun u => k u (0 ||| FLAG_PIN_FID) else k () 0) s = .ok () t) :
    t.readU32 (d + AdpOff.magic) = MAGIC_ADAPTER ∧ t.readU8 (d + AdpOff.feedType) = ty ∧
    readPubkey t (d + AdpOff.percProg) = readPubkey s prog ∧ readPubkey t (d + AdpOff.market) = readPubkey s market ∧
    ((t.readU8 (d + AdpOff.flags) &&& FLAG_PIN_FID) ≠ 0 → readPubkey t (d + AdpOff.feedId) = readPubkey s src) := by
  svm_symexec +split h
  all_goals
    obtain ⟨magic, kind, progKey, marketKey, flags, feedId⟩ := quoted h
    refine ⟨magic, kind, progKey.trans (by svm_frame_close), marketKey.trans (by svm_frame_close), fun pin => ?_⟩
    first | exact feedId.trans (by svm_frame_close) | exact absurd (flags ▸ pin) (by decide)

private theorem adapterWords_le (len : UInt64) (h : validAdapterSize len = true) :
    (len >>> 3).toNat * 8 ≤ AdpOff.hybridSize.toNat := by
  simp only [validAdapterSize, Bool.or_eq_true, beq_iff_eq] at h
  rcases h with rfl | rfl <;> decide
theorem oracleAdapter_init_pins_feed_and_market (input : Ptr) (s s' : SvmState)
    (h : handleInitAdapter input s = .ok () s') :
    ∃ (n : UInt64) (adp : AccountView) (ix : LeanSVM.ByteSlice) (progId : Ptr)
    (admin perc mkt : AccountView) (aData : Ptr) (feedType : UInt8),
    Input.parseIxOnly input s = .ok (n, adp, ix, progId) s ∧ AccountView.nextCursor adp s = .ok admin s ∧
    AccountView.nextCursor admin s = .ok perc s ∧ AccountView.nextCursor perc s = .ok mkt s ∧
    aData = AccountView.dataPtr adp ∧ feedType = s.readU8 (ix.ptr + 2) ∧ (SpanValid aData AdpOff.hybridSize →
    spansDisjoint aData AdpOff.hybridSize (AccountView.keyPtr perc) 32 →
    spansDisjoint aData AdpOff.hybridSize (AccountView.keyPtr mkt) 32 →
    spansDisjoint aData AdpOff.hybridSize (ix.ptr + 28) 32 → (AccountView.keyPtr perc).toNat + 32 ≤ 2 ^ 64 →
    (AccountView.keyPtr mkt).toNat + 32 ≤ 2 ^ 64 → (ix.ptr + 28).toNat + 32 ≤ 2 ^ 64 →
    s'.readU32 (aData + AdpOff.magic) = MAGIC_ADAPTER ∧ s'.readU8 (aData + AdpOff.feedType) = feedType ∧
    readPubkey s' (aData + AdpOff.percProg) = readPubkey s (AccountView.keyPtr perc) ∧
    readPubkey s' (aData + AdpOff.market) = readPubkey s (AccountView.keyPtr mkt) ∧
    ((s'.readU8 (aData + AdpOff.flags) &&& FLAG_PIN_FID) ≠ 0 →
    readPubkey s' (aData + AdpOff.feedId) = readPubkey s (ix.ptr + 28))) := by
  unfold handleInitAdapter at h
  obtain ⟨⟨n, adp, ix, progId⟩, hp, h⟩ := step_parseIxOnly h
  svm_symexec h
  refine ⟨n, adp, ix, progId, admin, percProg, mkt, _, _, hp, hcursor, hcursor_1, hcursor_2,
    rfl, rfl, fun hv dp dm df np nm nf => ?_⟩
  have words := adapterWords_le _ ‹_›
  extract_lets data idle stamp ewma quote pinned at h
  let good (k : Unit → UInt8 → SolanaM Unit) := ∀ {fl u}, k () fl u = .ok () s' →
    Out adp.dataPtr (AccountView.keyPtr percProg) (AccountView.keyPtr mkt) (s.readU8 (ix.ptr + 2)) fl u s'
  have stored : good stamp := by
    intro fl u run
    exact commit_ok hv dp dm np nm run
  have priced : good ewma := by
    intro fl u run
    clear h
    dsimp only [ewma, data] at run
    clear_value stamp
    svm_symexec +split run
    all_goals
      apply (stored run).pre (s := u) (by svm_frame_close) (by svm_frame_close) (by svm_frame_close)
      first | rfl | exact or_pin_stable _ _ (by decide)
  have quoted : good quote := by
    intro fl u run
    clear h
    dsimp only [quote, data] at run
    clear_value ewma
    svm_symexec +split run
    all_goals
      apply (priced run).pre (s := u) (by svm_frame_close) (by svm_frame_close) (by svm_frame_close)
      first
        | rfl
        | exact or_pin_stable _ _ (by decide)
        | exact (or_pin_stable _ _ (by decide)).trans (or_pin_stable _ _ (by decide))
  clear_value quote
  dsimp only [data] at h
  split at h
  · svm_peel_ext_all h
    exact pin_after_zero (c := ix.len ≥ 60) hv dp dm df np nm nf words quoted h
  · exact pin_after_zero (c := ix.len ≥ 60) hv dp dm df np nm nf words quoted h

theorem oracleAdapter_init_pythV2_rejects_zero_feedId (input : Ptr) (s s' : SvmState)
    (h : handleInitAdapter input s = .ok () s') :
    ∃ (n : UInt64) (adp : AccountView) (ix : LeanSVM.ByteSlice) (progId : Ptr),
    Input.parseIxOnly input s = .ok (n, adp, ix, progId) s ∧ (ix.len ≥ 60 → s.readU8 (ix.ptr + 2) = FEED_PYTH_V2 →
    (s.readU64 (ix.ptr + 28) ||| s.readU64 (ix.ptr + 36) |||
    s.readU64 (ix.ptr + 44) ||| s.readU64 (ix.ptr + 52)) ≠ 0) := by
  unfold handleInitAdapter at h
  obtain ⟨⟨n, adp, ix, progId⟩, hParse, h⟩ := step_parseIxOnly h
  svm_symexec h
  refine ⟨n, adp, ix, progId, hParse, fun hLen hPyth => ?_⟩
  have hCond : (decide (ix.len ≥ 60) && s.readU8 (ix.ptr + 2) == FEED_PYTH_V2) = true := by
    simp [hLen, hPyth]
  simp only [hCond, ↓reduceIte] at h
  svm_peel_ext_all h
  assumption
theorem oracleAdapter_init_maxFeedAge_capped (input : Ptr) (s s' : SvmState)
    (h : handleInitAdapter input s = .ok () s') :
    ∃ (n : UInt64) (adp : AccountView) (ix : LeanSVM.ByteSlice) (progId : Ptr),
    Input.parseIxOnly input s = .ok (n, adp, ix, progId) s ∧
    1 ≤ s.readU64 (ix.ptr + 4) ∧ s.readU64 (ix.ptr + 4) ≤ MAX_ORACLE_STALENESS := by
  unfold handleInitAdapter at h
  obtain ⟨⟨n, adp, ix, progId⟩, hParse, h⟩ := step_parseIxOnly h
  svm_symexec h
  refine ⟨n, adp, ix, progId, hParse, ?_⟩
  exact (show (_ ∧ _) ∧ _ from ‹_›).1.1
end Percolator.Verify.TypedOracleAdapterSpecs
