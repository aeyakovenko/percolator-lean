import Percolator.Reward.Proofs.RewardCrossExec

/-!
# Percolator.Reward.Proofs.RewardCrossReadback

Post-state commit readback and 6-account frame for Core-funded `StartEpoch` (`startEpoch_linked_readback`),
separating memory/commit readback from `RewardLedger` preservation in `RewardCrossStart.lean`.
-/
namespace Percolator.Reward.Proofs

open LeanSVM LeanSVM.Verify LeanSVM.Verify.ConstructiveChainAuto
open LeanSVM.Verify.TxForward LeanSVM.Verify.TxCommitFrame LeanSVM.Verify.MathSpecs
open LeanSVM.Verify.SplTokenSpecs LeanSVM.Verify.HandlerContract
open LeanSVM.AccountView (dataPtr keyPtr ownerPtr nextCursor)
open Percolator Percolator.RewardModule Percolator.Reward.Audit
open Percolator.Reward.CrossAudit Percolator.Core Percolator.Core.Audit Percolator.Core.Impl
open Percolator.Verify.TypedRewardModuleSpecs

private theorem acctOrEmpty_some' {c : Chain} {k : Pubkey} {a : ChainAcct}
    (h : c.accts k = some a) : c.acctOrEmpty k = a := by
  simp [Chain.acctOrEmpty, h]

private theorem slot_readU32_of_readback' {c : Chain} {pid : Pubkey} {ms : List TxAccMeta}
    {sg : List Pubkey} {ix : ByteArray} {n : Nat}
    {b : TxSlotBundle c ms sg ix pid n} {sPost : SvmState} {i : Fin n}
    (rb : SlotReadback b sPost i) {off : UInt64} (hFit : off.toNat + 4 ≤ (b.acct i).data.size) :
    byteArrayReadU32 ((commitTx c ms sg sPost).acctOrEmpty (b.key i)).data off.toNat =
      sPost.readU32 (b.dataPtr i.val + off) := by
  rw [rb.data_eq]
  have hEnd := rb.span_valid.2
  have h := byteArrayReadU32_readByteArray sPost (b.dataPtr i.val) (b.acct i).data.size
    off.toNat hFit (by omega)
  simpa [UInt64.ofNat_toNat] using h

private theorem slot_readPubkey_of_readback' {c : Chain} {pid : Pubkey} {ms : List TxAccMeta}
    {sg : List Pubkey} {ix : ByteArray} {n : Nat}
    {b : TxSlotBundle c ms sg ix pid n} {sPost : SvmState} {i : Fin n}
    (rb : SlotReadback b sPost i) {off : UInt64} (hFit : off.toNat + 32 ≤ (b.acct i).data.size) :
    byteArrayReadPubkey ((commitTx c ms sg sPost).acctOrEmpty (b.key i)).data off.toNat =
      readPubkey sPost (b.dataPtr i.val + off) := by
  have hEnd := rb.span_valid.2
  have hO := u64_add_toNat_noWrap (a := b.dataPtr i.val) (b := off) (by omega)
  have hW (k : Nat) (hk : k + 8 ≤ 32) :
      byteArrayReadU64 ((commitTx c ms sg sPost).acctOrEmpty (b.key i)).data (off.toNat + k) =
        sPost.readU64 (b.dataPtr i.val + off + UInt64.ofNat k) := by
    have h1 := slot_readU64_of_readback rb (off := off + UInt64.ofNat k) (by
      rw [u64_add_ofNat_toNat_noWrap (by omega)]
      omega)
    rw [u64_add_ofNat_toNat_noWrap (by omega)] at h1
    rw [← UInt64.add_assoc] at h1
    exact h1
  unfold byteArrayReadPubkey readPubkey
  have h0 := hW 0 (by decide)
  simp only [Nat.add_zero, show (UInt64.ofNat 0 : UInt64) = 0 from rfl, UInt64.add_zero] at h0
  rw [h0, hW 8 (by decide), hW 16 (by decide), hW 24 (by decide)]
  rfl

/-- Bundled post-commit readback + 6-account frame for Core-funded `StartEpoch`. -/
structure StartLinkedReadback (c c' : Chain) (rewPid cfgKey epKey dex mkt dexVault qVault : Pubkey)
    (cfg0 dex0 mkt0 dv0 qv0 cfg' ep' dex' mkt' dv' qv' : ChainAcct) : Prop where
  hCfgLk : c'.accts cfgKey = some cfg'
  hEpLk : c'.accts epKey = some ep'
  hDexLk : c'.accts dex = some dex'
  hMktLk : c'.accts mkt = some mkt'
  hDvLk : c'.accts dexVault = some dv'
  hQvLk : c'.accts qVault = some qv'
  hCfgOwn : cfg'.owner = rewPid
  hCfgSz : cfg'.data.size = RewOff.size.toNat
  hEpOwn : ep'.owner = rewPid
  hEpSz : ep'.data.size = EpochOff.size.toNat
  hDexSz : dex'.data.size = DexOff.size.toNat
  hMktSz : mkt'.data.size = MktOff.size.toNat
  hDvSz : dv'.data.size = 165
  hQvSz : qv'.data.size = 165
  hDexOwn : dex'.owner = dex0.owner
  hMktOwn : mkt'.owner = mkt0.owner
  hDvOwn : dv'.owner = dv0.owner
  hActPos : 0 < rewActiveQuote cfg'.data
  hActFull : rewReserveRate cfg0.data = POS_SCALE →
    (rewRolloverQuote cfg0.data + (Market.readBytes mkt0.data).rewardAccrued).toNat ≤ 4_611_686_018_427_000_000 →
    rewActiveQuote cfg'.data = rewRolloverQuote cfg0.data + (Market.readBytes mkt0.data).rewardAccrued
  hSumEq : (rewActiveQuote cfg'.data).toNat + (rewRolloverQuote cfg'.data).toNat =
    (rewRolloverQuote cfg0.data).toNat + (Market.readBytes mkt0.data).rewardAccrued.toNat
  hCfgMag : rewMagic cfg'.data = rewMagic cfg0.data
  hCfgBm : rewBurnMode cfg'.data = rewBurnMode cfg0.data
  hCfgMin : rewMinBatch cfg'.data = rewMinBatch cfg0.data
  hCfgRes : rewReserveRate cfg'.data = rewReserveRate cfg0.data
  hCfgQv : rewQuoteVault cfg'.data = rewQuoteVault cfg0.data
  hCfgTe : rewTargetEscrow cfg'.data = rewTargetEscrow cfg0.data
  hCfgPend : rewPendingClaims cfg'.data = rewPendingClaims cfg0.data
  hCfgActEp : rewActiveEpochAcc cfg'.data = epKey
  hEpMag : epMagic ep'.data = MAGIC_EPOCH
  hEpSet : epSettled ep'.data = 0
  hEpCfg : epCfg ep'.data = cfgKey
  hEpQp : epQuotePot ep'.data = rewActiveQuote cfg'.data
  hEpTb : epTotalBids ep'.data = 0
  hEpCb : epClaimedBids ep'.data = 0
  hEpCq : epClaimedQuote ep'.data = 0
  hDexVb : (Dex.readBytes dex'.data).vaultBalance =
    (Dex.readBytes dex0.data).vaultBalance - (Market.readBytes mkt0.data).rewardAccrued
  hDexTr : (Dex.readBytes dex'.data).totalRewards =
    (Dex.readBytes dex0.data).totalRewards - (Market.readBytes mkt0.data).rewardAccrued
  hDexCap : (Dex.readBytes dex'.data).totalCapital = (Dex.readBytes dex0.data).totalCapital
  hDexIns : (Dex.readBytes dex'.data).totalInsurance = (Dex.readBytes dex0.data).totalInsurance
  hDexRes : (Dex.readBytes dex'.data).totalResidual = (Dex.readBytes dex0.data).totalResidual
  hDexBuf : (Dex.readBytes dex'.data).totalBuffer = (Dex.readBytes dex0.data).totalBuffer
  hMktRew : (Market.readBytes mkt'.data).rewardAccrued = 0
  hDvSpl : dv'.splAmount = dv0.splAmount - (Market.readBytes mkt0.data).rewardAccrued
  hQvSpl : qv'.splAmount = qv0.splAmount + (Market.readBytes mkt0.data).rewardAccrued
  hFrame6 : ∀ k, k ≠ cfgKey → k ≠ epKey → k ≠ dex → k ≠ mkt → k ≠ dexVault → k ≠ qVault →
    c'.accts k = c.accts k

theorem startEpoch_linked_readback {c : Chain} {rewPid corePid cfgKey epKey dex mkt
    rewAuth qMint dexVault qVault : Pubkey} {cfg0 ep0 dex0 mkt0 dv0 qv0 : ChainAcct}
    {sFinal sPostCpi : SvmState} {prop : UInt64 → UInt8}
    (S : LocalTxSetup c
      (startEpochMetas cfgKey epKey dex mkt rewAuth qMint dexVault qVault splTokenProgId corePid)
      [] startEpochIx rewPid)
    (hLive : RewardLive c
      (startEpochMetas cfgKey epKey dex mkt rewAuth qMint dexVault qVault splTokenProgId corePid))
    (hPre : FeeFundedStartPreReady c rewPid corePid cfgKey epKey dex mkt rewAuth qMint dexVault qVault
      cfg0 ep0 dex0 mkt0 dv0 qv0)
    (hTailOk : startEpochTail (S.slots.slotPtr 0) (S.slots.slotPtr 1) false
      (Market.readBytes mkt0.data).rewardAccrued sPostCpi = .ok () sFinal)
    (hMemProp : ∀ a, sPostCpi.mem a = prop a)
    (hOutProp : ∀ x,
      ¬ inSpan (dataPtr (S.slots.slotPtr 2)) DexOff.size x →
      ¬ inSpan (dataPtr (S.slots.slotPtr 3)) MktOff.size x →
      ¬ inSpan (dataPtr (S.slots.slotPtr 6)) 165 x →
      ¬ inSpan (dataPtr (S.slots.slotPtr 7)) 165 x →
      STACK_MEM_HI.toNat ≤ x.toNat →
      prop x = S.slots.sPre.mem x)
    (hDexVb : memReadU64 prop (dataPtr (S.slots.slotPtr 2) + DexOff.vaultBalance) =
      S.slots.sPre.readU64 (dataPtr (S.slots.slotPtr 2) + DexOff.vaultBalance) -
        (Market.readBytes mkt0.data).rewardAccrued)
    (hDexTr : memReadU64 prop (dataPtr (S.slots.slotPtr 2) + DexOff.totalRewards) =
      S.slots.sPre.readU64 (dataPtr (S.slots.slotPtr 2) + DexOff.totalRewards) -
        (Market.readBytes mkt0.data).rewardAccrued)
    (hDexOut : ∀ x, inSpan (dataPtr (S.slots.slotPtr 2)) DexOff.size x →
      ¬ inSpan (dataPtr (S.slots.slotPtr 2) + DexOff.vaultBalance) 8 x →
      ¬ inSpan (dataPtr (S.slots.slotPtr 2) + DexOff.totalRewards) 8 x →
      prop x = S.slots.sPre.mem x)
    (hMktRew : memReadU64 prop (dataPtr (S.slots.slotPtr 3) + MktOff.rewardAccrued) =
      S.slots.sPre.readU64 (dataPtr (S.slots.slotPtr 3) + MktOff.rewardAccrued) -
        (Market.readBytes mkt0.data).rewardAccrued)
    (hDvSpl : memReadU64 prop (dataPtr (S.slots.slotPtr 6) + 64) =
      S.slots.sPre.readU64 (dataPtr (S.slots.slotPtr 6) + 64) -
        (Market.readBytes mkt0.data).rewardAccrued)
    (hQvSpl : memReadU64 prop (dataPtr (S.slots.slotPtr 7) + 64) =
      S.slots.sPre.readU64 (dataPtr (S.slots.slotPtr 7) + 64) +
        (Market.readBytes mkt0.data).rewardAccrued)
    (hRoom64 : StackRoom sPostCpi 64) :
    ∃ cfg' ep' dex' mkt' dv' qv',
      StartLinkedReadback c
        (commitTx c
          (startEpochMetas cfgKey epKey dex mkt rewAuth qMint dexVault qVault splTokenProgId corePid)
          [] sFinal)
        rewPid cfgKey epKey dex mkt dexVault qVault cfg0 dex0 mkt0 dv0 qv0
        cfg' ep' dex' mkt' dv' qv' := by
  let ms := startEpochMetas cfgKey epKey dex mkt rewAuth qMint dexVault qVault splTokenProgId corePid
  let avail := (Market.readBytes mkt0.data).rewardAccrued
  have hLen10 : (startEpochMetas cfgKey epKey dex mkt rewAuth qMint dexVault qVault
      splTokenProgId corePid).length = 10 := rfl
  obtain ⟨_, hLkCfg, hLkEp, hLkDex, hLkMkt, hLkDv, hLkQv, hCfgOwn, hCfgSz, _, _, _, _, _,
    _, _, _, hMin1, _, hRHi, _, _, hEpOwn, hEpSz, _, _, hDexSz, _, _, hMktSz,
    _, _, _, _, _, _, _, _, _, hDvSz, _, _, hQvSz, _, _, _, hRollNw, _, _⟩ := hPre
  have hA0 : S.slots.acct ⟨0, by omega⟩ = cfg0 := by
    simp [TxSlotBundle.acct, TxSlotBundle.key, TxSlotBundle.accMeta, startEpochMetas,
      Chain.acctOrEmpty, hLkCfg]
  have hA1 : S.slots.acct ⟨1, by omega⟩ = ep0 := by
    simp [TxSlotBundle.acct, TxSlotBundle.key, TxSlotBundle.accMeta, startEpochMetas,
      Chain.acctOrEmpty, hLkEp]
  have hA2 : S.slots.acct ⟨2, by omega⟩ = dex0 := by
    simp [TxSlotBundle.acct, TxSlotBundle.key, TxSlotBundle.accMeta, startEpochMetas,
      Chain.acctOrEmpty, hLkDex]
  have hA3 : S.slots.acct ⟨3, by omega⟩ = mkt0 := by
    simp [TxSlotBundle.acct, TxSlotBundle.key, TxSlotBundle.accMeta, startEpochMetas,
      Chain.acctOrEmpty, hLkMkt]
  have hA6 : S.slots.acct ⟨6, by omega⟩ = dv0 := by
    simp [TxSlotBundle.acct, TxSlotBundle.key, TxSlotBundle.accMeta, startEpochMetas,
      Chain.acctOrEmpty, hLkDv]
  have hA7 : S.slots.acct ⟨7, by omega⟩ = qv0 := by
    simp [TxSlotBundle.acct, TxSlotBundle.key, TxSlotBundle.accMeta, startEpochMetas,
      Chain.acctOrEmpty, hLkQv]
  have hSz0 : (S.slots.acct ⟨0, by omega⟩).data.size = 408 := by
    rw [hA0, hCfgSz]
    rfl
  have hSz1 : (S.slots.acct ⟨1, by omega⟩).data.size = 112 := by
    rw [hA1, hEpSz]
    rfl
  have hSz2 : (S.slots.acct ⟨2, by omega⟩).data.size = DexOff.size.toNat := by
    rw [hA2, hDexSz]
  have hSz3 : (S.slots.acct ⟨3, by omega⟩).data.size = MktOff.size.toNat := by
    rw [hA3, hMktSz]
  have hSz6 : (S.slots.acct ⟨6, by omega⟩).data.size = 165 := by
    rw [hA6, hDvSz]
  have hSz7 : (S.slots.acct ⟨7, by omega⟩).data.size = 165 := by
    rw [hA7, hQvSz]
  have hStAcc : STACK_MEM_HI.toNat < ACC_MEM_LO.toNat := by decide
  have hSlotSpan (j : Nat) (hj : j < 10) :
      ACC_MEM_LO.toNat ≤ (dataPtr (S.slots.slotPtr j)).toNat ∧
      (dataPtr (S.slots.slotPtr j)).toNat + (S.slots.acct ⟨j, by omega⟩).data.size < 2 ^ 64 ∧
      (keyPtr (S.slots.slotPtr j)).toNat = (S.slots.slotPtr j).toNat + 8 ∧
      (dataPtr (S.slots.slotPtr j)).toNat = (S.slots.slotPtr j).toNat + 88 ∧
      ACC_MEM_LO.toNat ≤ (S.slots.slotPtr j).toNat ∧
      (S.slots.slotPtr j).toNat + 88 + (S.slots.acct ⟨j, by omega⟩).data.size < 2 ^ 64 := by
    have hI := S.slots.slot_info (S.nonDup ⟨j, by omega⟩)
    dsimp only at hI
    have hBound : (S.slots.slotPtr j).toNat + 88 + (S.slots.acct ⟨j, by omega⟩).data.size < 2 ^ 64 := by
      have hMpi := hI.2.1
      omega
    have hK : (keyPtr (S.slots.slotPtr j)).toNat = (S.slots.slotPtr j).toNat + 8 := by
      unfold keyPtr
      exact u64_add_ofNat_toNat_noWrap (a := S.slots.slotPtr j) (k := 8) (by omega)
    have hD : (dataPtr (S.slots.slotPtr j)).toNat = (S.slots.slotPtr j).toNat + 88 := by
      unfold dataPtr
      exact u64_add_ofNat_toNat_noWrap (a := S.slots.slotPtr j) (k := 88) (by omega)
    exact ⟨by omega, by omega, hK, hD, hI.1, hBound⟩
  have hSpC := hSlotSpan 0 (by decide)
  have hSpE := hSlotSpan 1 (by decide)
  rw [hSz0] at hSpC
  rw [hSz1] at hSpE
  have hTailFr := startEpochTail_memStackOr (S.slots.slotPtr 0) (S.slots.slotPtr 1) false avail
    hRoom64 hSpC.2.1 hSpE.2.1 hTailOk
  have hAllFr : MemStackOr S.slots.sPre sFinal (fun x =>
      inSpan (dataPtr (S.slots.slotPtr 0)) 408 x ∨ inSpan (dataPtr (S.slots.slotPtr 1)) 112 x ∨
      inSpan (dataPtr (S.slots.slotPtr 2)) DexOff.size x ∨ inSpan (dataPtr (S.slots.slotPtr 3)) MktOff.size x ∨
      inSpan (dataPtr (S.slots.slotPtr 6)) 165 x ∨ inSpan (dataPtr (S.slots.slotPtr 7)) 165 x) := by
    intro x hx
    have hNotSt : ¬ x.toNat < STACK_MEM_HI.toNat := fun h => hx (Or.inl h)
    have hNot0 : ¬ inSpan (dataPtr (S.slots.slotPtr 0)) 408 x := fun h => hx (Or.inr (Or.inl h))
    have hNot1 : ¬ inSpan (dataPtr (S.slots.slotPtr 1)) 112 x := fun h => hx (Or.inr (Or.inr (Or.inl h)))
    have hNot2 : ¬ inSpan (dataPtr (S.slots.slotPtr 2)) DexOff.size x :=
      fun h => hx (Or.inr (Or.inr (Or.inr (Or.inl h))))
    have hNot3 : ¬ inSpan (dataPtr (S.slots.slotPtr 3)) MktOff.size x :=
      fun h => hx (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))
    have hNot6 : ¬ inSpan (dataPtr (S.slots.slotPtr 6)) 165 x :=
      fun h => hx (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))))
    have hNot7 : ¬ inSpan (dataPtr (S.slots.slotPtr 7)) 165 x :=
      fun h => hx (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h))))))
    have h1 := hTailFr x (by
      rintro (hSt | h0 | h1)
      · exact hNotSt hSt
      · exact hNot0 h0
      · exact hNot1 h1)
    rw [h1, hMemProp x]
    exact hOutProp x hNot2 hNot3 hNot6 hNot7 (by omega)
  have hInFullOfData (j : Nat) (hj : j < 10) (len : UInt64)
      (hLen : len.toNat = (S.slots.acct ⟨j, by omega⟩).data.size) (x : Ptr)
      (hInD : inSpan (dataPtr (S.slots.slotPtr j)) len x) :
      inSlotFull (S.slots.slotPtr j) (S.slots.acct ⟨j, by omega⟩).data.size x := by
    have hIj := hSlotSpan j hj
    unfold inSlotFull inSpanNat
    unfold inSpan at hInD
    omega
  have hHdrUnch (i : Nat) (hi : i < 10) :
      AccMemUnchanged S.slots.sPre sFinal (S.slots.slotPtr i) 88 := by
    intro x hx
    have hIi := hSlotSpan i hi
    unfold inSpan at hx
    have h88 : (88 : UInt64).toNat = 88 := rfl
    have hInHdr : inSlotFull (S.slots.slotPtr i) (S.slots.acct ⟨i, by omega⟩).data.size x := by
      unfold inSlotFull inSpanNat
      omega
    have hNotData (j : Nat) (hj : j < 10) (len : UInt64)
        (hLen : len.toNat = (S.slots.acct ⟨j, by omega⟩).data.size) :
        ¬ inSpan (dataPtr (S.slots.slotPtr j)) len x := by
      intro hInD
      by_cases hij : i = j
      · subst hij
        unfold inSpan at hInD
        omega
      · exact slot_inSlotFull_disjoint S (i := i) (j := j) (x := x)
          (by omega) (by omega) hij hInHdr (hInFullOfData j hj len hLen _ hInD)
    exact (hAllFr x (by
      rintro (hSt | h0 | h1 | h2 | h3 | h6 | h7)
      · omega
      · exact hNotData 0 (by decide) 408 hSz0.symm h0
      · exact hNotData 1 (by decide) 112 hSz1.symm h1
      · exact hNotData 2 (by decide) DexOff.size hSz2.symm h2
      · exact hNotData 3 (by decide) MktOff.size hSz3.symm h3
      · exact hNotData 6 (by decide) 165 hSz6.symm h6
      · exact hNotData 7 (by decide) 165 hSz7.symm h7)).symm
  have hWr0 : metaIsWritable ms (S.slots.key ⟨0, by omega⟩) = true := by
    change metaIsWritable ms cfgKey = true
    simp [metaIsWritable, ms, startEpochMetas]
  have hWr1 : metaIsWritable ms (S.slots.key ⟨1, by omega⟩) = true := by
    change metaIsWritable ms epKey = true
    simp [metaIsWritable, ms, startEpochMetas]
  have hWr2 : metaIsWritable ms (S.slots.key ⟨2, by omega⟩) = true := by
    change metaIsWritable ms dex = true
    simp [metaIsWritable, ms, startEpochMetas]
  have hWr3 : metaIsWritable ms (S.slots.key ⟨3, by omega⟩) = true := by
    change metaIsWritable ms mkt = true
    simp [metaIsWritable, ms, startEpochMetas]
  have hWr6 : metaIsWritable ms (S.slots.key ⟨6, by omega⟩) = true := by
    change metaIsWritable ms dexVault = true
    simp [metaIsWritable, ms, startEpochMetas]
  have hWr7 : metaIsWritable ms (S.slots.key ⟨7, by omega⟩) = true := by
    change metaIsWritable ms qVault = true
    simp [metaIsWritable, ms, startEpochMetas]
  obtain ⟨cfg', hCfgLk', _, rb0⟩ := slot_readback_of_header S (i := ⟨0, by omega⟩) hWr0
    (live_of_size_ne_zero hLive hWr0 (by
      change (S.slots.acct ⟨0, by omega⟩).data.size ≠ 0
      rw [hSz0]
      decide)) (hHdrUnch 0 (by decide))
  obtain ⟨ep', hEpLk', _, rb1⟩ := slot_readback_of_header S (i := ⟨1, by omega⟩) hWr1
    (live_of_size_ne_zero hLive hWr1 (by
      change (S.slots.acct ⟨1, by omega⟩).data.size ≠ 0
      rw [hSz1]
      decide)) (hHdrUnch 1 (by decide))
  obtain ⟨dex', hDexLk', _, rb2⟩ := slot_readback_of_header S (i := ⟨2, by omega⟩) hWr2
    (live_of_size_ne_zero hLive hWr2 (by
      change (S.slots.acct ⟨2, by omega⟩).data.size ≠ 0
      rw [hSz2]
      decide)) (hHdrUnch 2 (by decide))
  obtain ⟨mkt', hMktLk', _, rb3⟩ := slot_readback_of_header S (i := ⟨3, by omega⟩) hWr3
    (live_of_size_ne_zero hLive hWr3 (by
      change (S.slots.acct ⟨3, by omega⟩).data.size ≠ 0
      rw [hSz3]
      decide)) (hHdrUnch 3 (by decide))
  obtain ⟨dv', hDvLk', _, rb6⟩ := slot_readback_of_header S (i := ⟨6, by omega⟩) hWr6
    (live_of_size_ne_zero hLive hWr6 (by
      change (S.slots.acct ⟨6, by omega⟩).data.size ≠ 0
      rw [hSz6]
      decide)) (hHdrUnch 6 (by decide))
  obtain ⟨qv', hQvLk', _, rb7⟩ := slot_readback_of_header S (i := ⟨7, by omega⟩) hWr7
    (live_of_size_ne_zero hLive hWr7 (by
      change (S.slots.acct ⟨7, by omega⟩).data.size ≠ 0
      rw [hSz7]
      decide)) (hHdrUnch 7 (by decide))
  have hTailKeep (j : Nat) (hj : j < 10) (hj0 : j ≠ 0) (hj1 : j ≠ 1) (o : UInt64)
      (ho : o.toNat + 8 ≤ (S.slots.acct ⟨j, by omega⟩).data.size) :
      sFinal.readU64 (dataPtr (S.slots.slotPtr j) + o) =
        memReadU64 prop (dataPtr (S.slots.slotPtr j) + o) := by
    have hIj := hSlotSpan j hj
    have hO := u64_add_toNat_noWrap (a := dataPtr (S.slots.slotPtr j)) (b := o) (by omega)
    have hEq := readU64_eq_of_memEqRange (s1 := sFinal) (s2 := sPostCpi)
      (a := dataPtr (S.slots.slotPtr j) + o) (by omega) fun x hx => by
      have hInJ : inSlotFull (S.slots.slotPtr j) (S.slots.acct ⟨j, by omega⟩).data.size x := by
        unfold inSlotFull inSpanNat
        unfold inSpan at hx
        have h8 : (8 : UInt64).toNat = 8 := rfl
        omega
      exact hTailFr x (by
        rintro (hSt | h0 | h1)
        · unfold inSpan at hx
          omega
        · exact slot_inSlotFull_disjoint S (i := j) (j := 0) (x := x) (by omega) (by omega) hj0 hInJ
            (hInFullOfData 0 (by decide) 408 hSz0.symm x h0)
        · exact slot_inSlotFull_disjoint S (i := j) (j := 1) (x := x) (by omega) (by omega) hj1 hInJ
            (hInFullOfData 1 (by decide) 112 hSz1.symm x h1))
    rw [hEq]
    change memReadU64 sPostCpi.mem _ = memReadU64 prop _
    rw [funext hMemProp]
  have hCfgDataPre : ∀ x, inSpan (dataPtr (S.slots.slotPtr 0)) 408 x →
      sPostCpi.mem x = S.slots.sPre.mem x := fun x hx => by
    rw [hMemProp x]
    have hIn0 := hInFullOfData 0 (by decide) 408 hSz0.symm x hx
    have hNotJ (j : Nat) (hj : j < 10) (hj0 : 0 ≠ j) (len : UInt64)
        (hLen : len.toNat = (S.slots.acct ⟨j, by omega⟩).data.size) :
        ¬ inSpan (dataPtr (S.slots.slotPtr j)) len x := fun h =>
      slot_inSlotFull_disjoint S (i := 0) (j := j) (x := x) (by omega) (by omega) hj0 hIn0
        (hInFullOfData j hj len hLen x h)
    exact hOutProp x
      (hNotJ 2 (by decide) (by decide) DexOff.size hSz2.symm)
      (hNotJ 3 (by decide) (by decide) MktOff.size hSz3.symm)
      (hNotJ 6 (by decide) (by decide) 165 hSz6.symm)
      (hNotJ 7 (by decide) (by decide) 165 hSz7.symm)
      (by
        unfold inSpan at hx
        omega)
  have hCfgPostRd (o : UInt64) (ho : o.toNat + 8 ≤ 408) :
      sPostCpi.readU64 (dataPtr (S.slots.slotPtr 0) + o) = byteArrayReadU64 cfg0.data o.toNat := by
    have hO := u64_add_toNat_noWrap (a := dataPtr (S.slots.slotPtr 0)) (b := o) (by omega)
    have hEq := readU64_eq_of_memEqRange (s1 := sPostCpi) (s2 := S.slots.sPre)
      (a := dataPtr (S.slots.slotPtr 0) + o) (by omega) fun x hx => hCfgDataPre x (by
        unfold inSpan at hx ⊢
        have h8 : (8 : UInt64).toNat = 8 := rfl
        have h408 : (408 : UInt64).toNat = 408 := rfl
        omega)
    rw [hEq]
    have h1 := (S.facts 0 (by omega)).readU64 o (by
      rw [hSz0]
      exact ho)
    rw [hA0] at h1
    exact h1
  have hKeyPostEq (i : Nat) (hi : i < 10) :
      readPubkey sPostCpi (keyPtr (S.slots.slotPtr i)) = S.slots.key ⟨i, by omega⟩ := by
    have hIi := hSlotSpan i hi
    have hW (k : UInt64) (hk : k.toNat ≤ 24) :
        sPostCpi.readU64 (keyPtr (S.slots.slotPtr i) + k) =
        S.slots.sPre.readU64 (keyPtr (S.slots.slotPtr i) + k) := by
      have hO := u64_add_toNat_noWrap (a := keyPtr (S.slots.slotPtr i)) (b := k) (by omega)
      exact readU64_eq_of_memEqRange (s1 := sPostCpi) (s2 := S.slots.sPre)
        (a := keyPtr (S.slots.slotPtr i) + k) (by omega) fun x hx => by
        rw [hMemProp x]
        have hInK : inSlotFull (S.slots.slotPtr i) (S.slots.acct ⟨i, by omega⟩).data.size x := by
          unfold inSlotFull inSpanNat
          unfold inSpan at hx
          have h8 : (8 : UInt64).toNat = 8 := rfl
          omega
        have hNotD (j : Nat) (hj : j < 10) (len : UInt64)
            (hLen : len.toNat = (S.slots.acct ⟨j, by omega⟩).data.size) :
            ¬ inSpan (dataPtr (S.slots.slotPtr j)) len x := fun h => by
          by_cases hij : i = j
          · subst hij
            unfold inSpan at hx h
            have h8 : (8 : UInt64).toNat = 8 := rfl
            omega
          · exact slot_inSlotFull_disjoint S (i := i) (j := j) (x := x) (by omega) (by omega) hij hInK
              (hInFullOfData j hj len hLen x h)
        exact hOutProp x
          (hNotD 2 (by decide) DexOff.size hSz2.symm)
          (hNotD 3 (by decide) MktOff.size hSz3.symm)
          (hNotD 6 (by decide) 165 hSz6.symm)
          (hNotD 7 (by decide) 165 hSz7.symm)
          (by
            unfold inSpan at hx
            omega)
    have hRd : readPubkey sPostCpi (keyPtr (S.slots.slotPtr i)) =
        readPubkey S.slots.sPre (keyPtr (S.slots.slotPtr i)) := by
      unfold readPubkey
      have h0 := hW 0 (by decide)
      rw [UInt64.add_zero] at h0
      rw [h0, hW 8 (by decide), hW 16 (by decide), hW 24 (by decide)]
    exact hRd.trans (S.facts i (by omega)).key
  have h01Order : (S.slots.slotPtr 0).toNat + 88 + 408 ≤ (S.slots.slotPtr 1).toNat ∨
      (S.slots.slotPtr 1).toNat + 88 + 112 ≤ (S.slots.slotPtr 0).toNat := by
    have hD01 : ∀ x, inSlotFull (S.slots.slotPtr 0) 408 x → inSlotFull (S.slots.slotPtr 1) 112 x → False :=
      fun x h0 h1 => slot_inSlotFull_disjoint S (i := 0) (j := 1) (x := x) (by omega) (by omega) (by decide)
        (by
          rw [hSz0]
          exact h0)
        (by
          rw [hSz1]
          exact h1)
    by_cases hLt : (S.slots.slotPtr 0).toNat ≤ (S.slots.slotPtr 1).toNat
    · left
      exact Classical.byContradiction fun hGt =>
        hD01 (S.slots.slotPtr 1)
          (by
            unfold inSlotFull inSpanNat
            omega)
          (by
            unfold inSlotFull inSpanNat
            omega)
    · right
      exact Classical.byContradiction fun hGt =>
        hD01 (S.slots.slotPtr 0)
          (by
            unfold inSlotFull inSpanNat
            omega)
          (by
            unfold inSlotFull inSpanNat
            omega)
  obtain ⟨hActPosP, hAccEqP, hCfgRestP, hEpMagP, hEpSetP, hEpCfgP, hEpQpP, hEpTbP, hEpCbP, hEpCqP⟩ :=
    startEpochTail_ledger_writes (S.slots.slotPtr 0) (S.slots.slotPtr 1) false avail hRoom64
      hSpC.1 hSpE.1 ⟨by omega, by omega⟩ ⟨by omega, by omega⟩ hSpC.2.1 hSpE.2.1
      (by
        unfold spansDisjoint
        have : (408 : UInt64).toNat = 408 := rfl
        have : (112 : UInt64).toNat = 112 := rfl
        omega)
      (by
        unfold spansDisjoint
        have : (32 : UInt64).toNat = 32 := rfl
        have : (112 : UInt64).toNat = 112 := rfl
        omega)
      (by
        unfold spansDisjoint
        have : (32 : UInt64).toNat = 32 := rfl
        omega)
      (by
        unfold spansDisjoint
        have : (408 : UInt64).toNat = 408 := rfl
        have : (32 : UInt64).toNat = 32 := rfl
        omega)
      (by
        rw [hCfgPostRd RewOff.minBatchQuote (by decide)]
        exact hMin1)
      (by
        rw [hCfgPostRd RewOff.reserveRateE6 (by decide)]
        exact hRHi)
      hTailOk
  have hNatSum := startEpochTail_nat_sum (S.slots.slotPtr 0) (S.slots.slotPtr 1) false avail
    hSpC.2.1 hTailOk
  rw [hCfgPostRd RewOff.rolloverQuote (by decide)] at hNatSum
  have hRbC64 (o : UInt64) (ho : o.toNat + 8 ≤ 408) :
      byteArrayReadU64 cfg'.data o.toNat = sFinal.readU64 (dataPtr (S.slots.slotPtr 0) + o) := by
    have h := slot_readU64_of_readback rb0 (off := o) (by
      rw [hSz0]
      exact ho)
    rw [acctOrEmpty_some' hCfgLk'] at h
    exact h
  have hRbE64 (o : UInt64) (ho : o.toNat + 8 ≤ 112) :
      byteArrayReadU64 ep'.data o.toNat = sFinal.readU64 (dataPtr (S.slots.slotPtr 1) + o) := by
    have h := slot_readU64_of_readback rb1 (off := o) (by
      rw [hSz1]
      exact ho)
    rw [acctOrEmpty_some' hEpLk'] at h
    exact h
  have hSumEq : (rewActiveQuote cfg'.data).toNat + (rewRolloverQuote cfg'.data).toNat =
      (rewRolloverQuote cfg0.data).toNat + avail.toNat := by
    unfold rewActiveQuote rewRolloverQuote
    rw [hRbC64 RewOff.activeQuote (by decide), hRbC64 RewOff.rolloverQuote (by decide),
      hNatSum, u64_add_toNat_noWrap hRollNw]
  have hCfgMemKeep (x : Ptr) (hIn : inSpan (dataPtr (S.slots.slotPtr 0)) 408 x)
      (hOut : ¬ ((dataPtr (S.slots.slotPtr 0)).toNat + 296 ≤ x.toNat ∧
          x.toNat < (dataPtr (S.slots.slotPtr 0)).toNat + 328) ∧
        ¬ ((dataPtr (S.slots.slotPtr 0)).toNat + 352 ≤ x.toNat ∧
          x.toNat < (dataPtr (S.slots.slotPtr 0)).toNat + 376)) :
      sFinal.mem x = S.slots.sPre.mem x := by
    have hn1 : ¬ inSpan (dataPtr (S.slots.slotPtr 0) + RewOff.activeEpochAcc) 32 x := fun hi => by
      unfold inSpan at hi
      have : RewOff.activeEpochAcc.toNat = 296 := rfl
      have := u64_add_toNat_noWrap (a := dataPtr (S.slots.slotPtr 0)) (b := RewOff.activeEpochAcc) (by omega)
      have : (32 : UInt64).toNat = 32 := rfl
      omega
    have hn2 : ¬ inSpan (dataPtr (S.slots.slotPtr 0) + RewOff.activeEpochId) 24 x := fun hi => by
      unfold inSpan at hi
      have : RewOff.activeEpochId.toNat = 352 := rfl
      have := u64_add_toNat_noWrap (a := dataPtr (S.slots.slotPtr 0)) (b := RewOff.activeEpochId) (by omega)
      have : (24 : UInt64).toNat = 24 := rfl
      omega
    rw [hCfgRestP x hIn hn1 hn2, hCfgDataPre x hIn]
  have hCfgKeepU64 (o : UInt64) (ho : o.toNat + 8 ≤ 408)
      (h1 : (o.toNat + 8 ≤ 296 ∨ 328 ≤ o.toNat) ∧ (o.toNat + 8 ≤ 352 ∨ 376 ≤ o.toNat)) :
      byteArrayReadU64 cfg'.data o.toNat = byteArrayReadU64 cfg0.data o.toNat := by
    rw [hRbC64 o ho]
    have hO := u64_add_toNat_noWrap (a := dataPtr (S.slots.slotPtr 0)) (b := o) (by omega)
    have hEq := readU64_eq_of_memEqRange (s1 := sFinal) (s2 := S.slots.sPre)
      (a := dataPtr (S.slots.slotPtr 0) + o) (by omega) fun x hx =>
      hCfgMemKeep x (by
        unfold inSpan at hx ⊢
        have : (8 : UInt64).toNat = 8 := rfl
        have : (408 : UInt64).toNat = 408 := rfl
        omega) (by
        unfold inSpan at hx
        have : (8 : UInt64).toNat = 8 := rfl
        omega)
    rw [hEq]
    have hF := (S.facts 0 (by omega)).readU64 o (by
      rw [hSz0]
      exact ho)
    rw [hA0] at hF
    exact hF
  have hCfgKeepPk (o : UInt64) (ho : o.toNat + 32 ≤ 296) :
      byteArrayReadPubkey cfg'.data o.toNat = byteArrayReadPubkey cfg0.data o.toNat := by
    unfold byteArrayReadPubkey
    have hW (k : Nat) (hk : k ≤ 24) :
        byteArrayReadU64 cfg'.data (o.toNat + k) = byteArrayReadU64 cfg0.data (o.toNat + k) := by
      have hOk := u64_add_ofNat_toNat_noWrap (a := o) (k := k) (by omega)
      have h := hCfgKeepU64 (o + UInt64.ofNat k) (by omega) ⟨Or.inl (by omega), Or.inl (by omega)⟩
      rw [hOk] at h
      exact h
    have h0 := hW 0 (by decide)
    rw [Nat.add_zero] at h0
    rw [h0, hW 8 (by decide), hW 16 (by decide), hW 24 (by decide)]
  have hCfgMag' : rewMagic cfg'.data = rewMagic cfg0.data := by
    have hR := slot_readU32_of_readback' rb0 (off := RewOff.magic) (by
      rw [hSz0]
      decide)
    rw [acctOrEmpty_some' hCfgLk'] at hR
    have hEq := readU32_eq_of_memEqRange (s1 := sFinal) (s2 := S.slots.sPre)
      (a := dataPtr (S.slots.slotPtr 0) + RewOff.magic) (by
        have : RewOff.magic.toNat = 0 := rfl
        have := u64_add_toNat_noWrap (a := dataPtr (S.slots.slotPtr 0)) (b := RewOff.magic) (by omega)
        omega) fun x hx =>
      hCfgMemKeep x (by
        unfold inSpan at hx ⊢
        have : RewOff.magic.toNat = 0 := rfl
        have := u64_add_toNat_noWrap (a := dataPtr (S.slots.slotPtr 0)) (b := RewOff.magic) (by omega)
        have : (4 : UInt64).toNat = 4 := rfl
        have : (408 : UInt64).toNat = 408 := rfl
        omega) (by
        unfold inSpan at hx
        have : RewOff.magic.toNat = 0 := rfl
        have := u64_add_toNat_noWrap (a := dataPtr (S.slots.slotPtr 0)) (b := RewOff.magic) (by omega)
        have : (4 : UInt64).toNat = 4 := rfl
        omega)
    have hF := (S.facts 0 (by omega)).readU32 RewOff.magic (by
      rw [hSz0]
      decide)
    rw [hA0] at hF
    exact hR.trans (hEq.trans hF)
  have hCfgBm' : rewBurnMode cfg'.data = rewBurnMode cfg0.data := by
    have hR := slot_readU8_of_readback rb0 (off := RewOff.burnMode) (by
      rw [hSz0]
      decide)
    rw [acctOrEmpty_some' hCfgLk'] at hR
    have hO := u64_add_toNat_noWrap (a := dataPtr (S.slots.slotPtr 0)) (b := RewOff.burnMode) (by
      have : RewOff.burnMode.toNat = 5 := rfl
      omega)
    have hEq := hCfgMemKeep (dataPtr (S.slots.slotPtr 0) + RewOff.burnMode) (by
      unfold inSpan
      have : RewOff.burnMode.toNat = 5 := rfl
      have : (408 : UInt64).toNat = 408 := rfl
      omega) (by
      have : RewOff.burnMode.toNat = 5 := rfl
      omega)
    have hF := (S.facts 0 (by omega)).readU8 RewOff.burnMode (by
      rw [hSz0]
      decide)
    rw [hA0] at hF
    exact hR.trans (hEq.trans hF)
  have hDexVb' : (Dex.readBytes dex'.data).vaultBalance = (Dex.readBytes dex0.data).vaultBalance - avail := by
    change byteArrayReadU64 dex'.data DexOff.vaultBalance.toNat =
      byteArrayReadU64 dex0.data DexOff.vaultBalance.toNat - avail
    have hFit : DexOff.vaultBalance.toNat + 8 ≤ (S.slots.acct ⟨2, by omega⟩).data.size := by
      rw [hSz2]
      decide
    have h1 := slot_readU64_of_readback rb2 (off := DexOff.vaultBalance) hFit
    rw [acctOrEmpty_some' hDexLk'] at h1
    dsimp only [TxSlotBundle.dataPtr] at h1
    rw [h1, hTailKeep 2 (by decide) (by decide) (by decide) DexOff.vaultBalance hFit, hDexVb]
    have h0 := (S.facts 2 (by omega)).readU64 DexOff.vaultBalance hFit
    rw [hA2] at h0
    rw [h0]
  have hDexTr' : (Dex.readBytes dex'.data).totalRewards = (Dex.readBytes dex0.data).totalRewards - avail := by
    change byteArrayReadU64 dex'.data DexOff.totalRewards.toNat =
      byteArrayReadU64 dex0.data DexOff.totalRewards.toNat - avail
    have hFit : DexOff.totalRewards.toNat + 8 ≤ (S.slots.acct ⟨2, by omega⟩).data.size := by
      rw [hSz2]
      decide
    have h1 := slot_readU64_of_readback rb2 (off := DexOff.totalRewards) hFit
    rw [acctOrEmpty_some' hDexLk'] at h1
    dsimp only [TxSlotBundle.dataPtr] at h1
    rw [h1, hTailKeep 2 (by decide) (by decide) (by decide) DexOff.totalRewards hFit, hDexTr]
    have h0 := (S.facts 2 (by omega)).readU64 DexOff.totalRewards hFit
    rw [hA2] at h0
    rw [h0]
  have hDexKeep (o : UInt64) (ho : o.toNat + 8 ≤ DexOff.size.toNat)
      (hNoVb : o.toNat + 8 ≤ DexOff.vaultBalance.toNat ∨ DexOff.vaultBalance.toNat + 8 ≤ o.toNat)
      (hNoTr : o.toNat + 8 ≤ DexOff.totalRewards.toNat ∨ DexOff.totalRewards.toNat + 8 ≤ o.toNat) :
      byteArrayReadU64 dex'.data o.toNat = byteArrayReadU64 dex0.data o.toNat := by
    have hFit : o.toNat + 8 ≤ (S.slots.acct ⟨2, by omega⟩).data.size := by
      rw [hSz2]
      exact ho
    have h1 := slot_readU64_of_readback rb2 (off := o) hFit
    rw [acctOrEmpty_some' hDexLk'] at h1
    dsimp only [TxSlotBundle.dataPtr] at h1
    rw [h1, hTailKeep 2 (by decide) (by decide) (by decide) o hFit]
    have hI2 := hSlotSpan 2 (by decide)
    rw [hSz2] at hI2
    have hO := u64_add_toNat_noWrap (a := dataPtr (S.slots.slotPtr 2)) (b := o) (by omega)
    have hEq : ({ mem := prop } : SvmState).readU64 (dataPtr (S.slots.slotPtr 2) + o) =
        S.slots.sPre.readU64 (dataPtr (S.slots.slotPtr 2) + o) :=
      readU64_eq_of_memEqRange (by omega) fun x hx => hDexOut x (by
        unfold inSpan at hx ⊢
        have : (8 : UInt64).toNat = 8 := rfl
        omega) (fun hV => by
        unfold inSpan at hx hV
        have hVbOff : DexOff.vaultBalance.toNat = 88 := rfl
        have hDxSz : DexOff.size.toNat = 136 := rfl
        have := u64_add_toNat_noWrap (a := dataPtr (S.slots.slotPtr 2)) (b := DexOff.vaultBalance) (by omega)
        have : (8 : UInt64).toNat = 8 := rfl
        omega) (fun hT => by
        unfold inSpan at hx hT
        have hTrOff : DexOff.totalRewards.toNat = 120 := rfl
        have hDxSz : DexOff.size.toNat = 136 := rfl
        have := u64_add_toNat_noWrap (a := dataPtr (S.slots.slotPtr 2)) (b := DexOff.totalRewards) (by omega)
        have : (8 : UInt64).toNat = 8 := rfl
        omega)
    have h0 := (S.facts 2 (by omega)).readU64 o hFit
    rw [hA2] at h0
    exact hEq.trans h0
  have hMktRew' : (Market.readBytes mkt'.data).rewardAccrued = 0 := by
    change byteArrayReadU64 mkt'.data MktOff.rewardAccrued.toNat = 0
    have hFit : MktOff.rewardAccrued.toNat + 8 ≤ (S.slots.acct ⟨3, by omega⟩).data.size := by
      rw [hSz3]
      decide
    have h1 := slot_readU64_of_readback rb3 (off := MktOff.rewardAccrued) hFit
    rw [acctOrEmpty_some' hMktLk'] at h1
    dsimp only [TxSlotBundle.dataPtr] at h1
    rw [h1, hTailKeep 3 (by decide) (by decide) (by decide) MktOff.rewardAccrued hFit, hMktRew]
    have h0 := (S.facts 3 (by omega)).readU64 MktOff.rewardAccrued hFit
    rw [hA3] at h0
    rw [h0]
    exact UInt64.sub_self _
  have hDvSpl' : dv'.splAmount = dv0.splAmount - avail := by
    change byteArrayReadU64 dv'.data (64 : UInt64).toNat = byteArrayReadU64 dv0.data (64 : UInt64).toNat - avail
    have hFit : (64 : UInt64).toNat + 8 ≤ (S.slots.acct ⟨6, by omega⟩).data.size := by
      rw [hSz6]
      decide
    have h1 := slot_readU64_of_readback rb6 (off := 64) hFit
    rw [acctOrEmpty_some' hDvLk'] at h1
    dsimp only [TxSlotBundle.dataPtr] at h1
    rw [h1, hTailKeep 6 (by decide) (by decide) (by decide) 64 hFit, hDvSpl]
    have h0 := (S.facts 6 (by omega)).readU64 64 hFit
    rw [hA6] at h0
    rw [h0]
  have hQvSpl' : qv'.splAmount = qv0.splAmount + avail := by
    change byteArrayReadU64 qv'.data (64 : UInt64).toNat = byteArrayReadU64 qv0.data (64 : UInt64).toNat + avail
    have hFit : (64 : UInt64).toNat + 8 ≤ (S.slots.acct ⟨7, by omega⟩).data.size := by
      rw [hSz7]
      decide
    have h1 := slot_readU64_of_readback rb7 (off := 64) hFit
    rw [acctOrEmpty_some' hQvLk'] at h1
    dsimp only [TxSlotBundle.dataPtr] at h1
    rw [h1, hTailKeep 7 (by decide) (by decide) (by decide) 64 hFit, hQvSpl]
    have h0 := (S.facts 7 (by omega)).readU64 64 hFit
    rw [hA7] at h0
    rw [h0]
  have hEpMag' : epMagic ep'.data = MAGIC_EPOCH := by
    have h := slot_readU32_of_readback' rb1 (off := EpochOff.magic) (by
      rw [hSz1]
      decide)
    rw [acctOrEmpty_some' hEpLk'] at h
    exact h.trans hEpMagP
  have hEpSet' : epSettled ep'.data = 0 := by
    have h := slot_readU8_of_readback rb1 (off := EpochOff.settled) (by
      rw [hSz1]
      decide)
    rw [acctOrEmpty_some' hEpLk'] at h
    exact h.trans hEpSetP
  have hActEp' : rewActiveEpochAcc cfg'.data = epKey := by
    have h := slot_readPubkey_of_readback' rb0 (off := RewOff.activeEpochAcc) (by
      rw [hSz0]
      decide)
    rw [acctOrEmpty_some' hCfgLk'] at h
    exact h.trans (hAccEqP.trans (hKeyPostEq 1 (by decide)))
  have hEpCfg' : epCfg ep'.data = cfgKey := by
    have h := slot_readPubkey_of_readback' rb1 (off := EpochOff.cfg) (by
      rw [hSz1]
      decide)
    rw [acctOrEmpty_some' hEpLk'] at h
    exact h.trans (hEpCfgP.trans (hKeyPostEq 0 (by decide)))
  have hFrame6 : ∀ k, k ≠ cfgKey → k ≠ epKey → k ≠ dex → k ≠ mkt → k ≠ dexVault → k ≠ qVault →
      (commitTx c ms [] sFinal).accts k = c.accts k := by
    intro k hk0 hk1 hk2 hk3 hk6 hk7
    have hDirty : MemStackOr S.slots.sPre sFinal (S.slots.inDirtySlots [0, 1, 2, 3, 6, 7]) :=
      hAllFr.weaken fun x hx => by
        rcases hx with h0 | h1 | h2 | h3 | h6 | h7
        · exact ⟨⟨0, by omega⟩, by simp, S.nonDup _, hInFullOfData 0 (by decide) 408 hSz0.symm x h0⟩
        · exact ⟨⟨1, by omega⟩, by simp, S.nonDup _, hInFullOfData 1 (by decide) 112 hSz1.symm x h1⟩
        · exact ⟨⟨2, by omega⟩, by simp, S.nonDup _, hInFullOfData 2 (by decide) DexOff.size hSz2.symm x h2⟩
        · exact ⟨⟨3, by omega⟩, by simp, S.nonDup _, hInFullOfData 3 (by decide) MktOff.size hSz3.symm x h3⟩
        · exact ⟨⟨6, by omega⟩, by simp, S.nonDup _, hInFullOfData 6 (by decide) 165 hSz6.symm x h6⟩
        · exact ⟨⟨7, by omega⟩, by simp, S.nonDup _, hInFullOfData 7 (by decide) 165 hSz7.symm x h7⟩
    exact accts_unchanged_of_memStackOr_dirty S hLive hDirty fun d hd _ => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
      rcases hd with rfl | rfl | rfl | rfl | rfl | rfl
      · exact hk0.symm
      · exact hk1.symm
      · exact hk2.symm
      · exact hk3.symm
      · exact hk6.symm
      · exact hk7.symm
  have hOwnOf {i : Fin 10} {a a' : ChainAcct} {pid : Pubkey} (rb : SlotReadback S.slots sFinal i)
      (hLk : (commitTx c ms [] sFinal).accts (S.slots.key i) = some a')
      (hAi : S.slots.acct i = a) (hO : a.owner = pid) : a'.owner = pid := by
    have h := rb.owner_eq
    rw [acctOrEmpty_some' hLk, hAi, hO] at h
    exact h
  have hSzOf {i : Fin 10} {a a' : ChainAcct} {n : Nat} (rb : SlotReadback S.slots sFinal i)
      (hLk : (commitTx c ms [] sFinal).accts (S.slots.key i) = some a')
      (hAi : S.slots.acct i = a) (hS : a.data.size = n) : a'.data.size = n := by
    have h := rb.data_size_eq
    rw [acctOrEmpty_some' hLk, hAi, hS] at h
    exact h
  exact ⟨cfg', ep', dex', mkt', dv', qv',
    ⟨hCfgLk', hEpLk', hDexLk', hMktLk', hDvLk', hQvLk',
    hOwnOf rb0 hCfgLk' hA0 hCfgOwn, hSzOf rb0 hCfgLk' hA0 hCfgSz,
    hOwnOf rb1 hEpLk' hA1 hEpOwn, hSzOf rb1 hEpLk' hA1 hEpSz,
    hSzOf rb2 hDexLk' hA2 hDexSz, hSzOf rb3 hMktLk' hA3 hMktSz,
    hSzOf rb6 hDvLk' hA6 hDvSz, hSzOf rb7 hQvLk' hA7 hQvSz,
    hOwnOf rb2 hDexLk' hA2 rfl, hOwnOf rb3 hMktLk' hA3 rfl, hOwnOf rb6 hDvLk' hA6 rfl,
    by
      change 0 < byteArrayReadU64 cfg'.data RewOff.activeQuote.toNat
      rw [hRbC64 RewOff.activeQuote (by decide)]
      exact hActPosP,
    fun hFull hSmall => (hRbC64 RewOff.activeQuote (by decide)).trans
      ((startEpochTail_full_rate_eq (S.slots.slotPtr 0) (S.slots.slotPtr 1) avail hSpC.2.1
        ((hCfgPostRd RewOff.reserveRateE6 (by decide)).trans hFull)
        (by
          rw [hCfgPostRd RewOff.rolloverQuote (by decide)]
          exact hSmall) hTailOk).trans
        (congrArg (· + avail) (hCfgPostRd RewOff.rolloverQuote (by decide)))),
    hSumEq,
    hCfgMag', hCfgBm',
    hCfgKeepU64 RewOff.minBatchQuote (by decide) ⟨Or.inr (by decide), Or.inl (by decide)⟩,
    hCfgKeepU64 RewOff.reserveRateE6 (by decide) ⟨Or.inr (by decide), Or.inl (by decide)⟩,
    hCfgKeepPk RewOff.quoteVault (by decide),
    hCfgKeepPk RewOff.targetEscrow (by decide),
    hCfgKeepU64 RewOff.pendingClaims (by decide) ⟨Or.inr (by decide), Or.inr (by decide)⟩,
    hActEp', hEpMag', hEpSet', hEpCfg',
    (hRbE64 EpochOff.quotePot (by decide)).trans (hEpQpP.trans (hRbC64 RewOff.activeQuote (by decide)).symm),
    (hRbE64 EpochOff.totalBids (by decide)).trans hEpTbP,
    (hRbE64 EpochOff.claimedBids (by decide)).trans hEpCbP,
    (hRbE64 EpochOff.claimedQuote (by decide)).trans hEpCqP,
    hDexVb', hDexTr',
    hDexKeep DexOff.totalCapital (by decide) (Or.inr (by decide)) (Or.inl (by decide)),
    hDexKeep DexOff.totalInsurance (by decide) (Or.inr (by decide)) (Or.inl (by decide)),
    hDexKeep DexOff.totalResidual (by decide) (Or.inr (by decide)) (Or.inl (by decide)),
    hDexKeep DexOff.totalBuffer (by decide) (Or.inr (by decide)) (Or.inr (by decide)),
    hMktRew', hDvSpl', hQvSpl', hFrame6⟩⟩

end Percolator.Reward.Proofs
