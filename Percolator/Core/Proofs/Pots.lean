import Percolator.Core.Records
import Percolator.Core.Audit.PotsExact
import Percolator.Core.Proofs.CashFrame
import Percolator.Core.Proofs.Money
import Percolator.Core.Proofs.VaultPayoutsNV

/-! Proofs of the promises in `Audit/Pots.lean` and `Audit/PotsExact.lean`. -/
namespace Percolator.Core.Proofs.Pots
open LeanSVM LeanSVM.Verify LeanSVM.Verify.ConstructiveChainAuto LeanSVM.Verify.HandlerContract
open Percolator Percolator.Core Percolator.Core.Audit Percolator.Core.Audit.Pots
open LeanSVM.Verify.VerifiedCpiHandler LeanSVM.Verify.DslSplForward LeanSVM.Verify.DslCpiEffect
open Percolator.Core.VaultOps Percolator.Core.Impl Percolator.Core.Proofs Percolator.Core.Proofs.CashFrame
open Percolator.Verify.AbstractVaultSpecs Percolator.Verify.AbstractToken2022VaultCpi
open Percolator.Verify.TypedChainComposition LeanSVM.Verify.Token2022Transfer

/-- The model of SPL Token refuses every call to Token-2022. -/
theorem not_2022 {mem mem' : UInt64 → UInt8} {inv : CpiInvocation} (h : isToken2022Inv mem inv) :
    defaultCpiHandler mem inv ≠ (0, mem') := by
  obtain ⟨h0, h1, h2, h3⟩ := h
  have sys : ((memReadU64 mem inv.progKeyPtr ||| memReadU64 mem (inv.progKeyPtr + 8) |||
      memReadU64 mem (inv.progKeyPtr + 16) ||| memReadU64 mem (inv.progKeyPtr + 24)) == 0) = false := by
    rw [h0, h1, h2, h3]
    decide
  have v1 : (memReadU64 mem inv.progKeyPtr == 0x93a165d7e1f6dd06 &&
      memReadU64 mem (inv.progKeyPtr + 8) == 0xac79ebce46e1cbd9 &&
      memReadU64 mem (inv.progKeyPtr + 16) == 0x91375b5fed85b41c &&
      memReadU64 mem (inv.progKeyPtr + 24) == 0xa900ff7e85f58c3a) = false := by
    rw [h0, h1, h2, h3]
    decide
  intro e
  unfold defaultCpiHandler at e
  cases r : resolveDefaultCpiInfos mem inv with
  | none =>
    rw [r] at e
    exact absurd (show (1 : UInt64) = 0 from congrArg Prod.fst e) (by decide)
  | some infos =>
    simp only [r, sys, v1, Bool.false_eq_true, ↓reduceIte] at e
    exact absurd (show (1 : UInt64) = 0 from congrArg Prod.fst e) (by decide)

/-- A successful withdrawal, up to and including the payment. `s` is the memory just before the payment. -/
structure Paid (d : Call) (t : SvmState) (b : Slots d.c d.metas d.sg d.ix d.pid) (s : SvmState) : Prop where
  after : d.after = commitTx d.c d.metas d.sg t
  nd : ∀ i, b.nonDup i = true
  auth : Authorization b vaultSlots
  dex : StateSlot b 0 Dex.size
  mkt : StateSlot b 1 Market.size
  pre : PreGen (svm_codec Market) b Market.size MAGIC_MARKET
  link : d.market.dex = d.dex.key
  key : d.pot.key d.market = d.auth.key ∧ d.pot.key d.market ≠ Pubkey.zero
  amount : 0 < d.amount ∧ d.amount ≤ d.pot.held d.market ∧ d.amount ≤ d.pot.total d.dexNow ∧
    d.amount ≤ d.dexNow.vaultBalance
  writes : MemStackOr b.sPre s (TxCommitFrame.dirtyData b [1, 0])
  newDex : Dex.read s (b.dataPtr 0) = d.pot.takeDex d.dexNow d.amount
  newMkt : Market.read s (b.dataPtr 1) = d.pot.takeMarket d.market d.amount
  /-- The same record with all its bytes: only the two sums of the pots can differ. -/
  newRec : ∃ insurance buffer, Rec.Market.read s (b.dataPtr 1) =
    { Rec.Market.readBytes (b.acct 1).data with insurance, buffer }
  paid : TokenEffectGen b 5 3 4 5 d.amount s t
  classic : d.tokProg.key = splTokenProgId

/-- The payment out of the vault is one transfer, and SPL Token does it. -/
theorem payment {c : Chain} {ms : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray} {pid : Pubkey}
    (b : Slots c ms sg ix pid) (nd : ∀ i, b.nonDup i = true) (auth : Authorization b vaultSlots) {s t : SvmState}
    (fw : MemStackOr b.sPre s (TxCommitFrame.dirtyData b [1, 0])) (hCpi : s.cpiHandler = defaultCpiHandler)
    (hCal : s.callerProgramId = pubkeyToBytes pid) (hPriv : s.callerSlotPrivileges = b.sPre.callerSlotPrivileges)
    (hOrig : s.callerSlotOrigDataLens = b.sPre.callerSlotOrigDataLens) (hLo : 449 ≤ s.stackSp.toNat)
    (hHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat) {amount : UInt64} {dec bump : UInt8}
    (run : CPI.tokenTransferCheckedSigned (b.slotPtr 6) (b.slotPtr 5) (b.slotPtr 4) (b.slotPtr 3) (b.slotPtr 5)
      amount dec TAG_DEX_VAULT (AccountView.keyPtr (b.slotPtr 0)) bump s = .ok () t) :
    TokenEffectGen b 5 3 4 5 amount s t ∧ b.key 6 = splTokenProgId := by
  have hPol := defaultCpiHandler_satisfies_cpiPolicyAgave pid
  rcases auth.tokenProgram with tok | tok
  · exact ⟨(transfer_effect_signed b nd (src := 5) (dst := 3) (mint := 4) (auth := 5) (by decide) tok fw (by decide)
      (by decide) ⟨hPol, hCpi, hCal, hPriv, hOrig, hLo, hHi⟩ run).1, tok⟩
  · obtain ⟨a, sA, _, hALo, hAHi, hAH, hAC, hAPriv, _, hASp, hAbvA, hA0, hA1, hA2, hA3, _, hExec⟩ :=
      signed_prep_sA (token := (6 : Fin 7)) (src := 5) (mint := 4) (dst := 3) (auth := 5) b hLo hHi run
    have key := (b.slot_hdr_info_of_unchanged (nd 6) (b.hdr_unchanged_of_inDirtyDataSlots fw (nd 6))).1
    have p := mirrorExecTransferChecked_prep (token := (6 : Fin 7)) b nd hCpi hAH hAC hAPriv hASp hALo hAHi
      hAbvA hA0 hA1 hA2 hA3 (key.trans tok) hExec
    exact absurd p.hHandCall (not_2022 p.h22)

theorem paid (d : Call) (h : d.ok) : ∃ t b s, Paid d t b s := by
  obtain ⟨t, hD, hRun⟩ := run_of_ok h
  obtain ⟨o, hCode, hHand⟩ := routeOK d.fits (hCpi := defaultCpiHandler) hD
  have hC := hCode.symm.trans d.isWithdraw.2
  obtain ⟨pot, c, pid, sg, ix, dex, mkt, auth, destTok, mint, vault, tokProg, rest, fits, is⟩ := d
  cases pot with
  | insurance =>
    replace hC : o.code = IxOp.withdrawInsurance := hC
    have ho : o = .withdrawInsurance := by
      clear hHand
      cases o
      all_goals first | rfl | exact absurd hC (by decide)
    subst ho
    obtain ⟨b, s0, s1, s2, s, nd, _, d, fd, a, fa, auth, hLink, hNon, hAuth, hPos, hFund, hLeD, hLeV, hs0, hSt1,
      hSt2, hSt3, hCpiS, hCalS, hPrivS, hOrigS, hSpLo, hSpHi, hXfer⟩ :=
      peel_payoutHandler (ctx := .empty) fits Market.insuranceAuthOff Market.insuranceOff Dex.totalInsuranceOff
        false false (by decide) (by decide) (by decide) hHand
    simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte] at hPos hFund hLeD hLeV hSt1 hSt2 hSt3 hXfer
    have hPre := pre_gen (svm_codec Market) nd d a fd fa
    obtain ⟨hM, hW1⟩ := Market.read_after_set_insurance (b.dataPtr 1) _ s0 s1 a.span hSt1
    obtain ⟨hD2, hW2⟩ := Dex.read_after_set_totalInsurance (b.dataPtr 0) _ s1 s2 d.span hSt2
    obtain ⟨hD3, hW3⟩ := Dex.read_after_set_vaultBalance (b.dataPtr 0) _ s2 s d.span hSt3
    have fm : MemStackOr s0 s1 (TxCommitFrame.dirtyData b [1]) :=
      b.dirty_of_fieldWrite (nd 1) (by decide) a.span a.fits (by decide) hW1
    have fd : MemStackOr s1 s (TxCommitFrame.dirtyData b [0]) :=
      (b.dirty_of_fieldWrite (nd 0) (by decide) d.span d.fits (by decide) hW2).trans_same
        (b.dirty_of_fieldWrite (nd 0) (by decide) d.span d.fits (by decide) hW3)
    have fw : MemStackOr b.sPre s (TxCommitFrame.dirtyData b [1, 0]) := fun x hnot =>
      (writes_join fm fd x hnot).trans (hs0 ▸ congrFun (b.sPreCpi_mem defaultCpiHandler) x)
    have rM : Market.read s0 (b.dataPtr 1) = Market.readBytes (b.acct 1).data :=
      (hs0 ▸ (frameMarket ..).trans (readCpi Market.read b _)).trans hPre.stRead.symm
    have rD : Dex.read s1 (b.dataPtr 0) = Dex.readBytes (b.acct 0).data :=
      ((d.keep (svm_codec Dex) (nd 0) fm (by decide)).trans
        (hs0 ▸ (frameDex ..).trans (readCpi Dex.read b _))).trans hPre.dexRead.symm
    rw [rM] at hM
    rw [hD2, rD] at hD3
    have newRec : ∃ i f, Rec.Market.read s (b.dataPtr 1) =
        { Rec.Market.readBytes (b.acct 1).data with insurance := i, buffer := f } := by
      have was : Rec.Market.read s0 (b.dataPtr 1) = Rec.Market.readBytes (b.acct 1).data := by
        have framed : Rec.Market.read s0 (b.dataPtr 1) =
            Rec.Market.read (b.sPreCpi defaultCpiHandler) (b.dataPtr 1) := by
          rw [hs0]
          rfl
        exact framed.trans ((readCpi Rec.Market.read b _).trans (a.readPre (svm_codec Rec.Market) (nd 1)).symm)
      have stored := (Rec.Market.read_after_set_insurance (b.dataPtr 1) _ s0 s1 a.span hSt1).1
      rw [was] at stored
      exact ⟨_, _, (a.keep (svm_codec Rec.Market) (nd 1) fd (by decide)).trans stored⟩
    have pay := payment b nd auth fw hCpiS hCalS hPrivS hOrigS hSpLo hSpHi hXfer
    exact ⟨t, b, s, hRun, nd, auth, d, a, hPre, hLink, ⟨hAuth, hNon⟩,
      ⟨hPos, hFund, UInt64.le_iff_toNat_le.mpr hLeD, UInt64.le_iff_toNat_le.mpr hLeV⟩, fw, hD3,
      (a.keep (svm_codec Market) (nd 1) fd (by decide)).trans hM, newRec,
      pay.1, pay.2⟩
  | buffer =>
    replace hC : o.code = IxOp.withdrawBuffer := hC
    have ho : o = .withdrawBuffer := by
      clear hHand
      cases o
      all_goals first | rfl | exact absurd hC (by decide)
    subst ho
    obtain ⟨b, s0, s1, s2, s, nd, _, d, fd, a, fa, auth, hLink, hNon, hAuth, hPos, hFund, hLeD, hLeV, hs0, hSt1,
      hSt2, hSt3, hCpiS, hCalS, hPrivS, hOrigS, hSpLo, hSpHi, hXfer⟩ :=
      peel_payoutHandler (ctx := .empty) fits Market.bufferAuthOff Market.bufferOff Dex.totalBufferOff
        false false (by decide) (by decide) (by decide) hHand
    simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte] at hPos hFund hLeD hLeV hSt1 hSt2 hSt3 hXfer
    have hPre := pre_gen (svm_codec Market) nd d a fd fa
    obtain ⟨hM, hW1⟩ := Market.read_after_set_buffer (b.dataPtr 1) _ s0 s1 a.span hSt1
    obtain ⟨hD2, hW2⟩ := Dex.read_after_set_totalBuffer (b.dataPtr 0) _ s1 s2 d.span hSt2
    obtain ⟨hD3, hW3⟩ := Dex.read_after_set_vaultBalance (b.dataPtr 0) _ s2 s d.span hSt3
    have fm : MemStackOr s0 s1 (TxCommitFrame.dirtyData b [1]) :=
      b.dirty_of_fieldWrite (nd 1) (by decide) a.span a.fits (by decide) hW1
    have fd : MemStackOr s1 s (TxCommitFrame.dirtyData b [0]) :=
      (b.dirty_of_fieldWrite (nd 0) (by decide) d.span d.fits (by decide) hW2).trans_same
        (b.dirty_of_fieldWrite (nd 0) (by decide) d.span d.fits (by decide) hW3)
    have fw : MemStackOr b.sPre s (TxCommitFrame.dirtyData b [1, 0]) := fun x hnot =>
      (writes_join fm fd x hnot).trans (hs0 ▸ congrFun (b.sPreCpi_mem defaultCpiHandler) x)
    have rM : Market.read s0 (b.dataPtr 1) = Market.readBytes (b.acct 1).data :=
      (hs0 ▸ (frameMarket ..).trans (readCpi Market.read b _)).trans hPre.stRead.symm
    have rD : Dex.read s1 (b.dataPtr 0) = Dex.readBytes (b.acct 0).data :=
      ((d.keep (svm_codec Dex) (nd 0) fm (by decide)).trans
        (hs0 ▸ (frameDex ..).trans (readCpi Dex.read b _))).trans hPre.dexRead.symm
    rw [rM] at hM
    rw [hD2, rD] at hD3
    have newRec : ∃ i f, Rec.Market.read s (b.dataPtr 1) =
        { Rec.Market.readBytes (b.acct 1).data with insurance := i, buffer := f } := by
      have was : Rec.Market.read s0 (b.dataPtr 1) = Rec.Market.readBytes (b.acct 1).data := by
        have framed : Rec.Market.read s0 (b.dataPtr 1) =
            Rec.Market.read (b.sPreCpi defaultCpiHandler) (b.dataPtr 1) := by
          rw [hs0]
          rfl
        exact framed.trans ((readCpi Rec.Market.read b _).trans (a.readPre (svm_codec Rec.Market) (nd 1)).symm)
      have stored := (Rec.Market.read_after_set_buffer (b.dataPtr 1) _ s0 s1 a.span hSt1).1
      rw [was] at stored
      exact ⟨_, _, (a.keep (svm_codec Rec.Market) (nd 1) fd (by decide)).trans stored⟩
    have pay := payment b nd auth fw hCpiS hCalS hPrivS hOrigS hSpLo hSpHi hXfer
    exact ⟨t, b, s, hRun, nd, auth, d, a, hPre, hLink, ⟨hAuth, hNon⟩,
      ⟨hPos, hFund, UInt64.le_iff_toNat_le.mpr hLeD, UInt64.le_iff_toNat_le.mpr hLeV⟩, fw, hD3,
      (a.keep (svm_codec Market) (nd 1) fd (by decide)).trans hM, newRec,
      pay.1, pay.2⟩

variable {d : Call} {t : SvmState} {b : Slots d.c d.metas d.sg d.ix d.pid} {s : SvmState}

theorem Paid.frame (p : Paid d t b s) : FrameSlots b 5 3 b.sPre t :=
  frameGen_to_slots b p.nd (withdraw_frame b p.paid p.writes (by decide))

/-- The market and the dex after the call. -/
theorem Paid.records (p : Paid d t b s) (f : d.funded) :
    marketRec d.after d.mkt.key = d.pot.takeMarket d.market d.amount ∧
    dexRec d.after d.dex.key = d.pot.takeDex d.dexNow d.amount ∧
    ∀ k ∈ [d.mkt.key, d.dex.key], (d.after.acctOrEmpty k).owner = d.pid ∧
      (d.after.acctOrEmpty k).lamports = (d.c.acctOrEmpty k).lamports := by
  have hdr (i : Fin 7) (h5 : i ≠ 5) (h3 : i ≠ 3) : AccMemUnchanged b.sPre t (b.slotPtr i.val) 88 := fun x hx =>
    (b.hdr_unchanged_of_inDirtyDataSlots p.writes (p.nd i) x hx).trans (clean_of_dirtySlots2 p.nd
      (eff_frame_slots p.nd p.paid) (slotPrefix (b := b) (i := i) (w := 88) (by decide)) h5 h3 x hx)
  have live0 : (b.acct 0).lamports ≠ 0 := f.1 d.dex.key (by simp)
  have live1 : (b.acct 1).lamports ≠ 0 := f.1 d.mkt.key (by simp)
  obtain ⟨r0, l0⟩ := TxCommitFrame.readback_of_header ⟨p.nd 0, p.dex.writable⟩ live0 (hdr 0 (by decide) (by decide))
  obtain ⟨r1, l1⟩ := TxCommitFrame.readback_of_header ⟨p.nd 1, p.mkt.writable⟩ live1 (hdr 1 (by decide) (by decide))
  have m := (r1.readStruct (svm_codec Market) p.mkt.fits).trans
    ((xfer_keeps_state (svm_codec Market) p.nd p.paid p.mkt (by decide) (by decide)).trans p.newMkt)
  have x := (r0.readStruct (svm_codec Dex) p.dex.fits).trans
    ((xfer_keeps_state (svm_codec Dex) p.nd p.paid p.dex (by decide) (by decide)).trans p.newDex)
  rw [p.after]
  refine ⟨m, x, fun k hk => ?_⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl
  · exact ⟨r1.owner_eq.trans p.pre.stOwner, l1⟩
  · exact ⟨r0.owner_eq.trans p.pre.dexOwner, l0⟩

/-- The market after the call, with all its bytes. -/
theorem Paid.marketBytes (p : Paid d t b s) (f : d.funded) : ∃ insurance buffer,
    Rec.Market.readBytes (d.after.acctOrEmpty d.mkt.key).data =
      { Rec.Market.readBytes (d.c.acctOrEmpty d.mkt.key).data with insurance, buffer } := by
  have hdr : AccMemUnchanged b.sPre t (b.slotPtr 1) 88 := fun x hx =>
    (b.hdr_unchanged_of_inDirtyDataSlots p.writes (p.nd 1) x hx).trans (clean_of_dirtySlots2 p.nd
      (eff_frame_slots p.nd p.paid) (slotPrefix (b := b) (i := 1) (w := 88) (by decide)) (by decide) (by decide) x hx)
  obtain ⟨r, _⟩ := TxCommitFrame.readback_of_header ⟨p.nd 1, p.mkt.writable⟩
    (show (b.acct 1).lamports ≠ 0 from f.1 d.mkt.key (by simp)) hdr
  obtain ⟨i, v, new⟩ := p.newRec
  rw [p.after]
  exact ⟨i, v, (r.readStruct (svm_codec Rec.Market) p.mkt.fits).trans
    ((xfer_keeps_state (svm_codec Rec.Market) p.nd p.paid p.mkt (by decide) (by decide)).trans new)⟩

/-- The market and the dex keep their sizes. -/
theorem Paid.sizes (p : Paid d t b s) (f : d.funded) :
    (d.after.acctOrEmpty d.mkt.key).data.size = (d.c.acctOrEmpty d.mkt.key).data.size ∧
    (d.after.acctOrEmpty d.dex.key).data.size = (d.c.acctOrEmpty d.dex.key).data.size := by
  have hdr (i : Fin 7) (h5 : i ≠ 5) (h3 : i ≠ 3) : AccMemUnchanged b.sPre t (b.slotPtr i.val) 88 := fun x hx =>
    (b.hdr_unchanged_of_inDirtyDataSlots p.writes (p.nd i) x hx).trans (clean_of_dirtySlots2 p.nd
      (eff_frame_slots p.nd p.paid) (slotPrefix (b := b) (i := i) (w := 88) (by decide)) h5 h3 x hx)
  obtain ⟨r0, _⟩ := TxCommitFrame.readback_of_header ⟨p.nd 0, p.dex.writable⟩
    (show (b.acct 0).lamports ≠ 0 from f.1 d.dex.key (by simp)) (hdr 0 (by decide) (by decide))
  obtain ⟨r1, _⟩ := TxCommitFrame.readback_of_header ⟨p.nd 1, p.mkt.writable⟩
    (show (b.acct 1).lamports ≠ 0 from f.1 d.mkt.key (by simp)) (hdr 1 (by decide) (by decide))
  rw [p.after]
  exact ⟨r1.data_size_eq, r0.data_size_eq⟩

/-- Both token accounts keep lamports. -/
theorem Paid.live (p : Paid d t b s) (f : d.funded) :
    t.readU64 (b.slotPtr 5 + ABI.accLamportsOffset) ≠ 0 ∧ t.readU64 (b.slotPtr 3 + ABI.accLamportsOffset) ≠ 0 := by
  refine p.paid.spl.funded p.paid.distinct (p.paid.srcLam.symm ▸ f.1 d.vault.key (by simp))
    (p.paid.dstLam.symm ▸ f.1 d.destTok.key (by simp)) fun native => ?_
  have amt : splBalance s (b.slotPtr (5 : Fin 7).val) = (b.acct 5).splAmount :=
    congrArg VaultTokenFields.amount p.paid.srcRead
  rw [amt, p.paid.srcLam]
  have few := f.2 fun z => native ((congrArg VaultTokenFields.nativeOpt p.paid.srcRead).trans z)
  have held : tokens d.c d.vault.key = (d.c.acctOrEmpty d.vault.key).splAmount.toNat :=
    Money.tokens_eq (.inl p.paid.srcOwner)
  exact held ▸ few

theorem Paid.dest (p : Paid d t b s) (f : d.funded) :
    Audit.OnlyBalance (d.c.acctOrEmpty d.destTok.key) (d.after.acctOrEmpty d.destTok.key) ∧
    (d.after.acctOrEmpty d.destTok.key).splAmount = splBalance t (b.slotPtr 3) := by
  rw [p.after]
  exact token_after (i := 3) p.nd p.paid p.writes (by decide) (.inr rfl) (by decide) (.inl ⟨rfl, rfl⟩) (p.live f).2

theorem Paid.vault (p : Paid d t b s) (f : d.funded) {hi : Nat}
    (tight : hi = 129 ∨ (d.c.acctOrEmpty d.vault.key).splDelegateOpt = 0 ∧ hi = 72) :
    Audit.OnlyBytes 64 hi (d.c.acctOrEmpty d.vault.key) (d.after.acctOrEmpty d.vault.key) ∧
    (d.after.acctOrEmpty d.vault.key).splAmount = splBalance t (b.slotPtr 5) := by
  rw [p.after]
  exact token_after (i := 5) p.nd p.paid p.writes (by decide) (.inl rfl) (by decide) (.inr tight) (p.live f).1

theorem Paid.genuine (p : Paid d t b s) : IsDex d.c d.pid d.dex.key ∧ IsMarket d.c d.pid d.dex.key d.mkt.key :=
  ⟨⟨p.pre.dexOwner, p.pre.dexSize, p.pre.dexMagic⟩, p.pre.stOwner, p.pre.stSize, p.pre.stMagic, p.link⟩

theorem Paid.others (p : Paid d t b s) {k : Pubkey} (hk : k ∉ [d.mkt.key, d.dex.key, d.destTok.key, d.vault.key]) :
    d.after.accts k = d.c.accts k ∨
      (metaIsWritable d.metas k = true ∧ (d.c.acctOrEmpty k).lamports = 0 ∧ d.after.accts k = none) := by
  simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hk
  rw [p.after]
  exact others_same b p.frame hk.2.1 hk.1 hk.2.2.2 hk.2.2.1

theorem onlyTheNamedKey : OnlyTheNamedKey := by
  intro d h
  obtain ⟨t, b, s, p⟩ := paid d h
  exact ⟨p.key.1, p.auth.signer, p.key.2⟩

theorem tokensArrive : TokensArrive := by
  intro d h
  obtain ⟨t, b, s, p⟩ := paid d h
  have mint := p.auth.quoteMint.trans (congrArg Dex.quoteMint p.pre.dexRead).symm
  refine ⟨p.auth.vault.trans (congrArg Dex.vaultPda p.pre.dexRead).symm, mint, p.classic,
    p.auth.mintOwner.trans p.classic, fun k hk => ?_, fun f => ?_⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
    rcases hk with rfl | rfl
    · exact ⟨p.paid.srcOwner, p.paid.srcSize, p.paid.srcMintPre.trans mint⟩
    · exact ⟨p.paid.dstOwner, p.paid.dstSize, p.paid.dstMintPre.trans mint⟩
  obtain ⟨_, enough, room, debit, credit⟩ := p.paid.spl.effect.2.resolve_left (p.paid.distinct ∘ And.left)
  have src : splBalance s (b.slotPtr 5) = (d.c.acctOrEmpty d.vault.key).splAmount :=
    congrArg VaultTokenFields.amount p.paid.srcRead
  have dst : splBalance s (b.slotPtr 3) = (d.c.acctOrEmpty d.destTok.key).splAmount :=
    congrArg VaultTokenFields.amount p.paid.dstRead
  change _ ≤ (splBalance s (b.slotPtr 5)).toNat at enough
  change (splBalance s (b.slotPtr 3)).toNat + _ < _ at room
  change splBalance t (b.slotPtr 5) = splBalance s (b.slotPtr 5) - _ at debit
  change splBalance t (b.slotPtr 3) = splBalance s (b.slotPtr 3) + _ at credit
  have src0 : tokens d.c d.vault.key = (d.c.acctOrEmpty d.vault.key).splAmount.toNat :=
    Money.tokens_eq (.inl p.paid.srcOwner)
  have dst0 : tokens d.c d.destTok.key = (d.c.acctOrEmpty d.destTok.key).splAmount.toNat :=
    Money.tokens_eq (.inl p.paid.dstOwner)
  constructor
  · rw [Money.tokens_eq (.inl ((p.dest f).1.1.trans p.paid.dstOwner)), dst0,
      (p.dest f).2, credit, MathAuto.toNat_add_eq room, dst]
  · rw [Money.tokens_eq (.inl ((p.vault f (.inl rfl)).1.1.trans p.paid.srcOwner)), src0,
      (p.vault f (.inl rfl)).2, debit, UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr enough), ← src]
    omega

theorem onlyThisPotPays : OnlyThisPotPays := by
  intro d h
  obtain ⟨t, b, s, p⟩ := paid d h
  exact ⟨p.genuine.1, p.genuine.2, p.amount.1, p.amount.2.1, p.amount.2.2.1, p.amount.2.2.2,
    fun f => ⟨(p.records f).1, (p.records f).2.1⟩⟩

theorem noTraderPays : NoTraderPays := by
  intro d h
  obtain ⟨t, b, s, p⟩ := paid d h
  refine ⟨fun dex k pf live => ?_, fun f => ?_⟩
  · refine (p.others fun hk => ?_).resolve_right fun gone => live gone.2.1
    have size (n : Nat) (hn : (d.c.acctOrEmpty k).data.size = n) : n = PflOff.size.toNat := hn.symm.trans pf.2.1
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
    rcases hk with rfl | rfl | rfl | rfl
    · exact absurd (size _ p.pre.stSize) (by decide)
    · exact absurd (size _ p.pre.dexSize) (by decide)
    · exact absurd (size _ p.paid.dstSize) (by decide)
    · exact absurd (size _ p.paid.srcSize) (by decide)
  · rw [(p.records f).2.1]
    cases d.pot
    all_goals rfl

theorem nothingElseChanges : NothingElseChanges := by
  intro d h
  obtain ⟨t, b, s, p⟩ := paid d h
  refine ⟨fun k hk => p.others hk, fun k hk => ?_, fun f => ⟨(p.records f).2.2, (p.dest f).1, (p.vault f (.inl rfl)).1,
    fun none => (p.vault f (.inr ⟨none, rfl⟩)).1⟩⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl
  · exact p.mkt.writable
  · exact p.dex.writable
  · exact p.paid.dstWritable
  · exact p.paid.srcWritable

/-- A successful withdrawal has at least seven accounts. -/
theorem seven {pot : Pot} {c : Chain} {pid : Pubkey} {ms : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray}
    (fits : AgaveTxBounds c ms sg ix) (is : byteArrayRead ix 0 = pot.op) (h : coreOk c pid ms sg ix = true) :
    7 ≤ ms.length := by
  obtain ⟨t, hD, -⟩ := run_of_ok h
  obtain ⟨o, hCode, hHand⟩ := routeOK fits (hCpi := defaultCpiHandler) hD
  have hC := hCode.symm.trans is
  cases pot with
  | insurance =>
    replace hC : o.code = IxOp.withdrawInsurance := hC
    have ho : o = .withdrawInsurance := by
      clear hHand
      cases o
      all_goals first | rfl | exact absurd hC (by decide)
    subst ho
    exact (peel_payoutHandler (ctx := .empty) fits Market.insuranceAuthOff Market.insuranceOff Dex.totalInsuranceOff
      false false (by decide) (by decide) (by decide) hHand).choose.hLen
  | buffer =>
    replace hC : o.code = IxOp.withdrawBuffer := hC
    have ho : o = .withdrawBuffer := by
      clear hHand
      cases o
      all_goals first | rfl | exact absurd hC (by decide)
    subst ho
    exact (peel_payoutHandler (ctx := .empty) fits Market.bufferAuthOff Market.bufferOff Dex.totalBufferOff
      false false (by decide) (by decide) (by decide) hHand).choose.hLen

theorem refusalChangesNothing : RefusalChangesNothing :=
  ⟨fun _ h => refused_same h, fun _ _ _ _ _ _ fits _ is few =>
    Bool.eq_false_iff.mpr fun h => absurd (seven fits is h) (Nat.not_le.mpr few)⟩

/-- `Ready` in the words of the exact theorem about payouts, for the three places in the records that a pot uses. -/
theorem works {d : Call} (r : Ready d) (authOff stOff dexOff : UInt64)
    (hAuthFit : authOff.toNat + 32 ≤ Market.size.toNat) (hStFit : stOff.toNat + 8 ≤ Market.size.toNat)
    (hDexFit : dexOff.toNat + 8 ≤ Dex.size.toNat)
    (route : ∀ s, Percolator.Verify.TypedChainComposition.route d.pot.op ACC_MEM_LO s =
      runVault7 (payoutHandler authOff stOff dexOff false) ACC_MEM_LO s)
    (key : byteArrayReadPubkey (d.c.acctOrEmpty d.mkt.key).data authOff.toNat = d.pot.key d.market)
    (held : byteArrayReadU64 (d.c.acctOrEmpty d.mkt.key).data stOff.toNat = d.pot.held d.market)
    (total : byteArrayReadU64 (d.c.acctOrEmpty d.dex.key).data dexOff.toNat = d.pot.total d.dexNow) : d.ok := by
  have hLen : 7 ≤ d.metas.length := by simp [Call.metas]
  let x := Query.inputs d.c d.metas d.sg d.ix d.pid (payoutSlotIdx false hLen)
  have f := r.transfer
  have w0 := r.writable d.dex.key (by simp)
  have w1 := r.writable d.mkt.key (by simp)
  have w3 := r.writable d.destTok.key (by simp)
  have w5 := r.writable d.vault.key (by simp)
  have sizeOf {n : Nat} {u : UInt64} (h : n = u.toNat) : UInt64.ofNat n = u := by
    rw [h, UInt64.ofNat_toNat]
  have ne : d.destTok.key ≠ d.vault.key := by
    have := r.distinct
    simp only [Call.metas, List.take_succ_cons, List.take_zero, List.map_cons, List.map_nil, List.nodup_cons,
      List.mem_cons, List.not_mem_nil, or_false, not_or] at this
    exact this.2.2.2.1.2.1
  have hEv := (payoutHandler_eval_ok_iff authOff stOff dexOff false x 0 _ _ _ _).mpr
    ⟨r.data.1, decide_eq_true r.yours.2.1, w0, w1, w3, w5,
      r.genuine.1.1, sizeOf r.genuine.1.2.1, r.genuine.1.2.2, r.genuine.2.1, sizeOf r.genuine.2.2.1,
      r.genuine.2.2.2.1, r.genuine.2.2.2.2, r.yours.2.2, key.trans r.yours.1, .inl r.dexTokens.2.2,
      r.dexTokens.2.1.symm, r.dexTokens.1.symm, f.mintOwner.trans r.dexTokens.2.2.symm,
      f.srcOwner.trans r.dexTokens.2.2.symm, ne, r.data.2, held.symm ▸ r.there, rfl,
      UInt64.le_iff_toNat_le.mp (total.symm ▸ r.booked.1), UInt64.le_iff_toNat_le.mp r.booked.2, rfl, rfl, rfl⟩
  have pre : ∀ v res fs₁ fs₂, (payoutV1Handler authOff stOff dexOff false).eval x 0 = .ok (v, res, fs₁, fs₂) →
      LeanSVM.Verify.DslSplSelfAuth.SplChainPreV1SelfAuth payoutSplCall x v d.pid := by
    intro v res fs₁ fs₂ h
    obtain rfl := congrArg Prod.fst (Except.ok.inj (hEv.symm.trans h))
    exact ⟨r.dexTokens.2.2, f.srcOwner, f.dstOwner, f.mintOwner, f.srcSize, f.dstSize, f.mintSize, f.mintInit,
      f.mintDecimals, f.srcInit, f.dstInit, f.srcNative, f.dstNative, f.srcMint, f.dstMint, f.srcAuthority,
      fun h => f.noMatchingDelegate.resolve_left fun n => n h, f.srcNonExec, f.dstNonExec,
      r.vaultAddress.2, r.vaultAddress.1⟩
  have iff := (payout_splV1_prefix_iff d.pot.op authOff stOff dexOff false false hAuthFit hStFit hDexFit
    route hLen ⟨d.fits, r.distinct⟩ d.isWithdraw.1 d.isWithdraw.2 (hCpi := defaultCpiHandler) (.inl rfl)
    (pda := payoutVaultPda d.dex.key) (fun a _ hp => ⟨a.bump, hp⟩) pre).1
  exact iff.mpr ⟨_, _, _, _, hEv, w5, w3, .inr ⟨_, r.vaultAddress.2⟩,
    UInt64.le_iff_toNat_le.mpr f.debit, f.credit⟩

theorem payoutWorks : PayoutWorks := by
  intro d r
  obtain ⟨pot, c, pid, sg, ix, dex, mkt, auth, destTok, mint, vault, tokProg, rest, fits, is⟩ := d
  cases pot with
  | insurance =>
    exact works r Market.insuranceAuthOff Market.insuranceOff Dex.totalInsuranceOff (by decide) (by decide)
      (by decide) (fun _ => rfl) rfl rfl rfl
  | buffer =>
    exact works r Market.bufferAuthOff Market.bufferOff Dex.totalBufferOff (by decide) (by decide)
      (by decide) (fun _ => rfl) rfl rfl rfl

theorem exactPayout : ExactPayout :=
  ⟨withdrawInsurance_splV1_iff, withdrawBuffer_splV1_iff,
    withdrawInsurance_splDyn2022_iff, withdrawBuffer_splDyn2022_iff⟩

/-! ### The example -/

open Percolator.Core.Abi

/-- One withdrawal of 40,000 from a pot that holds 200,000. -/
def example_ (pot : Pot) (signed : Bool) : Call where
  pot := pot
  c := WitnessAuto.mkChain 1 bufInsAccts
  pid := abiVaultPid
  sg := if signed then [abiWOwnerKey] else []
  ix := amountIx pot.op 40_000
  dex := ⟨abiDexKey, true⟩
  mkt := ⟨abiWMktKey, true⟩
  auth := ⟨abiWOwnerKey, false⟩
  destTok := ⟨abiWDestKey, true⟩
  mint := ⟨abiWMintKey, false⟩
  vault := ⟨abiVaultKey, true⟩
  tokProg := ⟨splTokenProgId, false⟩
  rest := []
  fits := by
    cases pot
    all_goals
      cases signed
      all_goals exact ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩
  isWithdraw := by
    cases pot
    all_goals decide

theorem example_ready (pot : Pot) : Ready (example_ pot true) := by
  constructor
  case transfer =>
    cases pot
    all_goals
      constructor
      all_goals decide +kernel
  case vaultAddress =>
    cases pot
    all_goals exact ⟨show ed25519IsOffCurve abiVaultKey = true by decide +kernel, by decide +kernel⟩
  all_goals
    cases pot
    all_goals
      first
      | decide +kernel
      | exact ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel⟩, by decide +kernel, by decide +kernel,
          by decide +kernel, by decide +kernel⟩

theorem example_local (pot : Pot) : let d := example_ pot true
    LocalTxSetup d.c d.metas d.sg d.ix d.pid := by
  cases pot
  all_goals exact ⟨by decide +kernel, by decide, by decide, by decide +kernel⟩

theorem example_funded (pot : Pot) : (example_ pot true).funded := by
  refine ⟨?_, fun native => absurd (by decide +kernel : openVaultAcct.splIsNative = 0) native⟩
  change ∀ k ∈ [abiDexKey, abiWMktKey, abiWDestKey, abiVaultKey],
    ((WitnessAuto.mkChain 1 bufInsAccts).acctOrEmpty k).lamports ≠ 0
  decide +kernel

end Percolator.Core.Proofs.Pots

namespace Percolator.Core.Proofs
open Percolator.Core.Audit Percolator.Core.Abi

theorem potsPromises_proved : PotsPromises :=
  ⟨Pots.onlyTheNamedKey, Pots.tokensArrive, Pots.onlyThisPotPays, Pots.noTraderPays, Pots.nothingElseChanges,
    Pots.refusalChangesNothing, Pots.payoutWorks⟩

theorem potsExact_proved : PotsExact := Pots.exactPayout

private theorem okOf (pot : Pots.Pot) : (Pots.example_ pot true).ok := Pots.payoutWorks _ (Pots.example_ready pot)

private theorem shown (pot : Pots.Pot) : Pots.Shown pot (Pots.example_ pot true) (Pots.example_ pot false) :=
  ⟨rfl, Pots.example_ready pot, Pots.example_funded pot, rfl, okOf pot, rfl, rfl, rfl, rfl, rfl, rfl,
    fun h => absurd (Pots.onlyTheNamedKey _ h).2.1 List.not_mem_nil⟩

theorem potsPromisesNV_proved : PotsPromisesNV := ⟨_, _, _, _, shown .insurance, shown .buffer⟩

theorem potsExactNV_proved : PotsExactNV := by
  have localIns := Pots.example_local .insurance
  have localBuf := Pots.example_local .buffer
  have okIns := okOf .insurance
  have okBuf := okOf .buffer
  obtain ⟨pre9, _, _, S9, pos9, op9, _, _, tok9, _, size9, dyn9, _, ok9, _⟩ :=
    op9_iff_and_t22_nv localIns okIns
  obtain ⟨pre25, _, _, S25, pos25, op25, _, _, tok25, _, size25, dyn25, _, ok25, _⟩ :=
    op25_iff_and_t22_nv localBuf okBuf
  exact ⟨_, bufIns2022Chain,
    ⟨_, (Pots.example_ .insurance true).metas, _, _, Nat.le_refl 7, localIns,
      by decide, rfl, by decide +kernel, pre9, okIns⟩,
    ⟨abiVaultPid, wIns2022Metas, [abiWOwnerKey], withdrawInsuranceIx 40_000, Nat.le_refl 7,
      S9, pos9, op9, by decide +kernel, rfl, (congrArg (·.data.size) (CashFrame.lookup_eq tok9)).trans size9,
      fun v res f g h => .inr (dyn9 v res f g h), ok9⟩,
    ⟨_, (Pots.example_ .buffer true).metas, _, _, Nat.le_refl 7, localBuf,
      by decide, rfl, by decide +kernel, pre25, okBuf⟩,
    ⟨abiVaultPid, wBuf2022Metas, [abiWOwnerKey], withdrawBufferIx 40_000, Nat.le_refl 7,
      S25, pos25, op25, by decide +kernel, rfl, (congrArg (·.data.size) (CashFrame.lookup_eq tok25)).trans size25,
      fun v res f g h => .inr (dyn25 v res f g h), ok25⟩⟩

end Percolator.Core.Proofs
