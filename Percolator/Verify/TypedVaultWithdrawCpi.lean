import Percolator.Verify.TypedVaultWithdrawExists
/-! Constructive PDA-signed `cpiVaultTransfer7` (`WithdrawCollateral`) forward existence and committed-mode payment
    readback for `PercolatorVault.handleWithdrawVault` (#82-B). -/
namespace Percolator.Verify.TypedVaultWithdrawCpi
open LeanSVM LeanSVM.Verify LeanSVM.Verify.WireAuto LeanSVM.Verify.TxForward LeanSVM.Verify.MathSpecs
open Percolator Percolator.PercolatorVault LeanSVM.CPI LeanSVM.Verify.CpiInvokeAuto
open LeanSVM.Verify.WireAuto.CpiBufAuto (inAccMem inAccMem_sub)

/-- `cpiVaultTransfer7` (no trailing markets) after its seven account-table loads. -/
def vtTail (percProg dex vaultPfl pda tokAcc mint dexVault tokProg : AccountView) (op : UInt8) (amount : UInt64)
    (vk : Ptr) (bump : UInt8) : SolanaM Unit := do
  let buf ← stackAlloc 1208
  let metas := buf + 40
  let infos := buf + 280
  let data  := buf + 1120
  let sbuf  := buf + 1136
  storeU8  data 0 op
  storeU64 data 1 amount
  writeMeta metas        dex      1 0
  writeMeta (metas + 16) vaultPfl 1 0
  writeMeta (metas + 32) pda      0 1
  writeMeta (metas + 48) tokAcc   1 0
  writeMeta (metas + 64) mint     0 0
  writeMeta (metas + 80) dexVault 1 0
  writeMeta (metas + 96) tokProg  0 0
  writeAccountInfo infos         dex
  writeAccountInfo (infos + 56)  vaultPfl
  writeAccountInfo (infos + 112) pda
  writeAccountInfo (infos + 168) tokAcc
  writeAccountInfo (infos + 224) mint
  writeAccountInfo (infos + 280) dexVault
  writeAccountInfo (infos + 336) tokProg
  writeInstruction buf (AccountView.keyPtr percProg) metas 7 data 9
  let signersArr ← writePvPdaSeeds sbuf vk bump
  let rc ← sysInvokeSignedC buf infos 7 signersArr 1
  SolanaM.require (rc == 0) rc

theorem bind_loadU64_eq {α : Type} (p off : Ptr) (f : UInt64 → SolanaM α) (s : SvmState) :
    (loadU64 p off >>= f) s = f (s.readU64 (p + off)) s := rfl

theorem body_shape (percProg : AccountView) (accs7 : Ptr) (op : UInt8) (amount : UInt64) (vk : Ptr) (bump : UInt8)
    (ts : AccountView) (s : SvmState) :
    cpiVaultTransfer7 percProg accs7 op amount vk bump 1 ts 0 s =
    vtTail percProg (s.readU64 (accs7 + 0)) (s.readU64 (accs7 + 8)) (s.readU64 (accs7 + 16))
      (s.readU64 (accs7 + 24)) (s.readU64 (accs7 + 32)) (s.readU64 (accs7 + 40)) (s.readU64 (accs7 + 48))
      op amount vk bump s := by
  unfold cpiVaultTransfer7
  have hreq : ∀ (f : Unit → SolanaM Unit) (e : UInt64) (w : SvmState),
      (SolanaM.require ((0 : UInt64) ≤ MAX_LEGS) e >>= f) w = f () w := fun _ _ _ => rfl
  rw [hreq, bind_loadU64_eq, bind_loadU64_eq, bind_loadU64_eq, bind_loadU64_eq, bind_loadU64_eq,
    bind_loadU64_eq, bind_loadU64_eq]
  have h7 : (7 : UInt64) + 0 = 7 := by decide
  have hn : ¬ ((0 : UInt64) > 0) := by decide
  simp only [hn, h7, ↓reduceIte]
  rfl

/-- The seven CPI meta entries (`pda` is the only signer). -/
def vtEntries (dex vaultPfl pda tokAcc mint dexVault tokProg : AccountView) : List MetaEntry :=
  [(dex, 1, 0), (vaultPfl, 1, 0), (pda, 0, 1), (tokAcc, 1, 0), (mint, 0, 0), (dexVault, 1, 0), (tokProg, 0, 0)]

/-- CPI buffer layout of `cpiVaultTransfer7` for the stack buffer `buf` (infos at `buf + 280`). -/
def vtLayout (buf : Ptr) (dex vaultPfl pda tokAcc mint dexVault tokProg : AccountView) : CpiBufLayout :=
  ⟨buf, buf + 40, buf + 280, vtEntries dex vaultPfl pda tokAcc mint dexVault tokProg,
    [dex, vaultPfl, pda, tokAcc, mint, dexVault, tokProg], buf + 1136 + 56, 1⟩

theorem metas7_run {β : Type} {rest : Unit → SolanaM β} {b : Ptr}
    {dex vaultPfl pda tokAcc mint dexVault tokProg : AccountView} {s sM t : SvmState} {r : β}
    (hM : writeMetasList (b + 40) (vtEntries dex vaultPfl pda tokAcc mint dexVault tokProg) s = .ok () sM)
    (hr : rest () sM = .ok r t) :
    (writeMeta (b + 40) dex 1 0 >>= fun _ => writeMeta (b + 40 + 16) vaultPfl 1 0 >>= fun _ =>
      writeMeta (b + 40 + 32) pda 0 1 >>= fun _ => writeMeta (b + 40 + 48) tokAcc 1 0 >>= fun _ =>
      writeMeta (b + 40 + 64) mint 0 0 >>= fun _ => writeMeta (b + 40 + 80) dexVault 1 0 >>= fun _ =>
      writeMeta (b + 40 + 96) tokProg 0 0 >>= rest) s = .ok r t := by
  simp only [vtEntries, writeMetasList, u64_add_assoc, UInt64.reduceAdd] at hM ⊢
  simp only [bind_ok_iff, pure_ok_iff] at hM ⊢
  obtain ⟨⟨⟩, s1, h1, ⟨⟩, s2, h2, ⟨⟩, s3, h3, ⟨⟩, s4, h4, ⟨⟩, s5, h5, ⟨⟩, s6, h6, ⟨⟩, s7, h7, -, rfl⟩ := hM
  exact ⟨_, s1, h1, _, s2, h2, _, s3, h3, _, s4, h4, _, s5, h5, _, s6, h6, _, _, h7, hr⟩

theorem infos7_run {β : Type} {rest : Unit → SolanaM β} {b : Ptr}
    {dex vaultPfl pda tokAcc mint dexVault tokProg : AccountView} {s sI t : SvmState} {r : β}
    (hI : writeInfosList (b + 280) [dex, vaultPfl, pda, tokAcc, mint, dexVault, tokProg] s = .ok () sI)
    (hr : rest () sI = .ok r t) :
    (writeAccountInfo (b + 280) dex >>= fun _ => writeAccountInfo (b + 280 + 56) vaultPfl >>= fun _ =>
      writeAccountInfo (b + 280 + 112) pda >>= fun _ => writeAccountInfo (b + 280 + 168) tokAcc >>= fun _ =>
      writeAccountInfo (b + 280 + 224) mint >>= fun _ => writeAccountInfo (b + 280 + 280) dexVault >>= fun _ =>
      writeAccountInfo (b + 280 + 336) tokProg >>= rest) s = .ok r t := by
  simp only [writeInfosList, u64_add_assoc, UInt64.reduceAdd] at hI ⊢
  simp only [bind_ok_iff, pure_ok_iff] at hI ⊢
  obtain ⟨⟨⟩, s1, h1, ⟨⟩, s2, h2, ⟨⟩, s3, h3, ⟨⟩, s4, h4, ⟨⟩, s5, h5, ⟨⟩, s6, h6, ⟨⟩, s7, h7, -, rfl⟩ := hI
  exact ⟨_, s1, h1, _, s2, h2, _, s3, h3, _, s4, h4, _, s5, h5, _, s6, h6, _, _, h7, hr⟩

theorem op_run {β : Type} {rest : Unit → SolanaM β} {p : Ptr} {op : UInt8} {amount : UInt64}
    {s s2 t : SvmState} {r : β}
    (h : (storeU8 p 0 op >>= fun _ => storeU64 p 1 amount) s = .ok () s2) (hr : rest () s2 = .ok r t) :
    (storeU8 p 0 op >>= fun _ => storeU64 p 1 amount >>= rest) s = .ok r t := by
  obtain ⟨_, s1, h1, h2⟩ := (bind_ok_iff ..).mp h
  exact (bind_ok_iff ..).mpr ⟨(), s1, h1, (bind_ok_iff ..).mpr ⟨(), s2, h2, hr⟩⟩

/-- Marshalling never touches the baseline snapshot or linked-callee table. -/
def CfgKept (s t : SvmState) : Prop :=
  t.cpiBaselineMem = s.cpiBaselineMem ∧ t.cpiBaselineSlots = s.cpiBaselineSlots ∧
    t.linkedCalleeProgs = s.linkedCalleeProgs

theorem CfgKept.trans {s u t : SvmState} (h : CfgKept u t) (g : CfgKept s u) : CfgKept s t :=
  ⟨h.1.trans g.1, h.2.1.trans g.2.1, h.2.2.trans g.2.2⟩

theorem writeMetasList_cfg (p : Ptr) (es : List MetaEntry) {s t : SvmState}
    (run : writeMetasList p es s = .ok () t) : CfgKept s t := by
  induction es generalizing p s with
  | nil =>
    cases run
    exact ⟨rfl, rfl, rfl⟩
  | cons e es ih =>
    obtain ⟨_, u, head, tail⟩ := (bind_ok_iff ..).mp run
    have hu : CfgKept s u := by
      cases head
      exact ⟨rfl, rfl, rfl⟩
    exact (ih _ tail).trans hu

theorem writeInfosList_cfg (p : Ptr) (vs : List AccountView) {s t : SvmState}
    (run : writeInfosList p vs s = .ok () t) : CfgKept s t := by
  induction vs generalizing p s with
  | nil =>
    cases run
    exact ⟨rfl, rfl, rfl⟩
  | cons a vs ih =>
    obtain ⟨_, u, head, tail⟩ := (bind_ok_iff ..).mp run
    have hu : CfgKept s u := by
      cases head
      exact ⟨rfl, rfl, rfl⟩
    exact (ih _ tail).trans hu

/-- The PDA seed writer always succeeds, keeps the configuration, and is the library 3-seed signer buffer. -/
theorem seeds_run (sbuf vk : Ptr) (bump : UInt8) (s : SvmState) (hNW : sbuf.toNat + 72 ≤ 2 ^ 64) :
    ∃ s', writePvPdaSeeds sbuf vk bump s = .ok (sbuf + 56) s' ∧ CfgKept s s' ∧ s'.cpiTrace = s.cpiTrace ∧
      s'.callerSlotPrivileges = s.callerSlotPrivileges ∧ s'.stackSp = s.stackSp ∧ s'.cpiHandler = s.cpiHandler ∧
      s'.callerProgramId = s.callerProgramId ∧ s'.txDataAllocated = s.txDataAllocated ∧ s'.slot = s.slot ∧
      SplTokenSpecs.Pda3BufAt s' sbuf TAG_PV_AUTH vk bump ∧ ∀ x, ¬ inSpanNat sbuf 72 x → s'.mem x = s.mem x := by
  obtain ⟨s', h, cfg, tr, pv⟩ : ∃ s', writePvPdaSeeds sbuf vk bump s = .ok (sbuf + 56) s' ∧ CfgKept s s' ∧
      s'.cpiTrace = s.cpiTrace ∧ s'.callerSlotPrivileges = s.callerSlotPrivileges :=
    ⟨_, rfl, ⟨rfl, rfl, rfl⟩, rfl, rfl⟩
  have hm : SplTokenSpecs.mirrorWritePdaSigner3 sbuf TAG_PV_AUTH vk bump s = .ok (sbuf + 56) s' := h
  obtain ⟨-, sp, hd, cp, tx, sl, pb, fr⟩ := SplTokenSpecs.mirrorWritePdaSigner3_ok_spec sbuf TAG_PV_AUTH vk bump s s'
    _ hNW hm
  exact ⟨s', h, cfg, tr, pv, sp, hd, cp, tx, sl, pb, fr⟩

theorem vt_fits {s : SvmState} {buf : Ptr} (bg : CpiScratchBudget s 1208 buf)
    (dex vaultPfl pda tokAcc mint dexVault tokProg : AccountView) :
    (vtLayout buf dex vaultPfl pda tokAcc mint dexVault tokProg).Fits buf s.stackSp := by
  have bn : buf.toNat + 1208 = s.stackSp.toNat := by
    have h1 := bg.bNat
    have h2 := bg.room.1
    change buf.toNat = s.stackSp.toNat - (1208 : UInt64).toNat at h1
    have : (1208 : UInt64).toNat = 1208 := rfl
    omega
  have hi := bg.room.2
  have m40 : (buf + 40).toNat = buf.toNat + 40 := u64_add_toNat_noWrap (by
    have : (40 : UInt64).toNat = 40 := rfl
    have : STACK_MEM_HI.toNat < 2 ^ 64 := by decide
    omega)
  have m280 : (buf + 280).toNat = buf.toNat + 280 := u64_add_toNat_noWrap (by
    have : (280 : UInt64).toNat = 280 := rfl
    have : STACK_MEM_HI.toNat < 2 ^ 64 := by decide
    omega)
  refine ⟨⟨Nat.le_refl _, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, hi, Or.inl ?_, Or.inl ?_, Or.inl ?_,
    by simp [vtLayout, vtEntries], by simp [vtLayout, vtEntries]⟩
  all_goals simp only [vtLayout, vtEntries, List.length_cons, List.length_nil, m40, m280]
  all_goals omega

theorem marshal_stage {s : SvmState} {percProg dex vaultPfl pda tokAcc mint dexVault tokProg : AccountView}
    {op : UInt8} {amount : UInt64} {buf : Ptr} (bg : CpiScratchBudget s 1208 buf)
    (mems : ∀ a ∈ [dex, vaultPfl, pda, tokAcc, mint, dexVault, tokProg], inAccMem a 88) :
    let L := vtLayout buf dex vaultPfl pda tokAcc mint dexVault tokProg
    ∃ s2 sM sI sX, (storeU8 (buf + 1120) 0 op >>= fun _ => storeU64 (buf + 1120) 1 amount)
        { s with stackSp := buf } = .ok () s2 ∧
      writeMetasList (buf + 40) L.entries s2 = .ok () sM ∧ writeInfosList (buf + 280) L.views sM = .ok () sI ∧
      writeInstruction buf percProg.keyPtr (buf + 40) 7 (buf + 1120) 9 sI = .ok () sX ∧
      CpiInvokeSpec s sX L.call percProg ⟨buf + 1120, 9⟩ L.entries L.views ∧
      CpiScratchFrame buf s.stackSp s sX ∧ CfgKept s sX ∧
      MetasReady sX (buf + 40) L.entries ∧ InfosReady s sX (buf + 280) L.views ∧
      IxHdrReady sX buf percProg.keyPtr (buf + 40) 7 (buf + 1120) 9 ∧
      BytesReady sX (buf + 1120) ([op] ++ u64ToLeBytes amount) ∧
      ∀ x, ¬ inSpanNat buf 1120 x → sX.mem x = s2.mem x := by
  intro L
  obtain ⟨hAlloc, -, sc0⟩ := CpiScratchBudget.alloc_frame_eq (reserve := 1208) rfl bg.room bg.bufNz bg.bufEq.symm
  have wins : ∀ a ∈ L.views, AccWindow a := fun a ha => AccWindow.of_inAccMem88 (mems a ha)
  obtain ⟨s2, hOp, sc2, brIx2, -⟩ := bg.op_u64_seq sc0 1120 op amount (by decide)
  obtain ⟨sM, hM⟩ := writeMetasList_ok L.entries L.metasPtr s2
  obtain ⟨sI, hI⟩ := writeInfosList_ok L.views L.infosPtr sM
  obtain ⟨sX, hX⟩ := writeInstruction_ok L.ixPtr percProg.keyPtr L.metasPtr (UInt64.ofNat L.entries.length)
    (buf + 1120) 9 sI
  have fit := vt_fits bg dex vaultPfl pda tokAcc mint dexVault tokProg
  obtain ⟨wire, -, scX, wMem⟩ := bg.marshal_metasFirst_within (L := L) (wAll := 1120) (kM := 40) (kI := 280)
    (wM := 112) (wI := 392) percProg ⟨buf + 1120, 9⟩ fit sc2 wins rfl rfl rfl rfl rfl (by decide) (by decide)
    (by decide) (by decide) hM hI hX
  have hIx := bg.hi0 (w := 40) (by decide)
  have hdr := IxHdrReady.of_write hIx hX
  have wMem' : ∀ x, ¬ inSpanNat buf 1120 x → sX.mem x = s2.mem x := by
    simpa only [u64_add_0] using wMem
  have bN := bg.hi0 (w := 1208) (Nat.le_refl _)
  have bNw : STACK_MEM_HI.toNat < 2 ^ 64 := by decide
  have metasU := wire.metas
  change decodeCpiMetas sX.mem (sX.readU64 (buf + 8)) (sX.readU64 (buf + 16)).toNat = _ at metasU
  rw [hdr.2.2.1, hdr.2.2.2.1] at metasU
  have hOpCfg : CfgKept { s with stackSp := buf } s2 := by
    obtain ⟨_, s1, h1, h2⟩ := (bind_ok_iff ..).mp hOp
    cases h1
    cases h2
    exact ⟨rfl, rfl, rfl⟩
  have hXCfg : CfgKept sI sX := by
    cases hX
    exact ⟨rfl, rfl, rfl⟩
  refine ⟨s2, sM, sI, sX, hOp, hM, hI, hX, wire, scX,
    hXCfg.trans ((writeInfosList_cfg _ _ hI).trans ((writeMetasList_cfg _ _ hM).trans hOpCfg)),
    ⟨(by svm_frame_arith : (buf + 40).toNat + 16 * 7 ≤ _), metasU⟩, ⟨wire.infosEnd, wire.infos⟩, hdr, ?_, wMem'⟩
  exact brIx2.preserve (W := inSpanNat buf 1120) wMem' fun x hx => by
    unfold inSpanNat at hx ⊢
    svm_frame_arith

/-- Committed mode copies every byte of a writable account's original data window, whatever its owner. -/
theorem committed_addr_writable {mem prop : Ptr → UInt8} {inv : CpiInvocation} {info : CpiAccountInfo} {x : Ptr}
    (hMem : info ∈ inv.infos) (hWrt : cpiMetaAllowsWrite mem inv info = true)
    (nw : info.dataLen.toNat + MAX_PERMITTED_DATA_INCREASE.toNat < 2 ^ 64)
    (hLenMax : info.dataLen ≤ MAX_ACCOUNT_DATA_LEN) (hIn : x - info.dataPtr < info.dataLen) :
    cpiAddrWritable mem prop inv x .committed = true := by
  unfold cpiAddrWritable
  refine List.any_eq_true.mpr ⟨info, hMem, ?_⟩
  have hCapGe : info.dataLen ≤ cpiCappedDataLen info.dataLen (memReadU64 prop (info.infoPtr + 16)) := by
    unfold cpiCappedDataLen
    split
    · rename_i hgt
      split
      · exact UInt64.le_of_lt hgt
      · refine UInt64.le_iff_toNat_le.mpr ?_
        rw [u64_add_toNat_noWrap nw]
        omega
    · exact UInt64.le_refl _
  have hLe : info.dataLen ≤ cpiWritebackDataLen info.dataLen (memReadU64 prop (info.infoPtr + 16)) := by
    unfold cpiWritebackDataLen
    split
    · exact hCapGe
    · exact hLenMax
  unfold cpiAccountWritable cpiWriteWindowOf
  have hc : (CpiWritebackMode.committed == CpiWritebackMode.committed) = true := rfl
  simp [hWrt, CpiWriteWindow.contains, hc, UInt64.lt_of_lt_of_le hIn hLe]

/-- Committed post-call `UInt64` on a resolved writable view (any owner) equals the callee's proposal. -/
theorem committed_view_u64 {s u t : SvmState} {call : CpiCallArgs} {program b : AccountView} {ix : LeanSVM.ByteSlice}
    {entries : List MetaEntry} {views : List AccountView} {reserve i : Nat} {w sg : UInt8} {infoPtr off : Ptr}
    (spec : CpiForwardSpec s u t call program ix entries views reserve)
    (hi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat) (wb : AccWindow b) (windows : ∀ v ∈ views, AccWindow v)
    (idx : (expectedCpiMetasList entries)[i]? = some (expectedCpiMeta b w sg))
    (found : resolveKey (cpiInfoKey s.mem) (expectedCpiInfosList s call.infosPtr views) (accKey s b) =
      some (expectedCpiInfo s infoPtr b))
    (wnz : w ≠ 0) (com : cpiModeOf u (call.inv u) = .committed)
    (span : b.dataPtr.toNat + (s.readU64 (b + ABI.accDataLenOffset)).toNat + MAX_PERMITTED_DATA_INCREASE.toNat <
      2 ^ 64) (lenMax : s.readU64 (b + ABI.accDataLenOffset) ≤ MAX_ACCOUNT_DATA_LEN)
    (fit : off.toNat + 8 ≤ (s.readU64 (b + ABI.accDataLenOffset)).toNat) :
    t.readU64 (b.dataPtr + off) = memReadU64 (proposal call u) (b.dataPtr + off) := by
  have idxDec : (decodeCpiMetas u.mem (call.inv u).metasPtr (call.inv u).metasLen.toNat)[i]? =
      some (expectedCpiMeta b w sg) := by rw [spec.wire.metas, idx]
  obtain ⟨info, hFound, rights⟩ := resolveMeta spec.ok.privileges idxDec
  have lk := spec.wire.lookup_window hi wb windows idx
  rw [found, hFound] at lk
  obtain rfl := Option.some.inj lk
  have h8 : (8 : UInt64).toNat = 8 := rfl
  have pOff : (b.dataPtr + off).toNat = b.dataPtr.toNat + off.toNat := u64_add_toNat_noWrap (by omega)
  rw [memReadU64_eq_readU64 { SvmState.empty with mem := proposal call u }]
  refine readU64_eq_of_memEqRange (by omega) fun x hx => ?_
  rw [spec.ok.writeback x]
  have hAdd : cpiAddrWritable u.mem (proposal call u) (call.inv u) x (cpiModeOf u (call.inv u)) = true := by
    rw [com]
    have hl : (expectedCpiInfo s infoPtr b).dataLen = s.readU64 (b + ABI.accDataLenOffset) := rfl
    have hd : (expectedCpiInfo s infoPtr b).dataPtr = b.dataPtr := rfl
    have nw : (expectedCpiInfo s infoPtr b).dataLen.toNat + MAX_PERMITTED_DATA_INCREASE.toNat < 2 ^ 64 := by
      rw [hl]
      omega
    have lm : (expectedCpiInfo s infoPtr b).dataLen ≤ MAX_ACCOUNT_DATA_LEN := by
      rw [hl]
      exact lenMax
    refine committed_addr_writable rights.member (rights.writeAllowed (bne_iff_ne.mpr wnz)) nw lm ?_
    unfold inSpan at hx
    have hLe : b.dataPtr ≤ x := UInt64.le_iff_toNat_le.mpr (by omega)
    rw [hd, UInt64.lt_iff_toNat_lt, UInt64.toNat_sub_of_le x b.dataPtr hLe, hl]
    omega
  simp only [hAdd, ite_true]

theorem infoMember {s : SvmState} {info : CpiAccountInfo} (p : Ptr) (views : List AccountView)
    (bound : p.toNat + 56 * views.length ≤ STACK_MEM_HI.toNat) (member : info ∈ expectedCpiInfosList s p views) :
    ∃ a ∈ views, info = expectedCpiInfo s info.infoPtr a ∧ info.infoPtr.toNat + 24 ≤ STACK_MEM_HI.toNat := by
  induction views generalizing p with
  | nil => contradiction
  | cons a rest ih =>
    simp only [List.length_cons, Nat.mul_succ] at bound
    have limit : STACK_MEM_HI.toNat < 2 ^ 64 := by decide
    have h56 : (56 : UInt64).toNat = 56 := rfl
    rcases List.mem_cons.mp member with rfl | tail
    · exact ⟨a, List.mem_cons_self, rfl, by
        dsimp only [expectedCpiInfo]
        omega⟩
    · have addr : (p + 56).toNat = p.toNat + 56 := u64_add_toNat_noWrap (by omega)
      obtain ⟨b, hb, fields⟩ := ih (p + 56) (by omega) tail
      exact ⟨b, List.mem_cons_of_mem _ hb, fields⟩

/-- Every view of a key-distinct slot list resolves to its own `expectedCpiInfo`. -/
theorem resolve_mem {s : SvmState} (views : List AccountView) (p : Ptr) (nodup : (views.map (accKey s)).Nodup)
    {a : AccountView} (ha : a ∈ views) :
    ∃ q, resolveKey (cpiInfoKey s.mem) (expectedCpiInfosList s p views) (accKey s a) =
      some (expectedCpiInfo s q a) := by
  induction views generalizing p with
  | nil => cases ha
  | cons b rest ih =>
    rw [List.map_cons, List.nodup_cons] at nodup
    rcases List.mem_cons.mp ha with rfl | tl
    · refine ⟨p, ?_⟩
      have hb : @BEq.beq Pubkey instBEqOfDecidableEq (cpiInfoKey s.mem (expectedCpiInfo s p a)) (accKey s a) =
          true := @beq_self_eq_true Pubkey instBEqOfDecidableEq _ _
      unfold resolveKey expectedCpiInfosList List.find?
      rw [hb]
    · obtain ⟨q, hq⟩ := ih (p + 56) nodup.2 tl
      refine ⟨q, ?_⟩
      have hb : @BEq.beq Pubkey instBEqOfDecidableEq (cpiInfoKey s.mem (expectedCpiInfo s p b)) (accKey s a) =
          false := @beq_false_of_ne Pubkey instBEqOfDecidableEq _ _ _
        (fun h => nodup.1 (List.mem_map.mpr ⟨a, tl, h.symm⟩))
      unfold resolveKey at hq ⊢
      unfold expectedCpiInfosList List.find?
      rw [hb]
      exact hq

/-- Frame of the CPI outside the account footprints: `x` in no view's `[acc, data end + 10240)` is untouched. -/
theorem preserve_span {s u t : SvmState} {call : CpiCallArgs} {program : AccountView}
    {ix : LeanSVM.ByteSlice} {entries : List MetaEntry} {views : List AccountView} {k : Nat} {x : Ptr}
    (wire : CpiInvokeSpec s u call program ix entries views)
    (frame : AccountFrameAuto.StepFrame (writableByte call u) k s t)
    (hi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat) (xHi : STACK_MEM_HI.toNat ≤ x.toNat)
    (mems : ∀ a ∈ views, inAccMem a 88)
    (disj : ∀ a ∈ views, a.dataPtr.toNat + (s.readU64 (a + ABI.accDataLenOffset)).toNat +
      MAX_PERMITTED_DATA_INCREASE.toNat < 2 ^ 64 ∧ (x.toNat < a.toNat ∨
        a.dataPtr.toNat + (s.readU64 (a + ABI.accDataLenOffset)).toNat + MAX_PERMITTED_DATA_INCREASE.toNat ≤
          x.toNat)) :
    t.mem x = s.mem x := by
  have un : AccMemUnchanged s t x 1 := by
    apply wire.preserve frame (Nat.le_trans hi xHi)
    intro info hmem y hy
    obtain ⟨a, ha, hEq, hip⟩ := infoMember call.infosPtr views wire.infosEnd hmem
    rw [hEq]
    have wa := AccWindow.of_inAccMem (mems a ha)
    obtain ⟨bLim, side⟩ := disj a ha
    have hy1 : y = x := by
      unfold inSpan at hy
      have : (1 : UInt64).toNat = 1 := rfl
      apply UInt64.toNat_inj.mp
      omega
    subst hy1
    refine cpiAccountWritable_false_of_disjoint hip xHi wa (cpiModeOf u (call.inv u)) (Or.inr ?_)
    rcases side with hBelow | hAbove
    · exact AccWindow.disjoint_below (mems a ha) hBelow bLim _
    · exact AccWindow.disjoint_above (mems a ha) bLim hAbove _
  exact (un x ⟨Nat.le_refl _, by
    have : (1 : UInt64).toNat = 1 := rfl
    omega⟩).symm

/-- Exit-gate words of the Core-owned `vaultPfl` as seen through a `u64` reader. -/
def GateWords (rd : Ptr → UInt64) (f : Ptr) : Prop :=
  (rd (f + PflOff.totalIm) = 0 ∨
    rd (f + PflOff.totalIm) ≤ (rd (f + PflOff.capital) + rd (f + PflOff.totalLockedMm)) / 5) ∧
  (rd (f + PflOff.capital)).toNat + (rd (f + PflOff.totalLockedMm)).toNat < 2 ^ 64

/-- The marshalled `WithdrawCollateral` layout at caller state `s`. -/
abbrev VL (s : SvmState) (dex vaultPfl pda tokAcc mint dexVault tokProg : AccountView) : CpiBufLayout :=
  vtLayout (s.stackSp - 1208) dex vaultPfl pda tokAcc mint dexVault tokProg

/-- Core's `WithdrawCollateral` contract for the exact marshalled 9-byte instruction `[7] ++ amount_le`: the callee
    succeeds with a committed-safe proposal that credits `destTok`, debits `dexVault` by `amount`, and leaves
    `vaultPfl` satisfying the post-withdraw exit-gate words. -/
def CoreVaultWithdrawPaymentContract (s : SvmState) (percProg dex vaultPfl pda destTok mint dexVault tokProg :
    AccountView) (amount : UInt64) : Prop :=
  ∀ u, u.txDataAllocated = s.txDataAllocated →
    CpiInvokeSpec s u (VL s dex vaultPfl pda destTok mint dexVault tokProg).call percProg
      ⟨s.stackSp - 1208 + 1120, 9⟩ (VL s dex vaultPfl pda destTok mint dexVault tokProg).entries
      (VL s dex vaultPfl pda destTok mint dexVault tokProg).views →
    memReadBytes u.mem ((VL s dex vaultPfl pda destTok mint dexVault tokProg).call.inv u).dataPtr 9 =
      [IxOp.withdrawCollateral] ++ u64ToLeBytes amount →
    cpiPrivilegesValid u.mem ((VL s dex vaultPfl pda destTok mint dexVault tokProg).call.inv u) = true →
    ∃ prop, cpiDataLensValid u.mem prop ((VL s dex vaultPfl pda destTok mint dexVault tokProg).call.inv u)
        ((VL s dex vaultPfl pda destTok mint dexVault tokProg).call.inv u).infos = true ∧
      s.cpiHandler u.mem ((VL s dex vaultPfl pda destTok mint dexVault tokProg).call.inv u) = (0, prop) ∧
      (cpiModeOf u ((VL s dex vaultPfl pda destTok mint dexVault tokProg).call.inv u) == .committed →
        cpiCommittedWritebackOk u.mem prop ((VL s dex vaultPfl pda destTok mint dexVault tokProg).call.inv u) =
          true) ∧
      s.txDataAllocated ≤ s.txDataAllocated + cpiTotalDataIncrease u.mem prop
        ((VL s dex vaultPfl pda destTok mint dexVault tokProg).call.inv u)
        ((VL s dex vaultPfl pda destTok mint dexVault tokProg).call.inv u).infos ∧
      s.txDataAllocated + cpiTotalDataIncrease u.mem prop
        ((VL s dex vaultPfl pda destTok mint dexVault tokProg).call.inv u)
        ((VL s dex vaultPfl pda destTok mint dexVault tokProg).call.inv u).infos ≤ MAX_TX_DATA_ALLOC ∧
      memReadU64 prop (AccountView.dataPtr destTok + SPL_TOKEN_AMOUNT_OFF) =
        memReadU64 u.mem (AccountView.dataPtr destTok + SPL_TOKEN_AMOUNT_OFF) + amount ∧
      memReadU64 prop (AccountView.dataPtr dexVault + SPL_TOKEN_AMOUNT_OFF) =
        memReadU64 u.mem (AccountView.dataPtr dexVault + SPL_TOKEN_AMOUNT_OFF) - amount ∧
      (memReadU64 u.mem (AccountView.dataPtr destTok + SPL_TOKEN_AMOUNT_OFF)).toNat + amount.toNat < 2 ^ 64 ∧
      amount.toNat ≤ (memReadU64 u.mem (AccountView.dataPtr dexVault + SPL_TOKEN_AMOUNT_OFF)).toNat ∧
      GateWords (memReadU64 prop) (AccountView.dataPtr vaultPfl)

/-- Account geometry of the seven CPI accounts at the caller state. -/
structure VtGeom (s : SvmState) (dex vaultPfl pda destTok mint dexVault tokProg : AccountView) : Prop where
  span : ∀ a ∈ [dex, vaultPfl, pda, destTok, mint, dexVault, tokProg],
    a.dataPtr.toNat + (s.readU64 (a + ABI.accDataLenOffset)).toNat + MAX_PERMITTED_DATA_INCREASE.toNat < 2 ^ 64
  lenMax : ∀ a ∈ [vaultPfl, destTok, dexVault], s.readU64 (a + ABI.accDataLenOffset) ≤ MAX_ACCOUNT_DATA_LEN
  pFit : PflOff.size.toNat ≤ (s.readU64 (vaultPfl + ABI.accDataLenOffset)).toNat
  dFit : SPL_TOKEN_AMOUNT_OFF.toNat + 8 ≤ (s.readU64 (destTok + ABI.accDataLenOffset)).toNat
  vFit : SPL_TOKEN_AMOUNT_OFF.toNat + 8 ≤ (s.readU64 (dexVault + ABI.accDataLenOffset)).toNat

/-- Write footprint of the seven CPI accounts: header, data and the permitted growth region. -/
def CpiFoot (s : SvmState) (accs : List AccountView) (x : Ptr) : Prop :=
  ∃ a ∈ accs, a.toNat ≤ x.toNat ∧
    x.toNat < a.dataPtr.toNat + (s.readU64 (a + ABI.accDataLenOffset)).toNat + MAX_PERMITTED_DATA_INCREASE.toNat

/-- Forward existence of the PDA-signed 7-account Core `WithdrawCollateral` CPI of `cpiVaultTransfer7`
    (no trailing markets), with committed-mode economic readback at the post-state. -/
theorem cpiVaultTransfer7_committed_exists {s : SvmState}
    {percProg dex vaultPfl pda destTok mint dexVault tokProg : AccountView} {accs7 vk : Ptr}
    {amount : UInt64} {bump : UInt8} {ts : AccountView}
    (table : s.readU64 (accs7 + 0) = dex ∧ s.readU64 (accs7 + 8) = vaultPfl ∧ s.readU64 (accs7 + 16) = pda ∧
      s.readU64 (accs7 + 24) = destTok ∧ s.readU64 (accs7 + 32) = mint ∧ s.readU64 (accs7 + 40) = dexVault ∧
      s.readU64 (accs7 + 48) = tokProg)
    (room : StackRoom s 1208) (bufNz : (1208 : UInt64) < s.stackSp)
    (mems : ∀ a ∈ [dex, vaultPfl, pda, destTok, mint, dexVault, tokProg], inAccMem a 88)
    (mProg : inAccMem percProg 88)
    (callerSlots : ∀ a ∈ [dex, vaultPfl, pda, destTok, mint, dexVault, tokProg], CallerAccount s a)
    (nodup : ([dex, vaultPfl, pda, destTok, mint, dexVault, tokProg].map (accKey s)).Nodup)
    (wDex : SplTokenSpecs.accCallerWritable s dex = true) (wPfl : SplTokenSpecs.accCallerWritable s vaultPfl = true)
    (wDest : SplTokenSpecs.accCallerWritable s destTok = true)
    (wDexV : SplTokenSpecs.accCallerWritable s dexVault = true)
    (vkHi : STACK_MEM_HI.toNat ≤ vk.toNat) (vkNW : vk.toNat + 32 ≤ 2 ^ 64)
    (callerLen : s.callerProgramId.length = 32)
    (pdaEq : pdaDerive (pda3SeedsBytes TAG_PV_AUTH (readPubkey s vk) bump) s.callerProgramId =
      pubkeyToBytes (accKey s pda))
    (offCurve : ConcreteIsOffCurvePda (accKey s pda))
    (noBase : s.cpiBaselineMem = none)
    (link : s.linkedCalleeProgs.contains (pubkeyToBytes (accKey s percProg)) = true)
    (G : VtGeom s dex vaultPfl pda destTok mint dexVault tokProg)
    (C : CoreVaultWithdrawPaymentContract s percProg dex vaultPfl pda destTok mint dexVault tokProg amount) :
    ∃ sPost, cpiVaultTransfer7 percProg accs7 IxOp.withdrawCollateral amount vk bump 1 ts 0 s = .ok () sPost ∧
      splBalance sPost destTok = splBalance s destTok + amount ∧
      splBalance sPost dexVault = splBalance s dexVault - amount ∧
      (splBalance s destTok).toNat + amount.toNat < 2 ^ 64 ∧
      amount.toNat ≤ (splBalance s dexVault).toNat ∧
      GateWords sPost.readU64 (AccountView.dataPtr vaultPfl) ∧
      MemStackOr s sPost (CpiFoot s [dex, vaultPfl, pda, destTok, mint, dexVault, tokProg]) := by
  unfold CoreVaultWithdrawPaymentContract VL at C
  generalize hbuf : s.stackSp - 1208 = buf at C
  have bg : CpiScratchBudget s 1208 buf := hbuf ▸ CpiScratchBudget.of_room room bufNz
  obtain ⟨hAlloc, -, -⟩ := CpiScratchBudget.alloc_frame_eq (reserve := 1208) rfl room bufNz hbuf
  obtain ⟨s2, sM, sI, sX, hOp, hM, hI, hX, wireX, scX, cfgX, metasR, infosR, hdrR, bytesR, wMemX⟩ :=
    marshal_stage (percProg := percProg) (op := IxOp.withdrawCollateral) (amount := amount) bg mems
  have bn : buf.toNat + 1208 = s.stackSp.toNat := by
    have h1 := bg.bNat
    have h2 := room.1
    change buf.toNat = s.stackSp.toNat - (1208 : UInt64).toNat at h1
    have : (1208 : UInt64).toNat = 1208 := rfl
    omega
  have hi := room.2
  have hLim : STACK_MEM_HI.toNat < 2 ^ 64 := by decide
  have sb : (buf + 1136).toNat = buf.toNat + 1136 := u64_add_toNat_noWrap (by
    have : (1136 : UInt64).toNat = 1136 := rfl
    omega)
  obtain ⟨sS, hS, cfgS, trS, prS, spS, hdS, cpS, txS, slS, pb, fr⟩ := seeds_run (buf + 1136) vk bump sX (by omega)
  have scS : CpiScratchFrame buf s.stackSp s sS := by
    refine ⟨spS.trans scX.sp, hdS.trans scX.handler, cpS.trans scX.caller, txS.trans scX.txAlloc,
      slS.trans scX.slot, trS.trans scX.trace, prS.trans scX.privileges, fun x hx => ?_⟩
    rw [fr x (by
      unfold inSpanNat
      have : (72 : UInt64).toNat = 72 := rfl
      omega)]
    exact scX.outside x hx
  have above : ∀ x : Ptr, s.stackSp.toNat ≤ x.toNat → sS.mem x = s.mem x := scS.agreeAbove
  have e32 : (32 : UInt64).toNat = 32 := rfl
  have b1104 : (buf + 1104).toNat = buf.toNat + 1104 := u64_add_toNat_noWrap (by
    have : (1104 : UInt64).toNat = 1104 := rfl
    omega)
  obtain ⟨t0, t1, t2, t3, t4, t5, t6, t7, t8, t9⟩ := pb
  have signed : cpiSignedBySeeds sS.mem sS.callerProgramId (AccountView.keyPtr pda) (buf + 1136 + 56) 1 = true := by
    have h := ConstructiveAuto.pda3_signedBySeeds_ok s sS sS vk pda TAG_PV_AUTH bump (buf + 1104) callerLen
      scS.caller (by omega) (by omega) vkHi vkNW (Nat.le_trans (by decide) (mems pda (by simp)).1)
      (by have := (mems pda (by simp)).2
          omega) (fun _ _ => rfl) (fun x hx => above x (by omega))
      (by simpa only [u64_add_assoc, UInt64.reduceAdd, u64_add_0] using t0)
      (by simpa only [u64_add_assoc, UInt64.reduceAdd, u64_add_0] using t1)
      (by simpa only [u64_add_assoc, UInt64.reduceAdd, u64_add_0] using t2)
      (by simpa only [u64_add_assoc, UInt64.reduceAdd, u64_add_0] using t3)
      (by simpa only [u64_add_assoc, UInt64.reduceAdd, u64_add_0] using t4)
      (by simpa only [u64_add_assoc, UInt64.reduceAdd, u64_add_0] using t5)
      (by simpa only [u64_add_assoc, UInt64.reduceAdd, u64_add_0] using t6)
      (by simpa only [u64_add_assoc, UInt64.reduceAdd, u64_add_0] using t7)
      (by simpa only [u64_add_assoc, UInt64.reduceAdd, u64_add_0] using t8)
      (by simpa only [u64_add_assoc, UInt64.reduceAdd, u64_add_0] using t9) pdaEq offCurve
    simpa only [u64_add_assoc, UInt64.reduceAdd] using h
  have gnz : buf + 1136 + 56 ≠ 0 := fun e => by
    have h := congrArg UInt64.toNat e
    rw [u64_add_toNat_noWrap (by
      have : (56 : UInt64).toNat = 56 := rfl
      omega), sb] at h
    have : (56 : UInt64).toNat = 56 := rfl
    simp only [UInt64.toNat_zero] at h
    omega
  have fr' : ∀ x, ¬ inSpanNat (buf + 1136) 72 x → sS.mem x = sX.mem x := fr
  have metasS : MetasReady sS (buf + 40) (vtEntries dex vaultPfl pda destTok mint dexVault tokProg) :=
    metasR.preserve (W := inSpanNat (buf + 1136) 72) fr' fun x (hx : inSpanNat (buf + 40) (16 * 7) x) => by
      unfold inSpanNat at hx ⊢
      svm_frame_arith
  have infosS : InfosReady s sS (buf + 280) [dex, vaultPfl, pda, destTok, mint, dexVault, tokProg] :=
    infosR.preserve (W := inSpanNat (buf + 1136) 72) fr' fun x (hx : inSpanNat (buf + 280) (56 * 7) x) => by
      unfold inSpanNat at hx ⊢
      svm_frame_arith
  have hdrS := hdrR.preserve (W := inSpanNat (buf + 1136) 72) fr' fun x hx => by
    unfold inSpanNat at hx ⊢
    svm_frame_arith
  have hlen : ([IxOp.withdrawCollateral] ++ u64ToLeBytes amount).length = 9 := by simp [u64ToLeBytes]
  have bytesS := bytesR.preserve (W := inSpanNat (buf + 1136) 72) fr' fun x hx => by
    unfold inSpanNat at hx ⊢
    rw [hlen] at hx
    svm_frame_arith
  have fit := vt_fits bg dex vaultPfl pda destTok mint dexVault tokProg
  have wireS : CpiInvokeSpec s sS (vtLayout buf dex vaultPfl pda destTok mint dexVault tokProg).call percProg
      ⟨buf + 1120, 9⟩ (vtEntries dex vaultPfl pda destTok mint dexVault tokProg)
      [dex, vaultPfl, pda, destTok, mint, dexVault, tokProg] :=
    CpiInvokeSpec.of_slices scS metasS infosS hdrS
  have entWin : ∀ e ∈ (vtLayout buf dex vaultPfl pda destTok mint dexVault tokProg).entries, AccWindow e.1 := by
    intro e he
    simp only [vtLayout, vtEntries, List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals exact AccWindow.of_inAccMem88 (mems _ (by simp))
  have priv : ∀ e ∈ (vtLayout buf dex vaultPfl pda destTok mint dexVault tokProg).entries,
      ∃ v ∈ (vtLayout buf dex vaultPfl pda destTok mint dexVault tokProg).views, accKey s v = accKey s e.1 ∧
      (e.2.1 ≠ 0 → SplTokenSpecs.accCallerWritable s v = true) ∧
      (e.2.2 ≠ 0 → SplTokenSpecs.accCallerSigner s v = true ∨
        cpiSignedBySeeds sS.mem sS.callerProgramId v.keyPtr
          (vtLayout buf dex vaultPfl pda destTok mint dexVault tokProg).groups
          (vtLayout buf dex vaultPfl pda destTok mint dexVault tokProg).count = true) := by
    intro e he
    simp only [vtLayout, vtEntries, List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨dex, by simp [vtLayout], rfl, fun _ => wDex, fun h => absurd rfl h⟩
    · exact ⟨vaultPfl, by simp [vtLayout], rfl, fun _ => wPfl, fun h => absurd rfl h⟩
    · exact ⟨pda, by simp [vtLayout], rfl, fun h => absurd rfl h, fun _ => Or.inr signed⟩
    · exact ⟨destTok, by simp [vtLayout], rfl, fun _ => wDest, fun h => absurd rfl h⟩
    · exact ⟨mint, by simp [vtLayout], rfl, fun h => absurd rfl h, fun h => absurd rfl h⟩
    · exact ⟨dexVault, by simp [vtLayout], rfl, fun _ => wDexV, fun h => absurd rfl h⟩
    · exact ⟨tokProg, by simp [vtLayout], rfl, fun h => absurd rfl h, fun h => absurd rfl h⟩
  obtain ⟨t, hSys, spec⟩ := CpiMarshalForward.of_slices_forward (err := id) (reserve := 1208) (program := percProg)
    (ix := ⟨buf + 1120, 9⟩) fit scS metasS infosS hdrS
    (by omega) bg.nz0 (fun _ => bg.off_ne_zero (k := 40) (by decide))
    (fun _ => bg.off_ne_zero (k := 280) (by decide))
    (by decide : (1 : UInt64) ≤ MAX_CPI_SIGNERS) (fun _ => gnz) entWin
    (fun a ha => AccWindow.of_inAccMem88 (mems a ha)) nodup priv
    (fun h => by
      rw [(cfgS.1.trans cfgX.1).trans noBase] at h
      cases h)
    (fun hPriv => by
      obtain ⟨prop, c1, c2, c3, c4, c5, -⟩ := C sS scS.txAlloc wireS (wireS.bytes_of_ready_len bytesS hlen) hPriv
      exact ⟨prop, c1, c2, c3, c4, c5⟩)
    callerSlots
  obtain ⟨prop, -, c2, -, -, -, c6, c7, c6b, c7b, c8⟩ :=
    C sS scS.txAlloc wireS (wireS.bytes_of_ready_len bytesS hlen) spec.ok.privileges
  have hprop : proposal (vtLayout buf dex vaultPfl pda destTok mint dexVault tokProg).call sS = prop :=
    spec.handler_prop c2
  have windows : ∀ v ∈ [dex, vaultPfl, pda, destTok, mint, dexVault, tokProg], AccWindow v := fun v hv =>
    AccWindow.of_inAccMem88 (mems v hv)
  have com : cpiModeOf sS ((vtLayout buf dex vaultPfl pda destTok mint dexVault tokProg).call.inv sS) =
      .committed := by
    unfold cpiModeOf
    have kb : memReadBytes sS.mem ((vtLayout buf dex vaultPfl pda destTok mint dexVault tokProg).call.inv sS).progKeyPtr
        32 = pubkeyToBytes (accKey s percProg) := by
      rw [wireS.programPtr]
      refine (memReadBytes_32_eq_pubkeyToBytes ..).trans (congrArg pubkeyToBytes ?_)
      have a8 : percProg.keyPtr.toNat = percProg.toNat + 8 := u64_add_ofNat_toNat_noWrap (k := 8) (by
        have := mProg.2
        omega)
      exact readPubkey_eq_of_memEqRange (by have := mProg.2
                                            omega) fun x hx =>
        above x (by
          have := mProg.1
          have : STACK_MEM_HI.toNat ≤ ACC_MEM_LO.toNat := by decide
          have h1 := hx.1
          omega)
    rw [cfgS.2.2.trans cfgX.2.2, kb, link]
    rfl
  have rdU : ∀ x, inAccMem x 8 → memReadU64 sS.mem x = s.readU64 x := fun x hx => by
    rw [memReadU64_eq_readU64 sS]
    have hx2 := hx.2
    refine readU64_eq_of_memEqRange (by omega) fun y hy => wireS.above y ?_
    unfold inSpan at hy
    have := hx.1
    omega
  have inAcc : ∀ (b : AccountView) (off : UInt64), b ∈ [destTok, dexVault] →
      off.toNat + 8 ≤ (s.readU64 (b + ABI.accDataLenOffset)).toNat → inAccMem (b.dataPtr + off) 8 :=
    fun b off hb fit => by
      have mb := mems b (by
        rcases List.mem_cons.mp hb with rfl | hb
        · simp
        · rw [List.mem_singleton.mp hb]
          simp)
      have hsp := G.span b (by
        rcases List.mem_cons.mp hb with rfl | hb
        · simp
        · rw [List.mem_singleton.mp hb]
          simp)
      have ge := inAccMem_dataPtr_ge mb
      have := u64_add_toNat_noWrap (a := b.dataPtr) (b := off) (by omega)
      exact ⟨by omega, by omega⟩
  have cv : ∀ (b : AccountView) (off : UInt64) (i : Nat) (w sg : UInt8),
      b ∈ [vaultPfl, destTok, dexVault] →
      ((expectedCpiMetasList (vtLayout buf dex vaultPfl pda destTok mint dexVault tokProg).entries)[i]? =
        some (expectedCpiMeta b w sg)) → w ≠ 0 →
      off.toNat + 8 ≤ (s.readU64 (b + ABI.accDataLenOffset)).toNat →
      t.readU64 (b.dataPtr + off) = memReadU64 prop (b.dataPtr + off) := fun b off i w sg hb idx wnz fit => by
    have mem7 : b ∈ [dex, vaultPfl, pda, destTok, mint, dexVault, tokProg] := by
      rcases List.mem_cons.mp hb with rfl | hb
      · simp
      · rcases List.mem_cons.mp hb with rfl | hb
        · simp
        · rw [List.mem_singleton.mp hb]
          simp
    obtain ⟨q, found⟩ := resolve_mem [dex, vaultPfl, pda, destTok, mint, dexVault, tokProg]
      (vtLayout buf dex vaultPfl pda destTok mint dexVault tokProg).call.infosPtr nodup (a := b) mem7
    have lm : s.readU64 (b + ABI.accDataLenOffset) ≤ MAX_ACCOUNT_DATA_LEN := G.lenMax b hb
    rw [← hprop]
    exact committed_view_u64 spec hi (windows b mem7) windows idx found wnz com (G.span b mem7) lm fit
  have gF : ∀ off : UInt64, off.toNat + 8 ≤ PflOff.size.toNat →
      t.readU64 (AccountView.dataPtr vaultPfl + off) = memReadU64 prop (AccountView.dataPtr vaultPfl + off) :=
    fun off fit => cv vaultPfl off 1 1 0 (by simp) rfl (by decide) (Nat.le_trans fit G.pFit)
  refine ⟨t, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [body_shape, table.1, table.2.1, table.2.2.1, table.2.2.2.1, table.2.2.2.2.1, table.2.2.2.2.2.1,
      table.2.2.2.2.2.2]
    unfold vtTail
    refine (bind_ok_iff ..).mpr ⟨buf, _, hAlloc, ?_⟩
    refine op_run hOp ?_
    refine metas7_run hM ?_
    refine infos7_run hI ?_
    exact (bind_ok_iff ..).mpr ⟨(), sX, hX, (bind_ok_iff ..).mpr ⟨_, sS, hS, hSys⟩⟩
  · unfold splBalance
    rw [cv destTok _ 3 1 0 (by simp) rfl (by decide) G.dFit, c6, rdU _ (inAcc destTok _ (by simp) G.dFit)]
  · unfold splBalance
    rw [cv dexVault _ 5 1 0 (by simp) rfl (by decide) G.vFit, c7, rdU _ (inAcc dexVault _ (by simp) G.vFit)]
  · unfold splBalance
    rw [← rdU _ (inAcc destTok _ (by simp) G.dFit)]
    exact c6b
  · unfold splBalance
    rw [← rdU _ (inAcc dexVault _ (by simp) G.vFit)]
    exact c7b
  · have r1 := gF PflOff.totalIm (by decide)
    have r2 := gF PflOff.capital (by decide)
    have r3 := gF PflOff.totalLockedMm (by decide)
    unfold GateWords at c8 ⊢
    simp only [r1, r2, r3]
    exact c8
  · intro x hx
    simp only [stackOrRegion, not_or, Nat.not_lt] at hx
    obtain ⟨xHi, nf⟩ := hx
    refine preserve_span spec.wire spec.frame hi xHi mems fun a ha => ⟨G.span a ha, ?_⟩
    by_cases h1 : a.toNat ≤ x.toNat
    · exact Or.inr (Nat.le_of_not_lt fun h2 => nf ⟨a, ha, h1, h2⟩)
    · exact Or.inl (by omega)

end Percolator.Verify.TypedVaultWithdrawCpi

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedVaultWithdrawCpi."
