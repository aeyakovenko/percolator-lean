import Percolator.InsuranceModule
import LeanSVM.Verify
import LeanSVM.Verify.ConstructiveCpiFwd
/-! Constructive forward building blocks for `InsuranceModule.handleWithdrawK`: the 10-account
    parse chain and the PDA-signed 7-account `cpiWithdrawInsurance` CPI
    (via `CpiInvokeAuto.CpiMarshalForward.of_slices_forward`). -/
open LeanSVM hiding addU64At subU64At requireNonDup requireSigner requireWritable requireKeyEq requireKeyNe getClockSlot
open LeanSVM.Verify LeanSVM.Verify.MathSpecs LeanSVM.Verify.DoStep TxBuilderAuto LeanSVM.Verify.CpiInvokeAuto
open Percolator Percolator.InsuranceModule
open LeanSVM.Verify.WireAuto.CpiBufAuto (inAccMem inAccMem_sub)

namespace Percolator.Verify.TypedInsCpiForward

/-- Ten-account `parseIxOnly` + `nextCursor` chain on a transaction slot bundle. -/
theorem fwd_parse10 {c : Chain} {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray}
    {pid : Pubkey} {n : Nat} (b : TxSlotBundle c metas signers ix pid n) (len : 10 ≤ metas.length) :
    Input.parseIxOnly ACC_MEM_LO b.sPre =
      .ok (UInt64.ofNat metas.length, b.slotPtr 0, ixSlice b, b.progIdPtr) b.sPre ∧
    ∀ i, i < 9 → AccountView.nextCursor (b.slotPtr i) b.sPre = .ok (b.slotPtr (i + 1)) b.sPre :=
  ⟨parseIxOnly_ok b, fun _ hi => b.nextCursor_at (by omega)⟩

/-- State-level twin of `fwd_parse10` for any `ValidSerializedInput` with at least ten accounts. -/
theorem fwd_parse10_valid {s : SvmState} {input : Ptr} {accs : List SerializedAccSpec} {ixLen : UInt64}
    (hv : ValidSerializedInput s input accs ixLen) (len : 10 ≤ accs.length) :
    Input.parseIxOnly input s = .ok (UInt64.ofNat accs.length, accPtr input accs 0,
      { ptr := afterAccsPtr input accs + 8, len := ixLen }, afterAccsPtr input accs + 8 + ixLen) s ∧
    ∀ i, i < 9 → AccountView.nextCursor (accPtr input accs i) s = .ok (accPtr input accs (i + 1)) s :=
  ⟨hv.parseIxOnly_valid, fun _ hi => hv.nextCursor_at (by omega)⟩

/-! ### Program shape -/

/-- `cpiWithdrawInsurance` after its seven account-table loads. -/
def withdrawTail (percProg dex mkt pool destTok mint vault tokProg : AccountView) (amount : UInt64)
    (mk cd dl : Ptr) (bump op : UInt8) (tag : UInt64) : SolanaM Unit := do
  let buf ← stackAlloc 736
  let metas := buf + 40
  let infos := buf + 152
  let data  := buf + 544
  let sbuf  := buf + 560
  storeU8  data 0 op
  storeU64 data 1 amount
  CPI.writeMeta metas dex 1 0
  CPI.writeMeta (metas + 16) mkt 1 0
  CPI.writeMeta (metas + 32) pool 0 1
  CPI.writeMeta (metas + 48) destTok 1 0
  CPI.writeMeta (metas + 64) mint 0 0
  CPI.writeMeta (metas + 80) vault 1 0
  CPI.writeMeta (metas + 96) tokProg 0 0
  CPI.writeAccountInfo infos dex
  CPI.writeAccountInfo (infos + 56) mkt
  CPI.writeAccountInfo (infos + 112) pool
  CPI.writeAccountInfo (infos + 168) destTok
  CPI.writeAccountInfo (infos + 224) mint
  CPI.writeAccountInfo (infos + 280) vault
  CPI.writeAccountInfo (infos + 336) tokProg
  CPI.writeInstruction buf percProg.keyPtr metas 7 data 9
  writeInsPoolPdaSeedsD sbuf mk cd dl bump tag
  let signersArr := sbuf + 80
  let rc ← sysInvokeSignedC buf infos 7 signersArr 1
  SolanaM.require (rc == 0) rc

theorem bind_loadU64_eq {α : Type} (p off : Ptr) (f : UInt64 → SolanaM α) (s : SvmState) :
    (loadU64 p off >>= f) s = f (s.readU64 (p + off)) s := rfl

theorem body_shape (percProg : AccountView) (accs7 : Ptr) (amount : UInt64) (mk cd dl : Ptr)
    (bump op : UInt8) (tag : UInt64) (s : SvmState) :
    cpiWithdrawInsurance percProg accs7 amount mk cd dl bump op tag s =
    withdrawTail percProg (s.readU64 (accs7 + 0)) (s.readU64 (accs7 + 8)) (s.readU64 (accs7 + 16))
      (s.readU64 (accs7 + 24)) (s.readU64 (accs7 + 32)) (s.readU64 (accs7 + 40)) (s.readU64 (accs7 + 48))
      amount mk cd dl bump op tag s := by
  unfold cpiWithdrawInsurance
  rw [bind_loadU64_eq, bind_loadU64_eq, bind_loadU64_eq, bind_loadU64_eq, bind_loadU64_eq, bind_loadU64_eq,
    bind_loadU64_eq]
  rfl

/-- The seven CPI meta entries of `cpiWithdrawInsurance` (`pool` is the only signer). -/
def withdrawEntries (dex mkt pool destTok mint vault tokProg : AccountView) : List MetaEntry :=
  [(dex, 1, 0), (mkt, 1, 0), (pool, 0, 1), (destTok, 1, 0), (mint, 0, 0), (vault, 1, 0), (tokProg, 0, 0)]

theorem metas7_run {β : Type} {rest : Unit → SolanaM β} {b : Ptr}
    {dex mkt pool destTok mint vault tokProg : AccountView} {s sM t : SvmState} {r : β}
    (hM : writeMetasList (b + 40) (withdrawEntries dex mkt pool destTok mint vault tokProg) s = .ok () sM)
    (hr : rest () sM = .ok r t) :
    (CPI.writeMeta (b + 40) dex 1 0 >>= fun _ => CPI.writeMeta (b + 40 + 16) mkt 1 0 >>= fun _ =>
      CPI.writeMeta (b + 40 + 32) pool 0 1 >>= fun _ => CPI.writeMeta (b + 40 + 48) destTok 1 0 >>= fun _ =>
      CPI.writeMeta (b + 40 + 64) mint 0 0 >>= fun _ => CPI.writeMeta (b + 40 + 80) vault 1 0 >>= fun _ =>
      CPI.writeMeta (b + 40 + 96) tokProg 0 0 >>= rest) s = .ok r t := by
  simp only [withdrawEntries, writeMetasList, u64_add_assoc, UInt64.reduceAdd] at hM ⊢
  simp only [bind_ok_iff, pure_ok_iff] at hM ⊢
  obtain ⟨⟨⟩, s1, h1, ⟨⟩, s2, h2, ⟨⟩, s3, h3, ⟨⟩, s4, h4, ⟨⟩, s5, h5, ⟨⟩, s6, h6, ⟨⟩, s7, h7, -, rfl⟩ := hM
  exact ⟨_, s1, h1, _, s2, h2, _, s3, h3, _, s4, h4, _, s5, h5, _, s6, h6, _, _, h7, hr⟩

theorem infos7_run {β : Type} {rest : Unit → SolanaM β} {b : Ptr}
    {dex mkt pool destTok mint vault tokProg : AccountView} {s sI t : SvmState} {r : β}
    (hI : writeInfosList (b + 152) [dex, mkt, pool, destTok, mint, vault, tokProg] s = .ok () sI)
    (hr : rest () sI = .ok r t) :
    (CPI.writeAccountInfo (b + 152) dex >>= fun _ => CPI.writeAccountInfo (b + 152 + 56) mkt >>= fun _ =>
      CPI.writeAccountInfo (b + 152 + 112) pool >>= fun _ => CPI.writeAccountInfo (b + 152 + 168) destTok >>= fun _ =>
      CPI.writeAccountInfo (b + 152 + 224) mint >>= fun _ => CPI.writeAccountInfo (b + 152 + 280) vault >>= fun _ =>
      CPI.writeAccountInfo (b + 152 + 336) tokProg >>= rest) s = .ok r t := by
  simp only [writeInfosList, u64_add_assoc, UInt64.reduceAdd] at hI ⊢
  simp only [bind_ok_iff, pure_ok_iff] at hI ⊢
  obtain ⟨⟨⟩, s1, h1, ⟨⟩, s2, h2, ⟨⟩, s3, h3, ⟨⟩, s4, h4, ⟨⟩, s5, h5, ⟨⟩, s6, h6, ⟨⟩, s7, h7, -, rfl⟩ := hI
  exact ⟨_, s1, h1, _, s2, h2, _, s3, h3, _, s4, h4, _, s5, h5, _, s6, h6, _, _, h7, hr⟩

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

/-! ### PDA seed group -/

theorem stack_frame_readU64 {s t : SvmState} {p : Ptr} (hm : inAccMem p 8)
    (h : memEqOutside t.mem s.mem (fun x => x.toNat < STACK_MEM_HI.toNat)) : t.readU64 p = s.readU64 p :=
  readU64_eq_of_mem_eq_outside (Nat.le_of_lt hm.2) h fun _ hx => Nat.not_lt.mpr (Nat.le_trans hm.1 hx.1)

theorem stack_frame_readPubkey {s t : SvmState} {p : Ptr} (hm : inAccMem p 32)
    (h : memEqOutside t.mem s.mem (fun x => x.toNat < STACK_MEM_HI.toNat)) : readPubkey t p = readPubkey s p :=
  readPubkey_eq_of_mem_eq_outside (Nat.le_of_lt hm.2) h fun _ hx => Nat.not_lt.mpr (Nat.le_trans hm.1 hx.1)

theorem nonzeroSeedPointer {p : UInt64} (h : 0 < p.toNat) : (p == 0) = false :=
  beq_eq_false_iff_ne.mpr fun e => by simp [e] at h

theorem oneSeedByte (m : UInt64 → UInt8) (a : UInt64) : memReadBytes m a 1 = [m a] := rfl

theorem readOtherSeedWord {st : SvmState} {b k j v : UInt64} (hb : b.toNat + 176 ≤ 2 ^ 64)
    (hk : k.toNat + 8 ≤ 176) (hj : j.toNat + 8 ≤ 176) (hd : k.toNat + 8 ≤ j.toNat ∨ j.toNat + 8 ≤ k.toNat) :
    (st.writeU64 (b + k) v).readU64 (b + j) = st.readU64 (b + j) := by
  have ek : (b + k).toNat = b.toNat + k.toNat := u64_add_toNat_noWrap (by omega)
  have ej : (b + j).toNat = b.toNat + j.toNat := u64_add_toNat_noWrap (by omega)
  refine readU64_writeU64_disjoint_span st _ _ v (by omega) (by omega) ?_
  unfold spansDisjoint
  rw [ek, ej, show (8 : UInt64).toNat = 8 from rfl]
  omega

/-- Signer-seed bytes `tag ++ market ++ cooldown ++ [delay if nonzero] ++ bump` of `writeInsPoolPdaSeedsD`. -/
abbrev insSeedBytes (tag : UInt64) (market : Pubkey) (cooldown delay : UInt64) (bump : UInt8) : List UInt8 :=
  u64ToLeBytes tag ++ pubkeyToBytes market ++ u64ToLeBytes cooldown ++
    (if delay = 0 then [] else u64ToLeBytes delay) ++ [bump]

theorem poolSeedGroup {sbuf mk cd dl : Ptr} {bump : UInt8} {tag : UInt64} {s s' : SvmState} (hNe : sbuf ≠ 0)
    (hB : sbuf.toNat + 176 ≤ STACK_MEM_HI.toNat) (hMk : inAccMem mk 32) (hCd : inAccMem cd 8)
    (hDl : sbuf.toNat + 176 ≤ dl.toNat ∧ dl.toNat + 8 < 2 ^ 64)
    (h : writeInsPoolPdaSeedsD sbuf mk cd dl bump tag s = .ok () s') :
    (∀ {lo hi s₀}, lo.toNat ≤ sbuf.toNat → sbuf.toNat + 176 ≤ hi.toNat → CpiScratchFrame lo hi s₀ s →
      CpiScratchFrame lo hi s₀ s') ∧ CfgKept s s' ∧
      memEqOutside s'.mem s.mem (inSpanNat sbuf 176) ∧ ∀ {s₀ : SvmState},
      memEqOutside s.mem s₀.mem (fun x => x.toNat < STACK_MEM_HI.toNat) → decodeSignerSeedGroup s'.mem
      (s'.readU64 (sbuf + 80)) (s'.readU64 (sbuf + 80 + 8)).toNat = some (insSeedBytes tag (readPubkey s₀ mk)
      (s₀.readU64 cd) (s.readU64 dl) bump) := by
  obtain ⟨⟨hMk1, hMk2⟩, ⟨hCd1, hCd2⟩, ⟨hDl1, hDl2⟩⟩ := And.intro hMk (And.intro hCd hDl)
  have hb : sbuf.toNat + 176 ≤ 2 ^ 64 := by omega
  have n8 : 0 < (sbuf + 8).toNat := by svm_frame_arith
  unfold writeInsPoolPdaSeedsD writeInsPoolPdaSeeds writeInsPoolPdaSeeds5 at h
  svm_symexec +split h
  all_goals
    simp only [u64_add_assoc, u64_add_0, UInt64.reduceAdd] at *
    have fr : memEqOutside s'.mem s.mem (inSpanNat sbuf 176) := by svm_frame_close
    have r0 : s'.readU64 sbuf = tag := by svm_frame_close
    have rb : s'.mem (sbuf + 8) = bump := (by svm_frame_close : s'.readU8 (sbuf + 8) = bump)
    have rk : readPubkey s' mk = readPubkey s mk := by svm_frame_close
    have rc : s'.readU64 cd = s.readU64 cd := by svm_frame_close
    have rd : s'.readU64 dl = s.readU64 dl := by svm_frame_close
    first
    | subst hs₁₄ hs₁₃ hs₁₂ hs₁₁ hs₁₀ hs₉ hs₈ hs₇ hs₆ hs₅ hs₄ hs₃ hs₂ hs₁
    | subst hs₁₂ hs₁₁ hs₁₀ hs₉ hs₈ hs₇ hs₆ hs₅ hs₄ hs₃ hs₂ hs₁
    refine ⟨fun l h sc => sc.step rfl rfl rfl rfl rfl rfl rfl fr fun x hx => by
      unfold inSpanNat at hx
      omega, ⟨rfl, rfl, rfl⟩, fr, fun base => ?_⟩
    simp (disch := first | assumption | decide) only [readOtherSeedWord, SvmState.readU64_writeU64_same,
      decodeSignerSeedGroup, memReadU64_eq_readU64, u64_add_assoc, UInt64.reduceAdd, UInt64.reduceToNat,
      memReadBytes_8_eq_u64ToLeBytes, oneSeedByte, rb, memReadBytes_32_eq_pubkeyToBytes, r0, rd,
      rk.trans (stack_frame_readPubkey hMk base), rc.trans (stack_frame_readU64 hCd base),
      beq_eq_false_iff_ne.mpr hNe, nonzeroSeedPointer (p := mk) (by omega), nonzeroSeedPointer (p := cd) (by omega),
      nonzeroSeedPointer (p := dl) (by omega), nonzeroSeedPointer n8]
    simp [hc, MAX_PDA_SEED_LEN, insSeedBytes]

theorem poolSeedShape {sbuf mk cd dl : Ptr} {bump : UInt8} {tag : UInt64} {s s' : SvmState}
    (hB : sbuf.toNat + 176 ≤ STACK_MEM_HI.toNat)
    (h : writeInsPoolPdaSeedsD sbuf mk cd dl bump tag s = .ok () s') :
    (s'.readU64 (sbuf + 80 + 8) = 4 ∨ s'.readU64 (sbuf + 80 + 8) = 5) ∧ s'.readU64 (sbuf + 80) ≠ 0 := by
  have hb : sbuf.toNat + 176 ≤ 2 ^ 64 := by
    have := STACK_MEM_HI.toNat_lt
    omega
  have n16 : (sbuf + 16).toNat = sbuf.toNat + 16 := by svm_frame_arith
  have n96 : (sbuf + 96).toNat = sbuf.toNat + 96 := by svm_frame_arith
  unfold writeInsPoolPdaSeedsD writeInsPoolPdaSeeds writeInsPoolPdaSeeds5 at h
  svm_symexec +split h
  all_goals
    simp only [u64_add_assoc, u64_add_0, UInt64.reduceAdd] at *
    first
    | subst hs₁₄ hs₁₃ hs₁₂ hs₁₁ hs₁₀ hs₉ hs₈ hs₇ hs₆ hs₅ hs₄ hs₃ hs₂ hs₁
    | subst hs₁₂ hs₁₁ hs₁₀ hs₉ hs₈ hs₇ hs₆ hs₅ hs₄ hs₃ hs₂ hs₁
    simp (disch := first | assumption | decide) only [readOtherSeedWord, SvmState.readU64_writeU64_same,
      ne_eq]
    refine ⟨by simp, fun z => ?_⟩
    have := congrArg UInt64.toNat z
    simp [n16, n96] at this

theorem seeds_ok (sbuf mk cd dl : Ptr) (bump : UInt8) (tag : UInt64) (s : SvmState) :
    ∃ s', writeInsPoolPdaSeedsD sbuf mk cd dl bump tag s = .ok () s' := by
  unfold writeInsPoolPdaSeedsD writeInsPoolPdaSeeds writeInsPoolPdaSeeds5
  rw [bind_loadU64_eq]
  split
  · exact ⟨_, rfl⟩
  · exact ⟨_, rfl⟩

/-- A decoded 4/5-seed signer group whose hash is the key makes `cpiSignedBySeeds` true. -/
theorem signed_of_seeds {u : SvmState} {key groups : Ptr} {k : Pubkey} {bytes : List UInt8}
    (hG : groups ≠ 0) (hArr : u.readU64 groups ≠ 0)
    (hCnt : u.readU64 (groups + 8) = 4 ∨ u.readU64 (groups + 8) = 5)
    (hDec : decodeSignerSeedGroup u.mem (u.readU64 groups) (u.readU64 (groups + 8)).toNat = some bytes)
    (hLen : u.callerProgramId.length = 32) (hKey : memReadBytes u.mem key 32 = pubkeyToBytes k)
    (hPda : pdaDerive bytes u.callerProgramId = pubkeyToBytes k) (hOff : ConcreteIsOffCurvePda k) :
    cpiSignedBySeeds u.mem u.callerProgramId key groups 1 = true := by
  have hOffB := (concreteIsOffCurvePda_iff_isOffCurveBytes k).mp hOff
  have hHash : Sha256.hash (bytes ++ (u.callerProgramId ++ pdaMarkerBytes)) = pubkeyToBytes k := by
    simpa [pdaDerive, List.append_assoc] using hPda
  have hG1 : ((1 : UInt64) == 0 || (1 : UInt64) > MAX_CPI_SIGNERS || groups == 0) = false := by
    simp [beq_eq_false_iff_ne.mpr hG, show ¬ ((1 : UInt64) > MAX_CPI_SIGNERS) by decide]
  unfold cpiSignedBySeeds
  rw [hG1, show (1 : UInt64).toNat = 1 from rfl]
  unfold cpiSignedBySeedsLoop
  simp only [memReadU64_eq_readU64, hKey]
  rcases hCnt with c | c
  · have d : decodeSignerSeedGroup u.mem (u.readU64 groups) 4 = some bytes := by
      rw [c] at hDec
      exact hDec
    simp [c, d, hLen, hArr, hHash, hOffB, cpiSignedBySeedsLoop, show ¬ ((4 : UInt64) > MAX_PDA_SEEDS) by decide]
  · have d : decodeSignerSeedGroup u.mem (u.readU64 groups) 5 = some bytes := by
      rw [c] at hDec
      exact hDec
    simp [c, d, hLen, hArr, hHash, hOffB, cpiSignedBySeedsLoop, show ¬ ((5 : UInt64) > MAX_PDA_SEEDS) by decide]

/-! ### Marshalling stage -/

theorem op_run {β : Type} {rest : Unit → SolanaM β} {p : Ptr} {op : UInt8} {amount : UInt64}
    {s s2 t : SvmState} {r : β}
    (h : (storeU8 p 0 op >>= fun _ => storeU64 p 1 amount) s = .ok () s2) (hr : rest () s2 = .ok r t) :
    (storeU8 p 0 op >>= fun _ => storeU64 p 1 amount >>= rest) s = .ok r t := by
  obtain ⟨_, s1, h1, h2⟩ := (bind_ok_iff ..).mp h
  exact (bind_ok_iff ..).mpr ⟨(), s1, h1, (bind_ok_iff ..).mpr ⟨(), s2, h2, hr⟩⟩

theorem marshal_stage {s : SvmState} {percProg dex mkt pool destTok mint vault tokProg : AccountView}
    {op : UInt8} {amount : UInt64} {buf : Ptr} (bg : CpiScratchBudget s 736 buf)
    (mems : ∀ a ∈ [dex, mkt, pool, destTok, mint, vault, tokProg], inAccMem a 88) :
    let L := metasFirstLayout buf (withdrawEntries dex mkt pool destTok mint vault tokProg)
      [dex, mkt, pool, destTok, mint, vault, tokProg] (buf + 560 + 80) 1
    ∃ s2 sM sI sX, (storeU8 (buf + 544) 0 op >>= fun _ => storeU64 (buf + 544) 1 amount)
        { s with stackSp := buf } = .ok () s2 ∧
      writeMetasList (buf + 40) L.entries s2 = .ok () sM ∧ writeInfosList (buf + 152) L.views sM = .ok () sI ∧
      CPI.writeInstruction buf percProg.keyPtr (buf + 40) 7 (buf + 544) 9 sI = .ok () sX ∧
      CpiInvokeSpec s sX L.call percProg ⟨buf + 544, 9⟩ L.entries L.views ∧
      CpiScratchFrame buf s.stackSp s sX ∧ CfgKept s sX ∧
      MetasReady sX (buf + 40) L.entries ∧ InfosReady s sX (buf + 152) L.views ∧
      IxHdrReady sX buf percProg.keyPtr (buf + 40) 7 (buf + 544) 9 ∧
      BytesReady sX (buf + 544) ([op] ++ u64ToLeBytes amount) ∧
      ∀ x, ¬ inSpanNat buf 544 x → sX.mem x = s2.mem x := by
  intro L
  obtain ⟨hAlloc, -, sc0⟩ := CpiScratchBudget.alloc_frame_eq (reserve := 736) rfl bg.room bg.bufNz bg.bufEq.symm
  have wins : ∀ a ∈ L.views, AccWindow a := fun a ha => AccWindow.of_inAccMem88 (mems a ha)
  obtain ⟨s2, hOp, sc2, brIx2, -⟩ := bg.op_u64_seq sc0 544 op amount (by decide)
  obtain ⟨sM, hM⟩ := writeMetasList_ok L.entries L.metasPtr s2
  obtain ⟨sI, hI⟩ := writeInfosList_ok L.views L.infosPtr sM
  obtain ⟨sX, hX⟩ := writeInstruction_ok L.ixPtr percProg.keyPtr L.metasPtr (UInt64.ofNat L.entries.length)
    (buf + 544) 9 sI
  have fit := bg.fits_metasFirst (entries := L.entries) (views := L.views) (groups := buf + 560 + 80) (count := 1)
    (by decide : 40 + 16 * 7 + 56 * 7 ≤ (736 : UInt64).toNat) (by decide : 7 ≤ 255) (by decide : 7 ≤ 255)
  obtain ⟨wire, -, scX, wMem⟩ := bg.marshal_metasFirst_within (L := L) (wAll := 544) (kM := 40) (kI := 152)
    (wM := 112) (wI := 392) percProg ⟨buf + 544, 9⟩ fit sc2 wins rfl rfl rfl rfl rfl (by decide) (by decide)
    (by decide) (by decide) hM hI hX
  have hIx := bg.hi0 (w := 40) (by decide)
  have hdr := IxHdrReady.of_write hIx hX
  have wMem' : ∀ x, ¬ inSpanNat buf 544 x → sX.mem x = s2.mem x := by
    simpa only [u64_add_0] using wMem
  have bN := bg.hi0 (w := 736) (Nat.le_refl _)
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
  exact brIx2.preserve (W := inSpanNat buf 544) wMem' fun x hx => by
    unfold inSpanNat at hx ⊢
    svm_frame_arith

/-! ### Constructive forward existence of `cpiWithdrawInsurance` -/

/-- CPI buffer layout of `cpiWithdrawInsurance` when the caller stack pointer is `sp`. -/
def withdrawLayout (sp : Ptr) (dex mkt pool destTok mint vault tokProg : AccountView) : CpiBufLayout :=
  metasFirstLayout (sp - 736) (withdrawEntries dex mkt pool destTok mint vault tokProg)
    [dex, mkt, pool, destTok, mint, vault, tokProg] (sp - 736 + 560 + 80) 1

/-- Forward existence for the PDA-signed 7-account `WithdrawInsurance`/`WithdrawBuffer` CPI: when the callee
    contract succeeds on the exact marshalled invocation (and, in committed mode, passes
    `cpiCommittedWritebackOk`), `cpiWithdrawInsurance` returns `.ok` with the exact Agave writeback
    (`CpiForwardSpec`) and the marshalled instruction data `[op] ++ amount_le`. -/
theorem cpiWithdrawInsurance_exists {s : SvmState}
    {percProg dex mkt pool destTok mint vault tokProg : AccountView} {accs7 mk cd dl : Ptr}
    {amount : UInt64} {bump op : UInt8} {tag : UInt64}
    (table : s.readU64 (accs7 + 0) = dex ∧ s.readU64 (accs7 + 8) = mkt ∧ s.readU64 (accs7 + 16) = pool ∧
      s.readU64 (accs7 + 24) = destTok ∧ s.readU64 (accs7 + 32) = mint ∧ s.readU64 (accs7 + 40) = vault ∧
      s.readU64 (accs7 + 48) = tokProg)
    (room : StackRoom s 736) (bufNz : (736 : UInt64) < s.stackSp)
    (mems : ∀ a ∈ [dex, mkt, pool, destTok, mint, vault, tokProg], inAccMem a 88)
    (callerSlots : ∀ a ∈ [dex, mkt, pool, destTok, mint, vault, tokProg], CallerAccount s a)
    (nodup : ([dex, mkt, pool, destTok, mint, vault, tokProg].map (accKey s)).Nodup)
    (wDex : SplTokenSpecs.accCallerWritable s dex = true) (wMkt : SplTokenSpecs.accCallerWritable s mkt = true)
    (wDest : SplTokenSpecs.accCallerWritable s destTok = true)
    (wVault : SplTokenSpecs.accCallerWritable s vault = true)
    (hMk : inAccMem mk 32) (hCd : inAccMem cd 8) (hDl : inAccMem dl 8)
    (callerLen : s.callerProgramId.length = 32)
    (pda : pdaDerive (insSeedBytes tag (readPubkey s mk) (s.readU64 cd) (s.readU64 dl) bump) s.callerProgramId =
      pubkeyToBytes (accKey s pool))
    (offCurve : ConcreteIsOffCurvePda (accKey s pool))
    (noBase : s.cpiBaselineMem = none)
    (callee : ∀ u, u.txDataAllocated = s.txDataAllocated →
      CpiInvokeSpec s u (withdrawLayout s.stackSp dex mkt pool destTok mint vault tokProg).call
        percProg ⟨s.stackSp - 736 + 544, 9⟩ (withdrawLayout s.stackSp dex mkt pool destTok mint vault tokProg).entries
        (withdrawLayout s.stackSp dex mkt pool destTok mint vault tokProg).views →
      memReadBytes u.mem ((withdrawLayout s.stackSp dex mkt pool destTok mint vault tokProg).call.inv u).dataPtr 9 =
        [op] ++ u64ToLeBytes amount →
      let inv := (withdrawLayout s.stackSp dex mkt pool destTok mint vault tokProg).call.inv u
      cpiPrivilegesValid u.mem inv = true →
        ∃ prop, cpiDataLensValid u.mem prop inv inv.infos = true ∧ s.cpiHandler u.mem inv = (0, prop) ∧
          (cpiModeOf u inv == .committed → cpiCommittedWritebackOk u.mem prop inv = true) ∧
          s.txDataAllocated ≤ s.txDataAllocated + cpiTotalDataIncrease u.mem prop inv inv.infos ∧
          s.txDataAllocated + cpiTotalDataIncrease u.mem prop inv inv.infos ≤ MAX_TX_DATA_ALLOC) :
    let L := withdrawLayout s.stackSp dex mkt pool destTok mint vault tokProg
    ∃ u t, cpiWithdrawInsurance percProg accs7 amount mk cd dl bump op tag s = .ok () t ∧
      CpiForwardSpec s u t L.call percProg ⟨s.stackSp - 736 + 544, 9⟩ L.entries L.views 736 ∧
      memReadBytes u.mem (L.call.inv u).dataPtr 9 = [op] ++ u64ToLeBytes amount ∧
      u.linkedCalleeProgs = s.linkedCalleeProgs := by
  unfold withdrawLayout at callee ⊢
  generalize hbuf : s.stackSp - 736 = buf at callee ⊢
  intro L
  have bg : CpiScratchBudget s 736 buf := hbuf ▸ CpiScratchBudget.of_room room bufNz
  obtain ⟨hAlloc, -, -⟩ := CpiScratchBudget.alloc_frame_eq (reserve := 736) rfl room bufNz hbuf
  obtain ⟨s2, sM, sI, sX, hOp, hM, hI, hX, -, scX, cfgX, metasR, infosR, hdrR, bytesR, -⟩ :=
    marshal_stage (percProg := percProg) (op := op) (amount := amount) bg mems
  obtain ⟨sS, hS⟩ := seeds_ok (buf + 560) mk cd dl bump tag sX
  have bN := bg.hi0 (w := 736) (Nat.le_refl _)
  have bNw : STACK_MEM_HI.toNat < 2 ^ 64 := by decide
  have bn : buf.toNat + 736 = s.stackSp.toNat := by
    have h1 := bg.bNat
    have h2 := room.1
    change buf.toNat = s.stackSp.toNat - 736 at h1
    omega
  have hB : (buf + 560).toNat + 176 ≤ STACK_MEM_HI.toNat := by svm_frame_arith
  have bnz : buf + 560 ≠ 0 := bg.off_ne_zero (k := 560) (by decide)
  have base : memEqOutside sX.mem s.mem (fun x => x.toNat < STACK_MEM_HI.toNat) := fun x hx =>
    scX.agreeAbove x (Nat.le_trans room.2 (Nat.not_lt.mp hx))
  obtain ⟨scT, cfgS, fr, dec⟩ := poolSeedGroup bnz hB hMk hCd ⟨Nat.le_trans (by omega) hDl.1, hDl.2⟩ hS
  obtain ⟨hCnt, hArr⟩ := poolSeedShape hB hS
  have scS : CpiScratchFrame buf s.stackSp s sS :=
    scT (by svm_frame_arith) (by svm_frame_arith) scX
  have baseS : memEqOutside sS.mem s.mem (fun x => x.toNat < STACK_MEM_HI.toNat) := fun x hx =>
    scS.agreeAbove x (Nat.le_trans room.2 (Nat.not_lt.mp hx))
  have hKeyMem : inAccMem (AccountView.keyPtr pool) 32 :=
    inAccMem_sub (off := ABI.accKeyOffset) (mems pool (by simp)) (by decide)
  have gnz : buf + 560 + 80 ≠ 0 := fun e => by
    have := congrArg UInt64.toNat e
    svm_frame_arith
  have signed : cpiSignedBySeeds sS.mem sS.callerProgramId pool.keyPtr (buf + 560 + 80) 1 = true :=
    signed_of_seeds (k := accKey s pool) gnz hArr hCnt (dec base)
      (by
        rw [scS.caller]
        exact callerLen)
      ((memReadBytes_32_eq_pubkeyToBytes ..).trans (congrArg pubkeyToBytes
        ((stack_frame_readPubkey hKeyMem baseS).trans rfl)))
      (by
        rw [scS.caller, stack_frame_readU64 hDl base]
        exact pda)
      offCurve
  have metasS : MetasReady sS (buf + 40) L.entries := metasR.preserve (W := inSpanNat (buf + 560) 176) fr
    fun x (hx : inSpanNat (buf + 40) (16 * 7) x) => by
      unfold inSpanNat at hx ⊢
      svm_frame_arith
  have infosS : InfosReady s sS (buf + 152) L.views := infosR.preserve (W := inSpanNat (buf + 560) 176) fr
    fun x (hx : inSpanNat (buf + 152) (56 * 7) x) => by
      unfold inSpanNat at hx ⊢
      svm_frame_arith
  have hdrS := hdrR.preserve (W := inSpanNat (buf + 560) 176) fr fun x hx => by
    unfold inSpanNat at hx ⊢
    svm_frame_arith
  have hlen : ([op] ++ u64ToLeBytes amount).length = 9 := by simp [u64ToLeBytes]
  have bytesS := bytesR.preserve (W := inSpanNat (buf + 560) 176) fr fun x hx => by
    unfold inSpanNat at hx ⊢
    rw [hlen] at hx
    svm_frame_arith
  have fit : L.Fits buf s.stackSp := bg.fits_metasFirst (entries := L.entries) (views := L.views)
    (groups := buf + 560 + 80) (count := 1) (by decide : 40 + 16 * 7 + 56 * 7 ≤ (736 : UInt64).toNat)
    (by decide : 7 ≤ 255) (by decide : 7 ≤ 255)
  have wireS : CpiInvokeSpec s sS L.call percProg ⟨buf + 544, 9⟩ L.entries L.views :=
    CpiInvokeSpec.of_slices scS metasS infosS hdrS
  have entWin : ∀ e ∈ L.entries, AccWindow e.1 := by
    intro e he
    simp only [L, metasFirstLayout, withdrawEntries, List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals exact AccWindow.of_inAccMem88 (mems _ (by simp))
  have priv : ∀ e ∈ L.entries, ∃ v ∈ L.views, accKey s v = accKey s e.1 ∧
      (e.2.1 ≠ 0 → SplTokenSpecs.accCallerWritable s v = true) ∧
      (e.2.2 ≠ 0 → SplTokenSpecs.accCallerSigner s v = true ∨
        cpiSignedBySeeds sS.mem sS.callerProgramId v.keyPtr L.groups L.count = true) := by
    intro e he
    simp only [L, metasFirstLayout, withdrawEntries, List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨dex, by simp [L, metasFirstLayout], rfl, fun _ => wDex, fun h => absurd rfl h⟩
    · exact ⟨mkt, by simp [L, metasFirstLayout], rfl, fun _ => wMkt, fun h => absurd rfl h⟩
    · exact ⟨pool, by simp [L, metasFirstLayout], rfl, fun h => absurd rfl h, fun _ => Or.inr signed⟩
    · exact ⟨destTok, by simp [L, metasFirstLayout], rfl, fun _ => wDest, fun h => absurd rfl h⟩
    · exact ⟨mint, by simp [L, metasFirstLayout], rfl, fun h => absurd rfl h, fun h => absurd rfl h⟩
    · exact ⟨vault, by simp [L, metasFirstLayout], rfl, fun _ => wVault, fun h => absurd rfl h⟩
    · exact ⟨tokProg, by simp [L, metasFirstLayout], rfl, fun h => absurd rfl h, fun h => absurd rfl h⟩
  obtain ⟨t, hSys, spec⟩ := CpiMarshalForward.of_slices_forward (err := id) (reserve := 736) (program := percProg)
    (ix := ⟨buf + 544, 9⟩) fit scS metasS infosS hdrS
    (by omega) bg.nz0 (fun _ => bg.off_ne_zero (k := 40) (by decide))
    (fun _ => bg.off_ne_zero (k := UInt64.ofNat (40 + 16 * 7)) (by decide))
    (by decide : (1 : UInt64) ≤ MAX_CPI_SIGNERS) (fun _ => gnz) entWin
    (fun a ha => AccWindow.of_inAccMem88 (mems a ha)) nodup priv
    (fun h => by
      rw [(cfgS.1.trans cfgX.1).trans noBase] at h
      cases h)
    (fun hPriv => by
      exact callee sS scS.txAlloc wireS (wireS.bytes_of_ready_len bytesS hlen) hPriv)
    callerSlots
  refine ⟨sS, t, ?_, spec, wireS.bytes_of_ready_len bytesS hlen, cfgS.2.2.trans cfgX.2.2⟩
  rw [body_shape, table.1, table.2.1, table.2.2.1, table.2.2.2.1, table.2.2.2.2.1, table.2.2.2.2.2.1,
    table.2.2.2.2.2.2]
  unfold withdrawTail
  refine (bind_ok_iff ..).mpr ⟨buf, _, hAlloc, ?_⟩
  refine op_run hOp ?_
  refine metas7_run hM ?_
  refine infos7_run hI ?_
  exact (bind_ok_iff ..).mpr ⟨(), sX, hX, (bind_ok_iff ..).mpr ⟨(), sS, hS, hSys⟩⟩

end Percolator.Verify.TypedInsCpiForward

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedInsCpiForward."
