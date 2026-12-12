import Percolator.Verify.TypedVaultWithdrawCpi
/-!
`PercolatorVault.handleWithdrawVault` flat-vault forward existence (#82-B, final composition): the share-burn
prefix of `TypedVaultWithdrawExists` is continued by the PDA-signed Core `WithdrawCollateral` CPI of
`TypedVaultWithdrawCpi` (`payout > 0`) and the post-CPI exit gate, giving one theorem for both payout cases.
-/
namespace Percolator.Verify.TypedVaultWithdrawFinal
open LeanSVM LeanSVM.Verify LeanSVM.Verify.WireAuto LeanSVM.Verify.TxForward LeanSVM.Verify.MathSpecs
open Percolator Percolator.PercolatorVault LeanSVM.CPI LeanSVM.Verify.CpiInvokeAuto
open LeanSVM.Verify.WireAuto.CpiBufAuto (inAccMem inAccMem_sub)
open Percolator.Verify.TypedReduceOnlyForward Percolator.Verify.TypedReduceOnlyForwardStep
open Percolator.Verify.TypedVaultWithdrawExists Percolator.Verify.TypedVaultWithdrawCpi

/-- The seven accounts of the Core `WithdrawCollateral` CPI. -/
abbrev Seven (a : Accs) : List AccountView :=
  [a.dex, a.vaultPfl, a.vaultAuthPda, a.destTok, a.mint, a.dexVault, a.tokProg]

/-- Accounts whose header words the Core payment premises read. -/
abbrev Hdrs (a : Accs) : List AccountView := Seven a ++ [a.vault, a.percProg]

/-- The memory-dependent premises of the Core payment (account keys, writability, geometry), at a state. -/
structure CpiMemH (a : Accs) (bump : UInt8) (s : SvmState) : Prop where
  nodup : ((Seven a).map (accKey s)).Nodup
  wDex : SplTokenSpecs.accCallerWritable s a.dex = true
  wPfl : SplTokenSpecs.accCallerWritable s a.vaultPfl = true
  wDest : SplTokenSpecs.accCallerWritable s a.destTok = true
  wDexV : SplTokenSpecs.accCallerWritable s a.dexVault = true
  pdaEq : pdaDerive (pda3SeedsBytes TAG_PV_AUTH (readPubkey s (AccountView.keyPtr a.vault)) bump)
    s.callerProgramId = pubkeyToBytes (accKey s a.vaultAuthPda)
  offCurve : ConcreteIsOffCurvePda (accKey s a.vaultAuthPda)
  link : s.linkedCalleeProgs.contains (pubkeyToBytes (accKey s a.percProg)) = true
  geom : VtGeom s a.dex a.vaultPfl a.vaultAuthPda a.destTok a.mint a.dexVault a.tokProg

theorem avoid_sub {acc off len : UInt64} {W : Ptr → Prop} (m : inAccMem acc 88) (av : CpiBufAuto.Avoids acc 88 W)
    (h : off.toNat + len.toNat ≤ 88) : CpiBufAuto.Avoids (acc + off) len W := by
  intro x hx hw
  have ad := m.add_toNat (off := off) (by omega)
  have e88 : (88 : UInt64).toNat = 88 := rfl
  unfold inSpan at hx
  exact av x ⟨by omega, by omega⟩ hw

theorem hdr_byte {s P : SvmState} {W : Ptr → Prop} {acc : AccountView} (f : MemStackOr s P W)
    (m : inAccMem acc 88) (av : CpiBufAuto.Avoids acc 88 W) {off : UInt64} (h : off.toNat < 88) :
    P.mem (acc + off) = s.mem (acc + off) := by
  have m1 : inAccMem (acc + off) 1 := inAccMem_sub m (off := off) (w := 1) (by omega)
  have e1 : (1 : UInt64).toNat = 1 := rfl
  have a1 := avoid_sub (off := off) (len := 1) m av (by omega)
  exact CpiBufAuto.readU8_outside_writes f m1 a1

theorem writ_frame {s P : SvmState} {W : Ptr → Prop} {acc : AccountView} (f : MemStackOr s P W)
    (pl : P.callerSlotPrivileges = s.callerSlotPrivileges) (m : inAccMem acc 88)
    (av : CpiBufAuto.Avoids acc 88 W) (h : SplTokenSpecs.accCallerWritable s acc = true) :
    SplTokenSpecs.accCallerWritable P acc = true := by
  have b := hdr_byte f m av (off := ABI.accIsWritableOffset) (by decide)
  unfold SplTokenSpecs.accCallerWritable at h ⊢
  rw [pl, b]
  exact h

theorem CpiMemH.frame {a : Accs} {bump : UInt8} {s P : SvmState} {W : Ptr → Prop} (h : CpiMemH a bump s)
    (f : MemStackOr s P W) (pl : Plain s P) (mem : ∀ x ∈ Hdrs a, inAccMem x 88)
    (av : ∀ x ∈ Hdrs a, CpiBufAuto.Avoids x 88 W) : CpiMemH a bump P := by
  obtain ⟨m, sp, rfl⟩ := pl
  have key : ∀ x ∈ Hdrs a, accKey _ x = accKey s x := fun x hx =>
    CpiBufAuto.readPubkey_outside_writes f (CpiBufAuto.inAccMem_hdr_key (mem x hx))
      (avoid_sub (mem x hx) (av x hx) (by decide))
  have dl : ∀ x ∈ Seven a, _ = s.readU64 (x + ABI.accDataLenOffset) := fun x hx =>
    CpiBufAuto.readU64_outside_writes f (CpiBufAuto.inAccMem_hdr_dataLen (mem x (List.mem_append_left _ hx)))
      (avoid_sub (mem x (List.mem_append_left _ hx)) (av x (List.mem_append_left _ hx)) (by decide))
  have vm : a.vault ∈ Hdrs a := by simp [Hdrs, Seven]
  have pm : a.percProg ∈ Hdrs a := by simp [Hdrs, Seven]
  have wr : ∀ x ∈ Seven a, SplTokenSpecs.accCallerWritable s x = true →
      SplTokenSpecs.accCallerWritable _ x = true := fun x hx w =>
    writ_frame f rfl (mem x (List.mem_append_left _ hx)) (av x (List.mem_append_left _ hx)) w
  refine ⟨?_, wr _ (by simp [Seven]) h.wDex, wr _ (by simp [Seven]) h.wPfl, wr _ (by simp [Seven]) h.wDest,
    wr _ (by simp [Seven]) h.wDexV, ?_, ?_, ?_, ?_⟩
  · have e : (Seven a).map (accKey _) = (Seven a).map (accKey s) :=
      List.map_congr_left fun x hx => key x (List.mem_append_left _ hx)
    rw [e]
    exact h.nodup
  · have k1 := key a.vaultAuthPda (List.mem_append_left _ (by simp [Seven]))
    have k2 : readPubkey _ (AccountView.keyPtr a.vault) = readPubkey s (AccountView.keyPtr a.vault) := key a.vault vm
    rw [k1, k2]
    exact h.pdaEq
  · rw [key a.vaultAuthPda (List.mem_append_left _ (by simp [Seven]))]
    exact h.offCurve
  · rw [key a.percProg pm]
    exact h.link
  · obtain ⟨g1, g2, g3, g4, g5⟩ := h.geom
    refine ⟨fun x hx => ?_, fun x hx => ?_, ?_, ?_, ?_⟩
    · rw [dl x hx]
      exact g1 x hx
    · have hx' : x ∈ Seven a := by
        have hx2 := hx
        simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx2
        rcases hx2 with rfl | rfl | rfl
        · simp [Seven]
        · simp [Seven]
        · simp [Seven]
      rw [dl x hx']
      exact g2 x hx
    · rw [dl a.vaultPfl (by simp [Seven])]
      exact g3
    · rw [dl a.destTok (by simp [Seven])]
      exact g4
    · rw [dl a.dexVault (by simp [Seven])]
      exact g5

/-- The caller state just before `cpiVaultTransfer7`: a 56-byte stack table of the seven account pointers. -/
def stk7 (a : Accs) (u : SvmState) : SvmState :=
  let sp := u.stackSp - 56
  ((((((({ u with stackSp := sp }.writeU64 (sp + 0) a.dex).writeU64 (sp + 8) a.vaultPfl).writeU64 (sp + 16)
    a.vaultAuthPda).writeU64 (sp + 24) a.destTok).writeU64 (sp + 32) a.mint).writeU64 (sp + 40)
    a.dexVault).writeU64 (sp + 48) a.tokProg)

theorem hwCpi_eq (a : Accs) (pay mk nm : UInt64) (u : SvmState) (hp : pay > 0) :
    hwCpi a pay mk nm u = (cpiVaultTransfer7 a.percProg (u.stackSp - 56) IxOp.withdrawCollateral pay
      (AccountView.keyPtr a.vault) ((stk7 a u).readU8 (AccountView.dataPtr a.vault + PvOff.pdaBump)) 1 mk nm >>=
      fun _ => hwGate a pay) (stk7 a u) := by
  unfold hwCpi
  simp only [hp, ↓reduceIte]
  rfl

theorem rd_other (t : SvmState) (sp : UInt64) (hsp : sp.toNat + 56 ≤ 2 ^ 64) (i j : UInt64) (hi : i.toNat ≤ 48)
    (hj : j.toNat ≤ 48) (hd : i.toNat + 8 ≤ j.toNat ∨ j.toNat + 8 ≤ i.toNat) (v : UInt64) :
    (t.writeU64 (sp + i) v).readU64 (sp + j) = t.readU64 (sp + j) := by
  have e1 : (sp + i).toNat = sp.toNat + i.toNat := u64_add_toNat_noWrap (by omega)
  have e2 : (sp + j).toNat = sp.toNat + j.toNat := u64_add_toNat_noWrap (by omega)
  have e8 : (8 : UInt64).toNat = 8 := rfl
  refine readU64_writeU64_disjoint_span _ _ _ _ (by omega) (by omega) ?_
  unfold spansDisjoint
  omega

theorem stk7_table (a : Accs) (u : SvmState) (hr : StackRoom u 56) :
    (stk7 a u).readU64 (u.stackSp - 56 + 0) = a.dex ∧ (stk7 a u).readU64 (u.stackSp - 56 + 8) = a.vaultPfl ∧
    (stk7 a u).readU64 (u.stackSp - 56 + 16) = a.vaultAuthPda ∧ (stk7 a u).readU64 (u.stackSp - 56 + 24) = a.destTok ∧
    (stk7 a u).readU64 (u.stackSp - 56 + 32) = a.mint ∧ (stk7 a u).readU64 (u.stackSp - 56 + 40) = a.dexVault ∧
    (stk7 a u).readU64 (u.stackSp - 56 + 48) = a.tokProg := by
  have hs : (u.stackSp - 56).toNat = u.stackSp.toNat - 56 := u64_sub_toNat_noWrap (a := u.stackSp) (b := 56) (by
    have e : (56 : UInt64).toNat = 56 := rfl
    have := hr.1
    omega)
  have hsp : (u.stackSp - 56).toNat + 56 ≤ 2 ^ 64 := by
    have := hr.1
    have := hr.2
    have := UInt64.toNat_lt STACK_MEM_HI
    omega
  unfold stk7
  simp (disch := decide) only [rd_other _ _ hsp, SvmState.readU64_writeU64_same]
  exact ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem stk7_plain (a : Accs) (u : SvmState) : Plain u (stk7 a u) := ⟨_, _, rfl⟩

theorem stk7_frame (a : Accs) (u : SvmState) (hr : StackRoom u 56) : MemStackOr u (stk7 a u) (fun _ => False) := by
  have hs : (u.stackSp - 56).toNat = u.stackSp.toNat - 56 := u64_sub_toNat_noWrap (a := u.stackSp) (b := 56) (by
    have e : (56 : UInt64).toNat = 56 := rfl
    have := hr.1
    omega)
  have w : ∀ (t : SvmState) (k v : UInt64), k.toNat ≤ 48 →
      MemStackOr t (t.writeU64 (u.stackSp - 56 + k) v) (fun _ => False) := by
    intro t k v hk
    have e : (u.stackSp - 56 + k).toNat = (u.stackSp - 56).toNat + k.toNat :=
      u64_add_toNat_noWrap (by
        have := hr.2
        have := UInt64.toNat_lt STACK_MEM_HI
        omega)
    refine CpiBufAuto.stackOnly_writeU64 v ?_
    have h1 := hr.1
    have h2 := hr.2
    omega
  have z0 : MemStackOr u { u with stackSp := u.stackSp - 56 } (fun _ => False) := fun _ _ => rfl
  unfold stk7
  have c1 := z0.trans_same (w _ 0 a.dex (by decide))
  have c2 := c1.trans_same (w _ 8 a.vaultPfl (by decide))
  have c3 := c2.trans_same (w _ 16 a.vaultAuthPda (by decide))
  have c4 := c3.trans_same (w _ 24 a.destTok (by decide))
  have c5 := c4.trans_same (w _ 32 a.mint (by decide))
  have c6 := c5.trans_same (w _ 40 a.dexVault (by decide))
  have c7 := c6.trans_same (w _ 48 a.tokProg (by decide))
  exact c7

theorem hwGate_pos (a : Accs) (pay : UInt64) (w : SvmState)
    (g : GateWords w.readU64 (AccountView.dataPtr a.vaultPfl)) : hwGate a pay w = .ok () w := by
  obtain ⟨g1, fit⟩ := g
  unfold hwGate pvRequireExitGate
  have p : ((pay == 0 || w.readU64 (AccountView.dataPtr a.vaultPfl + PflOff.totalIm) == 0) ||
      decide (w.readU64 (AccountView.dataPtr a.vaultPfl + PflOff.totalIm) ≤
        (w.readU64 (AccountView.dataPtr a.vaultPfl + PflOff.capital) +
          w.readU64 (AccountView.dataPtr a.vaultPfl + PflOff.totalLockedMm)) / 5)) = true := by
    rcases g1 with h | h
    · simp [h]
    · simp [h]
  svm_fwd

theorem bal_mem {s : SvmState} {acc : AccountView} (m : inAccMem acc 88)
    (hs : acc.dataPtr.toNat + (s.readU64 (acc + ABI.accDataLenOffset)).toNat +
      MAX_PERMITTED_DATA_INCREASE.toNat < 2 ^ 64)
    (fit : SPL_TOKEN_AMOUNT_OFF.toNat + 8 ≤ (s.readU64 (acc + ABI.accDataLenOffset)).toNat) :
    inAccMem (AccountView.dataPtr acc + SPL_TOKEN_AMOUNT_OFF) 8 := by
  have e88 : ABI.accDataOffset.toNat = 88 := rfl
  have ed : AccountView.dataPtr acc = acc + ABI.accDataOffset := rfl
  have h1 := m.1
  have h2 := m.2
  have a1 : (acc + ABI.accDataOffset).toNat = acc.toNat + 88 := u64_add_toNat_noWrap (by omega)
  have dpn : (AccountView.dataPtr acc).toNat = acc.toNat + 88 := by
    rw [ed]
    exact a1
  have a2 : (AccountView.dataPtr acc + SPL_TOKEN_AMOUNT_OFF).toNat =
      (AccountView.dataPtr acc).toNat + SPL_TOKEN_AMOUNT_OFF.toNat := u64_add_toNat_noWrap (by omega)
  exact ⟨by omega, by omega⟩

theorem hwCpi_run (a : Accs) (pay mk : UInt64) (u : SvmState) (hp : pay > 0) (room : StackRoom u 1300)
    (mem : ∀ x ∈ Hdrs a, inAccMem x 88) (mV : inAccMem (AccountView.dataPtr a.vault) PvOff.size.toNat)
    (callerSlots : ∀ x ∈ Seven a, CallerAccount u x)
    (H : CpiMemH a (u.readU8 (AccountView.dataPtr a.vault + PvOff.pdaBump)) u)
    (callerLen : u.callerProgramId.length = 32) (noBase : u.cpiBaselineMem = none)
    (C : ∀ P, MemStackOr u P (fun _ => False) → Plain u P → P.stackSp = u.stackSp - 56 →
      CoreVaultWithdrawPaymentContract P a.percProg a.dex a.vaultPfl a.vaultAuthPda a.destTok a.mint a.dexVault
        a.tokProg pay) :
    ∃ v, hwCpi a pay mk 0 u = .ok () v ∧ splBalance v a.destTok = splBalance u a.destTok + pay ∧
      splBalance v a.dexVault = splBalance u a.dexVault - pay ∧
      (splBalance u a.destTok).toNat + pay.toNat < 2 ^ 64 ∧
      pay.toNat ≤ (splBalance u a.dexVault).toNat ∧
      MemStackOr u v (CpiFoot u (Seven a)) := by
  have r56 : StackRoom u 56 := room.mono (by omega)
  have fr := stk7_frame a u r56
  have hm : ∀ x ∈ Hdrs a, CpiBufAuto.Avoids x 88 (fun _ => False) := fun _ _ _ _ h => h
  have bumpEq : (stk7 a u).readU8 (AccountView.dataPtr a.vault + PvOff.pdaBump) =
      u.readU8 (AccountView.dataPtr a.vault + PvOff.pdaBump) :=
    CpiBufAuto.readU8_outside_writes fr (inAccMem_sub mV (off := PvOff.pdaBump) (w := 1) (by decide))
      (fun _ _ h => h)
  have HP : CpiMemH a ((stk7 a u).readU8 (AccountView.dataPtr a.vault + PvOff.pdaBump)) (stk7 a u) := by
    rw [bumpEq]
    exact H.frame fr (stk7_plain a u) mem hm
  have e56 : (56 : UInt64).toNat = 56 := rfl
  have hs : (u.stackSp - 56).toNat = u.stackSp.toNat - 56 := u64_sub_toNat_noWrap (a := u.stackSp) (b := 56) (by
    have h1 := room.1
    omega)
  have vkm := CpiBufAuto.inAccMem_hdr_key (mem a.vault (by simp [Hdrs]))
  have prm : inAccMem a.percProg 88 := mem a.percProg (by simp [Hdrs])
  obtain ⟨sPost, hrun, b1, b2, b1nw, b2nw, gw, fp⟩ :=
    cpiVaultTransfer7_committed_exists (s := stk7 a u) (accs7 := u.stackSp - 56)
    (vk := AccountView.keyPtr a.vault) (amount := pay) (ts := mk)
    (stk7_table a u r56) ⟨by
      show 1208 ≤ (u.stackSp - 56).toNat
      have h1 := room.1
      omega, by
      show (u.stackSp - 56).toNat ≤ STACK_MEM_HI.toNat
      have h2 := room.2
      omega⟩ (by
      show (1208 : UInt64) < u.stackSp - 56
      refine UInt64.lt_iff_toNat_lt.mpr ?_
      have e : (1208 : UInt64).toNat = 1208 := rfl
      have h1 := room.1
      omega)
    (fun x hx => mem x (List.mem_append_left _ hx)) prm callerSlots HP.nodup HP.wDex HP.wPfl HP.wDest HP.wDexV
    vkm.1 (by
      have h2 := vkm.2
      omega) callerLen HP.pdaEq HP.offCurve noBase HP.link HP.geom
    (C _ fr (stk7_plain a u) rfl)
  have dl : ∀ x ∈ Seven a, (stk7 a u).readU64 (x + ABI.accDataLenOffset) = u.readU64 (x + ABI.accDataLenOffset) :=
    fun x hx => CpiBufAuto.readU64_outside_writes fr
      (CpiBufAuto.inAccMem_hdr_dataLen (mem x (List.mem_append_left _ hx))) fun _ _ h => h
  have sd : splBalance (stk7 a u) a.destTok = splBalance u a.destTok :=
    CpiBufAuto.readU64_outside_writes fr (bal_mem (mem _ (by simp [Hdrs, Seven]))
      (H.geom.span a.destTok (by simp)) H.geom.dFit) fun _ _ h => h
  have sv : splBalance (stk7 a u) a.dexVault = splBalance u a.dexVault :=
    CpiBufAuto.readU64_outside_writes fr (bal_mem (mem _ (by simp [Hdrs, Seven]))
      (H.geom.span a.dexVault (by simp)) H.geom.vFit) fun _ _ h => h
  refine ⟨sPost, ?_, by rw [b1, sd], by rw [b2, sv], sd ▸ b1nw, sv ▸ b2nw, ?_⟩
  · rw [hwCpi_eq a pay mk 0 u hp]
    exact (bind_ok_iff ..).mpr ⟨(), sPost, hrun, hwGate_pos a pay sPost gw⟩
  · refine (fr.trans fp).weaken fun x hx => ?_
    rcases hx with h | ⟨y, hy, h1, h2⟩
    · exact h.elim
    · refine ⟨y, hy, h1, ?_⟩
      rw [← dl y hy]
      exact h2

theorem av_sub {b n p l : UInt64} {F : Ptr → Prop} (h : CpiBufAuto.Avoids b n F) (h1 : b.toNat ≤ p.toNat)
    (h2 : p.toNat + l.toNat ≤ b.toNat + n.toNat) : CpiBufAuto.Avoids p l F := by
  intro x hx hw
  unfold inSpan at hx
  exact h x ⟨by omega, by omega⟩ hw

/-- A word of an account's data region avoids a footprint that avoids the whole account. -/
theorem av_data {r : AccountView} {F : Ptr → Prop} {off len : UInt64} (m : inAccMem r 88)
    (mD : inAccMem (AccountView.dataPtr r) 152) (h : CpiBufAuto.Avoids r 240 F)
    (ho : off.toNat + len.toNat ≤ 152) : CpiBufAuto.Avoids (AccountView.dataPtr r + off) len F := by
  have e88 : ABI.accDataOffset.toNat = 88 := rfl
  have e240 : (240 : UInt64).toNat = 240 := rfl
  have a1 : (r + ABI.accDataOffset).toNat = r.toNat + 88 := u64_add_toNat_noWrap (by
    have := m.2
    omega)
  have ed : AccountView.dataPtr r = r + ABI.accDataOffset := rfl
  have dpn : (AccountView.dataPtr r).toNat = r.toNat + 88 := by
    rw [ed]
    exact a1
  have a2 := mD.add_toNat (off := off) (by omega)
  exact av_sub h (by omega) (by omega)

theorem RecFactsV.frame {a : Accs} {burn curSh : UInt64} {s u v : SvmState} {F : Ptr → Prop}
    (rf : RecFactsV a burn curSh s u) (f : MemStackOr u v F)
    (mR : inAccMem (AccountView.dataPtr a.receipt) 152) (mHr : inAccMem a.receipt 88) (mHo : inAccMem a.owner 88)
    (avR : CpiBufAuto.Avoids a.receipt 240 F) (avO : CpiBufAuto.Avoids a.owner 88 F) :
    RecFactsV a burn curSh s v := by
  obtain ⟨o1, o2, o3, o4, o5, o6, o7⟩ := rec_offs
  have om : PvRecOff.magic.toNat = 0 := by decide
  have e8 : (8 : UInt64).toNat = 8 := rfl
  have e4 : (4 : UInt64).toNat = 4 := rfl
  have e88 : (88 : UInt64).toNat = 88 := rfl
  have e240 : (240 : UInt64).toNat = 240 := rfl
  have sh : v.readU64 (AccountView.dataPtr a.receipt + PvRecOff.shares) =
      u.readU64 (AccountView.dataPtr a.receipt + PvRecOff.shares) :=
    CpiBufAuto.readU64_outside_writes f (CpiBufAuto.inAccMem_sub mR (off := PvRecOff.shares) (w := 8) (by omega))
      (av_data mHr mR avR (by omega))
  have mg : v.readU32 (AccountView.dataPtr a.receipt + PvRecOff.magic) =
      u.readU32 (AccountView.dataPtr a.receipt + PvRecOff.magic) :=
    CpiBufAuto.readU32_outside_writes f (CpiBufAuto.inAccMem_sub mR (off := PvRecOff.magic) (w := 4) (by omega))
      (av_data mHr mR avR (by omega))
  have lo : v.readU64 (a.owner + ABI.accLamportsOffset) = u.readU64 (a.owner + ABI.accLamportsOffset) :=
    CpiBufAuto.readU64_outside_writes f (CpiBufAuto.inAccMem_hdr_lamports mHo)
      (avoid_sub mHo avO (by decide))
  have lr : v.readU64 (a.receipt + ABI.accLamportsOffset) = u.readU64 (a.receipt + ABI.accLamportsOffset) :=
    CpiBufAuto.readU64_outside_writes f (CpiBufAuto.inAccMem_hdr_lamports mHr)
      (avoid_sub mHr (av_sub avR (by omega) (by omega)) (by decide))
  unfold RecFactsV at rf ⊢
  rw [sh, mg, lo, lr]
  exact rf

theorem foot_frame {s u : SvmState} {W : Ptr → Prop} (f : MemStackOr s u W) {accs : List AccountView}
    (mem : ∀ x ∈ accs, inAccMem x 88) (av : ∀ x ∈ accs, CpiBufAuto.Avoids x 88 W) {x : Ptr}
    (h : CpiFoot u accs x) : CpiFoot s accs x := by
  obtain ⟨y, hy, h1, h2⟩ := h
  refine ⟨y, hy, h1, ?_⟩
  rw [← CpiBufAuto.readU64_outside_writes f (CpiBufAuto.inAccMem_hdr_dataLen (mem y hy))
    (avoid_sub (mem y hy) (av y hy) (by decide))]
  exact h2

/-- The payout of the flat withdrawal: `floor (burn * capital / totalShares)`. -/
def payoutOf (a : Accs) (ix : LeanSVM.ByteSlice) (s : SvmState) : UInt64 :=
  UInt64.ofNat (floorMulDiv (s.readU64 (ix.ptr + 1)).toNat (capOf a s).toNat
    (s.readU64 (AccountView.dataPtr a.vault + PvOff.totalShares)).toNat)

/-- The token-balance words of the destination and the DEX vault: in account memory and untouched by the prefix. -/
structure BalHyps (a : Accs) : Prop where
  mDest : inAccMem (AccountView.dataPtr a.destTok + SPL_TOKEN_AMOUNT_OFF) 8
  mDexV : inAccMem (AccountView.dataPtr a.dexVault + SPL_TOKEN_AMOUNT_OFF) 8
  avDest : CpiBufAuto.Avoids (AccountView.dataPtr a.destTok + SPL_TOKEN_AMOUNT_OFF) 8 (Wall a)
  avDexV : CpiBufAuto.Avoids (AccountView.dataPtr a.dexVault + SPL_TOKEN_AMOUNT_OFF) 8 (Wall a)

/-- The premises of the Core `WithdrawCollateral` payment, stated at the caller state `s`. -/
structure PayHyps (a : Accs) (ix : LeanSVM.ByteSlice) (s : SvmState) : Prop where
  mem : ∀ x ∈ Hdrs a, inAccMem x 88
  slots : ∀ x ∈ Seven a, CallerAccount s x
  mems : CpiMemH a (s.readU8 (AccountView.dataPtr a.vault + PvOff.pdaBump)) s
  callerLen : s.callerProgramId.length = 32
  noBase : s.cpiBaselineMem = none
  avW : ∀ x ∈ Hdrs a, CpiBufAuto.Avoids x 88 (Wall a)
  avF : ∀ x, CpiFoot s (Seven a) x → ¬ inSpan a.receipt 240 x ∧ ¬ inSpan a.owner 88 x ∧
    ¬ inSpan (AccountView.dataPtr a.vault) PvOff.size x

/-- Core's payment contract, stable under any prefix-permitted memory (`Wall a`) and stack (`136`-byte) changes. -/
def PayContract (a : Accs) (ix : LeanSVM.ByteSlice) (s : SvmState) : Prop :=
  ∀ P, MemStackOr s P (Wall a) → Plain s P → StackStep s P 136 →
    CoreVaultWithdrawPaymentContract P a.percProg a.dex a.vaultPfl a.vaultAuthPda a.destTok a.mint a.dexVault
      a.tokProg (payoutOf a ix s)

/-- The post-state facts of the flat withdrawal inside footprint `F`, including exact non-wrapping natural-number
    token balance transfers (`destTok + payout`, `dexVault - payout`). -/
def WithdrawPost (a : Accs) (ix : LeanSVM.ByteSlice) (s v : SvmState) (F : Ptr → Prop) : Prop :=
  MemStackOr s v F ∧
  v.readU64 (AccountView.dataPtr a.vault + PvOff.totalShares) =
    s.readU64 (AccountView.dataPtr a.vault + PvOff.totalShares) - s.readU64 (ix.ptr + 1) ∧
  v.readU64 (AccountView.dataPtr a.vault + PvOff.totalPendingShares) =
    s.readU64 (AccountView.dataPtr a.vault + PvOff.totalPendingShares) -
      (if s.readU64 (ix.ptr + 1) ≥ s.readU64 (AccountView.dataPtr a.receipt + PvRecOff.pendingWithdrawShares)
        then s.readU64 (AccountView.dataPtr a.receipt + PvRecOff.pendingWithdrawShares)
        else s.readU64 (ix.ptr + 1)) ∧
  RecFactsV a (s.readU64 (ix.ptr + 1)) (s.readU64 (AccountView.dataPtr a.receipt + PvRecOff.shares)) s v ∧
  splBalance v a.destTok = splBalance s a.destTok + payoutOf a ix s ∧
  splBalance v a.dexVault = splBalance s a.dexVault - payoutOf a ix s ∧
  (splBalance v a.destTok).toNat = (splBalance s a.destTok).toNat + (payoutOf a ix s).toNat ∧
  (splBalance v a.dexVault).toNat + (payoutOf a ix s).toNat = (splBalance s a.dexVault).toNat

theorem payoutOf_toNat (a : Accs) (ix : LeanSVM.ByteSlice) (s : SvmState) (h : B1Hyp a ix (capOf a s) s) :
    (payoutOf a ix s).toNat = floorMulDiv (s.readU64 (ix.ptr + 1)).toNat (capOf a s).toNat
      (s.readU64 (AccountView.dataPtr a.vault + PvOff.totalShares)).toNat := by
  have hb' := h.hb
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hb'
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := hb'
  have le : (s.readU64 (ix.ptr + 1)).toNat ≤ (s.readU64 (AccountView.dataPtr a.vault + PvOff.totalShares)).toNat :=
    UInt64.le_iff_toNat_le.mp (UInt64.le_trans h2 h3)
  have bd := Nat.lt_of_le_of_lt (floorMulDiv_le_right (s.readU64 (ix.ptr + 1)).toNat (capOf a s).toNat _ le)
    (UInt64.toNat_lt (capOf a s))
  unfold payoutOf
  rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt bd]

theorem handleWithdrawVault_flat_pos_exists (input : Ptr) (a : Accs) (ix : LeanSVM.ByteSlice) (progId : Ptr)
    (s : SvmState) (hdr : Hdr input a ix progId s) (room : StackRoom s 2000) (align : s.stackSp.toNat % 8 = 0)
    (lay : Lay a ix) (nh : NavHyp a ix s.slot s) (fh : FreshHyp a s) (h : B1Hyp a ix (capOf a s) s)
    (hpos : 0 < (payoutOf a ix s).toNat) (BH : BalHyps a) (PH : PayHyps a ix s) (C : PayContract a ix s) :
    ∃ v, handleWithdrawVault input s = .ok () v ∧
      WithdrawPost a ix s v (fun x => Wall a x ∨ CpiFoot s (Seven a) x) := by
  have pt := payoutOf_toNat a ix s h
  refine handleWithdrawVault_flat_cps input a ix progId s hdr (room.mono (by omega)) align lay nh fh h
    (P := fun v => WithdrawPost a ix s v (fun x => Wall a x ∨ CpiFoot s (Seven a) x)) fun r u hr pc hp => ?_
  have hrp : r = payoutOf a ix s := UInt64.toNat_inj.mp (hr.trans pt.symm)
  subst hrp
  have rpos : payoutOf a ix s > 0 := by
    refine UInt64.lt_iff_toNat_lt.mpr ?_
    have e0 : (0 : UInt64).toNat = 0 := rfl
    omega
  obtain ⟨m0, sp0, e0⟩ := pc.plain
  have c1 : u.callerProgramId = s.callerProgramId := by rw [e0]
  have c2 : u.callerSlotPrivileges = s.callerSlotPrivileges := by rw [e0]
  have c3 : u.cpiBaselineMem = s.cpiBaselineMem := by rw [e0]
  have roomU : StackRoom u 1300 := pc.step.room_after (room.mono (by omega))
  have slotsU : ∀ x ∈ Seven a, CallerAccount u x := fun x hx => by
    have := PH.slots x hx
    unfold CallerAccount at this ⊢
    rw [c2]
    exact this
  have avBump : CpiBufAuto.Avoids (AccountView.dataPtr a.vault + PvOff.pdaBump) 1 (Wall a) := by
    obtain ⟨-, mV, mR, mHr, mHo, -, -, -, -, -, -, dVR, dVO, -⟩ := lay
    obtain ⟨n1, n2, n3, n4, n5, n6, n7, n8, n9, n10, n11, n12⟩ := vnums
    have o4 : PvOff.pdaBump.toNat = 4 := by decide
    have o5 : PvOff.pdaBump.toNat + 1 ≤ PvOff.size.toNat := by decide
    avoid_tac
  have bumpEq : u.readU8 (AccountView.dataPtr a.vault + PvOff.pdaBump) =
      s.readU8 (AccountView.dataPtr a.vault + PvOff.pdaBump) :=
    CpiBufAuto.readU8_outside_writes pc.frame (inAccMem_sub lay.mV (off := PvOff.pdaBump) (w := 1) (by decide))
      avBump
  have HU : CpiMemH a (u.readU8 (AccountView.dataPtr a.vault + PvOff.pdaBump)) u := by
    rw [bumpEq]
    exact PH.mems.frame pc.frame pc.plain PH.mem PH.avW
  have sub56 : ∀ P : SvmState, P.stackSp = u.stackSp - 56 → StackStep u P 56 := fun P sp => by
    have e56 : (56 : UInt64).toNat = 56 := rfl
    have hs : (u.stackSp - 56).toNat = u.stackSp.toNat - 56 :=
      u64_sub_toNat_noWrap (a := u.stackSp) (b := 56) (by
        have h1 := roomU.1
        omega)
    unfold StackStep
    rw [sp, hs]
    have h1 := roomU.1
    omega
  have avFu : ∀ x, CpiFoot u (Seven a) x → ¬ inSpan a.receipt 240 x ∧ ¬ inSpan a.owner 88 x ∧
      ¬ inSpan (AccountView.dataPtr a.vault) PvOff.size x := fun x hx =>
    PH.avF x (foot_frame pc.frame (fun y hy => PH.mem y (List.mem_append_left _ hy))
      (fun y hy => PH.avW y (List.mem_append_left _ hy)) hx)
  have avR : CpiBufAuto.Avoids a.receipt 240 (CpiFoot u (Seven a)) := fun x hx hw => (avFu x hw).1 hx
  have avO : CpiBufAuto.Avoids a.owner 88 (CpiFoot u (Seven a)) := fun x hx hw => (avFu x hw).2.1 hx
  have avV : CpiBufAuto.Avoids (AccountView.dataPtr a.vault) PvOff.size (CpiFoot u (Seven a)) :=
    fun x hx hw => (avFu x hw).2.2 hx
  obtain ⟨v, hv, b1, b2, b1nw, b2nw, ft⟩ := hwCpi_run a (payoutOf a ix s) 0 u rpos roomU PH.mem lay.mV slotsU HU
    (by
      rw [c1]
      exact PH.callerLen) (by
      rw [c3]
      exact PH.noBase) (fun P f pl sp => by
      have f1 : MemStackOr s P (Wall a) := (pc.frame.trans f).weaken fun x hx => hx.elim id False.elim
      have st : StackStep s P (80 + 56) := pc.step.trans (sub56 P sp)
      exact C P f1 (pc.plain.trans pl) st)
  have bd : splBalance u a.destTok = splBalance s a.destTok :=
    CpiBufAuto.readU64_outside_writes pc.frame BH.mDest BH.avDest
  have bv : splBalance u a.dexVault = splBalance s a.dexVault :=
    CpiBufAuto.readU64_outside_writes pc.frame BH.mDexV BH.avDexV
  have h1nw : (splBalance s a.destTok).toNat + (payoutOf a ix s).toNat < 2 ^ 64 := by
    rw [← bd]
    exact b1nw
  have h2nw : (payoutOf a ix s).toNat ≤ (splBalance s a.dexVault).toNat := by
    rw [← bv]
    exact b2nw
  have wV : ∀ {off len : UInt64}, off.toNat + len.toNat ≤ PvOff.size.toNat →
      CpiBufAuto.Avoids (AccountView.dataPtr a.vault + off) len (CpiFoot u (Seven a)) := fun {off len} ho => by
    have a2 := lay.mV.add_toNat (off := off) (by omega)
    exact av_sub avV (by omega) (by omega)
  refine ⟨v, hv, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · refine (pc.frame.trans ft).weaken fun x hx => hx.elim Or.inl fun hf => Or.inr ?_
    exact foot_frame pc.frame (fun y hy => PH.mem y (List.mem_append_left _ hy))
      (fun y hy => PH.avW y (List.mem_append_left _ hy)) hf
  · rw [CpiBufAuto.readU64_outside_writes ft (CpiBufAuto.inAccMem_sub lay.mV (off := PvOff.totalShares) (w := 8)
      (by decide)) (wV (by decide))]
    exact pc.tot
  · rw [CpiBufAuto.readU64_outside_writes ft (CpiBufAuto.inAccMem_sub lay.mV (off := PvOff.totalPendingShares)
      (w := 8) (by decide)) (wV (by decide))]
    exact hp
  · exact RecFactsV.frame pc.rcf ft lay.mR lay.mHr lay.mHo avR avO
  · rw [b1, bd]
  · rw [b2, bv]
  · rw [b1, bd, UInt64.toNat_add, Nat.mod_eq_of_lt h1nw]
  · rw [b2, bv, UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr h2nw), Nat.sub_add_cancel h2nw]

/-- Forward existence of the flat `PercolatorVault.handleWithdrawVault` for both zero and positive payouts:
    a zero payout needs no Core call, and a positive payout runs the PDA-signed 7-account Core
    `WithdrawCollateral` CPI and the post-CPI exit gate, reading back exact non-wrapping natural-number
    token balance transfers from caller memory after committed CPI writeback.
    Scope: exactly 11 accounts (no trailing markets), all 8 portfolio legs inactive, `withdrawDelaySlots = 0`,
    read-level header/layout premises (`Hdr`, `Lay`), and positive payouts conditional on `PayHyps` and
    `PayContract`. Does not derive premises from `ValidSerializedInput`, dispatch through the entrypoint,
    instantiate the linked Core contract, or lift through `commitTx`. -/
theorem handleWithdrawVault_flat_exists (input : Ptr) (a : Accs) (ix : LeanSVM.ByteSlice) (progId : Ptr)
    (s : SvmState) (hdr : Hdr input a ix progId s) (room : StackRoom s 2000) (align : s.stackSp.toNat % 8 = 0)
    (lay : Lay a ix) (nh : NavHyp a ix s.slot s) (fh : FreshHyp a s) (h : B1Hyp a ix (capOf a s) s)
    (BH : BalHyps a) (PH : 0 < (payoutOf a ix s).toNat → PayHyps a ix s)
    (C : 0 < (payoutOf a ix s).toNat → PayContract a ix s) :
    ∃ v, handleWithdrawVault input s = .ok () v ∧
      WithdrawPost a ix s v (fun x => Wall a x ∨ CpiFoot s (Seven a) x) := by
  by_cases hz : (payoutOf a ix s).toNat = 0
  · have pt := payoutOf_toNat a ix s h
    obtain ⟨v, hv, fr, t1, t2, rf⟩ := handleWithdrawVault_flat_zero_exists input a ix progId s hdr
      (room.mono (by omega)) align lay nh fh h (Or.inr (pt.symm.trans hz))
    have p0 : payoutOf a ix s = 0 := UInt64.toNat_inj.mp hz
    have bd : splBalance v a.destTok = splBalance s a.destTok :=
      CpiBufAuto.readU64_outside_writes fr BH.mDest BH.avDest
    have bv : splBalance v a.dexVault = splBalance s a.dexVault :=
      CpiBufAuto.readU64_outside_writes fr BH.mDexV BH.avDexV
    refine ⟨v, hv, fr.weaken fun x hx => Or.inl hx, t1, t2, rf, ?_, ?_, ?_, ?_⟩
    · rw [bd, p0, UInt64.add_zero]
    · rw [bv, p0, UInt64.sub_zero]
    · rw [bd, hz, Nat.add_zero]
    · rw [bv, hz, Nat.add_zero]
  · exact handleWithdrawVault_flat_pos_exists input a ix progId s hdr room align lay nh fh h
      (Nat.pos_of_ne_zero hz) BH (PH (Nat.pos_of_ne_zero hz)) (C (Nat.pos_of_ne_zero hz))

end Percolator.Verify.TypedVaultWithdrawFinal

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedVaultWithdrawFinal."
