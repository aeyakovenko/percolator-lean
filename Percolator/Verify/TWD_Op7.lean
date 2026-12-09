import Percolator.Verify.TypedWindDownAndLiveness
import Percolator.Verify.Liveness

namespace Percolator.Verify.TypedWindDownAndLiveness

open LeanSVM LeanSVM.Verify
open LeanSVM.Verify.ChainLiveness (txAccSpecs_all_nonDup_of_nodup serializeTx_slot_accIsWritable)
open Percolator.TypedAccounts
open LeanSVM.Verify.DoStep LeanSVM.Verify.MathSpecs LeanSVM.Verify.SplTokenSpecs
open LeanSVM.Verify.ChainLiveness
open Percolator.Verify.Liveness (tokenTransferCheckedSigned_succeeds)

section Op7Steps

theorem op7_ld64 {β : Type} {p o : UInt64} {f : UInt64 → SolanaM β} {b : β} {s s' : SvmState}
    (hf : f (s.readU64 (p + o)) s = .ok b s') : (loadU64 p o >>= f) s = .ok b s' :=
  bind_step ((loadU64_ok_iff ..).mpr ⟨rfl, rfl⟩) hf

theorem op7_ld8 {β : Type} {p o : UInt64} {f : UInt8 → SolanaM β} {b : β} {s s' : SvmState}
    (hf : f (s.readU8 (p + o)) s = .ok b s') : (loadU8 p o >>= f) s = .ok b s' :=
  bind_step ((loadU8_ok_iff ..).mpr ⟨rfl, rfl⟩) hf

theorem op7_st64 {β : Type} {p o v : UInt64} {f : Unit → SolanaM β} {b : β} {s s' : SvmState}
    (hf : f () (s.writeU64 (p + o) v) = .ok b s') : (storeU64 p o v >>= f) s = .ok b s' :=
  bind_step ((storeU64_ok_iff ..).mpr rfl) hf

theorem op7_req {β : Type} {c : Bool} {e : UInt64} {f : Unit → SolanaM β} {b : β} {s s' : SvmState}
    (hc : c = true) (hf : f () s = .ok b s') : (SolanaM.require c e >>= f) s = .ok b s' :=
  bind_step (guard hc) hf

/-- An all-flat portfolio passes the Op 7 freshness loop without touching state. -/
theorem op7_flatLoop (p ctx slot : UInt64) (rl : Bool) (s : SvmState)
    (flat : ∀ j : UInt64, j.toNat < 8 →
      (Leg.read s (Core.Kernels.legPtrAt p j)).active = 0 ∨
      (Leg.read s (Core.Kernels.legPtrAt p j)).side = SIDE_FLAT) :
    ∀ (k : Nat) (idx : UInt64), idx.toNat + k = 8 →
      Core.Kernels.checkAllLegsFreshLoop p ctx slot idx rl s = .ok () s := by
  intro k
  induction k with
  | zero =>
    intro idx hk
    have hGe : idx ≥ MAX_LEGS := UInt64.le_iff_toNat_le.mpr (by change 8 ≤ idx.toNat; omega)
    unfold Core.Kernels.checkAllLegsFreshLoop
    simp only [hGe, ↓reduceDIte]
    rfl
  | succ k ih =>
    intro idx hk
    have hLt : idx.toNat < 8 := by omega
    have hNotGe : ¬ idx ≥ MAX_LEGS := fun h => by
      have := UInt64.le_iff_toNat_le.mp h
      change 8 ≤ idx.toNat at this
      omega
    have hAdd : (idx + 1).toNat = idx.toNat + 1 :=
      u64_add_toNat_noWrap (by change idx.toNat + 1 < 2 ^ 64; omega)
    have next := ih (idx + 1) (by omega)
    unfold Core.Kernels.checkAllLegsFreshLoop
    simp only [hNotGe, ↓reduceDIte]
    refine bind_step ((Leg.get_active_ok_iff ..).mpr ⟨rfl, rfl⟩) ?_
    rcases flat idx hLt with h | h
    · rw [h]
      simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
      exact bind_step ((pure_ok_iff ..).mpr ⟨rfl, rfl⟩) next
    · by_cases hA : ((Leg.read s (Core.Kernels.legPtrAt p idx)).active != 0) = true
      · rw [ite_eq_left hA]
        refine bind_step ((Leg.get_side_ok_iff ..).mpr ⟨rfl, rfl⟩) ?_
        rw [h]
        simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
        exact bind_step ((pure_ok_iff ..).mpr ⟨rfl, rfl⟩) next
      · rw [ite_eq_right hA]
        exact bind_step ((pure_ok_iff ..).mpr ⟨rfl, rfl⟩) next

theorem op7_clock (s : SvmState) (hSpLo : 48 ≤ s.stackSp.toNat)
    (hSpHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat) (hAlign : s.stackSp.toNat % 8 = 0) :
    ∃ s', Core.Kernels.getClockSlot s = .ok s.slot s' ∧
      s'.stackSp = s.stackSp - 40 ∧ s'.cpiHandler = s.cpiHandler ∧
      s'.callerProgramId = s.callerProgramId ∧ s'.txDataAllocated = s.txDataAllocated ∧
      (∀ x : UInt64, STACK_MEM_HI.toNat ≤ x.toNat → s'.mem x = s.mem x) := by
  have hAcc : s.stackSp.toNat < ACC_MEM_LO.toNat := by
    have : STACK_MEM_HI.toNat < ACC_MEM_LO.toNat := by decide
    omega
  obtain ⟨s', hr⟩ : ∃ s', getClockSlotWithErr Err.invalidAccountData s = .ok s.slot s' :=
    ⟨_, (getClockSlotWithErr_ok_iff _ _ _ _ (by omega) hAcc hAlign).mpr ⟨rfl, rfl⟩⟩
  obtain ⟨_, _, hSp, hH, hC, hOut⟩ := getClockSlotWithErr_ok_spec (by omega) hAcc hAlign hr
  have h40 : (40 : UInt64).toNat = 40 := rfl
  have hSub : (s.stackSp - 40).toNat = s.stackSp.toNat - 40 := u64_sub_toNat_noWrap (by omega)
  refine ⟨s', ?_, hSp, hH, hC, ?_, fun x hx => hOut x (fun hin => ?_)⟩
  · simpa only [Core.Kernels.getClockSlot, getClockSlotWithErr, getClock, loadU64, u64_add_0] using hr
  · obtain ⟨_, hs'⟩ := (getClockSlotWithErr_ok_iff _ _ _ _ (by omega) hAcc hAlign).mp hr
    rw [hs']; rfl
  · unfold inSpan at hin
    rw [hSub, h40] at hin
    omega

theorem op7_legPtr_toNat (p j : UInt64) (hp : p.toNat + 976 ≤ 2 ^ 64) (hj : j.toNat < 8) :
    (Core.Kernels.legPtrAt p j).toNat = p.toNat + 144 + j.toNat * 104 := by
  change (p + PflOff.headerSize + j * PflOff.legStride).toNat = _
  have hHS : PflOff.headerSize.toNat = 144 := rfl
  have hLS : PflOff.legStride.toNat = 104 := rfl
  have hMul : (j * PflOff.legStride).toNat = j.toNat * 104 := by
    rw [UInt64.toNat_mul, hLS, Nat.mod_eq_of_lt (by omega)]
  rw [u64_add_toNat_noWrap (by rw [u64_add_toNat_noWrap (by omega), hHS, hMul]; omega),
    u64_add_toNat_noWrap (by omega), hHS, hMul]

theorem op7_checkOwnedMagic {acc : AccountView} {progId : Ptr} {exactLen : UInt64} {magic : UInt32}
    {err : UInt64} {s : SvmState}
    (hO : accOwner s acc = readPubkey s progId)
    (hL : s.readU64 (acc + ABI.accDataLenOffset) = exactLen)
    (hM : s.readU32 (AccountView.dataPtr acc + 0) = magic) :
    checkOwnedMagic acc progId exactLen magic err s = .ok () s := by
  unfold checkOwnedMagic checkOwned checkMagic AccountView.dataLen AccountView.readDataU32
  refine bind_step (bind_step ((requireKeyEq_ok_iff ..).mpr ⟨hO, rfl⟩)
    (bind_step ((rawLoadU64_ok_iff ..).mpr ⟨rfl, rfl⟩) (guard (beq_iff_eq.mpr hL)))) ?_
  have read : rawLoadU32 (acc + (ABI.accDataOffset + 0)) s = .ok magic s := by
    apply (rawLoadU32_ok_iff ..).mpr
    exact ⟨by simpa only [u64_add_0, AccountView.dataPtr] using hM.symm, rfl⟩
  exact bind_step read (guard (beq_iff_eq.mpr rfl))

theorem op7_checkDexVault {dData : Ptr} {mint vaultPda tokProg : AccountView} {s : SvmState}
    (hT : s.mem tokProg = ABI.nonDupMarker) (hM : s.mem mint = ABI.nonDupMarker)
    (hV : s.mem vaultPda = ABI.nonDupMarker) (hTok : accKey s tokProg = splTokenProgId)
    (hMint : accKey s mint = readPubkey s (dData + DexOff.quoteMint))
    (hVault : accKey s vaultPda = readPubkey s (dData + DexOff.vaultPda)) :
    Core.Kernels.checkDexVaultAndMint dData mint vaultPda tokProg s = .ok () s := by
  unfold Core.Kernels.checkDexVaultAndMint
  exact bind_step ((AccountView.requireNonDup_ok_iff ..).mpr ⟨hT, rfl⟩)
    (bind_step ((AccountView.requireNonDup_ok_iff ..).mpr ⟨hM, rfl⟩)
    (bind_step ((AccountView.requireNonDup_ok_iff ..).mpr ⟨hV, rfl⟩)
    (bind_step ((prog_checkTokenProg_ok_iff _ _ _).mpr ⟨hTok, rfl⟩)
    (bind_step ((requireKeyEq_ok_iff ..).mpr ⟨hMint, rfl⟩) ((requireKeyEq_ok_iff ..).mpr ⟨hVault, rfl⟩)))))

theorem op7_readU32_of_eqHi {s1 s2 : SvmState} {lo p : UInt64}
    (hEq : ∀ x : UInt64, lo.toNat ≤ x.toNat → s2.mem x = s1.mem x)
    (hpLo : lo.toNat ≤ p.toNat) (hpNW : p.toNat + 4 ≤ 2 ^ 64) : s2.readU32 p = s1.readU32 p :=
  readU32_eq_of_mem_eq_outside hpNW (fun x hx => hEq x (Nat.le_of_not_lt hx)) (fun x hx => by unfold inSpan at hx; omega)

theorem op7_readU64_of_eqHi {s1 s2 : SvmState} {lo p : UInt64}
    (hEq : ∀ x : UInt64, lo.toNat ≤ x.toNat → s2.mem x = s1.mem x)
    (hpLo : lo.toNat ≤ p.toNat) (hpNW : p.toNat + 8 ≤ 2 ^ 64) : s2.readU64 p = s1.readU64 p :=
  readU64_eq_of_mem_eq_outside hpNW (fun x hx => hEq x (Nat.le_of_not_lt hx)) (fun x hx => by unfold inSpan at hx; omega)

theorem op7_readPubkey_of_eqHi {s1 s2 : SvmState} {lo p : UInt64}
    (hEq : ∀ x : UInt64, lo.toNat ≤ x.toNat → s2.mem x = s1.mem x)
    (hpLo : lo.toNat ≤ p.toNat) (hpNW : p.toNat + 32 ≤ 2 ^ 64) : readPubkey s2 p = readPubkey s1 p :=
  readPubkey_eq_of_mem_eq_outside hpNW (fun x hx => hEq x (Nat.le_of_not_lt hx)) (fun x hx => by unfold inSpan at hx; omega)

/-- State-level Core Op 7 liveness on flat portfolios. -/
theorem op7_core_withdraw_flat
    {input : Ptr} {dex pfl owner destTok mint vaultPda tokProg : AccountView}
    {ix : LeanSVM.ByteSlice} {progId : Ptr} {amount : UInt64}
    {trailStart : Ptr} {s : SvmState}
    (hParse      : parseStrict7Trail input PErr.aliasedAccounts s =
                     .ok (dex, pfl, owner, destTok, mint, vaultPda, tokProg, trailStart, 0, ix, progId) s)
    (hCpi        : s.cpiHandler = defaultCpiHandler)
    (hSpLo       : 1024 ≤ s.stackSp.toNat) (hSpHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (hTxAlloc    : s.txDataAllocated ≤ MAX_TX_DATA_ALLOC) (hCallerL : s.callerProgramId.length = 32)
    (hInputHi    : STACK_MEM_HI.toNat ≤ input.toNat) (hInputNW : input.toNat + 8 ≤ 2 ^ 64)
    (hPidHi      : STACK_MEM_HI.toNat ≤ progId.toNat) (hPidNW : progId.toNat + 32 ≤ 2 ^ 64)
    (hDexHi      : STACK_MEM_HI.toNat ≤ dex.toNat) (hDexNW : dex.toNat + 88 + DexOff.size.toNat ≤ 2 ^ 64)
    (hPflHi      : STACK_MEM_HI.toNat ≤ pfl.toNat) (hPflNW : pfl.toNat + 88 + PflOff.size.toNat ≤ 2 ^ 64)
    (hTokHi      : STACK_MEM_HI.toNat ≤ tokProg.toNat) (hTokNW : tokProg.toNat + 88 < 2 ^ 64)
    (hVaultHi    : STACK_MEM_HI.toNat ≤ vaultPda.toNat) (hVaultNW : vaultPda.toNat + 88 + 165 < 2 ^ 64)
    (hMintHi     : STACK_MEM_HI.toNat ≤ mint.toNat) (hMintNW : mint.toNat + 88 + 82 < 2 ^ 64)
    (hDestHi     : STACK_MEM_HI.toNat ≤ destTok.toNat) (hDestNW : destTok.toNat + 88 + 165 < 2 ^ 64)
    (hDisjDP     : spansDisjoint dex (88 + DexOff.size) pfl (88 + PflOff.size))
    (hDisjDV     : spansDisjoint dex (88 + DexOff.size) vaultPda (88 + 165))
    (hDisjDM     : spansDisjoint dex (88 + DexOff.size) mint (88 + 82))
    (hDisjDD     : spansDisjoint dex (88 + DexOff.size) destTok (88 + 165))
    (hDisjDT     : spansDisjoint dex (88 + DexOff.size) tokProg 88)
    (hDisjPV     : spansDisjoint pfl (88 + PflOff.size) vaultPda (88 + 165))
    (hDisjPM     : spansDisjoint pfl (88 + PflOff.size) mint (88 + 82))
    (hDisjPD     : spansDisjoint pfl (88 + PflOff.size) destTok (88 + 165))
    (hDisjPT     : spansDisjoint pfl (88 + PflOff.size) tokProg 88)
    (hDisjVD     : spansDisjoint (AccountView.dataPtr vaultPda + 64) 8 (AccountView.dataPtr destTok + 64) 8)
    (hIxLen      : ix.len ≥ 9) (hAmtLoad : s.readU64 (ix.ptr + 1) = amount) (hAmtPos : amount > 0)
    (hOwnerSig   : s.mem (owner + ABI.accIsSignerOffset) ≠ 0)
    (hDexWr      : s.mem (dex + ABI.accIsWritableOffset) ≠ 0) (hPflWr : s.mem (pfl + ABI.accIsWritableOffset) ≠ 0)
    (hVaultWr    : s.mem (vaultPda + ABI.accIsWritableOffset) ≠ 0) (hDestWr : s.mem (destTok + ABI.accIsWritableOffset) ≠ 0)
    (hDexOwn     : accOwner s dex = readPubkey s progId) (hDexLen : s.readU64 (dex + ABI.accDataLenOffset) = DexOff.size)
    (hDexMagic   : s.readU32 (AccountView.dataPtr dex + DexOff.magic) = MAGIC_DEX)
    (hPflOwn     : accOwner s pfl = readPubkey s progId) (hPflLen : s.readU64 (pfl + ABI.accDataLenOffset) = PflOff.size)
    (hPflMagic   : s.readU32 (AccountView.dataPtr pfl + PflOff.magic) = MAGIC_PORTFOLIO)
    (hPflDex     : accKey s dex = readPubkey s (AccountView.dataPtr pfl + PflOff.dex))
    (hPflOwner   : accKey s owner = readPubkey s (AccountView.dataPtr pfl + PflOff.owner))
    (hTokND      : s.mem tokProg = ABI.nonDupMarker) (hMintND : s.mem mint = ABI.nonDupMarker) (hVaultND : s.mem vaultPda = ABI.nonDupMarker)
    (hTokId      : accKey s tokProg = splTokenProgId)
    (hDexMint    : accKey s mint = readPubkey s (AccountView.dataPtr dex + DexOff.quoteMint))
    (hDexVault   : accKey s vaultPda = readPubkey s (AccountView.dataPtr dex + DexOff.vaultPda))
    (hDestNeV    : accKey s destTok ≠ accKey s vaultPda) (hMintNeD : accKey s mint ≠ accKey s destTok)
    (hSpAlign    : s.stackSp.toNat % 8 = 0)
    (hFlat       : ∀ j : UInt64, j.toNat < 8 →
                     s.mem (Core.Kernels.legPtrAt (AccountView.dataPtr pfl) j + LegOff.active) = 0 ∨
                     s.mem (Core.Kernels.legPtrAt (AccountView.dataPtr pfl) j + LegOff.side) = SIDE_FLAT)
    (hCapGe      : amount.toNat ≤ (s.readU64 (AccountView.dataPtr pfl + PflOff.capital)).toNat)
    (hNoOvTot    : ((s.readU64 (AccountView.dataPtr pfl + PflOff.capital)).toNat - amount.toNat) +
                     (s.readU64 (AccountView.dataPtr pfl + PflOff.totalLockedMm)).toNat < 2 ^ 64)
    (hImOk       : (s.readU64 (AccountView.dataPtr pfl + PflOff.totalIm)).toNat ≤
                     ((s.readU64 (AccountView.dataPtr pfl + PflOff.capital)).toNat - amount.toNat) +
                     (s.readU64 (AccountView.dataPtr pfl + PflOff.totalLockedMm)).toNat)
    (hTotCapGe   : amount.toNat ≤ (s.readU64 (AccountView.dataPtr dex + DexOff.totalCapital)).toNat)
    (hVaultBalGe : amount.toNat ≤ (s.readU64 (AccountView.dataPtr dex + DexOff.vaultBalance)).toNat)
    (hVaultOwn   : accOwner s vaultPda = splTokenProgId) (hMintOwn : accOwner s mint = splTokenProgId) (hDestOwn : accOwner s destTok = splTokenProgId)
    (hVaultSz    : s.readU64 (vaultPda + ABI.accDataLenOffset) = 165) (hMintSz : s.readU64 (mint + ABI.accDataLenOffset) = 82)
    (hDestSz     : s.readU64 (destTok + ABI.accDataLenOffset) = 165)
    (hMintInit   : s.mem (AccountView.dataPtr mint + 45) = 1)
    (hMintDec    : s.mem (AccountView.dataPtr mint + 44) = s.mem (AccountView.dataPtr dex + DexOff.decimals))
    (hVaultSt    : s.mem (AccountView.dataPtr vaultPda + 108) = 1) (hDestSt : s.mem (AccountView.dataPtr destTok + 108) = 1)
    (hVaultMint  : readPubkey s (AccountView.dataPtr vaultPda) = accKey s mint) (hDestMint : readPubkey s (AccountView.dataPtr destTok) = accKey s mint)
    (hVaultNN    : s.readU32 (AccountView.dataPtr vaultPda + 109) = 0) (hDestNN : s.readU32 (AccountView.dataPtr destTok + 109) = 0)
    (hVaultAuth  : readPubkey s (AccountView.dataPtr vaultPda + 32) = accKey s vaultPda)
    (hSplBal     : amount.toNat ≤ (splBalance s vaultPda).toNat) (hSplNoOv : (splBalance s destTok).toNat + amount.toNat < 2 ^ 64)
    (hPda        : pdaDerive (pda3SeedsBytes TAG_DEX_VAULT (accKey s dex)
                     (s.mem (AccountView.dataPtr dex + DexOff.vaultBump))) s.callerProgramId = pubkeyToBytes (accKey s vaultPda))
    (hPdaOffCurve : ConcreteIsOffCurvePda (accKey s vaultPda)) :
    ∃ s',
      Core.VaultOps.handleWithdrawCollateral input s = .ok () s' ∧
      s'.readU64 (AccountView.dataPtr pfl + PflOff.capital) = s.readU64 (AccountView.dataPtr pfl + PflOff.capital) - amount ∧
      s'.readU64 (AccountView.dataPtr dex + DexOff.totalCapital) = s.readU64 (AccountView.dataPtr dex + DexOff.totalCapital) - amount ∧
      s'.readU64 (AccountView.dataPtr dex + DexOff.vaultBalance) = s.readU64 (AccountView.dataPtr dex + DexOff.vaultBalance) - amount ∧
      splBalance s' vaultPda = splBalance s vaultPda - amount ∧
      splBalance s' destTok = splBalance s destTok + amount ∧
      (∀ x : UInt64, STACK_MEM_HI.toNat ≤ x.toNat →
        ¬ inSpan (AccountView.dataPtr pfl + PflOff.capital) 8 x →
        ¬ inSpan (AccountView.dataPtr dex + DexOff.totalCapital) 8 x →
        ¬ inSpan (AccountView.dataPtr dex + DexOff.vaultBalance) 8 x →
        ¬ inSpan (AccountView.dataPtr vaultPda + 64) 8 x →
        ¬ inSpan (AccountView.dataPtr destTok + 64) 8 x → s'.mem x = s.mem x) := by
  have hStackHiN : STACK_MEM_HI.toNat = 0x300000000 := by decide
  have hDexSzN : DexOff.size.toNat = 136 := rfl; have hPflSzN : PflOff.size.toNat = 976 := rfl
  have hDDataN := dataPtr_toNat_of_lt (a := dex) (by omega); have hFDataN := dataPtr_toNat_of_lt (a := pfl) (by omega)
  have hVDataN := dataPtr_toNat_of_lt (a := vaultPda) (by omega); have hMDataN := dataPtr_toNat_of_lt (a := mint) (by omega)
  have hTDataN := dataPtr_toNat_of_lt (a := destTok) (by omega)
  -- Step A: clock slot, `freshCtx`, and the (flat) freshness loop.
  obtain ⟨sClk, hClkOk, hClkSp, hClkCpi, hClkCid, hClkAl, hClkHi⟩ := op7_clock s (by omega) hSpHi hSpAlign
  have hClkSpN : sClk.stackSp.toNat = s.stackSp.toNat - 40 := by rw [hClkSp, u64_sub_toNat_noWrap (by have : (40 : UInt64).toNat = 40 := rfl; omega)]; rfl
  let freshCtx : Ptr := sClk.stackSp - 40
  have hFcNat : freshCtx.toNat = s.stackSp.toNat - 80 := by change (sClk.stackSp - 40).toNat = _; rw [u64_sub_toNat_noWrap (by have : (40 : UInt64).toNat = 40 := rfl; omega), hClkSpN]; rfl
  let sFc0 : SvmState := { sClk with stackSp := freshCtx }
  let sFc1 := sFc0.writeU64 (freshCtx + 0) progId; let sFc2 := sFc1.writeU64 (freshCtx + 8) 0
  let sFc3 := sFc2.writeU64 (freshCtx + 16) 0; let sFc4 := sFc3.writeU64 (freshCtx + 24) 0
  let sFc5 := sFc4.writeU64 (freshCtx + 32) 0
  have hFcOff : ∀ (c : UInt64) (n : Nat), c.toNat = n → n ≤ 40 → (freshCtx + c).toNat = freshCtx.toNat + n := fun c n hc hn => by rw [u64_add_toNat_noWrap (by omega), hc]
  have hFcHiEq : ∀ x, STACK_MEM_HI.toNat ≤ x.toNat → sFc5.mem x = s.mem x := fun x hx => by
    have hOut : ∀ (c : UInt64) (n : Nat), c.toNat = n → n + 8 ≤ 40 → ¬ inSpan (freshCtx + c) 8 x := fun c n hc hn hin => by
      have := hin.2; rw [hFcOff c n hc (by omega)] at this; have : (8 : UInt64).toNat = 8 := rfl; omega
    dsimp only [sFc5, sFc4, sFc3, sFc2, sFc1, sFc0]
    rw [mem_writeU64_outside_span _ _ _ _ (by rw [hFcOff 32 32 rfl (by decide)]; omega) (hOut 32 32 rfl (by decide)),
        mem_writeU64_outside_span _ _ _ _ (by rw [hFcOff 24 24 rfl (by decide)]; omega) (hOut 24 24 rfl (by decide)),
        mem_writeU64_outside_span _ _ _ _ (by rw [hFcOff 16 16 rfl (by decide)]; omega) (hOut 16 16 rfl (by decide)),
        mem_writeU64_outside_span _ _ _ _ (by rw [hFcOff 8  8  rfl (by decide)]; omega) (hOut 8  8  rfl (by decide)),
        mem_writeU64_outside_span _ _ _ _ (by rw [hFcOff 0  0  rfl (by decide)]; omega) (hOut 0  0  rfl (by decide))]
    exact hClkHi x hx
  have hFlatFc : ∀ j : UInt64, j.toNat < 8 →
      (Leg.read sFc5 (Core.Kernels.legPtrAt (AccountView.dataPtr pfl) j)).active = 0 ∨
      (Leg.read sFc5 (Core.Kernels.legPtrAt (AccountView.dataPtr pfl) j)).side = SIDE_FLAT := by
    intro j hj
    have hAddr : ∀ off : UInt64, off.toNat < 104 →
        STACK_MEM_HI.toNat ≤ (Core.Kernels.legPtrAt (AccountView.dataPtr pfl) j + off).toNat := fun off ho => by
      have hLp := op7_legPtr_toNat (AccountView.dataPtr pfl) j (by omega) hj
      rw [u64_add_toNat_noWrap (by omega), hLp]; omega
    rcases hFlat j hj with h | h
    · left; change sFc5.mem (Core.Kernels.legPtrAt (AccountView.dataPtr pfl) j + LegOff.active) = 0
      rw [hFcHiEq _ (hAddr LegOff.active (by decide))]; exact h
    · right; change sFc5.mem (Core.Kernels.legPtrAt (AccountView.dataPtr pfl) j + LegOff.side) = SIDE_FLAT
      rw [hFcHiEq _ (hAddr LegOff.side (by decide))]; exact h
  obtain ⟨sFresh, hFreshOk, hFreshSpLo, hFreshSpHi, hFreshHiEq, hFreshCpi, hFreshCid, hFreshAl⟩ :
      ∃ sF : SvmState,
        Core.Kernels.checkAllLegsFreshLoop (AccountView.dataPtr pfl) freshCtx s.slot 0 true sFc5 = .ok () sF ∧
        512 ≤ sF.stackSp.toNat ∧ sF.stackSp.toNat ≤ freshCtx.toNat ∧
        (∀ x : UInt64, STACK_MEM_HI.toNat ≤ x.toNat → sF.mem x = sFc5.mem x) ∧
        sF.cpiHandler = sFc5.cpiHandler ∧ sF.callerProgramId = sFc5.callerProgramId ∧
        sF.txDataAllocated = sFc5.txDataAllocated :=
    ⟨sFc5, op7_flatLoop _ _ _ _ sFc5 hFlatFc 8 0 rfl, by change 512 ≤ freshCtx.toNat; omega,
      Nat.le_refl _, fun _ _ => rfl, rfl, rfl, rfl⟩
  have hFreshEqS : ∀ x, STACK_MEM_HI.toNat ≤ x.toNat → sFresh.mem x = s.mem x := fun x hx => (hFreshHiEq x hx).trans (hFcHiEq x hx)
  -- Step B: Portfolio & DEX accounting writes:
  let freeCap := s.readU64 (AccountView.dataPtr pfl + PflOff.capital); let remFree := freeCap - amount
  let lockedMm := s.readU64 (AccountView.dataPtr pfl + PflOff.totalLockedMm); let totIm := s.readU64 (AccountView.dataPtr pfl + PflOff.totalIm)
  let totCapDex := s.readU64 (AccountView.dataPtr dex + DexOff.totalCapital); let vBalDex := s.readU64 (AccountView.dataPtr dex + DexOff.vaultBalance)
  have hRdF : ∀ b off : UInt64, STACK_MEM_HI.toNat ≤ b.toNat → b.toNat + off.toNat + 8 ≤ 2 ^ 64 → sFresh.readU64 (b + off) = s.readU64 (b + off) :=
    fun b off hb hnw => op7_readU64_of_eqHi hFreshEqS (by rw [u64_add_toNat_noWrap (by omega)]; omega) (by rw [u64_add_toNat_noWrap (by omega)]; omega)
  have hRemNat : remFree.toNat = freeCap.toNat - amount.toNat := u64_sub_toNat_noWrap hCapGe
  have hTotGeIm : remFree + lockedMm ≥ totIm := UInt64.le_iff_toNat_le.mpr (by rw [u64_add_toNat_noWrap (by rw [hRemNat]; exact hNoOvTot), hRemNat]; exact hImOk)
  let sW1 := sFresh.writeU64 (AccountView.dataPtr pfl + PflOff.capital) remFree
  let sW2 := sW1.writeU64 (AccountView.dataPtr dex + DexOff.totalCapital) (totCapDex - amount)
  let sW3 := sW2.writeU64 (AccountView.dataPtr dex + DexOff.vaultBalance) (vBalDex - amount)
  have hPflCapN : (AccountView.dataPtr pfl + PflOff.capital).toNat = pfl.toNat + 176 := by have : PflOff.capital.toNat = 88 := rfl; rw [u64_add_toNat_noWrap (by omega), hFDataN, this]
  have hDexTCN : (AccountView.dataPtr dex + DexOff.totalCapital).toNat = dex.toNat + 184 := by have : DexOff.totalCapital.toNat = 96 := rfl; rw [u64_add_toNat_noWrap (by omega), hDDataN, this]
  have hDexVBN : (AccountView.dataPtr dex + DexOff.vaultBalance).toNat = dex.toNat + 176 := by have : DexOff.vaultBalance.toNat = 88 := rfl; rw [u64_add_toNat_noWrap (by omega), hDDataN, this]
  have hW3Out : ∀ x, STACK_MEM_HI.toNat ≤ x.toNat → ¬ inSpan (AccountView.dataPtr pfl + PflOff.capital) 8 x →
      ¬ inSpan (AccountView.dataPtr dex + DexOff.totalCapital) 8 x → ¬ inSpan (AccountView.dataPtr dex + DexOff.vaultBalance) 8 x →
      sW3.mem x = s.mem x := fun x hx hnp hnt hnv => by
    dsimp only [sW3, sW2, sW1]; rw [mem_writeU64_outside_span _ _ _ _ (by omega) hnv, mem_writeU64_outside_span _ _ _ _ (by omega) hnt, mem_writeU64_outside_span _ _ _ _ (by omega) hnp]; exact hFreshEqS x hx
  have hDsz : (88 + DexOff.size).toNat = 224 := (by decide)
  have hPsz : (88 + PflOff.size).toNat = 1064 := (by decide)
  have c8 : (8 : UInt64).toNat = 8 := rfl
  have hDexNotPflCap : ∀ x, inSpan dex (88 + DexOff.size) x → ¬ inSpan (AccountView.dataPtr pfl + PflOff.capital) 8 x := fun x hx hin => by
    have := hx.1; have := hx.2; have := hin.1; have := hin.2; rcases hDisjDP with h | h <;> omega
  have hSubTC : Dex.sub_totalCapital (AccountView.dataPtr dex) amount Err.arithmeticOverflow sW1 = .ok (totCapDex - amount) sW2 := by
    have hEq : sW1.readU64 (AccountView.dataPtr dex + DexOff.totalCapital) = totCapDex := readU64_eq_of_memEqRange (by omega) fun x hx => by
      dsimp only [sW1]; rw [mem_writeU64_outside_span _ _ _ _ (by omega) (hDexNotPflCap x ⟨by have := hx.1; omega, by have := hx.2; omega⟩)]; exact hFreshEqS x (by have := hx.1; omega)
    refine (subU64At_ok_iff _ _ _ _ _ _ _).mpr ⟨?_, ?_, ?_, rfl⟩
    · change amount.toNat ≤ (sW1.readU64 (AccountView.dataPtr dex + DexOff.totalCapital)).toNat
      rw [hEq]; exact hTotCapGe
    · change totCapDex - amount = sW1.readU64 (AccountView.dataPtr dex + DexOff.totalCapital) - amount
      rw [hEq]
    · change (totCapDex - amount).toNat = (sW1.readU64 (AccountView.dataPtr dex + DexOff.totalCapital)).toNat - amount.toNat
      rw [hEq]; exact u64_sub_toNat_noWrap hTotCapGe
  have hSubVB : Dex.sub_vaultBalance (AccountView.dataPtr dex) amount Err.arithmeticOverflow sW2 = .ok (vBalDex - amount) sW3 := by
    have hEq : sW2.readU64 (AccountView.dataPtr dex + DexOff.vaultBalance) = vBalDex := readU64_eq_of_memEqRange (by omega) fun x hx => by
      dsimp only [sW2, sW1]; rw [mem_writeU64_outside_span _ _ _ _ (by omega) (inSpan_disjoint_right (by omega) hx),
        mem_writeU64_outside_span _ _ _ _ (by omega) (hDexNotPflCap x ⟨by have := hx.1; omega, by have := hx.2; omega⟩)]; exact hFreshEqS x (by have := hx.1; omega)
    refine (subU64At_ok_iff _ _ _ _ _ _ _).mpr ⟨?_, ?_, ?_, rfl⟩
    · change amount.toNat ≤ (sW2.readU64 (AccountView.dataPtr dex + DexOff.vaultBalance)).toNat
      rw [hEq]; exact hVaultBalGe
    · change vBalDex - amount = sW2.readU64 (AccountView.dataPtr dex + DexOff.vaultBalance) - amount
      rw [hEq]
    · change (vBalDex - amount).toNat = (sW2.readU64 (AccountView.dataPtr dex + DexOff.vaultBalance)).toNat - amount.toNat
      rw [hEq]; exact u64_sub_toNat_noWrap hVaultBalGe
  have hW3EqAcc : ∀ (a : AccountView) (sz : UInt64), STACK_MEM_HI.toNat ≤ a.toNat →
      spansDisjoint dex (88 + DexOff.size) a sz → spansDisjoint pfl (88 + PflOff.size) a sz →
      ∀ x, inSpan a sz x → sW3.mem x = s.mem x := fun a sz ha hd hp x hx =>
    hW3Out x (by have := hx.1; omega) (fun hin => by have := hx.1; have := hx.2; have := hin.1; have := hin.2; rcases hp with h | h <;> omega)
      (fun hin => by have := hx.1; have := hx.2; have := hin.1; have := hin.2; rcases hd with h | h <;> omega)
      (fun hin => by have := hx.1; have := hx.2; have := hin.1; have := hin.2; rcases hd with h | h <;> omega)
  have hW3AccU8 : ∀ (a : AccountView) (sz p : UInt64), STACK_MEM_HI.toNat ≤ a.toNat →
      spansDisjoint dex (88 + DexOff.size) a sz → spansDisjoint pfl (88 + PflOff.size) a sz →
      a.toNat ≤ p.toNat → p.toNat < a.toNat + sz.toNat → sW3.mem p = s.mem p := fun a sz p ha hd hp h1 h2 => hW3EqAcc a sz ha hd hp p ⟨h1, h2⟩
  have hW3AccU32 : ∀ (a : AccountView) (sz p : UInt64), STACK_MEM_HI.toNat ≤ a.toNat →
      spansDisjoint dex (88 + DexOff.size) a sz → spansDisjoint pfl (88 + PflOff.size) a sz →
      a.toNat ≤ p.toNat → p.toNat + 4 ≤ a.toNat + sz.toNat → p.toNat + 4 ≤ 2 ^ 64 → sW3.readU32 p = s.readU32 p := fun a sz p ha hd hp h1 h2 hnw =>
    readU32_eq_of_memEqRange hnw fun x hx => hW3EqAcc a sz ha hd hp x ⟨by have := hx.1; omega, by have := hx.2; have : (4 : UInt64).toNat = 4 := rfl; omega⟩
  have hW3AccU64 : ∀ (a : AccountView) (sz p : UInt64), STACK_MEM_HI.toNat ≤ a.toNat →
      spansDisjoint dex (88 + DexOff.size) a sz → spansDisjoint pfl (88 + PflOff.size) a sz →
      a.toNat ≤ p.toNat → p.toNat + 8 ≤ a.toNat + sz.toNat → p.toNat + 8 ≤ 2 ^ 64 → sW3.readU64 p = s.readU64 p := fun a sz p ha hd hp h1 h2 hnw =>
    readU64_eq_of_memEqRange hnw fun x hx => hW3EqAcc a sz ha hd hp x ⟨by have := hx.1; omega, by have := hx.2; omega⟩
  have hW3AccPk : ∀ (a : AccountView) (sz p : UInt64), STACK_MEM_HI.toNat ≤ a.toNat →
      spansDisjoint dex (88 + DexOff.size) a sz → spansDisjoint pfl (88 + PflOff.size) a sz →
      a.toNat ≤ p.toNat → p.toNat + 32 ≤ a.toNat + sz.toNat → p.toNat + 32 ≤ 2 ^ 64 → readPubkey sW3 p = readPubkey s p := fun a sz p ha hd hp h1 h2 hnw =>
    readPubkey_eq_of_memEqRange hnw fun x hx => hW3EqAcc a sz ha hd hp x ⟨by have := hx.1; omega, by have := hx.2; have : (32 : UInt64).toNat = 32 := rfl; omega⟩
  have h253 : ((88 : UInt64) + 165).toNat = 253 := (by decide)
  have h170 : ((88 : UInt64) + 82).toNat = 170 := (by decide)
  have c88 : (88 : UInt64).toNat = 88 := rfl
  have hW3DexKey : accKey sW3 dex = accKey s dex := by
    have hK := keyPtr_toNat_of_lt (a := dex) (by omega)
    exact readPubkey_eq_of_memEqRange (by omega) fun x hx => hW3Out x (by have := hx.1; omega)
      (hDexNotPflCap x ⟨by have := hx.1; omega, by have := hx.2; have : (32 : UInt64).toNat = 32 := rfl; omega⟩)
      (inSpan_disjoint_right (by have : (32 : UInt64).toNat = 32 := rfl; omega) hx)
      (inSpan_disjoint_right (by have : (32 : UInt64).toNat = 32 := rfl; omega) hx)
  have hW3TokKey   : accKey sW3 tokProg  = accKey s tokProg  := hW3AccPk tokProg  88         _ hTokHi   hDisjDT hDisjPT (by rw [keyPtr_toNat_of_lt (by omega)]; omega) (by rw [keyPtr_toNat_of_lt (by omega)]; omega) (by rw [keyPtr_toNat_of_lt (by omega)]; omega)
  have hW3VaultKey : accKey sW3 vaultPda = accKey s vaultPda := hW3AccPk vaultPda (88 + 165) _ hVaultHi hDisjDV hDisjPV (by rw [keyPtr_toNat_of_lt (by omega)]; omega) (by rw [keyPtr_toNat_of_lt (by omega)]; omega) (by rw [keyPtr_toNat_of_lt (by omega)]; omega)
  have hW3MintKey  : accKey sW3 mint     = accKey s mint     := hW3AccPk mint     (88 + 82)  _ hMintHi  hDisjDM hDisjPM (by rw [keyPtr_toNat_of_lt (by omega)]; omega) (by rw [keyPtr_toNat_of_lt (by omega)]; omega) (by rw [keyPtr_toNat_of_lt (by omega)]; omega)
  have hW3DestKey  : accKey sW3 destTok  = accKey s destTok  := hW3AccPk destTok  (88 + 165) _ hDestHi  hDisjDD hDisjPD (by rw [keyPtr_toNat_of_lt (by omega)]; omega) (by rw [keyPtr_toNat_of_lt (by omega)]; omega) (by rw [keyPtr_toNat_of_lt (by omega)]; omega)
  have hW3VaultBal : splBalance sW3 vaultPda = splBalance s vaultPda := hW3AccU64 vaultPda (88 + 165) _ hVaultHi hDisjDV hDisjPV (by rw [u64_add_toNat_noWrap (by have : SPL_TOKEN_AMOUNT_OFF.toNat = 64 := rfl; omega)]; omega) (by rw [u64_add_toNat_noWrap (by have : SPL_TOKEN_AMOUNT_OFF.toNat = 64 := rfl; omega)]; have : SPL_TOKEN_AMOUNT_OFF.toNat = 64 := rfl; omega) (by rw [u64_add_toNat_noWrap (by have : SPL_TOKEN_AMOUNT_OFF.toNat = 64 := rfl; omega)]; have : SPL_TOKEN_AMOUNT_OFF.toNat = 64 := rfl; omega)
  have hW3DestBal  : splBalance sW3 destTok  = splBalance s destTok  := hW3AccU64 destTok  (88 + 165) _ hDestHi  hDisjDD hDisjPD (by rw [u64_add_toNat_noWrap (by have : SPL_TOKEN_AMOUNT_OFF.toNat = 64 := rfl; omega)]; omega) (by rw [u64_add_toNat_noWrap (by have : SPL_TOKEN_AMOUNT_OFF.toNat = 64 := rfl; omega)]; have : SPL_TOKEN_AMOUNT_OFF.toNat = 64 := rfl; omega) (by rw [u64_add_toNat_noWrap (by have : SPL_TOKEN_AMOUNT_OFF.toNat = 64 := rfl; omega)]; have : SPL_TOKEN_AMOUNT_OFF.toNat = 64 := rfl; omega)
  have hW3Cpi : sW3.cpiHandler = defaultCpiHandler := hFreshCpi.trans (hClkCpi.trans hCpi)
  have hW3Cid : sW3.callerProgramId = s.callerProgramId := hFreshCid.trans hClkCid
  have hW3Al  : sW3.txDataAllocated = s.txDataAllocated := hFreshAl.trans hClkAl
  -- Step C: Execute constructive SPL `tokenTransferCheckedSigned_succeeds`!
  obtain ⟨sCpi, hCpiRun, hCpiVBal, hCpiDBal, hCpiFrame⟩ :=
    tokenTransferCheckedSigned_succeeds (tokProg := tokProg) (vaultPda := vaultPda) (mint := mint) (destTok := destTok) (dex := dex)
      (amount := amount) (dec := s.mem (AccountView.dataPtr dex + DexOff.decimals))
      (bump := s.mem (AccountView.dataPtr dex + DexOff.vaultBump)) (tagU32 := TAG_DEX_VAULT) (s := sW3)
      hW3Cpi hFreshSpLo (by have : sFc5.stackSp.toNat = freshCtx.toNat := rfl; change sFresh.stackSp.toNat ≤ _; omega) (by rw [hW3Al]; exact hTxAlloc) (by rw [hW3Cid]; exact hCallerL)
      hDexHi (by omega) hTokHi hTokNW hVaultHi hVaultNW hMintHi hMintNW hDestHi hDestNW
      (by rw [hW3AccU8 vaultPda (88 + 165) _ hVaultHi hDisjDV hDisjPV (by rw [u64_add_toNat_noWrap (by have : ABI.accIsWritableOffset.toNat = 2 := rfl; omega)]; omega) (by rw [u64_add_toNat_noWrap (by have : ABI.accIsWritableOffset.toNat = 2 := rfl; omega)]; have : ABI.accIsWritableOffset.toNat = 2 := rfl; omega)]; exact hVaultWr)
      (by rw [hW3AccU8 destTok  (88 + 165) _ hDestHi  hDisjDD hDisjPD (by rw [u64_add_toNat_noWrap (by have : ABI.accIsWritableOffset.toNat = 2 := rfl; omega)]; omega) (by rw [u64_add_toNat_noWrap (by have : ABI.accIsWritableOffset.toNat = 2 := rfl; omega)]; have : ABI.accIsWritableOffset.toNat = 2 := rfl; omega)]; exact hDestWr)
      (hW3TokKey.trans hTokId)
      ((hW3AccPk vaultPda (88 + 165) _ hVaultHi hDisjDV hDisjPV (by rw [ownerPtr_toNat_of_lt (by omega)]; omega) (by rw [ownerPtr_toNat_of_lt (by omega)]; omega) (by rw [ownerPtr_toNat_of_lt (by omega)]; omega)).trans hVaultOwn)
      ((hW3AccPk mint     (88 + 82)  _ hMintHi  hDisjDM hDisjPM (by rw [ownerPtr_toNat_of_lt (by omega)]; omega) (by rw [ownerPtr_toNat_of_lt (by omega)]; omega) (by rw [ownerPtr_toNat_of_lt (by omega)]; omega)).trans hMintOwn)
      ((hW3AccPk destTok  (88 + 165) _ hDestHi  hDisjDD hDisjPD (by rw [ownerPtr_toNat_of_lt (by omega)]; omega) (by rw [ownerPtr_toNat_of_lt (by omega)]; omega) (by rw [ownerPtr_toNat_of_lt (by omega)]; omega)).trans hDestOwn)
      ((hW3AccU64 vaultPda (88 + 165) _ hVaultHi hDisjDV hDisjPV (by rw [u64_add_toNat_noWrap (by have : ABI.accDataLenOffset.toNat = 80 := rfl; omega)]; omega) (by rw [u64_add_toNat_noWrap (by have : ABI.accDataLenOffset.toNat = 80 := rfl; omega)]; have : ABI.accDataLenOffset.toNat = 80 := rfl; omega) (by rw [u64_add_toNat_noWrap (by have : ABI.accDataLenOffset.toNat = 80 := rfl; omega)]; have : ABI.accDataLenOffset.toNat = 80 := rfl; omega)).trans hVaultSz)
      ((hW3AccU64 mint     (88 + 82)  _ hMintHi  hDisjDM hDisjPM (by rw [u64_add_toNat_noWrap (by have : ABI.accDataLenOffset.toNat = 80 := rfl; omega)]; omega) (by rw [u64_add_toNat_noWrap (by have : ABI.accDataLenOffset.toNat = 80 := rfl; omega)]; have : ABI.accDataLenOffset.toNat = 80 := rfl; omega) (by rw [u64_add_toNat_noWrap (by have : ABI.accDataLenOffset.toNat = 80 := rfl; omega)]; have : ABI.accDataLenOffset.toNat = 80 := rfl; omega)).trans hMintSz)
      ((hW3AccU64 destTok  (88 + 165) _ hDestHi  hDisjDD hDisjPD (by rw [u64_add_toNat_noWrap (by have : ABI.accDataLenOffset.toNat = 80 := rfl; omega)]; omega) (by rw [u64_add_toNat_noWrap (by have : ABI.accDataLenOffset.toNat = 80 := rfl; omega)]; have : ABI.accDataLenOffset.toNat = 80 := rfl; omega) (by rw [u64_add_toNat_noWrap (by have : ABI.accDataLenOffset.toNat = 80 := rfl; omega)]; have : ABI.accDataLenOffset.toNat = 80 := rfl; omega)).trans hDestSz)
      ((hW3AccU8 mint     (88 + 82)  _ hMintHi  hDisjDM hDisjPM (by rw [u64_add_toNat_noWrap (by have : (45 : UInt64).toNat = 45 := rfl; omega)]; omega) (by rw [u64_add_toNat_noWrap (by have : (45 : UInt64).toNat = 45 := rfl; omega)]; have : (45 : UInt64).toNat = 45 := rfl; omega)).trans hMintInit)
      ((hW3AccU8 mint     (88 + 82)  _ hMintHi  hDisjDM hDisjPM (by rw [u64_add_toNat_noWrap (by have : (44 : UInt64).toNat = 44 := rfl; omega)]; omega) (by rw [u64_add_toNat_noWrap (by have : (44 : UInt64).toNat = 44 := rfl; omega)]; have : (44 : UInt64).toNat = 44 := rfl; omega)).trans hMintDec)
      ((hW3AccU8 vaultPda (88 + 165) _ hVaultHi hDisjDV hDisjPV (by rw [u64_add_toNat_noWrap (by have : (108 : UInt64).toNat = 108 := rfl; omega)]; omega) (by rw [u64_add_toNat_noWrap (by have : (108 : UInt64).toNat = 108 := rfl; omega)]; have : (108 : UInt64).toNat = 108 := rfl; omega)).trans hVaultSt)
      ((hW3AccU8 destTok  (88 + 165) _ hDestHi  hDisjDD hDisjPD (by rw [u64_add_toNat_noWrap (by have : (108 : UInt64).toNat = 108 := rfl; omega)]; omega) (by rw [u64_add_toNat_noWrap (by have : (108 : UInt64).toNat = 108 := rfl; omega)]; have : (108 : UInt64).toNat = 108 := rfl; omega)).trans hDestSt)
      ((hW3AccPk vaultPda (88 + 165) _ hVaultHi hDisjDV hDisjPV (by omega) (by omega) (by omega)).trans (hVaultMint.trans hW3MintKey.symm))
      ((hW3AccPk destTok  (88 + 165) _ hDestHi  hDisjDD hDisjPD (by omega) (by omega) (by omega)).trans (hDestMint.trans hW3MintKey.symm))
      ((hW3AccU32 vaultPda (88 + 165) _ hVaultHi hDisjDV hDisjPV (by rw [u64_add_toNat_noWrap (by have : (109 : UInt64).toNat = 109 := rfl; omega)]; omega) (by rw [u64_add_toNat_noWrap (by have : (109 : UInt64).toNat = 109 := rfl; omega)]; have : (109 : UInt64).toNat = 109 := rfl; omega) (by rw [u64_add_toNat_noWrap (by have : (109 : UInt64).toNat = 109 := rfl; omega)]; have : (109 : UInt64).toNat = 109 := rfl; omega)).trans hVaultNN)
      ((hW3AccU32 destTok  (88 + 165) _ hDestHi  hDisjDD hDisjPD (by rw [u64_add_toNat_noWrap (by have : (109 : UInt64).toNat = 109 := rfl; omega)]; omega) (by rw [u64_add_toNat_noWrap (by have : (109 : UInt64).toNat = 109 := rfl; omega)]; have : (109 : UInt64).toNat = 109 := rfl; omega) (by rw [u64_add_toNat_noWrap (by have : (109 : UInt64).toNat = 109 := rfl; omega)]; have : (109 : UInt64).toNat = 109 := rfl; omega)).trans hDestNN)
      ((hW3AccPk vaultPda (88 + 165) _ hVaultHi hDisjDV hDisjPV (by rw [u64_add_toNat_noWrap (by have : (32 : UInt64).toNat = 32 := rfl; omega)]; omega) (by rw [u64_add_toNat_noWrap (by have : (32 : UInt64).toNat = 32 := rfl; omega)]; have : (32 : UInt64).toNat = 32 := rfl; omega) (by rw [u64_add_toNat_noWrap (by have : (32 : UInt64).toNat = 32 := rfl; omega)]; have : (32 : UInt64).toNat = 32 := rfl; omega)).trans (hVaultAuth.trans hW3VaultKey.symm))
      (by rw [hW3VaultKey, hW3DestKey]; exact fun h => hDestNeV h.symm)
      (by rw [hW3MintKey, hW3DestKey]; exact hMintNeD)
      hDisjVD (by rw [hW3VaultBal]; exact hSplBal) (by rw [hW3DestBal]; exact hSplNoOv)
      (by rw [hW3DexKey, hW3VaultKey, hW3Cid]; exact hPda)
      (by rw [hW3VaultKey]; exact hPdaOffCurve)
  have hNotSpl : ∀ (a : AccountView) (sz : UInt64), spansDisjoint a sz vaultPda (88 + 165) → spansDisjoint a sz destTok (88 + 165) →
      ∀ x, inSpan a sz x → ¬ inSpan (AccountView.dataPtr vaultPda + 64) 8 x ∧ ¬ inSpan (AccountView.dataPtr destTok + 64) 8 x := fun a sz hv hd x hx => by
    have h64V : (AccountView.dataPtr vaultPda + 64).toNat = vaultPda.toNat + 152 := by have : (64 : UInt64).toNat = 64 := rfl; rw [u64_add_toNat_noWrap (by omega), hVDataN, this]
    have h64D : (AccountView.dataPtr destTok + 64).toNat = destTok.toNat + 152 := by have : (64 : UInt64).toNat = 64 := rfl; rw [u64_add_toNat_noWrap (by omega), hTDataN, this]
    have hx1 := hx.1; have hx2 := hx.2
    exact ⟨fun hin => by have := hin.1; have := hin.2; rcases hv with h | h <;> omega,
           fun hin => by have := hin.1; have := hin.2; rcases hd with h | h <;> omega⟩
  have hDecEq : sW3.mem (AccountView.dataPtr dex + DexOff.decimals) = s.mem (AccountView.dataPtr dex + DexOff.decimals) := by
    have ha : (AccountView.dataPtr dex + DexOff.decimals).toNat = dex.toNat + 94 := by have : DexOff.decimals.toNat = 6 := rfl; rw [u64_add_toNat_noWrap (by omega), hDDataN, this]
    exact hW3Out _ (by omega) (hDexNotPflCap _ ⟨by omega, by omega⟩) (fun hin => by have := hin.1; omega) (fun hin => by have := hin.1; omega)
  have hBumpEq : sW3.mem (AccountView.dataPtr dex + DexOff.vaultBump) = s.mem (AccountView.dataPtr dex + DexOff.vaultBump) := by
    have ha : (AccountView.dataPtr dex + DexOff.vaultBump).toNat = dex.toNat + 93 := by have : DexOff.vaultBump.toNat = 5 := rfl; rw [u64_add_toNat_noWrap (by omega), hDDataN, this]
    exact hW3Out _ (by omega) (hDexNotPflCap _ ⟨by omega, by omega⟩) (fun hin => by have := hin.1; omega) (fun hin => by have := hin.1; omega)
  refine ⟨sCpi, ?_,
    (readU64_eq_of_memEqRange (by omega) fun x hx => by have ⟨hv, hd⟩ := hNotSpl pfl (88 + PflOff.size) hDisjPV hDisjPD x ⟨by have := hx.1; omega, by have := hx.2; omega⟩; exact hCpiFrame x (by have := hx.1; omega) hv hd).trans
      ((readU64_eq_of_memEqRange (by omega) fun x hx => by
        dsimp only [sW3, sW2]; have hND : ∀ q : Ptr, dex.toNat ≤ q.toNat → q.toNat + 8 ≤ dex.toNat + 224 → ¬ inSpan q 8 x := fun _ hq1 hq2 hin => by have := hx.1; have := hx.2; have := hin.1; have := hin.2; rcases hDisjDP with h | h <;> omega
        rw [mem_writeU64_outside_span _ _ _ _ (by omega) (hND _ (by omega) (by omega)), mem_writeU64_outside_span _ _ _ _ (by omega) (hND _ (by omega) (by omega))]).trans (SvmState.readU64_writeU64_same _ _ _)),
    (readU64_eq_of_memEqRange (by omega) fun x hx => by have ⟨hv, hd⟩ := hNotSpl dex (88 + DexOff.size) hDisjDV hDisjDD x ⟨by have := hx.1; omega, by have := hx.2; omega⟩; exact hCpiFrame x (by have := hx.1; omega) hv hd).trans
      ((readU64_eq_of_memEqRange (by omega) fun x hx => mem_writeU64_outside_span _ _ _ _ (by omega) (inSpan_disjoint_left (by omega) hx)).trans (SvmState.readU64_writeU64_same _ _ _)),
    (readU64_eq_of_memEqRange (by omega) fun x hx => by have ⟨hv, hd⟩ := hNotSpl dex (88 + DexOff.size) hDisjDV hDisjDD x ⟨by have := hx.1; omega, by have := hx.2; omega⟩; exact hCpiFrame x (by have := hx.1; omega) hv hd).trans (SvmState.readU64_writeU64_same _ _ _),
    by change splBalance sCpi vaultPda = _; rw [hCpiVBal, hW3VaultBal],
    by change splBalance sCpi destTok = _; rw [hCpiDBal, hW3DestBal],
    fun x hx hnp hnt hnv hnvb hndb => (hCpiFrame x hx hnvb hndb).trans (hW3Out x hx hnp hnt hnv)⟩
  unfold Core.VaultOps.handleWithdrawCollateral
  refine bind_step hParse (op7_req (by simp [hIxLen]) ?_)
  refine bind_step ((requireSigner_ok_iff ..).mpr ⟨hOwnerSig, rfl⟩) ?_
  refine bind_step ((requireWritable_ok_iff ..).mpr ⟨hDexWr, rfl⟩) (bind_step ((requireWritable_ok_iff ..).mpr ⟨hPflWr, rfl⟩) ?_)
  refine bind_step (op7_checkOwnedMagic hDexOwn hDexLen (by simpa [DexOff.magic, u64_add_0] using hDexMagic)) ?_
  refine bind_step (op7_checkOwnedMagic hPflOwn hPflLen (by simpa [PflOff.magic, u64_add_0] using hPflMagic)) ?_
  refine bind_step ((requireKeyEq_ok_iff ..).mpr ⟨hPflDex, rfl⟩) (bind_step ((requireKeyEq_ok_iff ..).mpr ⟨hPflOwner, rfl⟩) ?_)
  refine bind_step (op7_checkDexVault hTokND hMintND hVaultND hTokId hDexMint hDexVault) ?_
  refine bind_step ((requireKeyNe_ok_iff ..).mpr ⟨hDestNeV, rfl⟩) (op7_ld64 ?_)
  rw [hAmtLoad]
  refine op7_req (by simp [hAmtPos]) (bind_step hClkOk ?_)
  refine bind_step ((stackAlloc_ok_iff 40 freshCtx sClk sFc0).mpr ⟨rfl, rfl⟩) ?_
  refine op7_st64 (op7_st64 (op7_st64 (op7_st64 (op7_st64 (bind_step hFreshOk (op7_ld64 ?_))))))
  have hRdP (off : UInt64) (h : off.toNat + 8 ≤ 976) :
      sFresh.readU64 (AccountView.dataPtr pfl + off) = s.readU64 (AccountView.dataPtr pfl + off) :=
    hRdF _ off (by omega) (by omega)
  have hRdD (off : UInt64) (h : off.toNat + 8 ≤ 136) :
      sFresh.readU64 (AccountView.dataPtr dex + off) = s.readU64 (AccountView.dataPtr dex + off) :=
    hRdF _ off (by omega) (by omega)
  refine bind_step ((checkedSub64_ok_iff ..).mpr ⟨?_, rfl, ?_, rfl⟩) ?_
  · change amount.toNat ≤ (sFresh.readU64 (AccountView.dataPtr pfl + PflOff.capital)).toNat
    rw [hRdP _ (by decide)]; exact hCapGe
  · change (sFresh.readU64 (AccountView.dataPtr pfl + PflOff.capital) - amount).toNat =
      (sFresh.readU64 (AccountView.dataPtr pfl + PflOff.capital)).toNat - amount.toNat
    rw [hRdP _ (by decide)]; exact hRemNat
  have hCapF : sFresh.readU64 (AccountView.dataPtr pfl + PortfolioHeader.capitalOff) = freeCap :=
    hRdP _ (by decide)
  have hLmF : sFresh.readU64 (AccountView.dataPtr pfl + PortfolioHeader.totalLockedMmOff) = lockedMm :=
    hRdP _ (by decide)
  have hImF : sFresh.readU64 (AccountView.dataPtr pfl + PortfolioHeader.totalImOff) = totIm :=
    hRdP _ (by decide)
  rw [hCapF]
  unfold PortfolioHeader.get_totalLockedMm
  refine op7_ld64 ?_
  rw [hLmF]
  refine bind_step ((checkedAdd64_ok_iff ..).mpr ⟨?_, rfl, u64_add_toNat_noWrap ?_, rfl⟩) ?_
  · rw [hRemNat]; exact hNoOvTot
  · rw [hRemNat]; exact hNoOvTot
  unfold PortfolioHeader.get_totalIm
  refine op7_ld64 ?_
  rw [hImF]
  refine op7_req (by simpa using hTotGeIm) ?_
  unfold PortfolioHeader.set_capital
  refine op7_st64 ?_
  refine bind_step hSubTC (bind_step hSubVB ?_)
  unfold Dex.get_decimals Dex.get_vaultBump
  refine op7_ld8 ?_
  rw [show sW3.readU8 (AccountView.dataPtr dex + Dex.decimalsOff) = s.mem (AccountView.dataPtr dex + DexOff.decimals) from hDecEq]
  refine op7_ld8 ?_
  rw [show sW3.readU8 (AccountView.dataPtr dex + Dex.vaultBumpOff) = s.mem (AccountView.dataPtr dex + DexOff.vaultBump) from hBumpEq]
  exact hCpiRun

end Op7Steps

end Percolator.Verify.TypedWindDownAndLiveness
