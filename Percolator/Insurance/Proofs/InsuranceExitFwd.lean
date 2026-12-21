import Percolator.Insurance.Audit.InsuranceCpi
import Percolator.Insurance.Proofs.InsuranceWithdraw
import Percolator.Verify.AbstractInsuranceSpecsModel
import Percolator.Verify.PromiseInsBufDelayedExitFwd
import Percolator.Verify.TypedInsCpiForward
import LeanSVM.Verify.CpiFunding
import LeanSVM.Verify.CpiSlotEffect
import LeanSVM.Verify.Hygiene

/-!
# Percolator.Insurance.Proofs.InsuranceExitFwd

Kernel-pure forward liveness proofs directly over REAL compiled `Percolator.InsuranceModule.dispatch`:
- `withdraw_live : WithdrawLive` (`WdLive` — instant & matured delayed paying/zero withdraw under
  `CoreAccepts`, working even while `mkt.insFronted > 0`, with zero `Percolator.Core` import).
- `delayed_exit_live : DelayedExitLive` (`Exit` — end-to-end `Op 4 RequestWithdraw` → slot
  progression → `Op 2 Withdraw` under `CoreAccepts`).
-/
set_option autoImplicit false
namespace Percolator.Insurance.Proofs

open LeanSVM LeanSVM.Input LeanSVM.Verify LeanSVM.Verify.ConstructiveChainAuto
open LeanSVM.Verify.HandlerContract LeanSVM.Verify.MathSpecs LeanSVM.Verify.TxForward
open LeanSVM.Verify.CheckedDispatch (bind_ok)
open LeanSVM.Verify.CpiInvokeAuto LeanSVM.Verify.TxCpiFrameAuto
open LeanSVM.Verify.WireAuto.CpiBufAuto (inAccMem inAccMem_sub stackOnly_of_memEqOutside
  Avoids readU64_outside_writes readU8_outside_writes)
open LeanSVM.Verify.CpiCallerTransport
open LeanSVM.Verify.CpiSlotEffect (amount_packet)
open LeanSVM.AccountView (dataPtr keyPtr)
open Percolator Percolator.InsuranceModule Percolator.Insurance.Audit
open LeanSVM.Verify.ExitViewAuto
open Percolator.Verify.AbstractInsuranceSpecs (peel_accs7_alloc)
open Percolator.Verify.PromiseDelayedExitFwdKit
open Percolator.Verify.PromiseInsBufDelayedExitFwd
open Percolator.Verify.TypedInsCpiForward

/-! ### Local 7-Account CPI Staging Helper (Zero `Percolator.Core` Import) -/

private def wdStage {α : Type} (dex mkt pool dest mint vault token : AccountView)
    (f : Ptr → SolanaM α) : SolanaM α := do
  let tbl ← stackAlloc 56
  storeU64 tbl 0 dex
  storeU64 tbl 8 mkt
  storeU64 tbl 16 pool
  storeU64 tbl 24 dest
  storeU64 tbl 32 mint
  storeU64 tbl 40 vault
  storeU64 tbl 48 token
  f tbl

private theorem wd_stage_forward {s : SvmState} (n : Nat)
    (dex mkt pool dest mint vault token : AccountView) (room : StackRoom s (n + 57)) :
    ∃ t, StackRoom t (n + 1) ∧ MemStackOr s t (fun _ => False) ∧ CfgEq s t ∧
      t.txDataAllocated = s.txDataAllocated ∧
      (t.readU64 (t.stackSp + 0) = dex ∧ t.readU64 (t.stackSp + 8) = mkt ∧
        t.readU64 (t.stackSp + 16) = pool ∧ t.readU64 (t.stackSp + 24) = dest ∧
        t.readU64 (t.stackSp + 32) = mint ∧ t.readU64 (t.stackSp + 40) = vault ∧
        t.readU64 (t.stackSp + 48) = token) ∧
      ∀ f : Ptr → SolanaM Unit, wdStage dex mkt pool dest mint vault token f s = f t.stackSp t := by
  let act := wdStage dex mkt pool dest mint vault token (pure : Ptr → SolanaM Ptr)
  let t := LeanSVM.Compiler.SourceSimulation.stepState (act s)
  have ready : act s = .ok t.stackSp t := rfl
  have lo := room.1
  have hi := room.2
  obtain ⟨tbl, u, sp, cfg, mem, tab, tail⟩ :=
    peel_accs7_alloc (show 56 < s.stackSp.toNat by omega) hi ready
  have eq : u = t := (SvmStep.ok.inj tail).2
  subst u
  have idx : tbl = t.stackSp := (SvmStep.ok.inj tail).1
  exact ⟨t, ⟨by omega, by omega⟩, stackOnly_of_memEqOutside mem, cfg, rfl, idx ▸ tab, fun _ => rfl⟩

private def wdRoute (j : Fin 7) : Fin 10 × UInt8 × UInt8 :=
  #[(3, 1, 0), (4, 1, 0), (0, 0, 1), (5, 1, 0), (6, 0, 0), (7, 1, 0), (8, 0, 0)][j.val]

/-! ### Instruction & Seed Roundtrip Helpers -/

theorem wd_ix_read (op : UInt8) (x : UInt64) :
    byteArrayRead ⟨⟨[op] ++ u64ToLeBytes x⟩⟩ 0 = op ∧
    (⟨⟨[op] ++ u64ToLeBytes x⟩⟩ : ByteArray).size = 9 ∧
    byteArrayReadU64 ⟨⟨[op] ++ u64ToLeBytes x⟩⟩ 1 = x := by
  let ix : ByteArray := ⟨⟨[op] ++ u64ToLeBytes x⟩⟩
  refine ⟨rfl, by simp [ByteArray.size, u64ToLeBytes], ?_⟩
  let ba0 : ByteArray := ⟨#[op, 0, 0, 0, 0, 0, 0, 0, 0]⟩
  have hPt : ∀ j, j < 9 →
      byteArrayRead ix j = byteArrayRead (patch ba0 1 (u64ToLeBytes x)) j := by
    intro j hj
    match j with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 => rfl
    | j + 9 => omega
  have hEq : byteArrayReadU64 ix 1 = byteArrayReadU64 (patch ba0 1 (u64ToLeBytes x)) 1 := by
    unfold byteArrayReadU64 byteArrayReadU32
    rw [hPt 1 (by decide), hPt 2 (by decide), hPt 3 (by decide), hPt 4 (by decide),
      hPt 5 (by decide), hPt 6 (by decide), hPt 7 (by decide), hPt 8 (by decide)]
  exact hEq.trans (Contract.byteArrayReadU64_patch_u64 (ba := ba0) (off := 1) (v := x)
    (by simp [ba0, ByteArray.size]))

private theorem wd_insSeedBytes_eq (kind : UInt8) (mkt : Pubkey) (cd dl : UInt64) (bump : UInt8) :
    insSeedBytes (poolTag kind) mkt cd dl bump = insPoolSeedBytes kind mkt cd dl bump := by
  unfold insSeedBytes insPoolSeedBytes
  by_cases h : dl = 0
  · subst h
    simp
  · simp [h]

theorem wd_matching_eq (c : Chain) (pool mkt : Pubkey) :
    matching c pool mkt = insMktMatchesPool c pool mkt := by
  unfold matching insMktMatchesPool
  dsimp only [poolOf, mktOf]
  have h1 : (InsPool.readBytes (c.acctOrEmpty pool).data).core =
      (InsPoolView.readBytes (c.acctOrEmpty pool).data).core := rfl
  have h2 : (InsPool.readBytes (c.acctOrEmpty pool).data).marketId =
      (InsPoolView.readBytes (c.acctOrEmpty pool).data).marketId := rfl
  have hSzEq : MktOff.size.toNat = Market.size.toNat := rfl
  rw [h1, h2, hSzEq]

private theorem wd_dispatch_to_action {c : Chain} {pid : Pubkey} {ms : List TxAccMeta}
    {sg : List Pubkey} {ix : ByteArray} {cpi : VerifyCpiHandler}
    (S : LocalTxSetup c ms sg ix pid) (h10 : 10 ≤ ms.length)
    (hIx : 0 < ix.size) (hTag : byteArrayRead ix 0 = 2)
    (hPoolSz : InsPoolOff.size.toNat ≤ (c.acctOrEmpty (ms[0]'(by omega)).key).data.size)
    (idx : WithdrawPos → Fin ms.length)
    (hIdx : idx .pool = ⟨0, by omega⟩ ∧ idx .receipt = ⟨1, by omega⟩ ∧
      idx .owner = ⟨2, by omega⟩ ∧ idx .dex = ⟨3, by omega⟩ ∧ idx .mkt = ⟨4, by omega⟩ ∧
      idx .dest = ⟨5, by omega⟩ ∧ idx .mint = ⟨6, by omega⟩ ∧ idx .vault = ⟨7, by omega⟩ ∧
      idx .token = ⟨8, by omega⟩ ∧ idx .core = ⟨9, by omega⟩) :
    let s0 := serializeTxWithCpi c ms sg ix pid cpi
    InsuranceModule.dispatch ACC_MEM_LO s0 =
      (withdrawAction (poolOf c (ms[0]'(by omega)).key).kind).run InsuranceModule.getClockSlot
        (Query.slotCursor S.slots idx) s0 := by
  intro s0
  have hv := S.bounds.valid_input_withCpi pid cpi
  have hLenSpec : (txAccSpecs c ms sg).length = ms.length := txAccSpecs_length c ms sg
  have hIxLt64 : ix.size < 2 ^ 64 := by
    have := S.bounds.2.2
    omega
  have hGe1Ix : UInt64.ofNat ix.size ≥ 1 := by
    rw [ge_iff_le, UInt64.le_iff_toNat_le, UInt64.toNat_ofNat', Nat.mod_eq_of_lt hIxLt64]
    exact hIx
  have hB0 : s0.readU8 (afterAccsPtr ACC_MEM_LO (txAccSpecs c ms sg) + 8 + 0) = 2 := by
    have h1 : s0.readU8 (afterAccsPtr ACC_MEM_LO (txAccSpecs c ms sg) + 8 + 0) =
        byteArrayRead ix (0 : UInt64).toNat := S.ixByte 0 hIx
    simpa only [UInt64.toNat_zero, hTag] using h1
  have hDisp2 : InsuranceModule.dispatch ACC_MEM_LO s0 = handleWithdraw ACC_MEM_LO s0 := by
    unfold InsuranceModule.dispatch
    rw [bind_ok hv.parseIxOnly_valid]
    dsimp only
    simp only [SolanaM.require, decide_eq_true hGe1Ix, ↓reduceIte, Bind.bind, SolanaM.bind,
      SolanaM.pure, loadU8, rawLoadU8]
    rw [hB0]
    rfl
  rw [hDisp2]
  unfold handleWithdraw
  have hPeek : peekPoolKind ACC_MEM_LO s0 = .ok (poolOf c (ms[0]'(by omega)).key).kind s0 := by
    unfold peekPoolKind
    rw [bind_ok hv.parseIxOnly_valid]
    dsimp only
    rw [bind_ok (by
      unfold AccountView.dataLen rawLoadU64
      rfl)]
    have hGe1 : UInt64.ofNat (txAccSpecs c ms sg).length ≥ 1 := by
      rw [ge_iff_le, UInt64.le_iff_toNat_le, UInt64.toNat_ofNat',
        Nat.mod_eq_of_lt hv.lenLt64, hLenSpec]
      have : (1 : UInt64).toNat = 1 := rfl
      omega
    have hDL : (s0.readU64 (accPtr ACC_MEM_LO (txAccSpecs c ms sg) 0 + ABI.accDataLenOffset)).toNat =
        (c.acctOrEmpty (ms[0]'(by omega)).key).data.size := by
      have h1 : s0.readU64 (accPtr ACC_MEM_LO (txAccSpecs c ms sg) 0 + ABI.accDataLenOffset) =
          UInt64.ofNat (c.acctOrEmpty (ms[0]'(by omega)).key).data.size := (S.facts 0 (by omega)).dataLen
      have hLt : (c.acctOrEmpty (ms[0]'(by omega)).key).data.size < 2 ^ 64 := by
        have := S.sizes (ms[0]'(by omega)) (List.getElem_mem (by omega))
        have : MAX_PERMITTED_DATA_LENGTH < 2 ^ 64 := by decide
        omega
      rw [h1, UInt64.toNat_ofNat', Nat.mod_eq_of_lt hLt]
    have hFit5 : InsPoolOff.poolKind.toNat < (c.acctOrEmpty (ms[0]'(by omega)).key).data.size := by
      have : InsPoolOff.poolKind.toNat = 5 := rfl
      have : InsPoolOff.size.toNat = 168 := rfl
      omega
    have hGt : (serializeTxWithCpi c ms sg ix pid cpi).readU64
        (accPtr ACC_MEM_LO (txAccSpecs c ms sg) 0 + ABI.accDataLenOffset) >
        InsPoolOff.poolKind := by
      rw [gt_iff_lt, UInt64.lt_iff_toNat_lt]
      exact hDL.symm ▸ hFit5
    simp only [decide_eq_true hGe1, decide_eq_true hGt, Bool.and_self, ↓reduceIte,
      loadU8, rawLoadU8]
    have hRd : (serializeTxWithCpi c ms sg ix pid cpi).readU8
        (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c ms sg) 0) +
        InsPoolOff.poolKind) =
        byteArrayRead (c.acctOrEmpty (ms[0]'(by omega)).key).data InsPoolOff.poolKind.toNat :=
      (S.facts 0 (by omega)).readU8 InsPoolOff.poolKind (by
        have : InsPoolOff.poolKind.toNat = 5 := rfl
        exact hFit5)
    rw [hRd]
    rfl
  rw [bind_ok hPeek]
  unfold handleWithdrawK
  rw [bind_ok hv.parseIxOnly_valid]
  dsimp only
  have hCount : decide (UInt64.ofNat (txAccSpecs c ms sg).length ≥ 10) = true :=
    decide_eq_true (UInt64.le_iff_toNat_le.mpr
      (((UInt64.toNat_ofNat' ..).trans (Nat.mod_eq_of_lt hv.lenLt64)).symm ▸ (hLenSpec ▸ h10)))
  rw [bind_ok (require_succeeds _ _ _ hCount)]
  have hCur (i : Nat) (hi : i < 9) :
      AccountView.nextCursor (accPtr ACC_MEM_LO (txAccSpecs c ms sg) i) s0 =
        .ok (accPtr ACC_MEM_LO (txAccSpecs c ms sg) (i + 1)) s0 :=
    hv.nextCursor_at (by omega)
  rw [bind_ok (hCur 0 (by decide)), bind_ok (hCur 1 (by decide)),
    bind_ok (hCur 2 (by decide)), bind_ok (hCur 3 (by decide)),
    bind_ok (hCur 4 (by decide)), bind_ok (hCur 5 (by decide)),
    bind_ok (hCur 6 (by decide)), bind_ok (hCur 7 (by decide)),
    bind_ok (hCur 8 (by decide))]
  have hNd (i : Nat) (hi : i < 10) :
      InsuranceModule.requireNonDup (accPtr ACC_MEM_LO (txAccSpecs c ms sg) i) s0 = .ok () s0 := by
    have hM : s0.mem (accPtr ACC_MEM_LO (txAccSpecs c ms sg) i) = ABI.nonDupMarker :=
      (S.facts i (by omega)).marker
    exact (AccountView.requireNonDup_ok_iff ..).mpr ⟨hM, rfl⟩
  rw [bind_ok (hNd 0 (by decide)), bind_ok (hNd 1 (by decide)),
    bind_ok (hNd 2 (by decide)), bind_ok (hNd 3 (by decide)),
    bind_ok (hNd 4 (by decide)), bind_ok (hNd 5 (by decide)),
    bind_ok (hNd 6 (by decide)), bind_ok (hNd 7 (by decide)),
    bind_ok (hNd 8 (by decide)), bind_ok (hNd 9 (by decide))]
  congr 1
  unfold Query.slotCursor TxBuilderAuto.ixSlice
  congr 1
  funext q
  cases q
  · exact congrArg (accPtr ACC_MEM_LO (txAccSpecs c ms sg)) (congrArg Fin.val hIdx.1).symm
  · exact congrArg (accPtr ACC_MEM_LO (txAccSpecs c ms sg)) (congrArg Fin.val hIdx.2.1).symm
  · exact congrArg (accPtr ACC_MEM_LO (txAccSpecs c ms sg)) (congrArg Fin.val hIdx.2.2.1).symm
  · exact congrArg (accPtr ACC_MEM_LO (txAccSpecs c ms sg)) (congrArg Fin.val hIdx.2.2.2.1).symm
  · exact congrArg (accPtr ACC_MEM_LO (txAccSpecs c ms sg)) (congrArg Fin.val hIdx.2.2.2.2.1).symm
  · exact congrArg (accPtr ACC_MEM_LO (txAccSpecs c ms sg)) (congrArg Fin.val hIdx.2.2.2.2.2.1).symm
  · exact congrArg (accPtr ACC_MEM_LO (txAccSpecs c ms sg)) (congrArg Fin.val hIdx.2.2.2.2.2.2.1).symm
  · exact congrArg (accPtr ACC_MEM_LO (txAccSpecs c ms sg)) (congrArg Fin.val hIdx.2.2.2.2.2.2.2.1).symm
  · exact congrArg (accPtr ACC_MEM_LO (txAccSpecs c ms sg)) (congrArg Fin.val hIdx.2.2.2.2.2.2.2.2.1).symm
  · exact congrArg (accPtr ACC_MEM_LO (txAccSpecs c ms sg)) (congrArg Fin.val hIdx.2.2.2.2.2.2.2.2.2).symm

private theorem wd_withdrawCash_eq (c : Chain) (pool mkt : Pubkey) :
    withdrawCash c pool mkt = insWithdrawCash c pool mkt := by
  unfold withdrawCash insWithdrawCash
  rw [wd_matching_eq]
  by_cases hm : insMktMatchesPool c pool mkt = true
  · simp only [hm, ↓reduceIte, poolCashOff]
    have hK : (poolOf c pool).kind = (InsPoolView.readBytes (c.acctOrEmpty pool).data).kind := rfl
    rw [hK]
    by_cases hk : (InsPoolView.readBytes (c.acctOrEmpty pool).data).kind = 0
    · simp [hk, Market.readBytes, MktOff.insurance, Market.insuranceOff]
    · simp [hk, Market.readBytes, MktOff.buffer, Market.bufferOff]
  · simp [hm]

theorem wd_floorMulDiv_eq' (a b d : Nat) :
    floorMulDiv a b d = floorMulDivNat a b d := by
  unfold floorMulDiv floorMulDivNat
  by_cases h : d = 0
  · simp [h]
  · simp [h]

private theorem wd_withdrawPayout_eq (c : Chain) (pool receipt mkt : Pubkey) (ix : ByteArray) :
    withdrawPayout c pool receipt mkt ix = insWithdrawPayout c pool receipt mkt (byteArrayReadU64 ix 1) := by
  unfold withdrawPayout insWithdrawPayout withdrawLivePayout withdrawCapLimit
  simp only [wd_withdrawCash_eq, wd_floorMulDiv_eq', ixReq]
  rfl

private theorem decodeCpiInfos_self_len (m : UInt64 → UInt8) :
    ∀ (n : Nat) (p : Ptr) (info : CpiAccountInfo),
      info ∈ decodeCpiInfos m p n → memReadU64 m (info.infoPtr + 16) = info.dataLen
  | 0, _, _, hm => by cases hm
  | n + 1, p, info, hm => by
    unfold decodeCpiInfos at hm
    rcases List.mem_cons.mp hm with rfl | hm'
    · rfl
    · exact decodeCpiInfos_self_len m n (p + 56) info hm'

private theorem readU64_eq_of_bytes (s1 s2 : SvmState) (p : Ptr)
    (hB : ∀ k : Nat, k < 8 → s1.mem (p + UInt64.ofNat k) = s2.mem (p + UInt64.ofNat k)) :
    s1.readU64 p = s2.readU64 p := by
  unfold SvmState.readU64 SvmState.readU32
  have h0 : s1.mem p = s2.mem p := by
    simpa only [show UInt64.ofNat 0 = 0 from rfl, UInt64.add_zero] using hB 0 (by decide)
  have h1 : s1.mem (p + 1) = s2.mem (p + 1) := hB 1 (by decide)
  have h2 : s1.mem (p + 2) = s2.mem (p + 2) := hB 2 (by decide)
  have h3 : s1.mem (p + 3) = s2.mem (p + 3) := hB 3 (by decide)
  have h4 : s1.mem (p + 4) = s2.mem (p + 4) := hB 4 (by decide)
  have h41 : p + 4 + 1 = p + UInt64.ofNat 5 := by
    rw [UInt64.add_assoc]
    rfl
  have h42 : p + 4 + 2 = p + UInt64.ofNat 6 := by
    rw [UInt64.add_assoc]
    rfl
  have h43 : p + 4 + 3 = p + UInt64.ofNat 7 := by
    rw [UInt64.add_assoc]
    rfl
  have h5 : s1.mem (p + 4 + 1) = s2.mem (p + 4 + 1) := by
    rw [h41]
    exact hB 5 (by decide)
  have h6 : s1.mem (p + 4 + 2) = s2.mem (p + 4 + 2) := by
    rw [h42]
    exact hB 6 (by decide)
  have h7 : s1.mem (p + 4 + 3) = s2.mem (p + 4 + 3) := by
    rw [h43]
    exact hB 7 (by decide)
  rw [h0, h1, h2, h3, h4, h5, h6, h7]

private theorem wd_slot_dataLen_ok {c : Chain} {ms : List TxAccMeta} {sg : List Pubkey}
    {ix : ByteArray} {pid : Pubkey} (S : LocalTxSetup c ms sg ix pid)
    (v u : SvmState) (hLen : 2 ≤ ms.length)
    (hRecSz1 : (S.slots.acct ⟨1, by omega⟩).data.size = 136)
    (hPoolSz0 : InsPoolOff.size.toNat ≤ (S.slots.acct ⟨0, by omega⟩).data.size)
    (hVHi : v.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (hAbove : ∀ p : Ptr, v.stackSp.toNat ≤ p.toNat → u.mem p = v.mem p)
    (hFrameSV : memEqOutside v.mem S.slots.sPre.mem
      (fun x => x.toNat < STACK_MEM_HI.toNat ∨
        (inSpan (S.slots.dataPtr 1) InsRecOff.size x ∨
          inSpan (S.slots.dataPtr 0 + InsPoolOff.totalShares) 8 x)))
    (j : Fin ms.length) :
    memReadU64 u.mem (S.slots.slotPtr j.val + ABI.accLamportsOffset + 8) =
      v.readU64 (S.slots.slotPtr j.val + ABI.accDataLenOffset) ∧
    v.readU64 (S.slots.slotPtr j.val + ABI.accDataLenOffset) ≤ MAX_ACCOUNT_DATA_LEN := by
  have hInfJ := (S.slots.slot_info (S.nonDup j)).2.1
  have hLoJ := (S.slots.slot_info (S.nonDup j)).1
  have hStkAcc : STACK_MEM_HI.toNat ≤ ACC_MEM_LO.toNat := by decide
  have h80 : ABI.accDataLenOffset.toNat = 80 := rfl
  have h88 : ABI.accDataOffset.toNat = 88 := rfl
  have hLam8 : S.slots.slotPtr j.val + ABI.accLamportsOffset + 8 =
      S.slots.slotPtr j.val + ABI.accDataLenOffset := by
    rw [UInt64.add_assoc]
    rfl
  have h80NW : (S.slots.slotPtr j.val + ABI.accDataLenOffset).toNat =
      (S.slots.slotPtr j.val).toNat + 80 := by
    rw [UInt64.toNat_add, h80, Nat.mod_eq_of_lt (by omega)]
  have hUV : memReadU64 u.mem (S.slots.slotPtr j.val + ABI.accDataLenOffset) =
      v.readU64 (S.slots.slotPtr j.val + ABI.accDataLenOffset) := by
    rw [memReadU64_eq_readU64 (s := u)]
    refine readU64_eq_of_bytes u v _ fun k hk => hAbove _ ?_
    have hKN : (UInt64.ofNat k).toNat = k := by
      rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
    have hAdd : (S.slots.slotPtr j.val + ABI.accDataLenOffset + UInt64.ofNat k).toNat =
        (S.slots.slotPtr j.val).toNat + 80 + k := by
      rw [UInt64.toNat_add, h80NW, hKN, Nat.mod_eq_of_lt (by omega)]
    omega
  have hVLen : v.readU64 (S.slots.slotPtr j.val + ABI.accDataLenOffset) =
      S.slots.sPre.readU64 (S.slots.slotPtr j.val + ABI.accDataLenOffset) := by
    refine readU64_eq_of_bytes v S.slots.sPre _ fun k hk => ?_
    have hKN : (UInt64.ofNat k).toNat = k := by
      rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
    have hAdd : (S.slots.slotPtr j.val + ABI.accDataLenOffset + UInt64.ofNat k).toNat =
        (S.slots.slotPtr j.val).toNat + 80 + k := by
      rw [UInt64.toNat_add, h80NW, hKN, Nat.mod_eq_of_lt (by omega)]
    refine hFrameSV _ fun bad => ?_
    rcases bad with low | hit
    · omega
    · rcases hit with rec | pl
      · have hInf1 := (S.slots.slot_info (S.nonDup ⟨1, by omega⟩)).2.1
        dsimp only at hInf1
        have hD1 : (S.slots.dataPtr 1).toNat = (S.slots.slotPtr 1).toNat + 88 := by
          change (S.slots.slotPtr 1 + ABI.accDataOffset).toNat = _
          rw [UInt64.toNat_add, h88, Nat.mod_eq_of_lt (by omega)]
        have hR1 : (S.slots.dataPtr 1).toNat ≤
            (S.slots.slotPtr j.val + ABI.accDataLenOffset + UInt64.ofNat k).toNat := rec.1
        have hR2 : (S.slots.slotPtr j.val + ABI.accDataLenOffset + UInt64.ofNat k).toNat <
            (S.slots.dataPtr 1).toNat + InsRecOff.size.toNat := rec.2
        have hRec136 : InsRecOff.size.toNat = 136 := rfl
        by_cases hj1 : j.val = 1
        · rw [hj1] at hAdd hR1
          omega
        · have hDisj := TxCommitFrame.slotDisjoint (Fin.ne_of_val_ne hj1)
            (S.nonDup j) (S.nonDup ⟨1, by omega⟩)
          have hSz1 : (S.slots.acct ⟨1, by omega⟩).data.size = 136 := hRecSz1
          rcases hDisj with hL | hR
          · dsimp only at hL
            omega
          · dsimp only at hR
            omega
      · have hInf0 := (S.slots.slot_info (S.nonDup ⟨0, by omega⟩)).2.1
        dsimp only at hInf0
        have hSz168 : InsPoolOff.size.toNat = 168 := rfl
        have hSz0 : 168 ≤ (S.slots.acct ⟨0, by omega⟩).data.size := by omega
        have hD0 : (S.slots.dataPtr 0).toNat = (S.slots.slotPtr 0).toNat + 88 := by
          change (S.slots.slotPtr 0 + ABI.accDataOffset).toNat = _
          rw [UInt64.toNat_add, h88, Nat.mod_eq_of_lt (by omega)]
        have hP16 : (S.slots.dataPtr 0 + InsPoolOff.totalShares).toNat =
            (S.slots.slotPtr 0).toNat + 88 + 16 := by
          have h16 : InsPoolOff.totalShares.toNat = 16 := rfl
          rw [UInt64.toNat_add, hD0, h16, Nat.mod_eq_of_lt (by omega)]
        have hP1 : (S.slots.dataPtr 0 + InsPoolOff.totalShares).toNat ≤
            (S.slots.slotPtr j.val + ABI.accDataLenOffset + UInt64.ofNat k).toNat := pl.1
        have hP2 : (S.slots.slotPtr j.val + ABI.accDataLenOffset + UInt64.ofNat k).toNat <
            (S.slots.dataPtr 0 + InsPoolOff.totalShares).toNat + (8 : UInt64).toNat := pl.2
        have h8 : (8 : UInt64).toNat = 8 := rfl
        by_cases hj0 : j.val = 0
        · rw [hj0] at hAdd hP1
          omega
        · have hDisj := TxCommitFrame.slotDisjoint (Fin.ne_of_val_ne hj0)
            (S.nonDup j) (S.nonDup ⟨0, by omega⟩)
          rcases hDisj with hL | hR
          · dsimp only at hL
            omega
          · dsimp only at hR
            omega
  have hPreLen : S.slots.sPre.readU64 (S.slots.slotPtr j.val + ABI.accDataLenOffset) =
      UInt64.ofNat (S.slots.acct j).data.size := (S.facts j.val j.isLt).dataLen
  have hSzLe : (S.slots.acct j).data.size ≤ MAX_PERMITTED_DATA_LENGTH :=
    S.sizes (ms[j.val]'j.isLt) (List.getElem_mem j.isLt)
  refine ⟨?_, ?_⟩
  · rw [hLam8]
    exact hUV
  · rw [hVLen, hPreLen]
    exact UInt64.le_iff_toNat_le.mpr (by
      have hMax : MAX_ACCOUNT_DATA_LEN.toNat = MAX_PERMITTED_DATA_LENGTH := rfl
      rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega), hMax]
      exact hSzLe)

private theorem expectedCpiInfosList_mem (v : SvmState) :
    ∀ (ps : List Ptr) (infosPtr : Ptr) (info : CpiAccountInfo),
      info ∈ expectedCpiInfosList v infosPtr ps →
      ∃ p ∈ ps, ∃ q, info = expectedCpiInfo v q p
  | [], _, _, h => by cases h
  | p :: ps, infosPtr, info, h => by
    unfold expectedCpiInfosList at h
    rcases List.mem_cons.mp h with rfl | h'
    · exact ⟨p, List.mem_cons_self .., infosPtr, rfl⟩
    · obtain ⟨p', hp', q, rfl⟩ := expectedCpiInfosList_mem v ps (infosPtr + 56) info h'
      exact ⟨p', List.mem_cons_of_mem p hp', q, rfl⟩

private theorem wd_self_dataLensValid (u v : SvmState) (inv : CpiInvocation) (infosPtr : Ptr)
    (ps : List Ptr)
    (hInfos : inv.infos = expectedCpiInfosList v infosPtr ps)
    (hInfoSelf : ∀ info ∈ inv.infos, memReadU64 u.mem (info.infoPtr + 16) = info.dataLen)
    (hOk : ∀ p ∈ ps,
      memReadU64 u.mem (p + ABI.accLamportsOffset + 8) = v.readU64 (p + ABI.accDataLenOffset) ∧
      v.readU64 (p + ABI.accDataLenOffset) ≤ MAX_ACCOUNT_DATA_LEN) :
    cpiDataLensValid u.mem u.mem inv (cpiActiveInfos u.mem inv) = true := by
  refine cpiDataLensValid_active u.mem u.mem inv ?_
  have hCheckOne : ∀ info ∈ inv.infos,
      memReadU64 u.mem (info.lamportsPtr + 8) = info.dataLen ∧
      info.dataLen ≤ MAX_ACCOUNT_DATA_LEN := by
    intro info hMem
    rw [hInfos] at hMem
    obtain ⟨p, hp, _, rfl⟩ := expectedCpiInfosList_mem v ps infosPtr info hMem
    exact hOk p hp
  unfold cpiDataLensValid
  rw [List.all_eq_true]
  intro info hMem
  by_cases hSkip : (!cpiMetaAllowsWrite u.mem inv info || !memEq32 u.mem info.ownerPtr inv.progKeyPtr) = true
  · rw [ite_eq_left hSkip]
  · rw [ite_eq_right hSkip]
    obtain ⟨hLamLen, hLeMax⟩ := hCheckOne info hMem
    have hInfSelf := hInfoSelf info hMem
    have h1 : (info.dataLen == memReadU64 u.mem (info.lamportsPtr + 8)) = true :=
      beq_iff_eq.mpr hLamLen.symm
    have h2 : decide (info.dataLen ≤ MAX_ACCOUNT_DATA_LEN) = true := decide_eq_true hLeMax
    have h3 : (memReadU64 u.mem (info.infoPtr + 16) == memReadU64 u.mem (info.lamportsPtr + 8)) = true :=
      beq_iff_eq.mpr (hInfSelf.trans hLamLen.symm)
    have h4 : decide ((memReadU64 u.mem (info.infoPtr + 16)).toNat ≤
        info.dataLen.toNat + MAX_PERMITTED_DATA_INCREASE.toNat) = true := by
      rw [hInfSelf]
      exact decide_eq_true (Nat.le_add_right _ _)
    have h5 : decide (memReadU64 u.mem (info.infoPtr + 16) ≤ MAX_ACCOUNT_DATA_LEN) = true := by
      rw [hInfSelf]
      exact h2
    simp only [h1, h2, h3, h4, h5, Bool.and_self]

/-! ### `WithdrawLive` (`WdLive`): Paying & Zero-Payout LP Exit Liveness Under `CoreAccepts` -/

private theorem wd_after_ok_abstract
    {c : Chain} {pid pool receipt owner dex mkt dest mint vault tok core : Pubkey}
    {ms : List TxAccMeta} {ix : ByteArray} {cpi : VerifyCpiHandler} {burn : UInt64}
    (S : LocalTxSetup c ms [owner] ix pid)
    (hMs : ms = Audit.withdrawMetas pool receipt owner dex mkt dest mint vault tok core)
    (hPool : PoolBound c pid pool core dex mkt mint)
    (hRec : RecBound c pid receipt pool owner)
    (hPosHyp : 0 < insWithdrawPayout c pool receipt mkt burn →
      (tok = splTokenProgId ∨ tok = splToken2022ProgId) ∧
      NonExec4 c dex mkt dest vault ∧
      pdaDerive (insPoolSeedBytes (InsPoolView.readBytes (c.acctOrEmpty pool).data).kind mkt
          (InsPoolView.readBytes (c.acctOrEmpty pool).data).cooldown
          (InsPoolView.readBytes (c.acctOrEmpty pool).data).delay
          (InsPoolView.readBytes (c.acctOrEmpty pool).data).bump) (pubkeyToBytes pid) =
        pubkeyToBytes pool ∧
      ConcreteIsOffCurvePda pool ∧
      CoreAccepts core (poolWithdrawOp (InsPoolView.readBytes (c.acctOrEmpty pool).data).kind)
        (insWithdrawPayout c pool receipt mkt burn) cpi)
    (idx : WithdrawPos → Fin ms.length)
    (hMsLen : ms.length = 10)
    (hIdx : idx .pool = ⟨0, by omega⟩ ∧ idx .receipt = ⟨1, by omega⟩ ∧
      idx .owner = ⟨2, by omega⟩ ∧ idx .dex = ⟨3, by omega⟩ ∧
      idx .mkt = ⟨4, by omega⟩ ∧ idx .dest = ⟨5, by omega⟩ ∧
      idx .mint = ⟨6, by omega⟩ ∧ idx .vault = ⟨7, by omega⟩ ∧
      idx .token = ⟨8, by omega⟩ ∧ idx .core = ⟨9, by omega⟩)
    {sClk : SvmState}
    (hSpClk : sClk.stackSp = STACK_MEM_HI - 40)
    (hClkAlloc : sClk.txDataAllocated = 0)
    (hClkAbove : ∀ x : Ptr, STACK_MEM_HI.toNat ≤ x.toNat →
      sClk.mem x = (serializeTxWithCpi c ms [owner] ix pid cpi).mem x)
    (hClkCfg : CfgEq (serializeTxWithCpi c ms [owner] ix pid cpi) sClk)
    (rd : WithdrawRead) (plan : WithdrawPlan)
    (hPlanPay : plan.payout = insWithdrawPayout c pool receipt mkt burn)
    (hRdBump : rd.bump = byteArrayRead (c.acctOrEmpty pool).data InsPoolOff.bump.toNat)
    (hFit2 : ∀ kv ∈ (withdrawReceiptWrites rd c.slot plan).words, kv.1.toNat + 8 ≤ InsRecOff.size.toNat) :
    let mid := Contract.writeWords (S.slots.dataPtr 1)
      (Contract.writeWords (S.slots.dataPtr 0) sClk (withdrawPoolWrites rd c.slot plan).words)
      (withdrawReceiptWrites rd c.slot plan).words
    ∃ post, withdrawAfter (poolOf c pool).kind rd c.slot plan (Query.slotCursor S.slots idx) mid =
      .ok () post := by
  intro mid
  let s0 := serializeTxWithCpi c ms [owner] ix pid cpi
  let k := (poolOf c pool).kind
  let pay := insWithdrawPayout c pool receipt mkt burn
  have hKeys : (ms[0]'(by omega)).key = pool ∧ (ms[1]'(by omega)).key = receipt ∧
      (ms[2]'(by omega)).key = owner ∧ (ms[3]'(by omega)).key = dex ∧
      (ms[4]'(by omega)).key = mkt ∧ (ms[5]'(by omega)).key = dest ∧
      (ms[6]'(by omega)).key = mint ∧ (ms[7]'(by omega)).key = vault ∧
      (ms[8]'(by omega)).key = tok ∧ (ms[9]'(by omega)).key = core := by
    subst hMs
    exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  by_cases hPayPos : pay > 0
  · obtain ⟨hTok, hNonExec, hPda, hOffCurve, hCoreAcc⟩ := hPosHyp hPayPos
    have hMidSp : mid.stackSp = STACK_MEM_HI - 40 := by
      dsimp only [mid]
      have hWsp (p : Ptr) (st : SvmState) (fs : Contract.Words) :
          (Contract.writeWords p st fs).stackSp = st.stackSp := by
        induction fs generalizing st with
        | nil => rfl
        | cons _ _ ih => exact ih _
      rw [hWsp, hWsp]
      exact hSpClk
    have hMidRoom : StackRoom mid 793 := by
      refine ⟨?_, ?_⟩
      · rw [hMidSp]
        decide
      · rw [hMidSp]
        decide
    have hMidCfg : CfgEq s0 mid := by
      have hWcfg (p : Ptr) (st : SvmState) (fs : Contract.Words) : CfgEq st (Contract.writeWords p st fs) := by
        induction fs generalizing st with
        | nil => exact CfgEq.refl _
        | cons _ _ ih => exact CfgEq.trans ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ (ih _)
      exact CfgEq.trans hClkCfg (CfgEq.trans (hWcfg _ _ _) (hWcfg _ _ _))
    have hPoolSz0 : InsPoolOff.size.toNat ≤ (S.slots.acct ⟨0, by omega⟩).data.size := by
      change InsPoolOff.size.toNat ≤ (c.acctOrEmpty (ms[0]'(by omega)).key).data.size
      rw [hKeys.1]
      exact hPool.2.1
    have hRecSz1 : (S.slots.acct ⟨1, by omega⟩).data.size = InsRecOff.size.toNat := by
      change (c.acctOrEmpty (ms[1]'(by omega)).key).data.size = InsRecOff.size.toNat
      rw [hKeys.2.1]
      exact hRec.2.1
    have hMidFrame : memEqOutside mid.mem s0.mem
        (fun x => x.toNat < STACK_MEM_HI.toNat ∨
          (inSpan (S.slots.dataPtr 1) InsRecOff.size x ∨
            inSpan (S.slots.dataPtr 0 + InsPoolOff.totalShares) 8 x)) := by
      intro x hx
      have hGe : STACK_MEM_HI.toNat ≤ x.toNat := Nat.le_of_not_lt fun h => hx (.inl h)
      have hNotR : ¬ inSpan (S.slots.dataPtr 1) InsRecOff.size x := fun h => hx (.inr (.inl h))
      have hNotP : ¬ inSpan (S.slots.dataPtr 0 + InsPoolOff.totalShares) 8 x :=
        fun h => hx (.inr (.inr h))
      have hWout {p : Ptr} {st : SvmState} {fs : Contract.Words}
          (hO : ∀ kv ∈ fs, (p + kv.1).toNat + 8 ≤ 2 ^ 64 ∧ ¬ inSpan (p + kv.1) 8 x) :
          (Contract.writeWords p st fs).mem x = st.mem x := by
        induction fs generalizing st with
        | nil => rfl
        | cons kv tl ih =>
          have h1 := hO kv (List.Mem.head _)
          exact (ih fun kv' hM => hO kv' (List.Mem.tail _ hM)).trans
            (mem_writeU64_outside_span st (p + kv.1) x kv.2 h1.1 h1.2)
      have hSpan0 := FrameAuto.slot_spanValid
        (FrameAuto.slot_data_subspan (S.nonDup ⟨0, by omega⟩)
          (off := InsPoolOff.totalShares) (w := 8)
          (by
            have : InsPoolOff.totalShares.toNat = 16 := rfl
            have : InsPoolOff.size.toNat = 168 := rfl
            have : (8 : UInt64).toNat = 8 := rfl
            omega))
        (S.nonDup ⟨0, by omega⟩)
      have hOut1 : ∀ kv ∈ (withdrawPoolWrites rd c.slot plan).words,
          (S.slots.dataPtr 0 + kv.1).toNat + 8 ≤ 2 ^ 64 ∧ ¬ inSpan (S.slots.dataPtr 0 + kv.1) 8 x := by
        intro kv hM
        have hList : (withdrawPoolWrites rd c.slot plan).words = [(InsPoolOff.totalShares, plan.newTotSh)] := rfl
        rw [hList, List.mem_singleton] at hM
        rw [hM]
        exact ⟨Nat.le_of_lt hSpan0.2, hNotP⟩
      have hOut2 : ∀ kv ∈ (withdrawReceiptWrites rd c.slot plan).words,
          (S.slots.dataPtr 1 + kv.1).toNat + 8 ≤ 2 ^ 64 ∧ ¬ inSpan (S.slots.dataPtr 1 + kv.1) 8 x := by
        intro kv hM
        have hFit := hFit2 kv hM
        have hSub := FrameAuto.slot_data_subspan (S.nonDup ⟨1, by omega⟩) (off := kv.1) (w := 8)
          (by
            rw [hRecSz1]
            have : (8 : UInt64).toNat = 8 := rfl
            omega)
        have hSp := FrameAuto.slot_spanValid hSub (S.nonDup ⟨1, by omega⟩)
        refine ⟨Nat.le_of_lt hSp.2, fun hIn => hNotR ?_⟩
        have hRecD : (S.slots.dataPtr 1).toNat + InsRecOff.size.toNat < 2 ^ 64 := by
          have hInfo : (S.slots.slotPtr 1).toNat + 88 + (S.slots.acct ⟨1, by omega⟩).data.size +
              ABI.maxPermittedDataIncrease.toNat < 2 ^ 64 :=
            (S.slots.slot_info (S.nonDup ⟨1, by omega⟩)).2.1
          have hD : (S.slots.dataPtr 1).toNat = (S.slots.slotPtr 1).toNat + 88 := by
            have h := FrameAuto.dataPtr_noWrap (FrameAuto.header_end_lt (S.nonDup ⟨1, by omega⟩))
            have : ABI.accDataOffset.toNat = 88 := rfl
            dsimp only [TxSlotBundle.dataPtr]
            exact this ▸ h
          rw [hRecSz1] at hInfo
          omega
        have hNW := u64_add_toNat_noWrap (a := S.slots.dataPtr 1) (b := kv.1) (by omega)
        unfold inSpan at hIn ⊢
        have : (8 : UInt64).toNat = 8 := rfl
        omega
      exact (hWout hOut2).trans ((hWout hOut1).trans (hClkAbove x hGe))
    obtain ⟨v, hVRoom, hVStack, hVCfg, hVTx, hVTab, hStage⟩ := wd_stage_forward 736
      (S.slots.slotPtr 3) (S.slots.slotPtr 4) (S.slots.slotPtr 0)
      (S.slots.slotPtr 5) (S.slots.slotPtr 6) (S.slots.slotPtr 7) (S.slots.slotPtr 8) hMidRoom
    have hFrameSV : memEqOutside v.mem s0.mem
        (fun x => x.toNat < STACK_MEM_HI.toNat ∨
          (inSpan (S.slots.dataPtr 1) InsRecOff.size x ∨
            inSpan (S.slots.dataPtr 0 + InsPoolOff.totalShares) 8 x)) := fun x hx =>
      (hVStack x fun h => h.elim (fun h1 => hx (.inl h1)) False.elim).trans (hMidFrame x hx)
    have hCfgSV : CfgEq s0 v := CfgEq.trans hMidCfg hVCfg
    let b10 : TxSlotBundle c ms [owner] ix pid 10 :=
      ⟨S.bounds, by omega, fun _ => true, fun j _ => S.slots.hNonDup ⟨j.val, by omega⟩ (S.nonDup ⟨j.val, by omega⟩)⟩
    have hValidSt : ValidSerializedInput s0 ACC_MEM_LO (txAccSpecs c ms [owner]) (UInt64.ofNat ix.size) :=
      S.bounds.valid_input_withCpi pid cpi
    have h10 : 10 ≤ (txAccSpecs c ms [owner]).length := by
      rw [txAccSpecs_length]
      omega
    have hNd10 : ∀ j (hj : j < 10), ((txAccSpecs c ms [owner])[j]'(by omega)).isDup = false :=
      fun j hj => S.slots.hNonDup ⟨j, by omega⟩ (S.nonDup ⟨j, by omega⟩)
    have hPoolLenSt : InsPoolOff.size ≤ s0.readU64 (S.slots.slotPtr 0 + ABI.accDataLenOffset) := by
      have h1 : s0.readU64 (S.slots.slotPtr 0 + ABI.accDataLenOffset) =
          UInt64.ofNat (S.slots.acct ⟨0, by omega⟩).data.size := (S.facts 0 (by omega)).dataLen
      have hLt : (S.slots.acct ⟨0, by omega⟩).data.size < 2 ^ 64 := by
        have hSz := S.sizes (ms[0]'(by omega)) (List.getElem_mem (by omega))
        change (S.slots.acct ⟨0, by omega⟩).data.size ≤ MAX_PERMITTED_DATA_LENGTH at hSz
        have : MAX_PERMITTED_DATA_LENGTH < 2 ^ 64 := by decide
        omega
      rw [h1, UInt64.le_iff_toNat_le, UInt64.toNat_ofNat', Nat.mod_eq_of_lt hLt]
      exact hPoolSz0
    have hRecLenSt : s0.readU64 (S.slots.slotPtr 1 + ABI.accDataLenOffset) = InsRecOff.size := by
      have h1 : s0.readU64 (S.slots.slotPtr 1 + ABI.accDataLenOffset) =
          UInt64.ofNat (S.slots.acct ⟨1, by omega⟩).data.size := (S.facts 1 (by omega)).dataLen
      rw [h1, hRecSz1]
      rfl
    have hPoolReg := CpiSlotEffect.record hValidSt (Nat.lt_of_lt_of_le (by decide : 0 < 10) h10)
      (hNd10 0 (by decide)) hPoolLenSt
    have hRecReg := CpiSlotEffect.record hValidSt (Nat.lt_of_lt_of_le (by decide : 1 < 10) h10)
      (hNd10 1 (by decide)) (UInt64.le_of_eq hRecLenSt.symm)
    have hTxInv : TxInv c ms [owner] ix pid cpi [] v := by
      refine ⟨S.bounds, hVRoom.2, hCfgSV, ?_⟩
      intro q hdr
      refine hFrameSV q fun bad => ?_
      rcases bad with low | hit
      · exact Nat.not_lt_of_ge (Nat.le_trans (by decide : STACK_MEM_HI.toNat ≤ ACC_MEM_LO.toNat)
          (CpiCallerFrame.CallerHeaderByte.input_le hValidSt hdr)) low
      · apply CpiCallerTransport.not_callerHeaderByte_of_inDirtyDataSlots b10 (dirty := [0, 1]) _ hdr
        rcases hit with rec | pl
        · exact ⟨1, by decide, rfl, rec.1, Nat.lt_of_lt_of_le rec.2 (Nat.add_le_add_left
            (Nat.le_trans (by decide) (Nat.le_add_left ..)) _)⟩
        · have full : inSpan (S.slots.dataPtr 0) InsPoolOff.size q := inSpan_sub_offset
            (Nat.lt_of_le_of_lt (Nat.add_le_add_left (by decide) _) hPoolReg.span.2) (by decide) pl
          exact ⟨0, by decide, rfl, full.1, Nat.lt_of_lt_of_le full.2 (Nat.add_le_add_left
            (Nat.le_trans (by decide) (Nat.le_add_left ..)) _)⟩
    let views7 := [S.slots.slotPtr 3, S.slots.slotPtr 4, S.slots.slotPtr 0,
      S.slots.slotPtr 5, S.slots.slotPtr 6, S.slots.slotPtr 7, S.slots.slotPtr 8]
    have hCallIdx : ∀ z ∈ views7, ∃ j : Fin 7, z = b10.slotPtr (wdRoute j).1.val := by
      intro z hz
      simp only [views7, List.mem_cons, List.not_mem_nil, or_false] at hz
      rcases hz with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact ⟨⟨0, by decide⟩, rfl⟩
      · exact ⟨⟨1, by decide⟩, rfl⟩
      · exact ⟨⟨2, by decide⟩, rfl⟩
      · exact ⟨⟨3, by decide⟩, rfl⟩
      · exact ⟨⟨4, by decide⟩, rfl⟩
      · exact ⟨⟨5, by decide⟩, rfl⟩
      · exact ⟨⟨6, by decide⟩, rfl⟩
    have hHeaders (j : Nat) (hj : j < 10) : inAccMem (S.slots.slotPtr j) 88 :=
      (CpiSlotEffect.slot_bounds hValidSt (Nat.lt_of_lt_of_le hj h10) (hNd10 j hj)).1.mono
        (Nat.le_add_right ..)
    have hMems : ∀ z ∈ views7, inAccMem z 88 := fun z hz =>
      let ⟨j, eq⟩ := hCallIdx z hz
      eq ▸ hHeaders _ (wdRoute j).1.isLt
    have hDistinct : (views7.map (accKey v)).Nodup :=
      CpiFunding.callerDistinct b10 hTxInv (indices := [3, 4, 0, 5, 6, 7, 8]) (by decide)
        (fun _ _ => rfl)
    have hCaller : ∀ z ∈ views7, CallerAccount v z := fun z hz =>
      let ⟨j, eq⟩ := hCallIdx z hz
      eq ▸ CpiFunding.callerAccount b10 hTxInv (i := (wdRoute j).1) rfl
    have hSlots : ∀ e ∈ withdrawEntries (S.slots.slotPtr 3) (S.slots.slotPtr 4)
        (S.slots.slotPtr 0) (S.slots.slotPtr 5) (S.slots.slotPtr 6)
        (S.slots.slotPtr 7) (S.slots.slotPtr 8),
        AgaveAuto.CallerSlotConsistent v e.1 (e.2.1 != 0) := by
      intro e he
      obtain ⟨j, rfl⟩ := List.mem_ofFn.mp (show e ∈ List.ofFn
        (fun r : Fin 7 => (b10.slotPtr (wdRoute r).1.val, (wdRoute r).2)) from he)
      apply CpiFunding.callerSlot b10 hTxInv (i := (wdRoute j).1) rfl
      by_cases write : ((wdRoute j).2.1 != 0) = true
      · have ex : (b10.acct (wdRoute j).1).executable = false := by
          match j with
          | ⟨0, _⟩ =>
            change (c.acctOrEmpty (ms[3]'(by omega)).key).executable = false
            rw [hKeys.2.2.2.1]
            exact hNonExec.1
          | ⟨1, _⟩ =>
            change (c.acctOrEmpty (ms[4]'(by omega)).key).executable = false
            rw [hKeys.2.2.2.2.1]
            exact hNonExec.2.1
          | ⟨3, _⟩ =>
            change (c.acctOrEmpty (ms[5]'(by omega)).key).executable = false
            rw [hKeys.2.2.2.2.2.1]
            exact hNonExec.2.2.1
          | ⟨5, _⟩ =>
            change (c.acctOrEmpty (ms[7]'(by omega)).key).executable = false
            rw [hKeys.2.2.2.2.2.2.2.1]
            exact hNonExec.2.2.2
          | ⟨2, _⟩ | ⟨4, _⟩ | ⟨6, _⟩ => simp [wdRoute] at write
        exact Bool.or_eq_true_iff.mpr (.inr (by simp [ex]))
      · exact Bool.or_eq_true_iff.mpr (.inl (by simpa using write))
    have hWrSlot (j : Fin 10) (hw : metaIsWritable ms (b10.key j) = true) :
        SplTokenSpecs.accCallerWritable v (S.slots.slotPtr j.val) = true :=
      (SplTokenSpecs.accCallerWritable_iff_metaIsWritable c ms [owner] ix pid b10.hB
        hTxInv.cfg.privileges (Nat.lt_of_lt_of_le j.isLt b10.hLen) (b10.hNonDup j rfl)).mpr hw
    have hPoolKeyV : accKey v (S.slots.slotPtr 0) = pool :=
      (CpiFunding.callerKey b10 hTxInv (i := 0) rfl).trans hKeys.1
    have hMktKeyV : readPubkey v (keyPtr (S.slots.slotPtr 4)) = mkt :=
      (CpiFunding.callerKey b10 hTxInv (i := 4) rfl).trans hKeys.2.2.2.2.1
    have hCoreKeyV : accKey v (S.slots.slotPtr 9) = core :=
      (CpiFunding.callerKey b10 hTxInv (i := 9) rfl).trans hKeys.2.2.2.2.2.2.2.2.2
    have hSeedClean {off n : UInt64} (fit : off.toNat + n.toNat ≤ InsPoolOff.size.toNat)
        (sep : off.toNat + n.toNat ≤ InsPoolOff.totalShares.toNat ∨
          InsPoolOff.totalShares.toNat + 8 ≤ off.toNat) :
        Avoids (S.slots.dataPtr 0 + off) n
          (fun x => inSpan (S.slots.dataPtr 1) InsRecOff.size x ∨
            inSpan (S.slots.dataPtr 0 + InsPoolOff.totalShares) 8 x) :=
      Avoids.spans₂ ((hPoolReg.field fit).disjoint hRecReg hValidSt (by decide))
        (FrameAuto.fields_disjoint hPoolReg.span fit (by decide) sep)
    have hPoolSpan : SpanValid (dataPtr (accPtr ACC_MEM_LO (txAccSpecs c ms [owner]) 0)) InsPoolOff.size :=
      inAccMem.spanValid hPoolReg.span (Nat.le_refl _)
    have hImg0 := (AccountImage.of_input b10 (st := s0) rfl 0 rfl).2
    have hPoolMemBytes : ∀ i < InsPoolOff.size.toNat, byteArrayRead (c.acctOrEmpty pool).data i =
        s0.mem (dataPtr (accPtr ACC_MEM_LO (txAccSpecs c ms [owner]) 0) + UInt64.ofNat i) := by
      intro i hi
      have hA0 : b10.acct 0 = c.acctOrEmpty pool := congrArg c.acctOrEmpty hKeys.1
      rw [← hA0]
      exact hImg0.bytes i (Nat.lt_of_lt_of_le hi (hImg0.size ▸ UInt64.le_iff_toNat_le.mp hPoolLenSt))
    have hPdaV : pdaDerive (insSeedBytes (poolTag k) (readPubkey v (keyPtr (S.slots.slotPtr 4)))
        (v.readU64 (S.slots.dataPtr 0 + InsPoolOff.cooldownSlots))
        (v.readU64 (S.slots.dataPtr 0 + InsPoolOff.withdrawDelaySlots))
        (v.readU8 (S.slots.dataPtr 0 + InsPoolOff.bump))) v.callerProgramId =
        pubkeyToBytes (accKey v (S.slots.slotPtr 0)) := by
      rw [hPoolKeyV, hMktKeyV, hTxInv.cfg.caller]
      dsimp only [TxSlotBundle.dataPtr, TxSlotBundle.slotPtr, TxSlotBundle.specs]
      rw [readU64_outside_writes hFrameSV (inAccMem_sub hPoolReg.span (off := InsPoolOff.cooldownSlots) (by decide))
          (hSeedClean (by decide) (by decide)),
        readU64_outside_writes hFrameSV (inAccMem_sub hPoolReg.span (off := InsPoolOff.withdrawDelaySlots) (by decide))
          (hSeedClean (by decide) (by decide)),
        readU8_outside_writes hFrameSV (inAccMem_sub hPoolReg.span (off := InsPoolOff.bump) (by decide))
          (hSeedClean (by decide) (by decide)),
        ← rb_u64_of_mem hPoolMemBytes hPoolSpan (off := InsPoolOff.cooldownSlots) (by decide),
        ← rb_u64_of_mem hPoolMemBytes hPoolSpan (off := InsPoolOff.withdrawDelaySlots) (by decide),
        ← rb_u8_of_mem hPoolMemBytes (off := InsPoolOff.bump) (by decide),
        wd_insSeedBytes_eq]
      exact hPda
    have hBumpEq : rd.bump = v.readU8 (S.slots.dataPtr 0 + InsPoolOff.bump) := by
      dsimp only [TxSlotBundle.dataPtr, TxSlotBundle.slotPtr, TxSlotBundle.specs]
      rw [readU8_outside_writes hFrameSV (inAccMem_sub hPoolReg.span (off := InsPoolOff.bump) (by decide))
        (hSeedClean (by decide) (by decide)),
        ← rb_u8_of_mem hPoolMemBytes (off := InsPoolOff.bump) (by decide)]
      exact hRdBump
    let L := withdrawLayout v.stackSp (S.slots.slotPtr 3) (S.slots.slotPtr 4) (S.slots.slotPtr 0)
      (S.slots.slotPtr 5) (S.slots.slotPtr 6) (S.slots.slotPtr 7) (S.slots.slotPtr 8)
    have hAdmitted : ∀ u, u.txDataAllocated = v.txDataAllocated →
        CpiInvokeSpec v u L.call (S.slots.slotPtr 9) ⟨v.stackSp - 736 + 544, 9⟩ L.entries L.views →
        memReadBytes u.mem (L.call.inv u).dataPtr 9 = [poolWithdrawOp k] ++ u64ToLeBytes pay →
        Admitted v u L.call := by
      intro u _ wire bytes
      unfold Admitted
      intro inv priv
      have hProgKey : memReadPubkey u.mem inv.progKeyPtr = core :=
        (wire.programKey_inAccMem (hHeaders 9 (by decide)) hVRoom.2).trans hCoreKeyV
      obtain ⟨hOpByte, hAmtWord⟩ := amount_packet bytes
      have hInfLen : inv.infos.length = 7 := by
        rw [wire.infos]
        rfl
      have hDecLen : ∀ (m : UInt64 → UInt8) (p : Ptr) (n : Nat),
          (decodeCpiMetas m p n).length = n := by
        intro m p n
        induction n generalizing p with
        | zero => rfl
        | succ n ih =>
          unfold decodeCpiMetas
          simp [ih]
      have hMetLen : inv.metasLen = 7 := by
        have hL := congrArg List.length wire.metas
        rw [hDecLen] at hL
        have hExp : (expectedCpiMetasList L.entries).length = 7 := rfl
        rw [hExp] at hL
        exact UInt64.toNat_inj.mp hL
      have hInfoSelf : ∀ info ∈ inv.infos, memReadU64 u.mem (info.infoPtr + 16) = info.dataLen :=
        decodeCpiInfos_self_len u.mem L.call.infosLen.toNat L.call.infosPtr
      have hSelfLens : cpiDataLensValid u.mem u.mem inv (cpiActiveInfos u.mem inv) = true := by
        have hSlotOk := wd_slot_dataLen_ok S v u (by omega) hRecSz1 hPoolSz0 hVRoom.2 wire.above hFrameSV
        refine wd_self_dataLensValid u v inv L.call.infosPtr
          [S.slots.slotPtr 3, S.slots.slotPtr 4, S.slots.slotPtr 0,
           S.slots.slotPtr 5, S.slots.slotPtr 6, S.slots.slotPtr 7, S.slots.slotPtr 8]
          wire.infos hInfoSelf ?_
        intro p hp
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
        rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · exact hSlotOk ⟨3, by omega⟩
        · exact hSlotOk ⟨4, by omega⟩
        · exact hSlotOk ⟨0, by omega⟩
        · exact hSlotOk ⟨5, by omega⟩
        · exact hSlotOk ⟨6, by omega⟩
        · exact hSlotOk ⟨7, by omega⟩
        · exact hSlotOk ⟨8, by omega⟩
      obtain ⟨hRc0, hLens, hComOk, hInc⟩ := hCoreAcc u.mem inv hProgKey wire.dataLen hOpByte hAmtWord
        hInfLen hMetLen priv hSelfLens hInfoSelf
      have hCpiEq : v.cpiHandler = cpi := hTxInv.cfg.handler
      have hTx0 : v.txDataAllocated = 0 := by
        have hWtx (p : Ptr) (st : SvmState) (fs : Contract.Words) :
            (Contract.writeWords p st fs).txDataAllocated = st.txDataAllocated := by
          induction fs generalizing st with
          | nil => rfl
          | cons _ _ ih => exact ih _
        rw [hVTx]
        dsimp only [mid]
        rw [hWtx, hWtx]
        exact hClkAlloc
      refine ⟨(cpi u.mem inv).2, hLens, ?_, ?_, ?_⟩
      · rw [hCpiEq]
        exact Prod.ext hRc0 rfl
      · exact fun _ => hComOk
      · rw [hTx0, show (0 : UInt64) + cpiTotalDataIncrease u.mem (cpi u.mem inv).2 inv
          (cpiActiveInfos u.mem inv) = cpiTotalDataIncrease u.mem (cpi u.mem inv).2 inv
          (cpiActiveInfos u.mem inv) from by simp]
        exact ⟨UInt64.zero_le, hInc⟩
    have hWr3 : metaIsWritable ms (b10.key 3) = true := by
      change metaIsWritable ms (ms[3]'(by omega)).key = true
      rw [hKeys.2.2.2.1, hMs]
      simp [Audit.withdrawMetas, metaIsWritable]
    have hWr4 : metaIsWritable ms (b10.key 4) = true := by
      change metaIsWritable ms (ms[4]'(by omega)).key = true
      rw [hKeys.2.2.2.2.1, hMs]
      simp [Audit.withdrawMetas, metaIsWritable]
    have hWr5 : metaIsWritable ms (b10.key 5) = true := by
      change metaIsWritable ms (ms[5]'(by omega)).key = true
      rw [hKeys.2.2.2.2.2.1, hMs]
      simp [Audit.withdrawMetas, metaIsWritable]
    have hWr7 : metaIsWritable ms (b10.key 7) = true := by
      change metaIsWritable ms (ms[7]'(by omega)).key = true
      rw [hKeys.2.2.2.2.2.2.2.1, hMs]
      simp [Audit.withdrawMetas, metaIsWritable]
    obtain ⟨u, t, hCpiOk, -, -, -⟩ := cpiWithdrawInsurance_exists
      (percProg := S.slots.slotPtr 9) (amount := pay) (op := poolWithdrawOp k)
      hVTab (hVRoom.mono (by decide)) (UInt64.lt_iff_toNat_lt.mpr hVRoom.1)
      hMems hCaller hDistinct
      (hWrSlot 3 hWr3) (hWrSlot 4 hWr4) (hWrSlot 5 hWr5) (hWrSlot 7 hWr7) hSlots
      (inAccMem_sub (hHeaders 4 (by decide)) (off := ABI.accKeyOffset) (by decide))
      (inAccMem_sub hPoolReg.span (off := InsPoolOff.cooldownSlots) (by decide))
      (inAccMem_sub hPoolReg.span (off := InsPoolOff.withdrawDelaySlots) (by decide))
      (by
        rw [hTxInv.cfg.caller]
        rfl)
      hPdaV (hPoolKeyV.symm ▸ hOffCurve) (hTxInv.cfg.untracked rfl) hAdmitted
    obtain ⟨post, hLog, -⟩ := Contract.logged EVT_INS_WITHDRAW rd.burn pay plan.newTotSh rd.ins t
    refine ⟨post, ?_⟩
    unfold withdrawAfter
    rw [hPlanPay, ite_eq_left hPayPos]
    have hSlotEq : ∀ q, (Query.slotCursor S.slots idx).slot q = S.slots.slotPtr (idx q).val := fun _ => rfl
    simp only [hSlotEq, congrArg Fin.val hIdx.1, congrArg Fin.val hIdx.2.2.2.1,
      congrArg Fin.val hIdx.2.2.2.2.1, congrArg Fin.val hIdx.2.2.2.2.2.1,
      congrArg Fin.val hIdx.2.2.2.2.2.2.1, congrArg Fin.val hIdx.2.2.2.2.2.2.2.1,
      congrArg Fin.val hIdx.2.2.2.2.2.2.2.2.1, congrArg Fin.val hIdx.2.2.2.2.2.2.2.2.2]
    unfold wdStage at hStage
    refine (hStage _).trans ?_
    change (do
      cpiWithdrawInsurance (S.slots.slotPtr 9) v.stackSp pay (keyPtr (S.slots.slotPtr 4))
        (S.slots.dataPtr 0 + InsPoolOff.cooldownSlots)
        (S.slots.dataPtr 0 + InsPoolOff.withdrawDelaySlots)
        rd.bump (poolWithdrawOp k) (poolTag k)
      log64 EVT_INS_WITHDRAW rd.burn pay plan.newTotSh rd.ins) v = _
    rw [hBumpEq]
    exact (bind_ok hCpiOk).trans hLog.run
  · obtain ⟨post, hLog, -⟩ := Contract.logged EVT_INS_WITHDRAW rd.burn pay plan.newTotSh rd.ins mid
    refine ⟨post, ?_⟩
    unfold withdrawAfter
    rw [hPlanPay, ite_eq_right hPayPos]
    exact hLog.run

private theorem wd_clock_cfg {s s' : SvmState} {slot : UInt64}
    (h : InsuranceModule.getClockSlot s = .ok slot s') :
    CfgEq s s' ∧ s'.txDataAllocated = s.txDataAllocated := by
  unfold InsuranceModule.getClockSlot at h
  obtain ⟨buf, s1, hAl, hR⟩ := (bind_ok_iff ..).mp h
  obtain ⟨rfl, rfl⟩ := SvmStep.ok.inj hAl
  obtain ⟨rc, s2, hSys, hR⟩ := (bind_ok_iff ..).mp hR
  obtain ⟨hRc0, hLd⟩ := SvmPeel.bind_require_ok hR
  obtain ⟨_, rfl⟩ := (loadU64_ok_iff ..).mp hLd
  unfold sysGetClock at hSys
  split at hSys
  · obtain ⟨rfl, _⟩ := SvmStep.ok.inj hSys
    exact absurd hRc0 (by decide)
  · split at hSys
    · cases hSys
    · obtain ⟨_, hs2⟩ := SvmStep.ok.inj hSys
      rw [← hs2]
      exact ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl⟩

theorem withdraw_live : WithdrawLive := by
  intro c pid pool receipt owner dex mkt dest mint vault tok core burn cpi
  dsimp only
  intro S hLive hPool hRec hBurnPos hBurnLe hShLe hCd hDel hPosHyp
  let ms := Audit.withdrawMetas pool receipt owner dex mkt dest mint vault tok core
  let ix := Audit.withdrawIx burn
  obtain ⟨hTag, hIxSz, hIxBurn⟩ := wd_ix_read 2 burn
  change byteArrayRead ix 0 = 2 at hTag
  change ix.size = 9 at hIxSz
  change byteArrayReadU64 ix 1 = burn at hIxBurn
  let S10 : StrictInput.Prefix 10 c
      (Percolator.Verify.PromiseInsBufDelayedExitFwd.withdrawMetas
        pool receipt owner dex mkt dest mint vault tok core {}) [owner] ix pid :=
    StrictInput.Prefix.ofLocal 10 S
  have hPoolNeRec : pool ≠ receipt := by
    have hNd := S.keys
    simp only [Audit.withdrawMetas, List.map_cons, List.nodup_cons, List.mem_cons] at hNd
    exact fun h => hNd.1 (.inl h)
  have hTotPos : 0 < (poolOf c pool).totalShares := by
    have h1 := UInt64.lt_iff_toNat_lt.mp hBurnPos
    have h2 := UInt64.le_iff_toNat_le.mp hBurnLe
    have h3 := UInt64.le_iff_toNat_le.mp hShLe
    change (recOf c receipt).shares.toNat ≤ (poolOf c pool).totalShares.toNat at h3
    change burn.toNat ≤ (recOf c receipt).shares.toNat at h2
    exact UInt64.lt_iff_toNat_lt.mpr (by omega)
  have hPayEq : withdrawPayout c pool receipt mkt ix =
      insWithdrawPayout c pool receipt mkt burn := by
    rw [wd_withdrawPayout_eq, hIxBurn]
  have hEn : WithdrawEnabled c ms [owner] ix pid pool receipt owner dex mkt dest mint vault tok core := by
    refine ⟨⟨?_, ?_, ?_, ?_, hPool.1, hPool.2.1, hPool.2.2.1, hPool.2.2.2.1.symm,
      hPool.2.2.2.2.1.symm, hPool.2.2.2.2.2.1.symm, hPool.2.2.2.2.2.2.symm,
      hRec.1, hRec.2.1, hRec.2.2.1, hRec.2.2.2.1, hRec.2.2.2.2,
      ?_, hShLe, hTotPos, hCd, ?_⟩,
      hPoolNeRec, ?_, ?_, ?_⟩
    · omega
    · simp [ms, Audit.withdrawMetas, metaIsWritable]
    · simp [ms, Audit.withdrawMetas, metaIsWritable]
    · simp
    · change 0 < byteArrayReadU64 ix 1
      rw [hIxBurn]
      exact hBurnPos
    · unfold withdrawMinPayout
      rw [hIxSz]
      simp [UInt64.zero_le]
    · change byteArrayReadU64 ix 1 ≤ (recOf c receipt).shares
      rw [hIxBurn]
      exact hBurnLe
    · intro hD
      obtain ⟨hP, hB, hU⟩ := hDel hD
      refine ⟨hP, ?_, hU⟩
      change byteArrayReadU64 ix 1 ≤ (recOf c receipt).pending
      rw [hIxBurn]
      exact hB
    · intro hP
      have hP' : 0 < insWithdrawPayout c pool receipt mkt burn := hPayEq ▸ hP
      obtain ⟨hTok, -, -, -, -⟩ := hPosHyp hP'
      refine ⟨?_, ?_, ?_, ?_, hTok⟩
      all_goals simp [ms, Audit.withdrawMetas, metaIsWritable]
  let s0 := serializeTxWithCpi c ms [owner] ix pid cpi
  let k := (poolOf c pool).kind
  have hMsLen : ms.length = 10 := rfl
  have hIdxProps : withdrawIndex {} .pool = ⟨0, by omega⟩ ∧
      withdrawIndex {} .receipt = ⟨1, by omega⟩ ∧
      withdrawIndex {} .owner = ⟨2, by omega⟩ ∧
      withdrawIndex {} .dex = ⟨3, by omega⟩ ∧
      withdrawIndex {} .mkt = ⟨4, by omega⟩ ∧
      withdrawIndex {} .dest = ⟨5, by omega⟩ ∧
      withdrawIndex {} .mint = ⟨6, by omega⟩ ∧
      withdrawIndex {} .vault = ⟨7, by omega⟩ ∧
      withdrawIndex {} .token = ⟨8, by omega⟩ ∧
      withdrawIndex {} .core = ⟨9, by omega⟩ :=
    ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  have hDisp := wd_dispatch_to_action (ms := ms) (cpi := cpi) S (by omega)
    (hIxSz.symm ▸ (by decide : 0 < 9)) hTag
    hPool.2.1 (withdrawIndex {}) hIdxProps
  have hClk := (fwd_clock_of InsuranceModule.getClockSlot) s0
    ⟨(by decide : 41 ≤ STACK_MEM_HI.toNat), Nat.le_refl _⟩
    (by decide : STACK_MEM_HI.toNat % 8 = 0)
  have hTime : TxExecState (fun _ => False) InsuranceModule.getClockSlot s0 c.slot _ := hClk.1
  let rd := withdrawReadOf c pool receipt dex mkt dest vault tok ix ms
  let plan := withdrawPlanOf c pool receipt dex mkt dest vault tok ix ms
  have hEv := (withdraw_eval_ok_iff S10 (rd, plan,
    (withdrawPoolWrites rd c.slot plan).words, (withdrawReceiptWrites rd c.slot plan).words)).mpr
    ⟨hEn, rfl⟩
  have hFull10 : ∀ q : WithdrawPos, S10.slots.nonDup (withdrawIndex {} q) = true :=
    fun q => S10.full (withdrawIndex {} q) (by
      cases q
      all_goals simp [withdrawIndex])
  obtain ⟨hToMid, _⟩ := (withdrawAction k).run_to_mid_state
    (withdraw_layout k) (withdraw_bounded k) S10.slots (withdrawIndex {})
    hFull10 (st := s0) rfl c.slot hTime hEv
  have hSafe := (withdraw_layout k) (Query.inputs c ms [owner] ix pid (withdrawIndex {}))
    c.slot rd plan _ _ hEv
  have hClkFr := dep_getClockSlot_frame (s := s0) rfl hTime.run
  have hClkCfg := wd_clock_cfg hTime.run
  have hOk : insCpiOk c pid ms [owner] ix cpi = true := by
    obtain ⟨post, hAfter⟩ := wd_after_ok_abstract S rfl hPool hRec hPosHyp
      (withdrawIndex {}) hMsLen hIdxProps hClkFr.1 hClkCfg.2 hClkFr.2 hClkCfg.1 rd plan hPayEq rfl
      (fun kv hM => by
        have h := hSafe.2.2.2.2.2.2 kv hM
        change kv.1.toNat + 8 ≤ (c.acctOrEmpty receipt).data.size at h
        rw [hRec.2.1] at h
        exact h)
    have hRun : InsuranceModule.dispatch ACC_MEM_LO s0 = .ok () post :=
      (hDisp.trans hToMid).trans hAfter
    unfold insCpiOk Contract.succeeded
    rw [show InsuranceModule.dispatch ACC_MEM_LO (serializeTxWithCpi c ms [owner] ix pid cpi) =
      .ok () post from hRun]
  refine ⟨hOk, ?_⟩
  obtain ⟨p1, r1, o1, d1, m1, ds1, mi1, v1, t1, co1, rs1, p', r', hMsEq', _, _, _, _, _, _, _,
    _, _, _, _, _, _, _, hPoolPost, hRecPost, hPoolV, hRecV, _⟩ :=
    withdraw_cash_only_and_bounds c pid ms [owner] ix cpi S hLive
      (hIxSz.symm ▸ (by decide : 0 < 9)) hTag hOk
  have hP1 : p1 = ⟨pool, true⟩ := by
    have := congrArg (fun l => l[0]?) hMsEq'
    simpa [ms, Audit.withdrawMetas] using this.symm
  have hR1 : r1 = ⟨receipt, true⟩ := by
    have := congrArg (fun l => l[1]?) hMsEq'
    simpa [ms, Audit.withdrawMetas] using this.symm
  subst hP1
  subst hR1
  rw [hIxBurn] at hPoolV hRecV
  exact ⟨p', r', hPoolPost, hRecPost, hPoolV, hRecV⟩

end Percolator.Insurance.Proofs

#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Insurance.Proofs."
