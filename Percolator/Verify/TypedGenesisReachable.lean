import Percolator.Verify.TypedComposition
import Percolator.Verify.TypedChainSums
import LeanSVM.Verify.TxForward
import LeanSVM.Verify.StructFrameAuto
import LeanSVM.Verify.SymExec

namespace Percolator.Verify.TypedGenesisReachable

open LeanSVM LeanSVM.Verify LeanSVM.Input LeanSVM.Math
open Percolator Percolator.TypedAccounts Percolator.Core.SimpleOps
open Percolator.Verify.TypedChainComposition
open Percolator.Verify.TypedSimpleSpecs (zeroDex handleInitDex_spec)
open LeanSVM.Verify.SplTokenSpecs
open TxForward FrameAuto TxCommitFrame HandlerAuto WireAuto SymExec

local elab "wire% " id:ident : term => pure (Lean.mkConst (Lean.mkPrivateNameCore
  `Percolator.Verify.TypedSimpleWire (`Percolator.Verify.TypedSimpleWire ++ id.getId)))
local elab "spec% " id:ident : term => pure (Lean.mkConst (Lean.mkPrivateNameCore
  `Percolator.Verify.TypedSimpleSpecs (`Percolator.Verify.TypedSimpleSpecs ++ id.getId)))
local elab "spl% " id:ident : term => pure (Lean.mkConst (Lean.mkPrivateNameCore
  `LeanSVM.Verify.SplTokenSpecs (`LeanSVM.Verify.SplTokenSpecs ++ id.getId)))
local elab "cpi% " id:ident : term => pure (Lean.mkConst (Lean.mkPrivateNameCore
  `LeanSVM.Verify.TypedCpiExt (`LeanSVM.Verify.TxSlotBundle ++ id.getId)))

local notation "vaultW " b:max => fun x : Ptr => inSpan (TxSlotBundle.slotPtr b 1 + ABI.accLamportsOffset) 8 x ∨
  inSpan (AccountView.ownerPtr (TxSlotBundle.slotPtr b 3)) 213 x

local macro "peel " h:ident " into " p:rcasesPat " using " e:term : tactic =>
  `(tactic| (replace $h:ident := $e $h:ident
             obtain $p:rcasesPat := $h:ident))

private theorem closeAuth_zero {progId hCpi tokProg acc mint s0 s1} (hPol : CpiPolicyAgave progId hCpi)
    (hOk : CPI.tokenInitializeAccount3 tokProg acc mint (AccountView.keyPtr acc) s0 = .ok () s1)
    (hHand : s0.cpiHandler = hCpi) (hSpLo : 224 ≤ s0.stackSp.toNat) (hSpHi : s0.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (hTokLo : ACC_MEM_LO.toNat ≤ tokProg.toNat) (hTokNW : tokProg.toNat + 88 < 2 ^ 64)
    (hTokId : accKey s0 tokProg = splTokenProgId) (hAccLo : ACC_MEM_LO.toNat ≤ acc.toNat)
    (hAccNW : acc.toNat + 253 < 2 ^ 64) : s1.readU32 (AccountView.dataPtr acc + 129) = 0 := by
  have hKey := keyPtr_toNat_of_lt (a := acc) (by omega)
  unfold CPI.tokenInitializeAccount3 at hOk
  simp only [bind_ok_iff] at hOk
  obtain ⟨b, sA, hAlloc, _, sD0, hD0, _, sD1, hD1, _, sM0, hM0, _, sM1, hM1, _, sI0, hI0, _, sI1, hI1, _, sPrep,
    hIx, rc, _, hSys, check⟩ := hOk
  obtain ⟨hRc0, rfl⟩ := (spl% require_ok_elim) check
  obtain rfl : rc = 0 := beq_iff_eq.mp hRc0
  have hStackLt : STACK_MEM_HI.toNat < ACC_MEM_LO.toNat := by decide
  have h32 : (32 : UInt64).toNat = 32 := rfl
  have h224 : (224 : UInt64).toNat = 224 := rfl
  obtain ⟨_, hb, hsA⟩ := (spl% stackAlloc_ok) (n := 224) (by decide) (by omega) hAlloc
  have h40 := (spl% ptr_add) (b := b) 40 40 (by omega)
  have h56 : (b + 40 + 16).toNat = b.toNat + 56 := by rw [(spl% ptr_add) 16 16 (by omega), h40]
  have h72 := (spl% ptr_add) (b := b) 72 72 (by omega)
  have h128 : (b + 72 + 56).toNat = b.toNat + 128 := by rw [(spl% ptr_add) 56 56 (by omega), h72]
  have h184 := (spl% ptr_add) (b := b) 184 184 (by omega)
  have h185 : (b + 184 + 1).toNat = b.toNat + 185 := by rw [(spl% ptr_add) 1 1 (by omega), h184]
  have hsD0 := (spl% storeU8_ok_elim) hD0
  rw [u64_add_0] at hsD0
  have hsD1 := (pubkeyCopy_ok_iff (b + 184 + 1) _ sD0 sD1 (Or.inl (by omega)) (by omega) (by omega)).mp hD1
  obtain ⟨_, mHand0, _, _, _, _, _, meta0⟩ := writeMeta_ok_spec _ _ _ _ _ _ (by omega) hM0
  obtain ⟨_, mHand1, _, _, _, _, _, meta1⟩ := writeMeta_ok_spec _ _ _ _ _ _ (by omega) hM1
  obtain ⟨_, iHand0, _, _, _, _, _, data0, _, _, _, info0⟩ := writeAccountInfo_ok_spec _ _ _ _ (by omega) hI0
  obtain ⟨_, iHand1, _, _, _, _, _, _, _, _, _, info1⟩ := writeAccountInfo_ok_spec _ _ _ _ (by omega) hI1
  obtain ⟨_, ixHand, _, _, prog, _, _, data, len, ixFrame⟩ :=
    writeInstruction_ok_spec _ _ _ _ _ _ _ _ (by omega) hIx
  change memEqOutside sM0.mem sD1.mem (inSpanNat (b + 40) 10) at meta0
  change memEqOutside sM1.mem sM0.mem (inSpanNat (b + 40 + 16) 10) at meta1
  change memEqOutside sI0.mem sM1.mem (inSpanNat (b + 72) 51) at info0
  change memEqOutside sI1.mem sI0.mem (inSpanNat (b + 72 + 56) 51) at info1
  change memEqOutside sPrep.mem sI1.mem (inSpanNat b 40) at ixFrame
  have opCode : sPrep.readU8 (b + 184) = 18 := by svm_frame_close
  have accData : memReadU64 sPrep.mem (b + 72 + 24) = acc.dataPtr := by
    rw [memReadU64_eq_readU64, ← data0]
    svm_frame_close
  have tokKey : readPubkey sPrep (AccountView.keyPtr tokProg) = readPubkey s0 (AccountView.keyPtr tokProg) := by
    svm_frame_close
  obtain ⟨_, _, _, proposedMem, call, _, _, _, _, postMem⟩ := sysInvokeSignedC_ok0_elim b (b + 72) 2 0 0 sPrep s1 hSys
  let inv := decodeCpiInvocation sPrep.mem b (b + 72) 2 0 0 sPrep.callerProgramId sPrep.txDataAllocated
  have spl : isSplTokenV1Inv sPrep.mem inv := (isSplTokenV1Inv_iff_readPubkey sPrep inv).mpr
    ((congrArg (readPubkey sPrep) (show inv.progKeyPtr = _ from prog)).trans (tokKey.trans hTokId))
  have handler : sPrep.cpiHandler = hCpi := by
    rw [ixHand, iHand1, iHand0, mHand1, mHand0, hsD1, hsD0, hsA]
    exact hHand
  obtain ⟨wr, own, _, sz, _, _, _, _, fields⟩ := defaultCpiHandler_splInitializeAccount3_ok sPrep.mem proposedMem
    inv _ _ [] spl (UInt64.le_of_eq len.symm) ((congrArg sPrep.mem (show inv.dataPtr = _ from data)).trans opCode)
    rfl ((hPol.1 sPrep.mem inv (Or.inl spl)).symm.trans (handler ▸ call))
  have hData := dataPtr_toNat_of_lt (a := acc) (by omega)
  obtain ⟨_, _, _, zero, _, _, _⟩ := fields (accData ▸ show acc.dataPtr.toNat + 165 ≤ 2 ^ 64 by omega)
  simp only [accData] at zero
  have h72 := (spl% ptr_add) (b := acc.dataPtr) 72 72 (by omega)
  have h108 := (spl% ptr_add) (b := acc.dataPtr) 108 108 (by omega)
  have h129 := (spl% ptr_add) (b := acc.dataPtr) 129 129 (by omega)
  have h4 : (4 : UInt64).toNat = 4 := rfl
  have h165 : (165 : UInt64).toNat = 165 := rfl
  rw [readU32_eq_of_memEqRange (s2 := { SvmState.empty with mem := fun _ => 0 }) (by omega) fun x hx => by
    unfold inSpan at hx
    have offset : x - memReadU64 sPrep.mem (b + 72 + 24) < 165 := by
      rw [accData, UInt64.lt_iff_toNat_lt, u64_sub_toNat_noWrap (by omega)]
      omega
    rw [postMem x, cpiAddrWritable_of_owned_data sPrep.mem proposedMem inv _ x (List.mem_cons_self ..)
      (cpiMetaAllowsWrite_of_calleeWritable sPrep.mem inv 0 _ wr) own (sz ▸ by decide) (sz ▸ offset)]
    exact zero x ⟨by omega, by omega⟩ fun he => absurd (congrArg UInt64.toNat he) (by omega)]
  simp [SvmState.readU32]

/-- The account state before InitDex. `tryFindPda` models the canonical vault address and bump. -/
structure CleanGenesis (w : TypedWorld) (c : Chain) (mintKey payer : Pubkey) : Prop where
  dex : ∃ a, c.accts w.dexKey = some a ∧ a.owner = w.progId ∧
    a.data = ByteArray.mk (Array.replicate Dex.size.toNat 0)
  vault : (c.acctOrEmpty w.vaultKey).owner = systemProgId ∧
    (c.acctOrEmpty w.vaultKey).data.size = 0
  vaultAddress : tryFindPda (u32ToLeBytes TAG_DEX_VAULT ++ pubkeyToBytes w.dexKey)
    (pubkeyToBytes w.progId) = some (pubkeyToBytes w.vaultKey, w.vaultBump)
  mint : ∃ a, c.accts mintKey = some a ∧ a.owner = splTokenProgId ∧
    a.data.size = 82 ∧ byteArrayRead a.data 45 = 1
  payerFunds : (2_039_280 : UInt64) ≤ (c.acctOrEmpty payer).lamports
  noMarket : ∀ k a, c.accts k = some a → ¬ IsMktAcct w.progId a
  noPortfolio : ∀ k a, c.accts k = some a → ¬ IsPflAcct w.progId a

/-- Fields and account exclusions specific to the state immediately after InitDex. -/
structure GenesisFields (w : TypedWorld) (c : Chain) (mintKey : Pubkey) : Prop where
  quoteMint : (dexOf (c.acctOrEmpty w.dexKey)).quoteMint = mintKey
  nextMarketId : (dexOf (c.acctOrEmpty w.dexKey)).nextMarketId = 1
  vaultBalance : (dexOf (c.acctOrEmpty w.dexKey)).vaultBalance = 0
  capital : (dexOf (c.acctOrEmpty w.dexKey)).totalCapital = 0
  insurance : (dexOf (c.acctOrEmpty w.dexKey)).totalInsurance = 0
  residual : (dexOf (c.acctOrEmpty w.dexKey)).totalResidual = 0
  rewards : (dexOf (c.acctOrEmpty w.dexKey)).totalRewards = 0
  buffer : (dexOf (c.acctOrEmpty w.dexKey)).totalBuffer = 0
  vaultMint : (c.acctOrEmpty w.vaultKey).splMint = mintKey
  vaultAmount : (c.acctOrEmpty w.vaultKey).splAmount = 0
  vaultCloseAuthority : (c.acctOrEmpty w.vaultKey).splCloseAuthOpt = 0
  noMarket : ∀ k a, c.accts k = some a → ¬ IsMktAcct w.progId a
  noPortfolio : ∀ k a, c.accts k = some a → ¬ IsPflAcct w.progId a

/-- Account keys in the deployment-specific positions of InitDex. -/
structure InitDexKeys (w : TypedWorld) (metas : List TxAccMeta) (mintKey payer : Pubkey) : Prop where
  dex : metas[0]?.map TxAccMeta.key = some w.dexKey
  payer : metas[1]?.map TxAccMeta.key = some payer
  mint : metas[2]?.map TxAccMeta.key = some mintKey
  vault : metas[3]?.map TxAccMeta.key = some w.vaultKey

private theorem pre_ok {α : Type} {m : SolanaM α} (hf : CpiHandlerFree m) {c metas signers ix p hCpi} {a : α}
    (h : m (serializeTxWithCpi c metas signers ix p hCpi) = .ok a (serializeTxWithCpi c metas signers ix p hCpi)) :
    m (serializeTx c metas signers ix p) = .ok a (serializeTx c metas signers ix p) :=
  hf defaultCpiHandler _ _ _ h

private theorem dispatch_initDex {c metas signers ix p hCpi} (bounds : AgaveTxBounds c metas signers ix)
    (nonempty : 0 < ix.size) (opcode : byteArrayRead ix 0 = IxOp.initDex) :
    Core.dispatch ACC_MEM_LO (serializeTxWithCpi c metas signers ix p hCpi) =
      handleInitDex ACC_MEM_LO (serializeTxWithCpi c metas signers ix p hCpi) := by
  have hSize : (UInt64.ofNat ix.size).toNat = ix.size := Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (by omega) bounds.2.2)
  have hByte := serializeTx_ix_byte c metas signers ix p bounds.2.2 (i := 0) nonempty
  rw [show UInt64.ofNat 0 = 0 from rfl, u64_add_0, opcode] at hByte
  rw [dispatch_eq_route (serializeTxWithCpi_valid_input_of_bounds c metas signers ix p hCpi bounds).parseIxOnly_valid
    ((congrArg (1 ≤ ·) hSize).mpr nonempty)]
  exact congrArg (route · ACC_MEM_LO _) hByte

/-- A successful opcode-0 program transaction: an InitDex execution within the Agave step relation. -/
inductive InitDexStep (w : TypedWorld) (c : Chain) (signers : List Pubkey)
    (mintKey payer : Pubkey) : Chain → Prop where
  | committed {metas : List TxAccMeta} {ix : ByteArray} {hCpi : VerifyCpiHandler} {post : SvmState}
      (keys : InitDexKeys w metas mintKey payer)
      (bounds : AgaveTxBounds c metas signers ix)
      (signerPolicy : ExtendedSignerOk w.isOffCurve w.allowedSigners w.allowedInboundPdas signers)
      (payerSigned : payer ∈ signers)
      (cpiPolicy : CpiPolicyAgave w.progId hCpi)
      (nonempty : 0 < ix.size) (opcode : byteArrayRead ix 0 = IxOp.initDex)
      (run : Core.dispatch ACC_MEM_LO (serializeTxWithCpi c metas signers ix w.progId hCpi) =
        .ok () post) :
      InitDexStep w c signers mintKey payer (commitTx c metas signers post)

/-- A successful top-level InitDex under the standard runtime is an InitDex step (payer signed). -/
theorem InitDexStep.ofTargetTx (w : TypedWorld) {c : Chain} {metas : List TxAccMeta}
    {signers : List Pubkey} {ix : ByteArray} {mintKey payer : Pubkey} {post : SvmState}
    (keys : InitDexKeys w metas mintKey payer) (bounds : AgaveTxBounds c metas signers ix)
    (signerPolicy : ∀ k ∈ signers, w.allowedSigners k ∧ ¬ w.isOffCurve k)
    (nonempty : 0 < ix.size) (opcode : byteArrayRead ix 0 = IxOp.initDex)
    (run : Core.dispatch ACC_MEM_LO (serializeTx c metas signers ix w.progId) = .ok () post) :
    InitDexStep w c signers mintKey payer
      (executeChainTxnWithCpi c w.progId Core.dispatch metas signers ix defaultCpiHandler) := by
  have exec := (serializeTxWithCpi_default c metas signers ix w.progId).symm ▸ run
  obtain ⟨b, signed, _⟩ := handleInitDex_spec bounds
    ((serializeTxWithCpi_default ..) ▸ (dispatch_initDex bounds nonempty opcode).symm.trans exec)
  have payerKey : some b.adminKey = some payer := (congrArg (Option.map TxAccMeta.key)
    (List.getElem?_eq_getElem (Nat.lt_of_lt_of_le (by decide : 1 < 6) b.tx.hLen))).symm.trans keys.payer
  simp only [executeChainTxnWithCpi, exec]
  exact .committed keys bounds (fun k hk => Or.inl (signerPolicy k hk)) (Option.some.inj payerKey ▸ signed)
    (defaultCpiHandler_satisfies_cpiPolicyAgave _) nonempty opcode exec

theorem InitDexStep.toAgaveStep {w : TypedWorld} {c c' : Chain} {signers : List Pubkey}
    {mintKey payer : Pubkey} (h : InitDexStep w c signers mintKey payer c') :
    w.Step c c' signers := by
  obtain @⟨metas, ix, hCpi, post, -, bounds, signerPolicy, -, cpiPolicy, -, -, run⟩ := h
  have agave : w.Step c (executeChainTxnWithCpi c w.progId Core.dispatch metas signers ix hCpi) signers :=
    ProgramAgaveStep.matcherTx c metas signers ix hCpi cpiPolicy trivial bounds signerPolicy
  simpa only [executeChainTxnWithCpi, run] using agave

/-- The transaction's ABI exits successfully with the same state used by the commit. -/
theorem InitDexStep.entrypoint_ok {w : TypedWorld} {c c' : Chain} {signers : List Pubkey}
    {mintKey payer : Pubkey} (h : InitDexStep w c signers mintKey payer c') :
    ∃ metas ix hCpi post,
      InitDexKeys w metas mintKey payer ∧ byteArrayRead ix 0 = IxOp.initDex ∧
      Core.entrypoint ACC_MEM_LO (serializeTxWithCpi c metas signers ix w.progId hCpi) = (0, post) ∧
      c' = commitTx c metas signers post := by
  obtain ⟨keys, -, -, -, -, -, opcode, run⟩ := h
  exact ⟨_, _, _, _, keys, opcode, entrypoint_of_dispatch_ok run, rfl⟩

/-- A successful InitDex establishes the chain invariant and the initial ledger and vault fields. -/
theorem genesis_initDex_establishes_globalInv (w : TypedWorld) {c0 c1 : Chain}
    {signers : List Pubkey} {mintKey payer : Pubkey}
    (genesis : CleanGenesis w c0 mintKey payer) (step : InitDexStep w c0 signers mintKey payer c1) :
    w.Inv c1 ∧ GenesisFields w c1 mintKey := by
  obtain @⟨metas, ix, hCpi, sPost, keys, hB, -, -, hPol, nonempty, opcode, hRun⟩ := step
  rw [dispatch_initDex hB nonempty opcode] at hRun
  unfold handleInitDex at hRun
  peel hRun into ⟨⟨_, _, _, _, _, _, _, _⟩, hUnp, hRun⟩ using bind_pureM_ok ((wire% pureM_unpack_initDex) _)
  obtain ⟨_, b, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ :=
    Lifecycle.InitDexAccs.unpack_sound hB (pre_ok ((wire% cpiFree_unpack_initDex) _) hUnp)
  have nd := b.allNonDup
  replace hRun := (SvmPeel.bind_require_ok hRun).2
  peel hRun into ⟨_, _, hRun⟩ using bind_pureM_ok (PureM.requireSigner _)
  peel hRun into ⟨_, hWV, hRun⟩ using bind_pureM_ok (PureM.requireWritable _)
  have hWrtV := (b.tx.lift_checkWritable (nd 3) (pre_ok ((wire% cpiFree_requireWritable) _) hWV)).1
  peel hRun into ⟨_, _, hRun⟩ using bind_pureM_ok (PureM.isSigner _)
  replace hRun := (SvmPeel.bind_require_ok hRun).2
  peel hRun into ⟨_, hFD, hRun⟩ using bind_pureM_ok (PureM.bind (PureM.requireWritable _) fun _ =>
    PureM.bind ((wire% pureOwnedCM) _ _ _) fun _ => (wire% pureUninitCM) _ _)
  obtain ⟨-, hWrtD, oldD, hd, hDOwn, sd, -, vd⟩ := (wire% fresh_slot) b.tx (nd 0) (by decide)
    (pre_ok ((wire% cpiFree_checkFresh) _ _ _) hFD)
  replace vd : SpanValid (AccountView.dataPtr (b.tx.slotPtr 0)) Dex.size := vd
  peel hRun into ⟨⟨⟩, sCT, hCT, hRun⟩ using (bind_ok_iff ..).mp
  obtain ⟨tokId, rfl⟩ := (wire% core_checkTokenProg_ok) hCT
  peel hRun into ⟨⟨⟩, sCS, hCS, hRun⟩ using (bind_ok_iff ..).mp
  obtain ⟨sysId, rfl⟩ := (wire% core_checkSysProg_ok) hCS
  have tokKey : b.tx.key 4 = splTokenProgId :=
    (b.tx.lift_read_keyPtr (nd 4)).symm.trans ((serializeTxWithCpi_accKey ..).symm.trans tokId)
  have sysKey : b.tx.key 5 = systemProgId :=
    (b.tx.lift_read_keyPtr (nd 5)).symm.trans ((serializeTxWithCpi_accKey ..).symm.trans sysId)
  svm_peel_fast hRun
  simp only [SplMintHeader.get_isInitialized, SplMintHeader.get_decimals] at hRun
  svm_peel_fast hRun
  obtain ⟨sf, freeze, hRun⟩ := Percolator.Verify.KernelSpecs.do_if_jp_ok hRun
  obtain rfl : sf = serializeTxWithCpi c0 metas signers ix w.progId hCpi := by
    split at freeze <;> simp_all only [require_ok_iff, pure_ok_iff]
  svm_peel_fast hRun
  obtain ⟨top, transfer, hRun⟩ := Percolator.Verify.KernelSpecs.do_if_jp_ok hRun
  have i0 := b.tx.slot_info (nd ⟨0, by decide⟩)
  have i1 := b.tx.slot_info (nd ⟨1, by decide⟩)
  have i2 := b.tx.slot_info (nd ⟨2, by decide⟩)
  have i3 := b.tx.slot_info (nd ⟨3, by decide⟩)
  have i4 := b.tx.slot_info (nd ⟨4, by decide⟩)
  have i5 := b.tx.slot_info (nd ⟨5, by decide⟩)
  dsimp only at i0 i1 i2 i3 i4 i5
  have pad : ABI.maxPermittedDataIncrease.toNat = 10240 := rfl
  have n165 : (165 : UInt64).toNat = 165 := rfl
  have n200 : (200 : UInt64).toNat = 200 := rfl
  have n224 : (224 : UInt64).toNat = 224 := rfl
  have fits (i : Fin 6) : WithinSlot b.tx i (b.tx.slotPtr i.val + ABI.accLamportsOffset) 8 :=
    slot_subspan (nd i) (by simp [slotSize, ABI.accLamportsOffset, ABI.maxPermittedDataIncrease])
  obtain ⟨topFrame, hH1, hLow, hHigh⟩ : MemStackOr b.tx.sPre top (fun x =>
      inSpan (b.tx.slotPtr 1 + ABI.accLamportsOffset) 8 x ∨ inSpan (b.tx.slotPtr 3 + ABI.accLamportsOffset) 8 x) ∧
      top.cpiHandler = hCpi ∧ 1024 ≤ top.stackSp.toNat ∧ top.stackSp.toNat ≤ STACK_MEM_HI.toNat := by
    split at transfer
    · obtain ⟨stack, handler, _, _, _, _, _, _, _, _, _, mem⟩ := systemTransfer_ok hPol rfl
        (show 200 ≤ STACK_MEM_HI.toNat by decide) (show STACK_MEM_HI.toNat ≤ STACK_MEM_HI.toNat by decide)
        i5.1 (by omega) sysId i1.1 (by omega) i3.1 (by omega)
        (slots_disjoint (fits 1) (fits 3) (by decide) (nd 1) (nd 3)) transfer
      rw [stack]
      exact ⟨mem, handler, show 1024 ≤ (STACK_MEM_HI - 200).toNat by decide,
        show (STACK_MEM_HI - 200).toNat ≤ STACK_MEM_HI.toNat by decide⟩
    · obtain ⟨_, rfl⟩ := (pure_ok_iff ..).mp transfer
      exact ⟨fun x _ => rfl, rfl, show 1024 ≤ STACK_MEM_HI.toNat by decide,
        show STACK_MEM_HI.toNat ≤ STACK_MEM_HI.toNat by decide⟩
  have W1 : MemStackOr b.tx.sPre top (vaultW b.tx) := by svm_frame_close
  have k0 := keyPtr_toNat_of_lt (a := b.tx.slotPtr 0) (by omega)
  have k3 := keyPtr_toNat_of_lt (a := b.tx.slotPtr 3) (by omega)
  have k4 := keyPtr_toNat_of_lt (a := b.tx.slotPtr 4) (by omega)
  have hVault : WithinSlot b.tx 3 (AccountView.ownerPtr (b.tx.slotPtr 3)) 213 :=
    slot_subspan (nd 3) (by simp [slotSize, ABI.accOwnerOffset, ABI.maxPermittedDataIncrease])
  have hdr {s} (fr : MemStackOr b.tx.sPre s (vaultW b.tx)) (i : Fin 6) (h : i.val ∉ [1, 3]) :=
    (cpi% slot_hdr_unchanged_of_memStackOr) b.tx (fr.weaken fun _ hx => hx.elim
      (fun h => ⟨1, by decide, nd 1, (wire% withinSlot_full) (fits 1) h⟩)
      fun h => ⟨3, by decide, nd 3, (wire% withinSlot_full) hVault h⟩) (nd i) h
  have keyAt {s} fr (i : Fin 6) h := (b.tx.slot_hdr_info_of_unchanged (s := s) (nd i) (hdr fr i h)).1
  have keySlot : WithinSlot b.tx 3 (AccountView.keyPtr (b.tx.slotPtr 3)) 32 :=
    slot_subspan (nd 3) (by simp [slotSize, ABI.accKeyOffset, ABI.maxPermittedDataIncrease])
  have d31 := slots_disjoint keySlot (fits 1) (by decide) (nd 3) (nd 1)
  have own3 := ownerPtr_toNat_of_lt (a := b.tx.slotPtr 3) (by omega)
  have data3 := dataPtr_toNat_of_lt (a := b.tx.slotPtr 3) (by omega)
  peel hRun into ⟨⟨⟩, s2, hAlloc, hRun⟩ using (bind_ok_iff ..).mp
  obtain ⟨sp2, _, h2, _, _, _, _, _, _, _, _, allocFrame⟩ := systemAllocateSigned_memStackOr hPol hH1
    (by omega) hHigh i5.1 (by omega) (keyAt W1 5 (by decide) |>.trans sysKey) i3.1 (by omega) (by omega)
    (by omega) hAlloc
  have W2 : MemStackOr b.tx.sPre s2 (vaultW b.tx) := by svm_frame_close
  have sp2' : s2.stackSp.toNat = top.stackSp.toNat - 200 := by rw [sp2, u64_sub_toNat_noWrap (by omega), n200]
  peel hRun into ⟨⟨⟩, s3, hAssign, hRun⟩ using (bind_ok_iff ..).mp
  obtain ⟨sp3, _, h3, _, _, _, assignFrame⟩ := systemAssignSigned_memStackOr hPol (h2.trans hH1)
    (by omega) (by omega) i5.1 (by omega) (keyAt W2 5 (by decide) |>.trans sysKey) i3.1 (by omega)
    (by omega) (by omega) (by omega) (by omega) hAssign
  have sp3' : s3.stackSp.toNat = s2.stackSp.toNat - 224 := by rw [sp3, u64_sub_toNat_noWrap (by omega), n224]
  have W3 : MemStackOr b.tx.sPre s3 (vaultW b.tx) := by svm_frame_close
  peel hRun into ⟨⟨⟩, s4, hInit, hRun⟩ using (bind_ok_iff ..).mp
  obtain ⟨_, _, _, _, own, len, _, mint, auth, bal, state, del, _, initFrame⟩ :=
    tokenInitializeAccount3_memStackOr hPol (h3.trans (h2.trans hH1)) (by omega) (by omega)
    i4.1 (by omega) (keyAt W3 4 (by decide) |>.trans tokKey) i3.1 (by omega) i2.1 (by omega)
    (by omega) (by omega) hInit
  have close := closeAuth_zero hPol hInit (h3.trans (h2.trans hH1)) (by omega) (by omega) i4.1 (by omega)
    (keyAt W3 4 (by decide) |>.trans tokKey) i3.1 (by omega)
  have W4 : MemStackOr b.tx.sPre s4 (vaultW b.tx) := by svm_frame_close
  have vaultKey {s} (fr : MemStackOr b.tx.sPre s (vaultW b.tx)) :
      readPubkey s (AccountView.keyPtr (b.tx.slotPtr 3)) = b.tx.key 3 := by
    refine ((wire% readPubkey_eq_of_disj_W) (pk := AccountView.keyPtr (b.tx.slotPtr 3))
      (b.tx.keyPtr_spanValid (i := 3) (nd 3)) fr fun x hKey h => ?_).trans (b.tx.lift_read_keyPtr (i := 3) (nd 3))
    refine h.elim (not_inSpan_of_spansDisjoint (spansDisjoint_symm d31) hKey) fun hv => ?_
    simp only [inSpan, UInt64.reduceToNat] at hKey hv
    omega
  have fit : Dex.size.toNat ≤ (b.tx.acct 0).data.size := Nat.le_of_eq ((wire% acct_eq) b.tx hd ▸ sd).symm
  obtain ⟨record, tailFrame⟩ := (spec% genesisRecord) vd (b.tx.keyPtr_spanValid (i := 2) (nd 2))
    (b.tx.keyPtr_spanValid (i := 3) (nd 3)) ((spec% dataKeyDisj) b.tx (by decide : (2 : Fin 6) ≠ 0) (nd 0) (nd 2) fit)
    ((spec% dataKeyDisj) b.tx (by decide : (3 : Fin 6) ≠ 0) (nd 0) (nd 3) fit) hRun
  have hdrTail : AccMemUnchanged s4 sPost (b.tx.slotPtr 0) 88 := by svm_frame_close
  have dRead := (readback_of_header (i := 0) ⟨nd 0, hWrtD⟩ ((hdr W4 0 (by decide)).trans hdrTail)).1
  have keyIs (i : Fin 6) : metas[i.val]?.map TxAccMeta.key = some (b.tx.key i) := by
    rw [List.getElem?_eq_getElem (Nat.lt_of_lt_of_le i.isLt b.tx.hLen)]
    rfl
  have dKey : b.tx.key 0 = w.dexKey := Option.some.inj ((keyIs 0).symm.trans keys.dex)
  have vKey : b.tx.key 3 = w.vaultKey := Option.some.inj ((keyIs 3).symm.trans keys.vault)
  have mKey : b.tx.key 2 = mintKey := Option.some.inj ((keyIs 2).symm.trans keys.mint)
  have old := (wire% acct_eq) b.tx hd
  have dSize : (postAcct b.tx sPost 0).data.size = Dex.size.toNat := (commitSlot_dataSize dRead).trans (old ▸ sd)
  have dRec : dexOf (postAcct b.tx sPost 0) = _ :=
    (commitSlot_readStruct dRead (svm_codec Percolator.Dex) fit).trans record
  have hdPost : (commitTx c0 metas signers sPost).accts w.dexKey = some (postAcct b.tx sPost 0) := dKey ▸ dRead.lookup
  have hvPost : (commitTx c0 metas signers sPost).accts w.vaultKey =
      some (readChainAcctFromSlot sPost w.vaultKey (b.tx.slotPtr 3) (b.tx.acct 3).executable) :=
    vKey ▸ commitTx_writable_at_slot c0 metas signers sPost hWrtV
      (Nat.lt_of_lt_of_le (by decide : 3 < 6) b.tx.hLen) rfl (b.tx.hNonDup _ (nd 3))
  have vaultSlot : WithinSlot b.tx 3 (b.tx.slotPtr 3) 253 := slot_base_span (by simp [slotSize, pad])
  have vaultValid := FrameAuto.slot_spanValid vaultSlot (nd 3)
  have vaultSame := tailFrame.accMemUnchanged vaultValid fun _ hv hw => not_inSpan_of_spansDisjoint
    (slots_disjoint (slot_data_span (nd 0) (Nat.le_trans fit (Nat.le_add_right ..))) vaultSlot (by decide) (nd 0)
      (nd 3)) hv hw
  have vLen : (sPost.readU64 (b.tx.slotPtr 3 + ABI.accDataLenOffset)).toNat = 165 := by
    rw [← vaultSame.readU64 (off := ABI.accDataLenOffset) vaultValid (by decide), len, n165]
  have dataValid := FrameAuto.slot_spanValid (slot_data_span (w := 165) (nd 3) (by simp [pad])) (nd 3)
  have same := vaultSame.subspan vaultValid (off := 88) (subSz := 165) (by decide)
  have vBound : (AccountView.dataPtr (b.tx.slotPtr 3)).toNat +
      (sPost.readU64 (b.tx.slotPtr 3 + ABI.accDataLenOffset)).toNat < 2 ^ 64 := by omega
  have vState := (readChainAcctFromSlot_byte sPost w.vaultKey _ (b.tx.acct 3).executable 108 (by omega)).trans
    ((same.readU8 (off := 108) dataValid (by decide)).symm.trans state)
  have vMint := (readChainAcctFromSlot_readPubkey sPost w.vaultKey _ (b.tx.acct 3).executable 0 (by omega)
    vBound).trans ((same.readPubkey (off := 0) dataValid (by decide)).symm.trans mint)
  have vAuth := (readChainAcctFromSlot_readPubkey sPost w.vaultKey _ (b.tx.acct 3).executable 32 (by omega)
    vBound).trans ((same.readPubkey (off := 32) dataValid (by decide)).symm.trans auth)
  have vAmount := (readChainAcctFromSlot_readU64 sPost w.vaultKey _ (b.tx.acct 3).executable 64 (by omega)
    (by omega)).trans ((same.readU64 (off := 64) dataValid (by decide)).symm.trans bal)
  have vDel := (readChainAcctFromSlot_readU32 sPost w.vaultKey _ (b.tx.acct 3).executable 72 (by omega)
    vBound).trans ((same.readU32 (off := 72) dataValid (by decide)).symm.trans del)
  have vClose := (readChainAcctFromSlot_readU32 sPost w.vaultKey _ (b.tx.acct 3).executable 129 (by omega)
    vBound).trans ((same.readU32 (off := 129) dataValid (by decide)).symm.trans close)
  let D : Pubkey → Prop := fun k => k = w.dexKey ∨ k = w.vaultKey
  have frame := (wire% accountFrame_of_avoid) (p := w.progId) (D := D) hB (W4.trans tailFrame)
    fun j hj hnd clean x hx write => by
      rcases write with (h | h) | h
      · exact (wire% lamports_disj_inSlotHeaderOrData) b.tx (nd 1) j hj hnd x hx h
      · exact (wire% disj_of_inDirtySlots) b.tx D (dirty := [3]) (fun i hi => Or.inr ((congrArg b.tx.key
          (Fin.ext (List.mem_singleton.mp hi))).trans vKey)) j hj hnd clean x hx
          ⟨3, by decide, nd 3, (wire% withinSlot_full) hVault h⟩
      · exact (wire% disj_of_inDirtyDataSlots) b.tx D (dirty := [0]) (fun i hi => Or.inl ((congrArg b.tx.key
          (Fin.ext (List.mem_singleton.mp hi))).trans dKey)) j hj hnd clean x hx
          ((wire% inDirtyDataSlots_sub) b.tx (nd 0) (List.mem_singleton_self _) fit h)
  have excludes (S : Nat) (R : ByteArray → Prop) (hS : S ≠ 0 ∧ S ≠ Dex.size.toNat ∧ S ≠ 165)
      (before : ∀ k a, c0.accts k = some a → ¬ (a.owner = w.progId ∧ a.data.size = S ∧ R a.data)) (k : Pubkey)
      (a' : ChainAcct) (hk : (commitTx c0 metas signers sPost).accts k = some a')
      (hP : a'.owner = w.progId ∧ a'.data.size = S ∧ R a'.data) : False := by
    by_cases h : D k
    · rcases h with rfl | rfl
      · exact hS.2.1 (hP.2.1.symm.trans (Option.some.inj (hk.symm.trans hdPost) ▸ dSize))
      · exact hS.2.2 (hP.2.1.symm.trans (Option.some.inj (hk.symm.trans hvPost) ▸
          (readChainAcctFromSlot_size ..).trans vLen))
    · cases hOld : c0.accts k with
      | none => exact hS.1 (hP.2.1.symm.trans ((wire% AccountFrame.absent) frame k h hOld a' hk).2)
      | some old =>
        obtain ⟨kept, hKept, hOwner, hData⟩ := (wire% AccountFrame.present) frame k old h hOld
        cases hKept.symm.trans hk
        exact before k old hOld ⟨hOwner ▸ hP.1, hData ▸ hP.2.1, hData ▸ hP.2.2⟩
  have noMarket : ∀ k a, (commitTx c0 metas signers sPost).accts k = some a → ¬ IsMktAcct w.progId a :=
    excludes _ (fun d => (Market.readBytes d).magic = MAGIC_MARKET) (by decide) genesis.noMarket
  have noPortfolio : ∀ k a, (commitTx c0 metas signers sPost).accts k = some a → ¬ IsPflAcct w.progId a :=
    excludes _ (fun d => (PortfolioHeader.readBytes d).magic = MAGIC_PORTFOLIO) (by decide) genesis.noPortfolio
  have mint3 : accKey s3 (b.tx.slotPtr 2) = mintKey := (keyAt W3 2 (by decide)).trans mKey
  have mint4 : readPubkey s4 (AccountView.keyPtr (b.tx.slotPtr (2 : Fin 6))) = mintKey :=
    (keyAt W4 2 (by decide)).trans mKey
  have hd := (wire% acctOrEmpty_some_eq) hdPost
  have hv := (wire% acctOrEmpty_some_eq) hvPost
  refine ⟨⟨_, _, hdPost, ⟨dRead.owner_eq.trans (old ▸ hDOwn), dSize, congrArg Dex.magic dRec⟩,
    (congrArg Dex.vaultPda dRec).trans ((vaultKey W4).trans vKey),
    (congrArg DexBucketsConserved dRec).mpr (rfl : (0 : Nat) = 0), hvPost,
    ⟨(vaultSame.readPubkey (off := ABI.accOwnerOffset) vaultValid (by decide)).symm.trans own,
      (readChainAcctFromSlot_size ..).trans vLen, vState⟩, vMint.trans (mint3.trans (by rw [dRec, mint4])),
    vAuth.trans ((vaultKey W3).trans vKey), vDel, dRec ▸ Nat.zero_le _, fun k a h ha _ => (noMarket k a h ha).elim,
    fun k a h ha _ => (noPortfolio k a h ha).elim⟩, ?_⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, noMarket, noPortfolio⟩ <;>
    simp only [hd, hv, dRec, ChainAcct.splMint, ChainAcct.splAmount, ChainAcct.splCloseAuthOpt, vMint, mint3, mint4,
      vAmount, vClose] <;> rfl

/-- A clean InitDex establishes the finite account sums, with an empty list of live rows. -/
theorem genesis_initDex_establishes_fullInv (w : TypedWorld) {c0 c1 : Chain}
    {signers : List Pubkey} {mintKey payer : Pubkey}
    (genesis : CleanGenesis w c0 mintKey payer) (step : InitDexStep w c0 signers mintKey payer c1) :
    TypedChainSums.TypedChainFullInvAt w.progId w.vaultKey c1 w.dexKey := by
  obtain ⟨inv, fields⟩ := genesis_initDex_establishes_globalInv w genesis step
  refine ⟨inv, TypedChainSums.TypedChainBucketSumsConserved.of_empty
    (fun k a h => fields.noPortfolio k a h.1 h.2.1)
    (fun k a h => fields.noMarket k a h.1 h.2.1) fields.capital ?_⟩
  simp [TypedChainSums.dexMarketCredit, fields.insurance, fields.buffer, fields.rewards]

/-- Every subsequent Agave trace with vault seed coverage preserves the invariant, authorities and rules
from the initialized state. -/
theorem from_genesis_initDex_agaveTrace_preserves_globalInv (w : TypedWorld) {c0 c1 cN : Chain}
    {signers : List Pubkey} {mintKey payer : Pubkey}
    (genesis : CleanGenesis w c0 mintKey payer) (step : InitDexStep w c0 signers mintKey payer c1)
    {trace : w.AgaveTrace c1 cN} (scope : VaultScopedTrace w trace) :
    w.Inv cN ∧ TypedChainGlobalInv cN w.dexKey ∧ w.Frozen c1 cN := by
  have start := (genesis_initDex_establishes_globalInv w genesis step).1
  obtain ⟨inv, frozen⟩ := TypedComposition.programAgaveTrace_preserves_globalInv w scope start
  exact ⟨inv, TypedChainGlobalInvAt.toInv inv, frozen⟩

end Percolator.Verify.TypedGenesisReachable

#print axioms Percolator.Verify.TypedGenesisReachable.genesis_initDex_establishes_globalInv
#print axioms Percolator.Verify.TypedGenesisReachable.from_genesis_initDex_agaveTrace_preserves_globalInv
