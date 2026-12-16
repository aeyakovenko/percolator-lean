import Percolator.Verify.TypedAuthenticCorePoolCpi

/-!
`.committed`-mode linked Core transaction serializer (`serializeLinkedCoreTx`) and compositional
`VaultReplaySafe` replay combinators from marshaled CPI callee states (`cpiBaselineMem = some ...`)
to top-level `serializeTx` states (`cpiBaselineMem = none`).
-/
namespace Percolator.Verify.TypedAuthenticCoreReplayPrims

open LeanSVM LeanSVM.Verify Percolator Percolator.Core Percolator.Core.VaultOps
open Percolator.Verify.TypedChainComposition

/-- Serialize a top-level module transaction with `coreId` registered in `linkedCalleeProgs`,
so Core CPIs execute in `.committed` writeback mode and atomically propagate both Core
accounting updates and nested SPL Token vault/user balance transfers. -/
def serializeLinkedCoreTx (coreId : Pubkey) (c : Chain) (metas : List TxAccMeta)
    (sg : List Pubkey) (ix : ByteArray) (modId : Pubkey) (hCpi : VerifyCpiHandler) : SvmState :=
  { serializeTxWithCpi c metas sg ix modId hCpi with linkedCalleeProgs := [pubkeyToBytes coreId] }

theorem validSerializedInput_with_linked {s : SvmState} {input : Ptr}
    {accs : List SerializedAccSpec} {ixLen : UInt64} {lp : List (List UInt8)}
    (hv : ValidSerializedInput s input accs ixLen) :
    ValidSerializedInput { s with linkedCalleeProgs := lp } input accs ixLen :=
  ⟨hv.aboveAccLo, hv.noWrap, hv.lenLt64, hv.numAccsEq, hv.slotsValid, hv.ixLenEq⟩

theorem serializeLinkedCoreTx_valid_input_of_bounds (coreId : Pubkey) (c : Chain)
    (metas : List TxAccMeta) (sg : List Pubkey) (ix : ByteArray) (modId : Pubkey)
    (hCpi : VerifyCpiHandler) (bounds : AgaveTxBounds c metas sg ix) :
    ValidSerializedInput (serializeLinkedCoreTx coreId c metas sg ix modId hCpi)
      ACC_MEM_LO (txAccSpecs c metas sg) (UInt64.ofNat ix.size) :=
  validSerializedInput_with_linked (serializeTxWithCpi_valid_input_of_bounds c metas sg ix modId hCpi bounds)

/-- Equivalence between a marshaled CPI callee state `s1` and a `serializeTx` state `s2`. -/
def CoreVaultStateEq (s1 s2 : SvmState) : Prop :=
  s1.mem = s2.mem ∧ s1.stackSp = s2.stackSp ∧ s1.callerProgramId = s2.callerProgramId ∧
  s1.callerSlotPrivileges = s2.callerSlotPrivileges ∧ s1.cpiHandler = s2.cpiHandler ∧
  s1.linkedCalleeProgs = s2.linkedCalleeProgs ∧ s1.txDataAllocated = s2.txDataAllocated ∧
  s2.cpiBaselineMem = none

/-- A `SolanaM` action that replays identically from `s1` to `s2` under `CoreVaultStateEq`. -/
structure VaultReplaySafe {α : Type} (m : SolanaM α) : Prop where
  replay : ∀ s1 s2 a t1, CoreVaultStateEq s1 s2 → m s1 = .ok a t1 →
    ∃ t2, m s2 = .ok a t2 ∧ CoreVaultStateEq t1 t2

theorem vr_pure {α : Type} (a : α) : VaultReplaySafe (pure a : SolanaM α) :=
  ⟨fun _ s2 _ _ hEq hRun => by
    cases hRun
    exact ⟨s2, rfl, hEq⟩⟩

theorem vr_require (c : Bool) (e : UInt64) : VaultReplaySafe (SolanaM.require c e) :=
  ⟨fun _ s2 _ _ hEq hRun => by
    unfold SolanaM.require at hRun ⊢
    cases c
    · cases hRun
    · cases hRun
      exact ⟨s2, rfl, hEq⟩⟩

theorem vr_bind {α β : Type} {m : SolanaM α} {f : α → SolanaM β}
    (hm : VaultReplaySafe m) (hf : ∀ a, VaultReplaySafe (f a)) : VaultReplaySafe (m >>= f) :=
  ⟨fun s1 s2 b t1 hEq hRun => by
    obtain ⟨a, mid1, h1, h2⟩ := (bind_ok_iff ..).mp hRun
    obtain ⟨mid2, h1', hEqM⟩ := hm.replay s1 s2 a mid1 hEq h1
    obtain ⟨t2, h2', hEqT⟩ := (hf a).replay mid1 mid2 b t1 hEqM h2
    exact ⟨t2, (bind_ok_iff ..).mpr ⟨a, mid2, h1', h2'⟩, hEqT⟩⟩

theorem vr_ite {α : Type} (p : Prop) [Decidable p] {a b : SolanaM α}
    (ha : VaultReplaySafe a) (hb : VaultReplaySafe b) : VaultReplaySafe (if p then a else b) := by
  by_cases hp : p
  · simpa only [hp, ↓reduceIte] using ha
  · simpa only [hp, ↓reduceIte] using hb

theorem vr_rawLoadU8 (p : Ptr) : VaultReplaySafe (rawLoadU8 p) :=
  ⟨fun _ s2 _ _ hEq hRun => by
    cases hRun
    exact ⟨s2, by simp only [rawLoadU8, SvmState.readU8, hEq.1], hEq⟩⟩

theorem vr_loadU8 (p off : Ptr) : VaultReplaySafe (loadU8 p off) := vr_rawLoadU8 (p + off)

theorem vr_rawLoadU32 (p : Ptr) : VaultReplaySafe (rawLoadU32 p) :=
  ⟨fun _ s2 _ _ hEq hRun => by
    cases hRun
    exact ⟨s2, by simp only [rawLoadU32, SvmState.readU32, hEq.1], hEq⟩⟩

theorem vr_loadU32 (p off : Ptr) : VaultReplaySafe (loadU32 p off) := vr_rawLoadU32 (p + off)

theorem vr_rawLoadU64 (p : Ptr) : VaultReplaySafe (rawLoadU64 p) :=
  ⟨fun _ s2 _ _ hEq hRun => by
    cases hRun
    exact ⟨s2, by simp only [rawLoadU64, SvmState.readU64, SvmState.readU32, hEq.1], hEq⟩⟩

theorem vr_loadU64 (p off : Ptr) : VaultReplaySafe (loadU64 p off) := vr_rawLoadU64 (p + off)

theorem vr_storeU8 (p off : Ptr) (v : UInt8) : VaultReplaySafe (storeU8 p off v) :=
  ⟨fun _ s2 _ _ hEq hRun => by
    unfold storeU8 rawStoreU8 at hRun ⊢
    cases hRun
    exact ⟨s2.writeU8 (p + off) v, rfl, by simp only [SvmState.writeU8, hEq.1], hEq.2.1, hEq.2.2.1,
      hEq.2.2.2.1, hEq.2.2.2.2.1, hEq.2.2.2.2.2.1, hEq.2.2.2.2.2.2.1, hEq.2.2.2.2.2.2.2⟩⟩

theorem vr_storeU32 (p off : Ptr) (v : UInt32) : VaultReplaySafe (storeU32 p off v) :=
  ⟨fun _ s2 _ _ hEq hRun => by
    unfold storeU32 rawStoreU32 at hRun ⊢
    cases hRun
    refine ⟨s2.writeU32 (p + off) v, rfl, ?_, hEq.2.1, hEq.2.2.1, hEq.2.2.2.1, hEq.2.2.2.2.1,
      hEq.2.2.2.2.2.1, hEq.2.2.2.2.2.2.1, hEq.2.2.2.2.2.2.2⟩
    dsimp only [SvmState.writeU32, SvmState.writeU16, SvmState.writeU8]
    rw [hEq.1]⟩

theorem vr_storeU64 (p off : Ptr) (v : UInt64) : VaultReplaySafe (storeU64 p off v) :=
  ⟨fun _ s2 _ _ hEq hRun => by
    unfold storeU64 rawStoreU64 at hRun ⊢
    cases hRun
    refine ⟨s2.writeU64 (p + off) v, rfl, ?_, hEq.2.1, hEq.2.2.1, hEq.2.2.2.1, hEq.2.2.2.2.1,
      hEq.2.2.2.2.2.1, hEq.2.2.2.2.2.2.1, hEq.2.2.2.2.2.2.2⟩
    dsimp only [SvmState.writeU64, SvmState.writeU32, SvmState.writeU16, SvmState.writeU8]
    rw [hEq.1]⟩

theorem vr_stackAlloc (n : UInt64) : VaultReplaySafe (stackAlloc n) :=
  ⟨fun _ s2 _ _ hEq hRun => by
    unfold stackAlloc rawStackAlloc at hRun ⊢
    cases hRun
    exact ⟨{ s2 with stackSp := s2.stackSp - (n + 7 &&& 0xFFFFFFFFFFFFFFF8) }, by rw [hEq.2.1],
      hEq.1, by rw [hEq.2.1], hEq.2.2.1, hEq.2.2.2.1, hEq.2.2.2.2.1,
      hEq.2.2.2.2.2.1, hEq.2.2.2.2.2.2.1, hEq.2.2.2.2.2.2.2⟩⟩

theorem vr_sysInvokeSignedC (ix infos n seeds ns : UInt64) :
    VaultReplaySafe (sysInvokeSignedC ix infos n seeds ns) :=
  ⟨fun s1 s2 rc t1 hEq hRun => by
    obtain ⟨hMem, hSp, hPid, hPriv, hCpi, hLk, hAlloc, hBase2⟩ := hEq
    unfold sysInvokeSignedC at hRun ⊢
    have hInv : decodeCpiInvocation s1.mem ix infos n seeds ns s1.callerProgramId s1.txDataAllocated
        s1.callerSlotPrivileges
        s1.slot s1.epochStartTimestamp s1.epoch s1.leaderScheduleEpoch
        s1.unixTimestamp s1.rent s1.callerSlotOrigDataLens =
      decodeCpiInvocation s2.mem ix infos n seeds ns s2.callerProgramId s2.txDataAllocated
        s2.callerSlotPrivileges
        s2.slot s2.epochStartTimestamp s2.epoch s2.leaderScheduleEpoch
        s2.unixTimestamp s2.rent s2.callerSlotOrigDataLens := by rw [hMem, hPid, hAlloc, hPriv]
    have hMode : ∀ inv, cpiModeOf s1 inv = cpiModeOf s2 inv := fun inv => by
      unfold cpiModeOf
      rw [hMem, hLk]
    by_cases c0 : (ix == 0 || (n != 0 && infos == 0) || n > 255) = true
    · rw [ite_eq_left c0] at hRun
      cases hRun
    · rw [ite_eq_right c0] at hRun ⊢
      dsimp only at hRun ⊢
      generalize decodeCpiInvocation s2.mem ix infos n seeds ns s2.callerProgramId
        s2.txDataAllocated s2.callerSlotPrivileges
        s2.slot s2.epochStartTimestamp s2.epoch s2.leaderScheduleEpoch
        s2.unixTimestamp s2.rent s2.callerSlotOrigDataLens = inv at hInv ⊢
      rw [hInv, hMem] at hRun
      by_cases c1 : (!cpiPrivilegesValid s2.mem inv || !cpiAccountInfosValid s2.mem inv) = true
      · rw [ite_eq_left c1] at hRun
        cases hRun
      · rw [ite_eq_right c1] at hRun ⊢
        by_cases c2 : (s1.cpiBaselineMem.isSome && !cpiDirectDiffValid (s1.cpiBaselineMem.getD s2.mem)
            s2.mem s1.callerProgramId s1.cpiBaselineSlots) = true
        · rw [ite_eq_left c2] at hRun
          cases hRun
        · rw [ite_eq_right c2] at hRun
          have c2' : ¬ (s2.cpiBaselineMem.isSome && !cpiDirectDiffValid (s2.cpiBaselineMem.getD s2.mem)
              s2.mem s2.callerProgramId s2.cpiBaselineSlots) = true := by simp [hBase2]
          rw [ite_eq_right c2']
          simp only [hCpi] at hRun
          by_cases c3 : ((s2.cpiHandler s2.mem inv).1 != 0) = true
          · rw [ite_eq_left c3] at hRun
            cases hRun
          · rw [ite_eq_right c3] at hRun ⊢
            rw [hMode inv] at hRun
            by_cases c4 : (cpiModeOf s2 inv == .committed &&
                !cpiCommittedWritebackOk s2.mem (s2.cpiHandler s2.mem inv).2 inv) = true
            · rw [ite_eq_left c4] at hRun
              cases hRun
            · rw [ite_eq_right c4] at hRun ⊢
              rw [hAlloc] at hRun
              by_cases c5 : (!cpiDataLensValid s2.mem (s2.cpiHandler s2.mem inv).2 inv inv.infos) = true
              · rw [ite_eq_left c5] at hRun
                cases hRun
              · rw [ite_eq_right c5] at hRun ⊢
                by_cases c6 : (s2.txDataAllocated + cpiTotalDataIncrease s2.mem (s2.cpiHandler s2.mem inv).2
                    inv inv.infos < s2.txDataAllocated || s2.txDataAllocated + cpiTotalDataIncrease s2.mem
                    (s2.cpiHandler s2.mem inv).2 inv inv.infos > MAX_TX_DATA_ALLOC) = true
                · rw [ite_eq_left c6] at hRun
                  cases hRun
                · rw [ite_eq_right c6] at hRun ⊢
                  cases hRun
                  exact ⟨_, rfl, rfl, hSp, hPid, hPriv, rfl, hLk, rfl, by simp [hBase2]⟩⟩

theorem vr_pubkeyEq (p1 p2 : Ptr) : VaultReplaySafe (pubkeyEq p1 p2) := by
  unfold pubkeyEq
  exact vr_bind (vr_rawLoadU64 _) fun _ => vr_bind (vr_rawLoadU64 _) fun _ =>
    vr_ite _ (vr_pure _) (vr_bind (vr_rawLoadU64 _) fun _ => vr_bind (vr_rawLoadU64 _) fun _ =>
      vr_ite _ (vr_pure _) (vr_bind (vr_rawLoadU64 _) fun _ => vr_bind (vr_rawLoadU64 _) fun _ =>
        vr_ite _ (vr_pure _) (vr_bind (vr_rawLoadU64 _) fun _ => vr_bind (vr_rawLoadU64 _) fun _ =>
          vr_pure _)))

theorem vr_writeMeta (p : Ptr) (a : AccountView) (w sg : UInt8) :
    VaultReplaySafe (CPI.writeMeta p a w sg) := by
  unfold CPI.writeMeta
  exact vr_bind (vr_storeU64 ..) fun _ => vr_bind (vr_storeU8 ..) fun _ => vr_storeU8 ..

theorem vr_writeInfo (p : Ptr) (a : AccountView) :
    VaultReplaySafe (CPI.writeAccountInfo p a) := by
  unfold CPI.writeAccountInfo
  exact vr_bind (vr_rawLoadU64 _) fun _ => vr_bind (vr_rawLoadU8 _) fun _ =>
    vr_bind (vr_rawLoadU8 _) fun _ => vr_bind (vr_rawLoadU8 _) fun _ =>
    vr_bind (vr_storeU64 ..) fun _ => vr_bind (vr_storeU64 ..) fun _ =>
    vr_bind (vr_storeU64 ..) fun _ => vr_bind (vr_storeU64 ..) fun _ =>
    vr_bind (vr_storeU64 ..) fun _ => vr_bind (vr_storeU64 ..) fun _ =>
    vr_bind (vr_storeU8 ..) fun _ => vr_bind (vr_storeU8 ..) fun _ => vr_storeU8 ..

theorem vr_execXfer (tok accs4 amt : UInt64) (dec : UInt8) (signPtr : Ptr) :
    VaultReplaySafe (SplTokenSpecs.mirrorExecTransferChecked tok accs4 amt dec signPtr) := by
  unfold SplTokenSpecs.mirrorExecTransferChecked CPI.writeInstruction
  exact vr_bind (vr_loadU64 ..) fun _ => vr_bind (vr_loadU64 ..) fun _ =>
    vr_bind (vr_loadU64 ..) fun _ => vr_bind (vr_loadU64 ..) fun _ =>
    vr_bind (vr_stackAlloc _) fun _ => vr_bind (vr_storeU8 ..) fun _ =>
    vr_bind (vr_storeU64 ..) fun _ => vr_bind (vr_storeU8 ..) fun _ =>
    vr_bind (vr_writeMeta ..) fun _ => vr_bind (vr_writeMeta ..) fun _ =>
    vr_bind (vr_writeMeta ..) fun _ => vr_bind (vr_writeMeta ..) fun _ =>
    vr_bind (vr_writeInfo ..) fun _ => vr_bind (vr_writeInfo ..) fun _ =>
    vr_bind (vr_writeInfo ..) fun _ => vr_bind (vr_writeInfo ..) fun _ =>
    vr_bind (vr_bind (vr_storeU64 ..) fun _ => vr_bind (vr_storeU64 ..) fun _ =>
      vr_bind (vr_storeU64 ..) fun _ => vr_bind (vr_storeU64 ..) fun _ => vr_storeU64 ..) fun _ =>
    vr_bind (vr_sysInvokeSignedC ..) fun _ => vr_require ..

#print axioms serializeLinkedCoreTx_valid_input_of_bounds
#print axioms vr_sysInvokeSignedC
#print axioms vr_execXfer
end Percolator.Verify.TypedAuthenticCoreReplayPrims
#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedAuthenticCoreReplayPrims."
