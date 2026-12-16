import Percolator.Verify.AbstractRewardAccountComplete

/-!
Constructive SPL burn and native wSOL sink CPI execution inputs, runtime writeback boundaries,
and downstream `CompleteRewardDbTrace` induction helpers.
-/
namespace Percolator.Verify.AbstractRewardAccountCpiInputs

open LeanSVM LeanSVM.Input LeanSVM.Verify LeanSVM.Verify.MathSpecs
open Percolator Percolator.RewardModule
open Percolator.Verify.TypedRewardCompiledTrace Percolator.Verify.TypedRewardClaimTail
open Percolator.Verify.TypedRewardSettleAndTrace Percolator.Verify.TypedRewardTraceInv
open Percolator.Verify.AbstractRewardAccountDb Percolator.Verify.AbstractRewardAccountReadback
open Percolator.Verify.AbstractRewardAccountTrace Percolator.Verify.AbstractRewardAccountComplete

private theorem spl_program_flags {mem : UInt64 → UInt8} {inv : CpiInvocation}
    (program : isSplTokenV1Inv mem inv) :
    ((memReadU64 mem inv.progKeyPtr ||| memReadU64 mem (inv.progKeyPtr + 8) |||
      memReadU64 mem (inv.progKeyPtr + 16) ||| memReadU64 mem (inv.progKeyPtr + 24)) == 0) = false ∧
    (memReadU64 mem inv.progKeyPtr == 0x93a165d7e1f6dd06 &&
      memReadU64 mem (inv.progKeyPtr + 8) == 0xac79ebce46e1cbd9 &&
      memReadU64 mem (inv.progKeyPtr + 16) == 0x91375b5fed85b41c &&
      memReadU64 mem (inv.progKeyPtr + 24) == 0xa900ff7e85f58c3a) = true := by
  rcases program with ⟨w0, w1, w2, w3⟩
  rw [w0, w1, w2, w3]
  decide

private theorem len1_of_ge {k : Nat} (hk : 1 ≤ k) {n : UInt64} (h : k ≤ n.toNat) : ¬ n < 1 := by
  intro lt
  have := UInt64.lt_iff_toNat_lt.mp lt
  change n.toNat < 1 at this
  omega

private theorem not_u64_lt_of_toNat_le {a b : UInt64} (h : b.toNat ≤ a.toNat) : ¬ a < b := by
  intro lt
  have := UInt64.lt_iff_toNat_lt.mp lt
  omega

/-- Owner-authorized burn inputs at the runtime CPI boundary. No execution result is assumed. -/
structure BurnCpiInput (mem : UInt64 → UInt8) (inv : CpiInvocation)
    (src mint auth : CpiAccountInfo) (amount : UInt64) : Prop where
  program : isSplTokenV1Inv mem inv
  length : 9 ≤ inv.dataLen
  opcode : mem inv.dataPtr = 8
  infos : inv.infos = [src, mint, auth]
  amountEq : memReadU64 mem (inv.dataPtr + 1) = amount
  sourceWritable : cpiCalleeIsWritable mem inv 0 src = true
  mintWritable : cpiCalleeIsWritable mem inv 1 mint = true
  authoritySigner : cpiCalleeIsSigner mem inv 2 auth = true
  sourceOwner : memEq32 mem src.ownerPtr inv.progKeyPtr = true
  mintOwner : memEq32 mem mint.ownerPtr inv.progKeyPtr = true
  sourceSize : src.dataLen = 165
  mintSize : mint.dataLen = 82
  mintInitialized : mem (mint.dataPtr + 45) = 1
  sourceInitialized : mem (src.dataPtr + 108) = 1
  sourceNonNative : memReadU32 mem (src.dataPtr + 109) = 0
  sourceMint : memEq32 mem src.dataPtr mint.keyPtr = true
  authorityOwner : memEq32 mem (src.dataPtr + 32) auth.keyPtr = true
  noMatchingDelegate : (memReadU32 mem (src.dataPtr + 72) == 1 &&
    memEq32 mem (src.dataPtr + 76) auth.keyPtr) = false
  debit : amount.toNat ≤ (memReadU64 mem (src.dataPtr + 64)).toNat
  supply : amount.toNat ≤ (memReadU64 mem (mint.dataPtr + 36)).toNat
  resolved : resolveDefaultCpiInfos mem inv = some [src, mint, auth]

/-- Constructive non-native burn success under the actual default runtime handler. -/
theorem burnCpi_succeeds {mem : UInt64 → UInt8} {inv : CpiInvocation}
    {src mint auth : CpiAccountInfo} {amount : UInt64} (input : BurnCpiInput mem inv src mint auth amount) :
    defaultCpiHandler mem inv = (0,
      memWriteU64 (memWriteU64 mem (src.dataPtr + 64) (memReadU64 mem (src.dataPtr + 64) - amount))
        (mint.dataPtr + 36) (memReadU64 mem (mint.dataPtr + 36) - amount)) := by
  have flags := spl_program_flags input.program
  have len1 := len1_of_ge (by decide) (UInt64.le_iff_toNat_le.mp input.length)
  have len9 := UInt64.not_lt.mpr input.length
  have debit := not_u64_lt_of_toNat_le input.debit
  have supply := not_u64_lt_of_toNat_le input.supply
  unfold defaultCpiHandler
  simp only [flags.1, flags.2, len1, input.opcode, input.resolved, len9, input.amountEq,
    input.sourceWritable, input.mintWritable, input.authoritySigner, input.sourceOwner, input.mintOwner,
    input.sourceSize, input.mintSize, input.mintInitialized, input.sourceInitialized, input.sourceNonNative,
    input.sourceMint, input.authorityOwner, input.noMatchingDelegate, debit, supply, Bool.false_eq_true,
    Bool.not_true, Bool.false_and, Bool.false_or, decide_false, bne_self_eq_false, beq_self_eq_true,
    ↓reduceIte, show ((8 : UInt8) == 3) = false by decide,
    show ((8 : UInt8) == 12) = false by decide, show ((8 : UInt8) == 7) = false by decide]

/-- The explicit result of an owner-authorized transfer, before native lamport movement. -/
def sinkTokenMem (mem : UInt64 → UInt8) (src dst : CpiAccountInfo) (amount : UInt64) : UInt64 → UInt8 :=
  let debited := memWriteU64 mem (src.dataPtr + 64) (memReadU64 mem (src.dataPtr + 64) - amount)
  memWriteU64 debited (dst.dataPtr + 64) (memReadU64 debited (dst.dataPtr + 64) + amount)

/-- TransferChecked inputs allowing native and non-native sources. -/
structure SinkCpiInput (mem : UInt64 → UInt8) (inv : CpiInvocation)
    (src mint dst auth : CpiAccountInfo) (amount : UInt64) : Prop where
  program : isSplTokenV1Inv mem inv
  length : 10 ≤ inv.dataLen
  opcode : mem inv.dataPtr = 12
  infos : inv.infos = [src, mint, dst, auth]
  amountEq : memReadU64 mem (inv.dataPtr + 1) = amount
  sourceWritable : cpiCalleeIsWritable mem inv 0 src = true
  destWritable : cpiCalleeIsWritable mem inv 2 dst = true
  authoritySigner : cpiCalleeIsSigner mem inv 3 auth = true
  sourceOwner : memEq32 mem src.ownerPtr inv.progKeyPtr = true
  mintOwner : memEq32 mem mint.ownerPtr inv.progKeyPtr = true
  destOwner : memEq32 mem dst.ownerPtr inv.progKeyPtr = true
  sourceSize : src.dataLen = 165
  mintSize : mint.dataLen = 82
  destSize : dst.dataLen = 165
  mintInitialized : mem (mint.dataPtr + 45) = 1
  decimals : mem (mint.dataPtr + 44) = mem (inv.dataPtr + 9)
  sourceInitialized : mem (src.dataPtr + 108) = 1
  destInitialized : mem (dst.dataPtr + 108) = 1
  sourceMint : memEq32 mem src.dataPtr mint.keyPtr = true
  destMint : memEq32 mem src.dataPtr dst.dataPtr = true
  nativeMatch : (memReadU32 mem (src.dataPtr + 109) != 0) = (memReadU32 mem (dst.dataPtr + 109) != 0)
  authorityOwner : memEq32 mem (src.dataPtr + 32) auth.keyPtr = true
  noMatchingDelegate : (memReadU32 mem (src.dataPtr + 72) == 1 &&
    memEq32 mem (src.dataPtr + 76) auth.keyPtr) = false
  distinct : memEq32 mem src.keyPtr dst.keyPtr = false
  debit : amount.toNat ≤ (memReadU64 mem (src.dataPtr + 64)).toNat
  credit : (memReadU64 (memWriteU64 mem (src.dataPtr + 64)
    (memReadU64 mem (src.dataPtr + 64) - amount)) (dst.dataPtr + 64)).toNat + amount.toNat < 2 ^ 64
  nativeDebit : memReadU32 mem (src.dataPtr + 109) ≠ 0 →
    amount.toNat ≤ (memReadU64 (sinkTokenMem mem src dst amount) src.lamportsPtr).toNat
  nativeCredit : memReadU32 mem (src.dataPtr + 109) ≠ 0 →
    (memReadU64 (sinkTokenMem mem src dst amount) dst.lamportsPtr).toNat + amount.toNat < 2 ^ 64
  resolved : resolveDefaultCpiInfos mem inv = some [src, mint, dst, auth]

/-- Constructive sink success for both SPL tokens and native wSOL. -/
theorem sinkCpi_succeeds {mem : UInt64 → UInt8} {inv : CpiInvocation}
    {src mint dst auth : CpiAccountInfo} {amount : UInt64} (input : SinkCpiInput mem inv src mint dst auth amount) :
    let tokens := sinkTokenMem mem src dst amount
    defaultCpiHandler mem inv = (0,
      if memReadU32 mem (src.dataPtr + 109) != 0 then
        memWriteU64 (memWriteU64 tokens src.lamportsPtr (memReadU64 tokens src.lamportsPtr - amount))
          dst.lamportsPtr (memReadU64 tokens dst.lamportsPtr + amount)
      else tokens) := by
  have flags := spl_program_flags input.program
  have len1 := len1_of_ge (by decide) (UInt64.le_iff_toNat_le.mp input.length)
  have len10 := UInt64.not_lt.mpr input.length
  have debit := not_u64_lt_of_toNat_le input.debit
  have credit := UInt64.not_lt.mpr ((u64_add_ge_self_iff _ _).mpr input.credit)
  have native (hn : memReadU32 mem (src.dataPtr + 109) ≠ 0) := not_u64_lt_of_toNat_le (input.nativeDebit hn)
  have nativeCredit (hn : memReadU32 mem (src.dataPtr + 109) ≠ 0) :=
    UInt64.not_lt.mpr ((u64_add_ge_self_iff _ _).mpr (input.nativeCredit hn))
  unfold defaultCpiHandler
  simp only [flags.1, flags.2, len1, input.opcode, input.resolved, len10, input.amountEq,
    input.sourceWritable, input.destWritable, input.authoritySigner, input.sourceOwner, input.mintOwner,
    input.destOwner, input.sourceSize, input.mintSize, input.destSize, input.mintInitialized, input.decimals,
    input.sourceInitialized, input.destInitialized, input.sourceMint, input.destMint, ← input.nativeMatch,
    input.authorityOwner, input.noMatchingDelegate, input.distinct, debit, credit, Bool.false_eq_true,
    Bool.not_true, Bool.false_and, Bool.false_or, bne_self_eq_false, beq_self_eq_true,
    ↓reduceIte, show ((12 : UInt8) == 3) = false by decide]
  simp only [sinkTokenMem] at native nativeCredit ⊢
  change (if (memReadU32 mem (src.dataPtr + 109) != 0) = true then _ else _) = _
  by_cases hn : memReadU32 mem (src.dataPtr + 109) = 0
  · simp only [hn, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
  · simp only [bne_iff_ne.mpr hn, ↓reduceIte, native hn, nativeCredit hn, decide_false, Bool.false_or,
      Bool.false_eq_true]

/-- Runtime guards on an explicitly computed proposal, independently of callee success. -/
structure SettlementCpiRuntimeInput (s : SvmState) (ixPtr infosPtr infosLen seedsPtr seedsLen : UInt64)
    (inv : CpiInvocation) (proposed : UInt64 → UInt8) : Prop where
  instruction : ixPtr ≠ 0
  infos : infosLen = 0 ∨ infosPtr ≠ 0
  count : infosLen ≤ 255
  decode : inv = decodeCpiInvocation s.mem ixPtr infosPtr infosLen seedsPtr seedsLen
    s.callerProgramId s.txDataAllocated s.callerSlotPrivileges
    s.slot s.epochStartTimestamp s.epoch s.leaderScheduleEpoch s.unixTimestamp s.rent s.callerSlotOrigDataLens
  privileges : cpiPrivilegesValid s.mem inv = true
  accounts : cpiAccountInfosValid inv = true
  baseline : s.cpiBaselineMem.isSome = true →
    cpiDirectDiffValid (s.cpiBaselineMem.getD s.mem) s.mem s.callerProgramId s.cpiBaselineSlots = true
  writeback : cpiModeOf s inv = .committed → cpiCommittedWritebackOk s.mem proposed inv = true
  lengths : cpiDataLensValid s.mem proposed inv inv.infos = true
  allocation : s.txDataAllocated ≤ s.txDataAllocated + cpiTotalDataIncrease s.mem proposed inv inv.infos
  budget : s.txDataAllocated + cpiTotalDataIncrease s.mem proposed inv inv.infos ≤ MAX_TX_DATA_ALLOC

/-- Agave commits precisely the writable windows of the computed CPI proposal. -/
def settlementCpiPost (s : SvmState) (inv : CpiInvocation) (proposed : UInt64 → UInt8) : SvmState :=
  let committed := fun a => if (inv.infos.filterMap
    (cpiWriteWindowOf s.mem proposed inv · (cpiModeOf s inv))).any (·.contains a) then proposed a else s.mem a
  let returned := match s.cpiReturnDataHandler s.mem inv with
    | none => ([], [])
    | some (pid, data) => if data.isEmpty then ([], []) else (data, pid)
  { s with
    mem := committed
    txDataAllocated := s.txDataAllocated + cpiTotalDataIncrease s.mem proposed inv inv.infos
    returnData := returned.1, returnDataProgramId := returned.2
    cpiBaselineMem := if s.cpiBaselineMem.isSome then some committed else s.cpiBaselineMem
    cpiTrace := s.cpiTrace ++ [inv] }

private theorem settlementCpi_runtime_succeeds {s : SvmState} {ixPtr infosPtr infosLen seedsPtr seedsLen : UInt64}
    {inv : CpiInvocation} {proposed : UInt64 → UInt8}
    (rt : SettlementCpiRuntimeInput s ixPtr infosPtr infosLen seedsPtr seedsLen inv proposed)
    (handler : s.cpiHandler s.mem inv = (0, proposed)) :
    sysInvokeSignedC ixPtr infosPtr infosLen seedsPtr seedsLen s = .ok 0 (settlementCpiPost s inv proposed) :=
  LeanSVM.Verify.ConstructiveCpiFwd.sysInvokeSignedC_succeeds ixPtr infosPtr infosLen seedsPtr seedsLen s inv
    proposed rt.instruction rt.infos rt.count rt.decode rt.privileges rt.accounts rt.baseline handler
    rt.writeback rt.lengths rt.allocation rt.budget

/-- The SPL burn proposal debits the escrow and mint supply. -/
def settlementBurnMem (mem : UInt64 → UInt8) (src mint : CpiAccountInfo) (amount : UInt64) : UInt64 → UInt8 :=
  memWriteU64 (memWriteU64 mem (src.dataPtr + 64) (memReadU64 mem (src.dataPtr + 64) - amount))
    (mint.dataPtr + 36) (memReadU64 mem (mint.dataPtr + 36) - amount)

/-- Constructive SPL burn through the actual syscall, without an assumed burn execution. -/
theorem settlementBurn_syscall_succeeds {s : SvmState} {ixPtr infosPtr infosLen seedsPtr seedsLen : UInt64}
    {inv : CpiInvocation} {src mint auth : CpiAccountInfo} {amount : UInt64}
    (handler : s.cpiHandler = defaultCpiHandler) (burn : BurnCpiInput s.mem inv src mint auth amount)
    (runtime : SettlementCpiRuntimeInput s ixPtr infosPtr infosLen seedsPtr seedsLen inv
      (settlementBurnMem s.mem src mint amount)) :
    sysInvokeSignedC ixPtr infosPtr infosLen seedsPtr seedsLen s =
      .ok 0 (settlementCpiPost s inv (settlementBurnMem s.mem src mint amount)) :=
  settlementCpi_runtime_succeeds runtime (handler ▸ burnCpi_succeeds burn)

/-- Native sink settlement moves lamports as well as the two token balances. -/
def settlementNativeSinkMem (mem : UInt64 → UInt8) (src dst : CpiAccountInfo) (amount : UInt64) :
    UInt64 → UInt8 :=
  let tokens := sinkTokenMem mem src dst amount
  memWriteU64 (memWriteU64 tokens src.lamportsPtr (memReadU64 tokens src.lamportsPtr - amount))
    dst.lamportsPtr (memReadU64 tokens dst.lamportsPtr + amount)

/-- Constructive native sink syscall with exact lamport writeback and no non-native interface. -/
theorem settlementNativeSink_syscall_succeeds {s : SvmState} {ixPtr infosPtr infosLen seedsPtr seedsLen : UInt64}
    {inv : CpiInvocation} {src mint dst auth : CpiAccountInfo} {amount : UInt64}
    (handler : s.cpiHandler = defaultCpiHandler) (sink : SinkCpiInput s.mem inv src mint dst auth amount)
    (native : memReadU32 s.mem (src.dataPtr + 109) ≠ 0)
    (runtime : SettlementCpiRuntimeInput s ixPtr infosPtr infosLen seedsPtr seedsLen inv
      (settlementNativeSinkMem s.mem src dst amount)) :
    sysInvokeSignedC ixPtr infosPtr infosLen seedsPtr seedsLen s =
      .ok 0 (settlementCpiPost s inv (settlementNativeSinkMem s.mem src dst amount)) := by
  apply settlementCpi_runtime_succeeds runtime
  rw [handler]
  simpa only [bne_iff_ne.mpr native, Bool.true_eq, ↓reduceIte, settlementNativeSinkMem] using sinkCpi_succeeds sink

/-- Complete trace preservation is exactly the remaining complete step preservation obligation. -/
theorem completeRewardDbTrace_preserves_inv_iff (authPda : Pubkey) :
    (∀ {L L' c d}, CompleteRewardDbInv authPda L c →
      CompleteRewardDbTrace authPda L c L' d → CompleteRewardDbInv authPda L' d) ↔
    (∀ {L L' c d}, CompleteRewardDbInv authPda L c →
      CompleteRewardDbStep authPda L c L' d → CompleteRewardDbInv authPda L' d) := by
  refine ⟨fun h L L' c d inv step => h inv ((CompleteRewardDbTrace.refl L c).step step), fun h L L' c d inv tr => ?_⟩
  induction tr with
  | refl => exact inv
  | step _ step ih => exact h (ih inv) step

/-- Claim dispatch follows after complete step preservation has actually been established. -/
theorem completeRewardDbTrace_claimQuote_liveness_of_step_preservation {authPda : Pubkey}
    (preserves : ∀ {L L' c d}, CompleteRewardDbInv authPda L c →
      CompleteRewardDbStep authPda L c L' d → CompleteRewardDbInv authPda L' d)
    {L₀ L : RewardDbLayout} {c₀ c : AccountDb} {tx : RewardDbTxn}
    {view : Pubkey → AccountView} {ep rc bd au dt qm tp : AccountView}
    {before after : List (AccountView × List AccountView)} {pre rest : List AccountView}
    (initial : CompleteRewardDbInv authPda L₀ c₀) (trace : CompleteRewardDbTrace authPda L₀ c₀ L c)
    (reads : RewardDbReadback L c view (tx.serialize L c))
    (cfgMeta : (tx.metas[0]?).map TxAccMeta.key = some L.cfgKey)
    (inputs : CompiledClaimInput (tx.serialize L c) (L.atViews view)
      ep rc bd au dt qm tp before after pre rest) :
    ∃ post, RewardModule.dispatch ACC_MEM_LO (tx.serialize L c) = .ok () post ∧
      tx.Succeeds L c (commitTx c tx.metas tx.signers post) ∧
      tx.execute L c = commitTx c tx.metas tx.signers post ∧
      ClaimPost (view L.cfgKey) ep rc bd (view L.quoteVaultKey) dt (tx.serialize L c) post :=
  ((completeRewardDbTrace_preserves_inv_iff authPda).mpr preserves initial trace).claimQuote_liveness
    reads cfgMeta inputs

/-- Positive native sink settlement cannot instantiate the old `SettleReady` contract. -/
theorem settleReady_excludes_positive_native_sink {s : SvmState} {n : UInt64}
    {cfg ep esc tm tp au sink : AccountView} (ready : SettleReady s n cfg ep esc tm tp au sink)
    (positive : 0 < (s.readU64 (ep.dataPtr + EpochOff.totalBids)).toNat)
    (mode : s.readU8 (cfg.dataPtr + RewOff.burnMode) ≠ 0) (native : s.readU32 (esc.dataPtr + 109) ≠ 0) : False :=
  sinkIn_excludes_native (ready.sink positive mode).1 native

/-- The old dispatch-existence theorem's tail inputs have the same native limitation. -/
theorem settleIn_excludes_positive_native_sink {s : SvmState} {n : UInt64}
    {cfg ep esc tm tp au sink : AccountView} (inputs : SettleIn s n cfg ep esc tm tp au sink)
    (positive : 0 < (s.readU64 (ep.dataPtr + EpochOff.totalBids)).toNat)
    (mode : s.readU8 (cfg.dataPtr + RewOff.burnMode) ≠ 0) (native : s.readU32 (esc.dataPtr + 109) ≠ 0) : False :=
  sinkIn_excludes_native (inputs.sink positive mode).1 native

end Percolator.Verify.AbstractRewardAccountCpiInputs

#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractRewardAccountCpiInputs."
