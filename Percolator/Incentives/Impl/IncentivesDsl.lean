import Percolator.Incentives.Impl.Layout
import LeanSVM.Svm.Decl

/-!
# Percolator.Incentives.Impl.IncentivesDsl

Declarative `#128` DSL (`LeanSVM.Svm.Decl`) ledger stages of `Percolator.IncentivesModule`.

`IncentivesModule` keeps each opcode's account parser and its ordered account, key and PDA guards,
so the first-failure error code of every rejected transaction is unchanged. A handler below then
runs on the parsed accounts and declares the reads, the post-clock checks and the ledger writes.

Ported: Op 1 (`InitEpochPool`).
-/
namespace Percolator.Incentives.Impl

open LeanSVM
open LeanSVM.Svm.Decl
open LeanSVM.Verify
open LeanSVM.Verify.Query
open LeanSVM.Verify.DslEvent
open Percolator.IncentivesModule

/-- Read the address of account `i`. -/
@[inline] def accountKey {ι : Type} {l : Nat} (i : ι) : Query ι l Pubkey :=
  ⟨fun p => loadPubkeyAt (AccountView.keyPtr (p.slot i)) 0,
   fun x => .ok (x.key i),
   fun _ => True,
   fun h _ => by
     have hk := h.key (.account i) trivial
     exact (loadPubkeyAt_ok_iff _ 0 _ _ _).mpr ⟨by simpa [Key.ptr, Key.get, u64_add_0] using hk.symm, rfl⟩⟩

/-! ### Op 1 (`InitEpochPool`) -/

/-- Decoded inputs of Op 1. `w0` is the pool's first word, whose low four bytes are the magic. -/
structure InitPoolRead where
  w0        : UInt64
  magic     : UInt32
  cfgKey    : Pubkey
  targetKey : Pubkey
  initMint  : UInt64
  ramp      : UInt64
  terminal  : UInt64
  epochLen  : UInt64
  genesis   : UInt64
  active    : UInt64
  pending   : UInt64
  activate  : UInt64
  epoch     : UInt64
  tActive   : UInt64
  tPending  : UInt64
  tActivate : UInt64

/-- Op 1 ledger stage. Accounts: `0: cfg`, `1: target`, `2: pool (W)`. Data: `[1, epoch : u64]`.
    Opens the pool of the current epoch with its emission cap. -/
@[inline] def initEpochPoolHandler : VerifiedHandlerEv (Fin 3) 9 InitPoolRead UInt64 where
  target  := 2
  specs   := []
  read    := do
    let w0 ← Query.word 2 0
    let magic ← Query.tag 2 EpochPool.magicOff
    let genesis ← Query.word 0 IncentiveConfig.genesisSlotOff
    let cfgKey : Pubkey := ← accountKey 0
    let targetKey : Pubkey := ← accountKey 1
    let initMint ← Query.word 0 IncentiveConfig.initEpochMintOff
    let ramp ← Query.word 0 IncentiveConfig.rampStepOff
    let terminal ← Query.word 0 IncentiveConfig.terminalEpochMintOff
    let epochLen ← Query.word 0 IncentiveConfig.epochLenSlotsOff
    let active ← Query.word 0 IncentiveConfig.activeMintBpsOff
    let pending ← Query.word 0 IncentiveConfig.pendingMintBpsOff
    let activate ← Query.word 0 IncentiveConfig.pendingMintActivateEpochOff
    let epoch ← Query.arg 1
    let tActive ← Query.word 1 IncentiveTarget.activeWeightOff
    let tPending ← Query.word 1 IncentiveTarget.pendingWeightOff
    let tActivate ← Query.word 1 IncentiveTarget.pendingActivateEpochOff
    return ⟨w0, magic, cfgKey, targetKey, initMint, ramp, terminal, epochLen, genesis, active, pending,
      activate, epoch, tActive, tPending, tActivate⟩
  compute := fun r nowSlot => do
    Scalar.require (r.magic == 0) Err.accountAlreadyInitialized
    Scalar.require (r.epochLen > 0 && nowSlot >= r.genesis) IErr.epochNotOpen
    Scalar.require (r.epoch == (nowSlot - r.genesis) / r.epochLen) IErr.epochNotOpen
    let bps := effValue r.active r.pending r.activate r.epoch
    let tWeight := effValue r.tActive r.tPending r.tActivate r.epoch
    Scalar.require (r.initMint <= r.terminal && bps <= BPS_DEN) IErr.badParams
    Scalar.require (tWeight <= BPS_DEN) IErr.badParams
    let epochBudget ← Scalar.mulDiv (baseEpochMint r.initMint r.ramp r.terminal r.epoch) bps BPS_DEN
    Scalar.mulDiv epochBudget tWeight BPS_DEN
  fields  := fun r _ targetCap =>
    Writes.nil
      |> putPubkey EpochPool.targetOff r.targetKey
      |>.put EpochPool.totalMintedOff 0
      |>.put EpochPool.totalScoreOff 0
      |>.put EpochPool.epochMintCapOff targetCap
      |>.put EpochPool.epochOff r.epoch
      |> putPubkey EpochPool.cfgOff r.cfgKey
      |> putU32 0 0 r.w0 INC_POOL_MAGIC
  event   := fun _ _ _ => DeclEvent.silent

/-- `initEpochPoolHandler` on the parsed accounts, flattened to straight-line code. `clock` runs between
    the reads and the post-clock checks, so the module passes its pool address check ahead of the clock. -/
@[inline] def initEpochPoolStage (clock : SolanaM UInt64) (cfg target pool : AccountView) (ix : LeanSVM.ByteSlice)
    (progId : Ptr) : SolanaM Unit :=
  unroll_handler [initEpochPoolHandler, accountKey]
    (initEpochPoolHandler.run clock ⟨LeanSVM.Verify.DslMultiWrite.vec3 cfg target pool, ix, progId⟩)

/-- The flattened code is the declared handler. -/
theorem initEpochPoolStage_eq (clock : SolanaM UInt64) (cfg target pool : AccountView)
    (ix : LeanSVM.ByteSlice) (progId : Ptr) :
    initEpochPoolStage clock cfg target pool ix progId =
      initEpochPoolHandler.run clock ⟨LeanSVM.Verify.DslMultiWrite.vec3 cfg target pool, ix, progId⟩ :=
  verifiedBody_eq _ _

/-- Straight-line form of the flattened stage, the shape the handler proofs execute. -/
theorem initEpochPoolStage_run (clock : SolanaM UInt64) (cfg target pool : AccountView)
    (ix : LeanSVM.ByteSlice) (progId : Ptr) :
    initEpochPoolStage clock cfg target pool ix progId = (do
      SolanaM.require (ix.len >= 9) Err.invalidInstructionData
      let pData := AccountView.dataPtr pool
      let cData := AccountView.dataPtr cfg
      let tData := AccountView.dataPtr target
      let w0 ← loadU64 pData
      let magic ← loadU32 pData EpochPool.magicOff
      let genesis ← loadU64 cData IncentiveConfig.genesisSlotOff
      let cfgKey ← loadPubkeyAt (AccountView.keyPtr cfg) 0
      let targetKey ← loadPubkeyAt (AccountView.keyPtr target) 0
      let initMint ← loadU64 cData IncentiveConfig.initEpochMintOff
      let ramp ← loadU64 cData IncentiveConfig.rampStepOff
      let terminal ← loadU64 cData IncentiveConfig.terminalEpochMintOff
      let epochLen ← loadU64 cData IncentiveConfig.epochLenSlotsOff
      let active ← loadU64 cData IncentiveConfig.activeMintBpsOff
      let pending ← loadU64 cData IncentiveConfig.pendingMintBpsOff
      let activate ← loadU64 cData IncentiveConfig.pendingMintActivateEpochOff
      let epoch ← loadU64 ix.ptr 1
      let tActive ← loadU64 tData IncentiveTarget.activeWeightOff
      let tPending ← loadU64 tData IncentiveTarget.pendingWeightOff
      let tActivate ← loadU64 tData IncentiveTarget.pendingActivateEpochOff
      let nowSlot ← clock
      SolanaM.require (magic == 0) Err.accountAlreadyInitialized
      SolanaM.require (epochLen > 0 && nowSlot >= genesis) IErr.epochNotOpen
      SolanaM.require (epoch == (nowSlot - genesis) / epochLen) IErr.epochNotOpen
      let bps := effValue active pending activate epoch
      SolanaM.require (initMint <= terminal && bps <= BPS_DEN) IErr.badParams
      SolanaM.require (effValue tActive tPending tActivate epoch <= BPS_DEN) IErr.badParams
      let epochBudget ← Math.mulDiv64 (baseEpochMint initMint ramp terminal epoch) bps BPS_DEN
      let targetCap ← Math.mulDiv64 epochBudget (effValue tActive tPending tActivate epoch) BPS_DEN
      storeU64 pData 0 (LeanSVM.Verify.DslSubWordAndSize.patchWordU32 w0 0 INC_POOL_MAGIC)
      storeU64 pData EpochPool.cfgOff cfgKey.w0
      storeU64 pData (EpochPool.cfgOff + 8) cfgKey.w1
      storeU64 pData (EpochPool.cfgOff + 16) cfgKey.w2
      storeU64 pData (EpochPool.cfgOff + 24) cfgKey.w3
      storeU64 pData EpochPool.epochOff epoch
      storeU64 pData EpochPool.epochMintCapOff targetCap
      storeU64 pData EpochPool.totalScoreOff 0
      storeU64 pData EpochPool.totalMintedOff 0
      storeU64 pData EpochPool.targetOff targetKey.w0
      storeU64 pData (EpochPool.targetOff + 8) targetKey.w1
      storeU64 pData (EpochPool.targetOff + 16) targetKey.w2
      storeU64 pData (EpochPool.targetOff + 24) targetKey.w3) := by
  unfold initEpochPoolStage LeanSVM.Verify.DslEvent.verifiedBody
  simp only [bind_assoc, pure_bind]
  rfl

/-- The low half of a joined pair of `u32` halves. -/
theorem low32_of_join (lo hi : UInt32) : (lo.toUInt64 ||| (hi.toUInt64 <<< 32)).toUInt32 = lo := by
  apply UInt32.toBitVec_inj.mp
  apply BitVec.eq_of_getLsbD_eq
  intro i inside
  simp [inside]

/-- A patched first word reads back the `u32` it carries. -/
theorem readU32_writeU64_patch (s : SvmState) (p w : UInt64) (v : UInt32) :
    (s.writeU64 p (LeanSVM.Verify.DslSubWordAndSize.patchWordU32 w 0 v)).readU32 p = v := by
  have low : ∀ t : SvmState, t.readU32 p = (t.readU64 p).toUInt32 := fun t => by
    simp only [SvmState.readU64]
    exact (low32_of_join _ _).symm
  rw [low, SvmState.readU64_writeU64_same]
  apply UInt32.toBitVec_inj.mp
  apply BitVec.eq_of_getLsbD_eq
  intro i inside
  simp [LeanSVM.Verify.DslSubWordAndSize.patchWordU32, inside]

end Percolator.Incentives.Impl
