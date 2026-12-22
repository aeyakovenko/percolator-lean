import LeanSVM.Math
import LeanSVM.Verify.TypedStruct
import LeanSVM.Verify.TypedMath

/-!
# Percolator.Incentives.Impl.Layout

Constants, error codes, typed `svm_struct` account layouts and the pure schedule arithmetic of
`Percolator.IncentivesModule` (`incentives_module.so`), shared by the module and its `#128` DSL handlers.
-/
namespace Percolator.IncentivesModule

open LeanSVM
open LeanSVM.Math
open LeanSVM.Verify

/-! ### Constants, errors and typed layouts -/

abbrev INC_CFG_MAGIC     : UInt32 := 0x47434E49 -- "INCG"
abbrev INC_TARGET_MAGIC  : UInt32 := 0x54434E49 -- "INCT"
abbrev INC_POOL_MAGIC    : UInt32 := 0x50434E49 -- "INCP"
abbrev INC_CHK_MAGIC     : UInt32 := 0x4B434E49 -- "INCK"
abbrev INC_APPLIED_MAGIC : UInt32 := 0x41434E49 -- "INCA"
abbrev DEAD_MAGIC        : UInt32 := 0x44414544 -- "DEAD"
abbrev TAG_INC_MINT      : UInt32 := 0x6D636E69 -- "incm" (mint authority seed)
abbrev TAG_INC_POOL      : UInt32 := 0x70636E69 -- "incp"
abbrev TAG_INC_CHK       : UInt32 := 0x63636E69 -- "incc"
abbrev TAG_INC_APPLIED   : UInt32 := 0x61636E69 -- "inca"
abbrev TAG_INC_TARGET    : UInt32 := 0x74636E69 -- "inct"
abbrev BPS_DEN           : UInt64 := 10_000
abbrev MAX_TARGETS       : UInt64 := 1024
abbrev VAULT_RECEIPT_MAGIC : UInt32 := 0x524C5650 -- "PVLR" (`PercolatorVault` `PvReceipt`)
abbrev INS_RECEIPT_MAGIC   : UInt32 := 0x52534E49 -- "INSR" (`InsuranceModule` `InsReceipt`)

namespace IErr
  def badParams      : UInt64 := 800
  def authMismatch   : UInt64 := 801
  def cfgMismatch    : UInt64 := 802
  def epochNotOpen   : UInt64 := 803
  def receiptBad     : UInt64 := 804
  def unsupported    : UInt64 := 805
  def staleEpoch     : UInt64 := 806
  def unclaimedPrev  : UInt64 := 807
  def alreadyClaimed : UInt64 := 808
  def claimNotOpen   : UInt64 := 809
  def nothingToClaim : UInt64 := 810
  def capExceeded    : UInt64 := 811
  def notGovernance  : UInt64 := 812
  def notPassed      : UInt64 := 813
  def alreadyApplied : UInt64 := 814
  def targetsFull    : UInt64 := 815
  def notOwner       : UInt64 := 816
  def badOp          : UInt64 := 817
  def submitClosed   : UInt64 := 818
  def graceOpen      : UInt64 := 819
  def proposalExpired : UInt64 := 820
end IErr

/-- Distributor root (`208` bytes). Fields up to `maxTargets` are frozen at `InitIncentives`. The mutable fields
    change only through a passed, timelocked `GovProposal` (or `VetoPendingActivation`). -/
svm_struct IncentiveConfig where
  magic                    : u32    @ 0
  version                  : u8     @ 4
  pdaBump                  : u8     @ 5
  mint                     : pubkey @ 8
  govProgram               : pubkey @ 40
  govRealm                 : pubkey @ 72
  initEpochMint            : u64    @ 104
  rampStep                 : u64    @ 112
  terminalEpochMint        : u64    @ 120
  epochLenSlots            : u64    @ 128
  genesisSlot              : u64    @ 136
  activationDelayEpochs    : u64    @ 144
  maxTargets               : u64    @ 152
  activeMintBps            : u64    @ 160
  pendingMintBps           : u64    @ 168
  pendingMintActivateEpoch : u64    @ 176
  targetCount              : u64    @ 184
  pendingMintPropId        : u64    @ 192
  weightReserve            : u64    @ 200

/-- Reward target (`144` bytes). `targetKind`: `0 = Vault, 1 = Insurance, 2 = Buffer, 3 = Amm, 4 = Market`. -/
svm_struct IncentiveTarget where
  magic                : u32    @ 0
  targetKind           : u8     @ 4
  cfg                  : pubkey @ 8
  targetKey            : pubkey @ 40
  receiptProgram       : pubkey @ 72
  activeWeight         : u64    @ 104
  pendingWeight        : u64    @ 112
  pendingActivateEpoch : u64    @ 120
  targetIndex          : u64    @ 128
  pendingPropId        : u64    @ 136

/-- Per-target, per-epoch emission pool (`104` bytes). -/
svm_struct EpochPool where
  magic        : u32    @ 0
  cfg          : pubkey @ 8
  epoch        : u64    @ 40
  epochMintCap : u64    @ 48
  totalScore   : u64    @ 56
  totalMinted  : u64    @ 64
  target       : pubkey @ 72

/-- Per-receipt accrual checkpoint (`160` bytes). -/
svm_struct ReceiptCheckpoint where
  magic           : u32    @ 0
  hasClaimed      : u8     @ 4
  cfg             : pubkey @ 8
  target          : pubkey @ 40
  receiptKey      : pubkey @ 72
  owner           : pubkey @ 104
  lastEpoch       : u64    @ 136
  lastCountedSlot : u64    @ 144
  epochScore      : u64    @ 152

/-- Replay marker of an applied proposal (`80` bytes). -/
svm_struct AppliedProposal where
  magic       : u32    @ 0
  applied     : u8     @ 4
  cfg         : pubkey @ 8
  proposalKey : pubkey @ 40
  proposalId  : u64    @ 72

/-! ### Pure deterministic schedule -/

/-- `min(terminal, init + e * ramp)`, overflow-free whenever `init <= terminal`. -/
@[inline] def baseEpochMint (init ramp terminal e : UInt64) : UInt64 :=
  if ramp == 0 then init
  else if e > (terminal - init) / ramp then terminal
  else init + e * ramp

/-- The value in force at epoch `e`: `pending` once its activation epoch is reached, else `active`.
    Used for both the mint rate and target weights. -/
@[inline] def effValue (active pending activateEpoch e : UInt64) : UInt64 :=
  if activateEpoch != 0 && e >= activateEpoch then pending else active

/-- Maximum weight selectable at any epoch while this slot pair is stored. -/
@[inline] def targetWeightBound (active pending activateEpoch : UInt64) : UInt64 :=
  if activateEpoch != 0 && pending > active then pending else active

/-- Shares of a receipt that are not queued for withdrawal. -/
@[inline] def activeShares (shares pending : UInt64) : UInt64 := if shares > pending then shares - pending else 0

/-- Slots of `[max(start, epochStart, counted), min(now, epochEnd))` still uncounted for a receipt, with the end
    clipped at `reqSlot` when a withdrawal was requested (`reqSlot != 0`) before the epoch ended. -/
@[inline] def uncountedSlots (startSlot epochStart counted nowSlot epochEnd reqSlot : UInt64) : UInt64 :=
  let effStart := maxU64 (maxU64 startSlot epochStart) counted
  let liveEnd := minU64 nowSlot epochEnd
  let effEnd := if reqSlot != 0 && reqSlot < epochEnd then minU64 liveEnd reqSlot else liveEnd
  if effEnd > effStart then effEnd - effStart else 0

/-- Length of the submission grace window after an epoch ends: half an epoch. -/
@[inline] def submitGraceSlots (epochLen : UInt64) : UInt64 := epochLen >>> 1

/-- `(epochStart, epochEnd, claimOpenSlot)` of `epoch`, with `claimOpenSlot = epochEnd + submitGraceSlots`.
    `SubmitReceipt` is open strictly before `claimOpenSlot` and `ClaimEpoch` from it onwards. -/
@[inline] def claimOpenSlot (genesis epochLen epoch : UInt64) : SolanaM (UInt64 × UInt64 × UInt64) := do
  let epochStart ← checkedAdd64 genesis (← checkedMul64 epoch epochLen)
  let epochEnd ← checkedAdd64 epochStart epochLen
  return (epochStart, epochEnd, ← checkedAdd64 epochEnd (submitGraceSlots epochLen))

/-- Apply deadline of a passed governance proposal. -/
@[inline] def applyDeadlineSlot (votingEndSlot delay epochLen : UInt64) : SolanaM UInt64 := do
  let horizon ← checkedMul64 (← checkedAdd64 delay 2) epochLen
  checkedAdd64 votingEndSlot horizon

end Percolator.IncentivesModule
