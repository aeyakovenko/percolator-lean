import LeanSVM.Verify.PromiseHistory
import Percolator.Incentives.Impl.Dispatch
import Percolator.Incentives.Audit.Vocabulary
import Percolator.Incentives.Audit.Claim
import Percolator.Incentives.Audit.ApplyRate
import Percolator.Incentives.Audit.ApplyWeight
import Percolator.Incentives.Audit.Submit

/-!
# Percolator.Incentives.Audit.History

Not yet part of the deployed program: the Incentives module still runs the old handlers.

Sentences over whole histories of the program.
-/
set_option autoImplicit false

namespace Percolator.Incentives

open LeanSVM LeanSVM.Verify

/-- Every target, checkpoint, pool and marker is at the one address of its own fields. -/
def RecordsAtTheirAddress : Prop := ∀ (dep : Deployment) (c : Chain), Reached entry dep c → ∀ k : Pubkey,
  let a := c.acctOrEmpty k
  (IsRecord a dep.progId IncentiveTarget.size TARGET →
    let r := IncentiveTarget.readBytes a.data
    AtCanonical (u32ToLeBytes seedTarget ++ pubkeyToBytes r.cfg ++ pubkeyToBytes r.targetKey) dep.progId k) ∧
  (IsRecord a dep.progId ReceiptCheckpoint.size CHECKPOINT →
    let r := ReceiptCheckpoint.readBytes a.data
    AtCanonical (u32ToLeBytes seedCheckpoint ++ pubkeyToBytes r.cfg ++ pubkeyToBytes r.receiptKey) dep.progId k) ∧
  (IsRecord a dep.progId EpochPool.size POOL →
    let r := EpochPool.readBytes a.data
    AtCanonical (u32ToLeBytes seedPool ++ pubkeyToBytes r.target ++ u64ToLeBytes r.epoch) dep.progId k) ∧
  (IsRecord a dep.progId AppliedProposal.size MARKER →
    let r := AppliedProposal.readBytes a.data
    AtCanonical (u32ToLeBytes seedMarker ++ pubkeyToBytes r.cfg ++ pubkeyToBytes r.proposalKey) dep.progId k)

def poolAt (c : Chain) (k : Pubkey) : EpochPool := EpochPool.readBytes (c.acctOrEmpty k).data
def PoolIn (c : Chain) (pid k : Pubkey) : Prop := IsRecord (c.acctOrEmpty k) pid EpochPool.size POOL

/-- `k` is still the same pool in `c'`: what it names and may mint is as it was, and what it has minted only grew. -/
def SamePool (pid : Pubkey) (c c' : Chain) (k : Pubkey) : Prop :=
  let a := poolAt c k
  let b := poolAt c' k
  PoolIn c' pid k ∧ b.cfg = a.cfg ∧ b.target = a.target ∧ b.epoch = a.epoch ∧ b.epochMintCap = a.epochMintCap ∧
  a.totalMinted.toNat ≤ b.totalMinted.toNat

/-- No instruction closes a pool or changes what names it or what it may mint. -/
def PoolsKept : Prop := ∀ (dep : Deployment) (c c' : Chain) (history : List TxEntry) (k : Pubkey),
  Reached entry dep c → HistoryPath (EntryStep dep) c history c' → PoolIn c dep.progId k → SamePool dep.progId c c' k

def configAt (c : Chain) (k : Pubkey) : IncentiveConfig := IncentiveConfig.readBytes (c.acctOrEmpty k).data

/-- The pools of one epoch, over all targets of a distributor, may together mint, and have together minted, at most
what the schedule gives that epoch. With a lower rate voted in, less: see `OpenPool.cap`. With `PoolsKept` no minted
amount leaves the sum. -/
def EpochWithinSchedule : Prop := ∀ (dep : Deployment) (c : Chain) (cfg : Pubkey) (epoch : UInt64)
  (pools : List Pubkey), Reached entry dep c → pools.Nodup →
  (∀ k ∈ pools, PoolIn c dep.progId k ∧ (poolAt c k).cfg = cfg ∧ (poolAt c k).epoch = epoch) →
  (pools.map fun k => (poolAt c k).epochMintCap.toNat).sum ≤ scheduled (configAt c cfg) epoch.toNat ∧
  (pools.map fun k => (poolAt c k).totalMinted.toNat).sum ≤ scheduled (configAt c cfg) epoch.toNat

/-- All claims of one epoch, over all targets of a distributor, together mint at most what the schedule gives that
epoch. -/
def ClaimsWithinSchedule : Prop := ∀ (dep : Deployment) (c₀ c' : Chain) (ds : List Claim) (cfg : Pubkey)
  (epoch : UInt64), dep.entrypoint = entry → dep.progId ≠ systemProgId →
  (∀ k, (c₀.acctOrEmpty k).owner ≠ dep.progId) → InRow dep c₀ ds c' →
  (∀ d ∈ ds, d.ok ∧ d.cfg.key = cfg ∧ d.pool.before.epoch = epoch) →
  (ds.map Claim.payout).sum ≤ scheduled (configAt c' cfg) epoch.toNat

/-- All claims of one pool together mint at most what its total says. -/
def ClaimsWithinPool : Prop := ∀ (dep : Deployment) (c₀ c' : Chain) (ds : List Claim) (pool : Pubkey),
  dep.entrypoint = entry → dep.progId ≠ systemProgId → (∀ k, (c₀.acctOrEmpty k).owner ≠ dep.progId) →
  InRow dep c₀ ds c' → (∀ d ∈ ds, d.ok ∧ d.pool.key = pool) →
  (ds.map Claim.payout).sum ≤ (poolAt c' pool).totalMinted.toNat

/-- What an active distributor was started with never changes: only the rate fields and the two target counts do. So
`scheduled (configAt c k)` is one function for all time. -/
def ScheduleFixed : Prop := ∀ (dep : Deployment) (c c' : Chain) (history : List TxEntry) (k : Pubkey),
  Reached entry dep c → HistoryPath (EntryStep dep) c history c' →
  IsRecord (c.acctOrEmpty k) dep.progId IncentiveConfig.size CONFIG →
  let a := configAt c k
  let b := configAt c' k
  IsRecord (c'.acctOrEmpty k) dep.progId IncentiveConfig.size CONFIG ∧
  b = { a with activeMintBps := b.activeMintBps, pendingMintBps := b.pendingMintBps,
               pendingMintActivateEpoch := b.pendingMintActivateEpoch, pendingMintPropId := b.pendingMintPropId,
               targetCount := b.targetCount, weightReserve := b.weightReserve }

/-- A distributor applies a proposal for a rate or a weight once, also after the mark is closed. -/
def NoApplyTwice : Prop :=
  (∀ (dep : Deployment) (d₁ : ApplyRate) (d₂ : ApplyRate), Later dep d₁ d₂ → d₁.ok → d₂.ok → d₁.cfg.key = d₂.cfg.key →
    d₁.prop.key = d₂.prop.key → d₂.prop.before.votingEndSlot = d₁.prop.before.votingEndSlot → False) ∧
  (∀ (dep : Deployment) (d₁ : ApplyRate) (d₂ : ApplyWeight), Later dep d₁ d₂ → d₁.ok → d₂.ok → d₁.cfg.key = d₂.cfg.key →
    d₁.prop.key = d₂.prop.key → d₂.prop.before.votingEndSlot = d₁.prop.before.votingEndSlot → False) ∧
  (∀ (dep : Deployment) (d₁ : ApplyWeight) (d₂ : ApplyRate), Later dep d₁ d₂ → d₁.ok → d₂.ok → d₁.cfg.key = d₂.cfg.key →
    d₁.prop.key = d₂.prop.key → d₂.prop.before.votingEndSlot = d₁.prop.before.votingEndSlot → False) ∧
  (∀ (dep : Deployment) (d₁ : ApplyWeight) (d₂ : ApplyWeight), Later dep d₁ d₂ → d₁.ok → d₂.ok →
    d₁.cfg.key = d₂.cfg.key →
    d₁.prop.key = d₂.prop.key → d₂.prop.before.votingEndSlot = d₁.prop.before.votingEndSlot → False)

/-- No slot of a receipt is rewarded twice by a distributor, also after the checkpoint is closed and opened again:
the slots that a later submission counts begin where an earlier one ended, or later. -/
def NoSlotTwice : Prop := ∀ (dep : Deployment) (d₁ d₂ : Submit), Later dep d₁ d₂ → d₁.ok → d₂.ok →
  d₁.cfg.key = d₂.cfg.key → d₁.receipt.key = d₂.receipt.key → 0 < d₁.added → d₁.to ≤ d₂.from

/-- A distributor lets no checkpoint claim an epoch twice, also after it is closed and opened again. -/
def NoClaimTwice : Prop := ∀ (dep : Deployment) (d₁ d₂ : Claim), Later dep d₁ d₂ → d₁.ok → d₂.ok →
  d₁.cfg.key = d₂.cfg.key → d₁.chk.key = d₂.chk.key → d₁.chk.before.lastEpoch = d₂.chk.before.lastEpoch → False

/-- Whoever scored and has not claimed is never short: whenever a checkpoint with a score matches a pool, the pool's
total is not 0 and what is left of its cap covers the payout. With `Claim.Works` the claim succeeds once claims open. -/
def ClaimNeverShort : Prop := ∀ (dep : Deployment) (d : Claim), Reached entry dep d.c → d.pid = dep.progId →
  IsRecord d.pool.old d.pid EpochPool.size POOL → IsRecord d.chk.old d.pid ReceiptCheckpoint.size CHECKPOINT →
  d.chk.before.cfg = d.pool.before.cfg → d.chk.before.target = d.pool.before.target →
  d.chk.before.lastEpoch = d.pool.before.epoch → d.chk.before.hasClaimed = 0 → 0 < d.chk.before.epochScore.toNat →
  0 < d.pool.before.totalScore.toNat ∧
  d.pool.before.totalMinted.toNat + d.payout ≤ d.pool.before.epochMintCap.toNat ∧
  0 < d.pool.before.epochMintCap.toNat ∧
  d.pool.before.epochMintCap.toNat ≤ (configAt d.c d.pool.before.cfg).terminalEpochMint.toNat

/-- Empty data and every first byte from 14 up are refused, whatever the accounts. -/
def UnknownRefused : Prop := ∀ (c : Chain) (ms : List TxAccMeta) (sg : List Pubkey) (ix : ByteArray) (pid : Pubkey)
  (st post : SvmState), AgaveTxBounds c ms sg ix → st.mem = (serializeTx c ms sg ix pid).mem →
  ix.size = 0 ∨ 14 ≤ (byteArrayRead ix 0).toNat → entry ACC_MEM_LO st ≠ .ok () post

end Percolator.Incentives
