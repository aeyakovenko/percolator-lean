import LeanSVM.Verify.WitnessAuto
import LeanSVM.Verify.CryptoPda
import Percolator.Reward.Proofs.SettleEpochWorks

/-!
# Percolator.Reward.Proofs.SettleEpochWitness

Op 3 `SettleEpoch`: an epoch with no bids settles, and one with bids settles with a `Burn`.
-/
set_option autoImplicit false

namespace Percolator.Reward.Proofs.SettleEpoch

open LeanSVM LeanSVM.Verify LeanSVM.Verify.ConstructiveChainAuto LeanSVM.Verify.HandlerContract
open Percolator Percolator.RewardModule Percolator.Reward.Records Percolator.Reward.Audit.SettleEpoch

abbrev wPid : Pubkey := ⟨1, 2, 3, 4⟩
abbrev wConfig : Pubkey := ⟨10, 11, 12, 13⟩
abbrev wEpoch : Pubkey := ⟨20, 21, 22, 23⟩
abbrev wAuthority : Pubkey := ⟨50, 51, 52, 53⟩
abbrev wEscrow : Pubkey := ⟨60, 61, 62, 63⟩
abbrev wMint : Pubkey := ⟨70, 71, 72, 73⟩

/-- A reward with epoch 1 open for a pot of 100, at one token per quote. -/
def configData : ByteArray :=
  ⟨⟨u32ToLeBytes MAGIC_REWARD ++ [255, 0, 6, 6] ++ List.replicate 160 0 ++ pubkeyToBytes wMint ++
    pubkeyToBytes wEscrow ++ pubkeyToBytes splTokenProgId ++ List.replicate 32 0 ++ pubkeyToBytes wEpoch ++
    u64ToLeBytes 100 ++ u64ToLeBytes 1 ++ u64ToLeBytes 1000000 ++ u64ToLeBytes 1 ++ u64ToLeBytes 100 ++
    u64ToLeBytes 0 ++ List.replicate 32 0⟩⟩

/-- Epoch 1: pot 100, reserve bid 100, no bids, over since slot 10. -/
def epochData : ByteArray :=
  ⟨⟨u32ToLeBytes MAGIC_EPOCH ++ [0, 0, 0, 0] ++ pubkeyToBytes wConfig ++ u64ToLeBytes 1 ++ u64ToLeBytes 100 ++
    u64ToLeBytes 100 ++ u64ToLeBytes 0 ++ List.replicate 8 0 ++ u64ToLeBytes 1 ++ u64ToLeBytes 10 ++
    List.replicate 16 0⟩⟩

def chain : Chain :=
  WitnessAuto.mkChain 60
    [⟨wConfig, wPid, 1000, configData, false⟩, ⟨wEpoch, wPid, 1000, epochData, false⟩,
     ⟨wAuthority, Pubkey.zero, 0, ByteArray.empty, false⟩,
     ⟨wEscrow, splTokenProgId, 1000, ⟨⟨List.replicate 165 0⟩⟩, false⟩,
     ⟨wMint, splTokenProgId, 1000, ByteArray.empty, false⟩]

def metas : List TxAccMeta :=
  [⟨wConfig, true⟩, ⟨wEpoch, true⟩, ⟨wAuthority, false⟩, ⟨wEscrow, true⟩, ⟨wMint, true⟩, ⟨splTokenProgId, false⟩]

def settleIx : ByteArray := ⟨⟨[3]⟩⟩

theorem fits : AgaveTxBounds chain metas [] settleIx := by
  unfold AgaveTxBounds
  decide +kernel

/-- A run of the program that succeeded with `n` calls, said of the call. -/
private theorem of_run (d : Call) (n : Nat)
    (run : Contract.succeeded (Percolator.Reward.Handlers.dispatch ACC_MEM_LO d.start) = true ∧
      (match Percolator.Reward.Handlers.dispatch ACC_MEM_LO d.start with
        | .ok _ post => post.cpiCalls.length
        | .err _ _ => 0) = n) : d.ok ∧ d.calls.length = n := by
  unfold Attempt.ok Attempt.calls
  revert run
  cases Percolator.Reward.Handlers.dispatch ACC_MEM_LO d.start with
  | ok u post => exact fun run => ⟨⟨post, rfl⟩, run.2⟩
  | err e post => exact fun run => by cases run.1

/-- With no bids and the authority the reward expects, the epoch settles without a call. -/
def quiet : Call :=
  { c := WitnessAuto.mkChain 60
      [⟨wConfig, wPid, 1000, ⟨⟨configData.data.toList.set 4 253⟩⟩, false⟩, ⟨wEpoch, wPid, 1000, epochData, false⟩,
       ⟨createProgramAddress (u32ToLeBytes TAG_REW_AUTH ++ pubkeyToBytes wConfig ++ [253]) wPid, Pubkey.zero, 0,
         ByteArray.empty, false⟩,
       ⟨wEscrow, splTokenProgId, 1000, ⟨⟨List.replicate 165 0⟩⟩, false⟩,
       ⟨wMint, splTokenProgId, 1000, ByteArray.empty, false⟩]
    pid := wPid, sg := [], ix := settleIx
    metas := metas.set 2
      ⟨createProgramAddress (u32ToLeBytes TAG_REW_AUTH ++ pubkeyToBytes wConfig ++ [253]) wPid, false⟩
    cpi := defaultCpiHandler, linked := [], returns := fun _ _ => none, enough := by decide +kernel
    fits := by
      unfold AgaveTxBounds
      decide +kernel
    opcode := by decide +kernel
    policy := defaultCpiHandler_satisfies_cpiPolicyNested wPid, unlinked := unlinked_nil }

theorem settles : quiet.ok ∧ quiet.epoch.before.pot = 100 ∧ quiet.epoch.before.totalBids = 0 ∧ quiet.paid = 0 := by
  have ran : Contract.succeeded (Percolator.Reward.Handlers.dispatch ACC_MEM_LO quiet.start) = true ∧
      (match Percolator.Reward.Handlers.dispatch ACC_MEM_LO quiet.start with
        | .ok _ post => post.cpiCalls.length
        | .err _ _ => 0) = 0 := by
    decide +kernel
  have run := of_run quiet 0 ran
  exact ⟨run.1, by decide +kernel⟩

/-- The reward authority of `wConfig` with bump 253. -/
def wPda : Pubkey :=
  createProgramAddress (u32ToLeBytes TAG_REW_AUTH ++ pubkeyToBytes wConfig ++ [253]) wPid

/-- The same epoch with 100 tokens bid, which the escrow holds. -/
def bidChain : Chain :=
  WitnessAuto.mkChain 60
    [⟨wConfig, wPid, 1000, ⟨⟨configData.data.toList.set 4 253⟩⟩, false⟩,
     ⟨wEpoch, wPid, 1000, ⟨⟨epochData.data.toList.take 64 ++ u64ToLeBytes 100 ++ epochData.data.toList.drop 72⟩⟩,
       false⟩,
     ⟨wPda, Pubkey.zero, 0, ByteArray.empty, false⟩,
     ⟨wEscrow, splTokenProgId, 1000, ⟨⟨pubkeyToBytes wMint ++ pubkeyToBytes wPda ++ u64ToLeBytes 100 ++
       List.replicate 36 0 ++ [1] ++ List.replicate 56 0⟩⟩, false⟩,
     ⟨wMint, splTokenProgId, 1000, ⟨⟨List.replicate 36 0 ++ u64ToLeBytes 100 ++ [6, 1] ++ List.replicate 36 0⟩⟩,
       false⟩]

def bidMetas : List TxAccMeta := metas.set 2 ⟨wPda, false⟩

theorem bidFits : AgaveTxBounds bidChain bidMetas [] settleIx := by
  unfold AgaveTxBounds
  decide +kernel

def burning : Call :=
  { c := bidChain, pid := wPid, sg := [], ix := settleIx, metas := bidMetas, cpi := defaultCpiHandler, linked := []
    returns := fun _ _ => none, enough := by decide +kernel, fits := bidFits, opcode := by decide +kernel
    policy := defaultCpiHandler_satisfies_cpiPolicyNested wPid, unlinked := unlinked_nil }

private theorem burning_run :
    Contract.succeeded (Percolator.Reward.Handlers.dispatch ACC_MEM_LO burning.start) = true ∧
      (match Percolator.Reward.Handlers.dispatch ACC_MEM_LO burning.start with
        | .ok _ post => post.cpiCalls.length
        | .err _ _ => 0) = 1 := by
  decide +kernel

private theorem burning_bids : burning.epoch.before.totalBids = 100 := by
  decide +kernel

private theorem burning_paid : burning.paid = 50 := by
  decide +kernel

/-- Half of the pot is owed to the bidders, and there is one call. -/
theorem burns : burning.ok ∧ burning.epoch.before.totalBids = 100 ∧ burning.paid = 50 ∧ burning.calls.length = 1 := by
  have run := of_run burning 1 burning_run
  exact ⟨run.1, burning_bids, burning_paid, run.2⟩

/-- That call meets the premises of `Works` beside `Allowed`, which it meets because it succeeds, and the premise of
    `TokensAreBurned`. -/
theorem ready : burning.Grants ∧ burning.TokensReady ∧ burning.mint.old.lamports ≠ 0 := by
  refine ⟨fun _ => ?_, fun _ => ?_, by decide +kernel⟩
  · refine ⟨?_, by decide +kernel, by decide +kernel⟩
    change metaIsWritable bidMetas wMint = true
    decide +kernel
  · constructor
    all_goals first
      | decide +kernel
      | (unfold IsTokenAccount
         decide +kernel)

end Percolator.Reward.Proofs.SettleEpoch
