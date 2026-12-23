import LeanSVM.Verify.WitnessAuto
import LeanSVM.Verify.CryptoPda
import Percolator.Reward.Proofs.ClaimQuoteWorks

/-!
# Percolator.Reward.Proofs.ClaimQuoteWitness

Op 4 `ClaimQuote`: a bidder of 100 tokens takes half of a pot of 100.
-/
set_option autoImplicit false

namespace Percolator.Reward.Proofs.ClaimQuote

open LeanSVM LeanSVM.Verify LeanSVM.Verify.ConstructiveChainAuto LeanSVM.Verify.HandlerContract
open Percolator Percolator.RewardModule Percolator.Reward.Records Percolator.Reward.Audit.ClaimQuote

abbrev wPid : Pubkey := ⟨1, 2, 3, 4⟩
abbrev wConfig : Pubkey := ⟨10, 11, 12, 13⟩
abbrev wEpoch : Pubkey := ⟨20, 21, 22, 23⟩
abbrev wReceipt : Pubkey := ⟨30, 31, 32, 33⟩
abbrev wBidder : Pubkey := ⟨40, 41, 42, 43⟩
abbrev wVault : Pubkey := ⟨60, 61, 62, 63⟩
abbrev wBidderTok : Pubkey := ⟨70, 71, 72, 73⟩
abbrev wMint : Pubkey := ⟨80, 81, 82, 83⟩

/-- The reward authority of `wConfig` with bump 253. -/
def wPda : Pubkey :=
  createProgramAddress (u32ToLeBytes TAG_REW_AUTH ++ pubkeyToBytes wConfig ++ [253]) wPid

/-- A reward that owes 50 quote. -/
def configData : ByteArray :=
  ⟨⟨u32ToLeBytes MAGIC_REWARD ++ [253, 0, 6, 6] ++ List.replicate 96 0 ++ pubkeyToBytes wMint ++
    pubkeyToBytes wVault ++ List.replicate 208 0 ++ u64ToLeBytes 50 ++ List.replicate 24 0⟩⟩

/-- Epoch 1, settled: pot 100, reserve bid 100, 100 tokens bid. -/
def epochData : ByteArray :=
  ⟨⟨u32ToLeBytes MAGIC_EPOCH ++ [1, 0, 0, 0] ++ pubkeyToBytes wConfig ++ u64ToLeBytes 1 ++ u64ToLeBytes 100 ++
    u64ToLeBytes 100 ++ u64ToLeBytes 100 ++ u64ToLeBytes 50 ++ List.replicate 32 0⟩⟩

def receiptData : ByteArray :=
  ⟨⟨u32ToLeBytes MAGIC_BID ++ [0, 0, 0, 0] ++ pubkeyToBytes wConfig ++ pubkeyToBytes wEpoch ++
    pubkeyToBytes wBidder ++ u64ToLeBytes 1 ++ u64ToLeBytes 100⟩⟩

def tokenData (owner : Pubkey) (amount : UInt64) : ByteArray :=
  ⟨⟨pubkeyToBytes wMint ++ pubkeyToBytes owner ++ u64ToLeBytes amount ++ List.replicate 36 0 ++ [1] ++
    List.replicate 56 0⟩⟩

def chain : Chain :=
  WitnessAuto.mkChain 60
    [⟨wConfig, wPid, 1000, configData, false⟩, ⟨wEpoch, wPid, 1000, epochData, false⟩,
     ⟨wReceipt, wPid, 1000, receiptData, false⟩, ⟨wBidder, Pubkey.zero, 1000, ByteArray.empty, false⟩,
     ⟨wPda, Pubkey.zero, 0, ByteArray.empty, false⟩, ⟨wVault, splTokenProgId, 1000, tokenData wPda 100, false⟩,
     ⟨wBidderTok, splTokenProgId, 1000, tokenData wBidder 0, false⟩,
     ⟨wMint, splTokenProgId, 1000, ⟨⟨List.replicate 36 0 ++ u64ToLeBytes 100 ++ [6, 1] ++ List.replicate 36 0⟩⟩,
       false⟩]

def metas : List TxAccMeta :=
  [⟨wConfig, true⟩, ⟨wEpoch, false⟩, ⟨wReceipt, true⟩, ⟨wBidder, true⟩, ⟨wPda, false⟩, ⟨wVault, true⟩,
    ⟨wBidderTok, true⟩, ⟨wMint, false⟩, ⟨splTokenProgId, false⟩]

def claimIx : ByteArray := ⟨⟨[4]⟩⟩

theorem fits : AgaveTxBounds chain metas [wBidder] claimIx := by
  unfold AgaveTxBounds
  decide +kernel

def attempt : Call :=
  { c := chain, pid := wPid, sg := [wBidder], ix := claimIx, metas := metas, cpi := defaultCpiHandler, linked := []
    returns := fun _ _ => none, enough := by decide +kernel, fits, opcode := by decide +kernel
    policy := defaultCpiHandler_satisfies_cpiPolicyNested wPid, unlinked := unlinked_nil }

/-- The bidder is paid 50, in one call. -/
theorem pays : attempt.ok ∧ attempt.pay = 50 ∧ attempt.calls.length = 1 := by
  have run : Contract.succeeded (Percolator.Reward.Handlers.dispatch ACC_MEM_LO attempt.start) = true ∧
      (match Percolator.Reward.Handlers.dispatch ACC_MEM_LO attempt.start with
        | .ok _ post => post.cpiCalls.length
        | .err _ _ => 0) = 1 := by
    decide +kernel
  have amount : attempt.pay = 50 := by decide +kernel
  unfold Attempt.ok Attempt.calls
  cases result : Percolator.Reward.Handlers.dispatch ACC_MEM_LO attempt.start with
  | ok u post =>
    rw [result] at run
    exact ⟨⟨post, rfl⟩, amount, run.2⟩
  | err e post =>
    rw [result] at run
    cases run.1

/-- That call meets the premises of `Works` beside `Allowed`, which it meets because it succeeds, and the condition
    under which `TokensArrive` speaks of amounts. -/
theorem ready : attempt.Grants ∧ attempt.TokensReady ∧
    FundedTransfer attempt.vault.old attempt.bidderTok.old (UInt64.ofNat attempt.pay) := by
  refine ⟨fun _ => ?_, fun _ => ?_, ?_⟩
  · refine ⟨?_, by decide +kernel, by decide +kernel⟩
    change metaIsWritable metas wBidderTok = true
    decide +kernel
  · constructor
    all_goals decide +kernel
  · unfold FundedTransfer
    decide +kernel

end Percolator.Reward.Proofs.ClaimQuote
