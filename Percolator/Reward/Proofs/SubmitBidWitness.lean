import LeanSVM.Verify.WitnessAuto
import Percolator.Reward.Proofs.SubmitBidPromises
import Percolator.Reward.Proofs.SubmitBidWorks

/-!
# Percolator.Reward.Proofs.SubmitBidWitness

Op 2 `SubmitBid`: a first bid and a second bid that work, and are refused without the bidder's signature.
-/
set_option autoImplicit false

namespace Percolator.Reward.Proofs.SubmitBid

open LeanSVM LeanSVM.Verify LeanSVM.Verify.ConstructiveChainAuto
open Percolator Percolator.RewardModule Percolator.Reward Percolator.Reward.Handlers Percolator.Reward.Audit.SubmitBid
open LeanSVM.Verify.HandlerContract

abbrev wPid : Pubkey := ⟨1, 2, 3, 4⟩
abbrev wConfig : Pubkey := ⟨10, 11, 12, 13⟩
abbrev wEpoch : Pubkey := ⟨20, 21, 22, 23⟩
abbrev wReceipt : Pubkey := ⟨30, 31, 32, 33⟩
abbrev wBidder : Pubkey := ⟨40, 41, 42, 43⟩
abbrev wSource : Pubkey := ⟨150, 151, 152, 153⟩
abbrev wEscrow : Pubkey := ⟨140, 141, 142, 143⟩
abbrev wMint : Pubkey := ⟨130, 131, 132, 133⟩

/-- A config of which the handler reads the magic, the target decimals, mint, escrow, token program and the current
    epoch. The open quote is 100; the other bytes are zero. -/
def configData : ByteArray :=
  ⟨⟨u32ToLeBytes MAGIC_REWARD ++ [0, 0, 0, 6] ++ List.replicate 160 0 ++ pubkeyToBytes wMint ++
    pubkeyToBytes wEscrow ++ pubkeyToBytes splTokenProgId ++ List.replicate 32 0 ++ pubkeyToBytes wEpoch ++
    List.replicate 32 0 ++ u64ToLeBytes 100 ++ List.replicate 40 0⟩⟩

/-- An open epoch: number 1, ends at slot 150, 200 tokens bid so far. -/
def epochData : ByteArray :=
  ⟨⟨u32ToLeBytes MAGIC_EPOCH ++ [0, 0, 0, 0] ++ pubkeyToBytes wConfig ++ u64ToLeBytes 1 ++ u64ToLeBytes 1000 ++
    u64ToLeBytes 1000 ++ u64ToLeBytes 200 ++ u64ToLeBytes 0 ++ u64ToLeBytes 50 ++ u64ToLeBytes 150 ++
    List.replicate 16 0⟩⟩

def usedReceipt : ByteArray :=
  ⟨⟨u32ToLeBytes MAGIC_BID ++ [0, 0, 0, 0] ++ pubkeyToBytes wConfig ++ pubkeyToBytes wEpoch ++
    pubkeyToBytes wBidder ++ u64ToLeBytes 1 ++ u64ToLeBytes 200⟩⟩

def tokenData (owner : Pubkey) (amount : UInt64) : ByteArray :=
  ⟨⟨pubkeyToBytes wMint ++ pubkeyToBytes owner ++ u64ToLeBytes amount ++ List.replicate 36 0 ++ [1] ++
    List.replicate 56 0⟩⟩

def mintData : ByteArray := ⟨⟨List.replicate 44 0 ++ [6, 1] ++ List.replicate 36 0⟩⟩

def chainWith (receipt : ByteArray) : Chain :=
  WitnessAuto.mkChain 60
    [⟨wConfig, wPid, 1000, configData, false⟩, ⟨wEpoch, wPid, 1000, epochData, false⟩,
     ⟨wReceipt, wPid, 1000, receipt, false⟩, ⟨wBidder, Pubkey.zero, 1000, ByteArray.empty, false⟩,
     ⟨wSource, splTokenProgId, 1000, tokenData wBidder 500, false⟩,
     ⟨wEscrow, splTokenProgId, 1000, tokenData wConfig 200, false⟩,
     ⟨wMint, splTokenProgId, 1000, mintData, false⟩]

def bidMetas : List TxAccMeta :=
  [⟨wConfig, false⟩, ⟨wEpoch, true⟩, ⟨wReceipt, true⟩, ⟨wBidder, false⟩, ⟨wSource, true⟩, ⟨wEscrow, true⟩,
    ⟨wMint, false⟩, ⟨splTokenProgId, false⟩]

def bidIx : ByteArray := ⟨⟨[2] ++ u64ToLeBytes 300⟩⟩

def freshChain : Chain := chainWith ⟨⟨List.replicate 120 0⟩⟩
def usedChain : Chain := chainWith usedReceipt

theorem freshFits (sg : List Pubkey) (short : sg = [wBidder, wReceipt] ∨ sg = [wReceipt]) :
    AgaveTxBounds freshChain bidMetas sg bidIx := by
  unfold AgaveTxBounds
  rcases short with rfl | rfl <;> decide +kernel

theorem usedFits (sg : List Pubkey) (short : sg = [wBidder] ∨ sg = []) : AgaveTxBounds usedChain bidMetas sg bidIx := by
  unfold AgaveTxBounds
  rcases short with rfl | rfl <;> decide +kernel

def attempt (c : Chain) (sg : List Pubkey) (enough : Bid.count ≤ bidMetas.length)
    (fits : AgaveTxBounds c bidMetas sg bidIx) (opcode : 0 < bidIx.size ∧ byteArrayRead bidIx 0 = 2) : Call :=
  { c, pid := wPid, sg, ix := bidIx, metas := bidMetas, cpi := defaultCpiHandler, linked := []
    returns := fun _ _ => none, enough, fits, opcode
    policy := defaultCpiHandler_satisfies_cpiPolicyNested wPid, unlinked := unlinked_nil }

theorem eight : Bid.count ≤ bidMetas.length := by decide
theorem isBid : 0 < bidIx.size ∧ byteArrayRead bidIx 0 = 2 := by decide +kernel

/-- A first bid: the blank receipt signs too. -/
def first : Call := attempt freshChain [wBidder, wReceipt] eight (freshFits _ (Or.inl rfl)) isBid
/-- A second bid on a receipt that holds 200. -/
def second : Call := attempt usedChain [wBidder] eight (usedFits _ (Or.inl rfl)) isBid

/-- These calls meet the premises of `Works`. -/
theorem firstReady : first.Allowed ∧ first.Grants ∧ first.TokensReady := by
  refine ⟨?_, ⟨?_, by decide +kernel⟩, ?_⟩
  · constructor
    case distinct =>
      change (bidMetas.map TxAccMeta.key).Nodup
      decide +kernel
    case signed =>
      change wBidder ∈ [wBidder, wReceipt]
      decide
    case writable =>
      change metaIsWritable bidMetas wEpoch = true ∧ metaIsWritable bidMetas wReceipt = true ∧
        metaIsWritable bidMetas wEscrow = true
      decide +kernel
    case config => exact ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩,
      by decide +kernel, by decide +kernel⟩
    case epoch => exact ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩,
      by decide +kernel, by decide +kernel, by decide +kernel⟩
    case receipt =>
      refine Or.inl ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩, ?_⟩
      change wReceipt ∈ [wBidder, wReceipt]
      decide
    all_goals decide +kernel
  · change metaIsWritable bidMetas wSource = true
    decide +kernel
  · constructor
    all_goals decide +kernel

theorem secondReady : second.Allowed ∧ second.Grants ∧ second.TokensReady := by
  refine ⟨?_, ⟨?_, by decide +kernel⟩, ?_⟩
  · constructor
    case distinct =>
      change (bidMetas.map TxAccMeta.key).Nodup
      decide +kernel
    case signed =>
      change wBidder ∈ [wBidder]
      decide
    case writable =>
      change metaIsWritable bidMetas wEpoch = true ∧ metaIsWritable bidMetas wReceipt = true ∧
        metaIsWritable bidMetas wEscrow = true
      decide +kernel
    case config => exact ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩,
      by decide +kernel, by decide +kernel⟩
    case epoch => exact ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩,
      by decide +kernel, by decide +kernel, by decide +kernel⟩
    case receipt =>
      exact Or.inr ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩, by decide +kernel,
        by decide +kernel, by decide +kernel, by decide +kernel⟩
    all_goals decide +kernel
  · change metaIsWritable bidMetas wSource = true
    decide +kernel
  · constructor
    all_goals decide +kernel

theorem firstBids : first.ok ∧ first.blank :=
  ⟨works _ firstReady.1 firstReady.2.1 firstReady.2.2, by decide +kernel⟩

theorem secondBids : second.ok ∧ ¬ second.blank :=
  ⟨works _ secondReady.1 secondReady.2.1 secondReady.2.2, by decide +kernel⟩

/-- Without the bidder's signature the call is refused. -/
theorem refused : ¬ (attempt freshChain [wReceipt] eight (freshFits _ (Or.inr rfl)) isBid).ok := fun ok => by
  have signed : wBidder ∈ [wReceipt] := (onlyIf.1 _ ok).signed
  exact absurd signed (by decide)

end Percolator.Reward.Proofs.SubmitBid
