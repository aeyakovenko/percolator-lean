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
open Percolator Percolator.RewardModule Percolator.Reward.Records Percolator.Reward.Audit.SubmitBid

abbrev wPid : Pubkey := ⟨1, 2, 3, 4⟩
abbrev wConfig : Pubkey := ⟨10, 11, 12, 13⟩
abbrev wEpoch : Pubkey := ⟨20, 21, 22, 23⟩
abbrev wReceipt : Pubkey := ⟨30, 31, 32, 33⟩
abbrev wBidder : Pubkey := ⟨40, 41, 42, 43⟩
abbrev wSource : Pubkey := ⟨150, 151, 152, 153⟩
abbrev wEscrow : Pubkey := ⟨140, 141, 142, 143⟩
abbrev wMint : Pubkey := ⟨130, 131, 132, 133⟩

/-- A config of which the handler reads the magic, the target decimals, mint, escrow, token program and the current
    epoch. The other bytes are zero. -/
def configData : ByteArray :=
  ⟨⟨u32ToLeBytes MAGIC_REWARD ++ [0, 0, 0, 6] ++ List.replicate 160 0 ++ pubkeyToBytes wMint ++
    pubkeyToBytes wEscrow ++ pubkeyToBytes splTokenProgId ++ List.replicate 32 0 ++ pubkeyToBytes wEpoch ++
    List.replicate 80 0⟩⟩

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

def attempt (c : Chain) (sg : List Pubkey) (fits : AgaveTxBounds c bidMetas sg bidIx) : Call :=
  { c, pid := wPid, sg, ix := bidIx, cpi := defaultCpiHandler
    config := ⟨wConfig, false⟩, epoch := ⟨wEpoch, true⟩, receipt := ⟨wReceipt, true⟩, bidder := ⟨wBidder, false⟩
    source := ⟨wSource, true⟩, escrow := ⟨wEscrow, true⟩, mint := ⟨wMint, false⟩, token := ⟨splTokenProgId, false⟩
    rest := [], fits, isBid := by decide +kernel
    rules := defaultCpiHandler_satisfies_cpiPolicyNested wPid }

def freshChain : Chain := chainWith ⟨⟨List.replicate 120 0⟩⟩
def usedChain : Chain := chainWith usedReceipt

theorem freshFits (sg : List Pubkey) (short : sg = [wBidder, wReceipt] ∨ sg = [wReceipt]) :
    AgaveTxBounds freshChain bidMetas sg bidIx := by
  unfold AgaveTxBounds
  rcases short with rfl | rfl <;> decide +kernel

theorem usedFits (sg : List Pubkey) (short : sg = [wBidder] ∨ sg = []) : AgaveTxBounds usedChain bidMetas sg bidIx := by
  unfold AgaveTxBounds
  rcases short with rfl | rfl <;> decide +kernel

theorem freshReady : Ready (attempt freshChain [wBidder, wReceipt] (freshFits _ (Or.inl rfl))) := by
  constructor
  case modelled => rfl
  case transfer =>
    constructor
    all_goals decide +kernel
  case receipt =>
    refine ⟨by decide +kernel, by decide +kernel, fun _ => by decide +kernel, fun used => absurd ?_ used⟩
    change bidMagic _ = 0
    decide +kernel
  all_goals decide +kernel

theorem usedReady : Ready (attempt usedChain [wBidder] (usedFits _ (Or.inl rfl))) := by
  have used : ¬ (attempt usedChain [wBidder] (usedFits _ (Or.inl rfl))).unused := by
    change ¬ bidMagic _ = 0
    decide +kernel
  constructor
  case modelled => rfl
  case transfer =>
    constructor
    all_goals decide +kernel
  case receipt =>
    refine ⟨by decide +kernel, by decide +kernel, fun unused => absurd unused used, fun _ => ?_⟩
    decide +kernel
  all_goals decide +kernel

/-- Without the bidder's signature the call is refused. -/
theorem refused (u : Call) (unsigned : u.bidder.key ∉ u.sg) : ¬ u.ok := fun ok =>
  unsigned (inTheSignersName u ok).1

theorem promisesNV : PromisesNV := by
  have fresh : (attempt freshChain [wBidder, wReceipt] (freshFits _ (Or.inl rfl))).unused := by
    change bidMagic _ = 0
    decide +kernel
  have used : ¬ (attempt usedChain [wBidder] (usedFits _ (Or.inl rfl))).unused := by
    change ¬ bidMagic _ = 0
    decide +kernel
  refine ⟨⟨_, attempt freshChain [wReceipt] (freshFits _ (Or.inr rfl)),
    ⟨freshReady, bidWorks _ freshReady, rfl, rfl, rfl, rfl, ?_, refused _ ?_⟩, fresh⟩,
    ⟨_, attempt usedChain [] (usedFits _ (Or.inr rfl)),
      ⟨usedReady, bidWorks _ usedReady, rfl, rfl, rfl, rfl, ?_, refused _ ?_⟩, used⟩⟩
  all_goals decide +kernel

/-- Every promise of `SubmitBid` that is proved. Open: `PaysWithTheBiddersTokens`, which needs `Transferred` to say who
    the delegate is. -/
theorem allButBiddersTokens : InTheSignersName ∧ OnlyWhileOpen ∧ PaysTheEscrow ∧ CountedOnce ∧ NothingElseChanges ∧
    RefusalChangesNothing ∧ NothingLeftOut ∧ BidWorks ∧ PromisesNV :=
  ⟨inTheSignersName, onlyWhileOpen, paysTheEscrow, countedOnce, nothingElseChanges, refusalChangesNothing,
    nothingLeftOut, bidWorks, promisesNV⟩

end Percolator.Reward.Proofs.SubmitBid
