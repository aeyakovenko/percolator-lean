import LeanSVM.Verify.WitnessAuto
import LeanSVM.Verify.CryptoPda
import LeanSVM.Verify.ExampleHistory
import Percolator.Reward.Proofs.SettleEpochWorks

/-!
# Percolator.Reward.Proofs.SettleEpochWitness

Op 3 `SettleEpoch`: an epoch with no bids settles, one with bids settles with a `Burn`, and one with bids in wrapped
SOL settles with an `UnwrapLamports` to the incinerator.
-/
set_option autoImplicit false

namespace Percolator.Reward.Proofs.SettleEpoch

open LeanSVM LeanSVM.Verify LeanSVM.Verify.ConstructiveChainAuto LeanSVM.Verify.HandlerContract
open Percolator Percolator.Reward Percolator.Reward.Records Percolator.Reward.Audit.SettleEpoch
open LeanSVM.Verify.ExampleHistory

abbrev wPid : Pubkey := ⟨1, 2, 3, 4⟩
abbrev wConfig : Pubkey := ⟨10, 11, 12, 13⟩
abbrev wEpoch : Pubkey := ⟨20, 21, 22, 23⟩
abbrev wAuthority : Pubkey := ⟨50, 51, 52, 53⟩
abbrev wEscrow : Pubkey := ⟨60, 61, 62, 63⟩
abbrev wMint : Pubkey := ⟨70, 71, 72, 73⟩

/-- A reward with epoch 1 open for a pot of 100, at one token per quote. -/
def configData : ByteArray :=
  ⟨⟨u32ToLeBytes MAGIC_REWARD ++ [255, 0, 6, 6] ++ List.replicate 160 0 ++ pubkeyToBytes wMint ++
    pubkeyToBytes wEscrow ++ pubkeyToBytes splTokenProgId ++ pubkeyToBytes wEpoch ++
    u64ToLeBytes 100 ++ u64ToLeBytes 1 ++ u64ToLeBytes 1000000 ++ u64ToLeBytes 1 ++ u64ToLeBytes 100 ++
    u64ToLeBytes 0 ++ List.replicate 16 0 ++ u64ToLeBytes 1⟩⟩

/-- Epoch 1: pot 100, reserve bid 100, no bids, over since slot 10. -/
def epochData : ByteArray :=
  ⟨⟨u32ToLeBytes MAGIC_EPOCH ++ [0, 0, 0, 0] ++ pubkeyToBytes wConfig ++ u64ToLeBytes 1 ++ u64ToLeBytes 100 ++
    u64ToLeBytes 100 ++ u64ToLeBytes 0 ++ List.replicate 8 0 ++ u64ToLeBytes 1 ++ u64ToLeBytes 10⟩⟩

def chain : Chain :=
  WitnessAuto.mkChain 60
    [⟨wConfig, wPid, 1000, configData, false⟩, ⟨wEpoch, wPid, 1000, epochData, false⟩,
     ⟨wAuthority, Pubkey.zero, 0, ByteArray.empty, false⟩,
     ⟨wEscrow, splTokenProgId, 1000, ⟨⟨List.replicate 165 0⟩⟩, false⟩,
     ⟨wMint, splTokenProgId, 1000, ⟨⟨List.replicate 82 0⟩⟩, false⟩]

def metas : List TxAccMeta :=
  [⟨wConfig, true⟩, ⟨wEpoch, true⟩, ⟨wAuthority, false⟩, ⟨wEscrow, true⟩, ⟨wMint, true⟩, ⟨splTokenProgId, false⟩]

def settleIx : ByteArray := ⟨⟨[3]⟩⟩

theorem fits : AgaveTxBounds chain metas [] settleIx := by
  unfold AgaveTxBounds
  decide +kernel

/-- With no bids and the authority the reward expects, the epoch settles without a call. -/
def quiet : Call :=
  { c := WitnessAuto.mkChain 60
      [⟨wConfig, wPid, 1000, ⟨⟨configData.data.toList.set 4 253⟩⟩, false⟩, ⟨wEpoch, wPid, 1000, epochData, false⟩,
       ⟨createProgramAddress (u32ToLeBytes TAG_REW_AUTH ++ pubkeyToBytes wConfig ++ [253]) wPid, Pubkey.zero, 0,
         ByteArray.empty, false⟩,
       ⟨wEscrow, splTokenProgId, 1000, ⟨⟨List.replicate 165 0⟩⟩, false⟩,
       ⟨wMint, splTokenProgId, 1000, ⟨⟨List.replicate 82 0⟩⟩, false⟩]
    pid := wPid, sg := [], ix := settleIx
    metas := metas.set 2
      ⟨createProgramAddress (u32ToLeBytes TAG_REW_AUTH ++ pubkeyToBytes wConfig ++ [253]) wPid, false⟩
    cpi := defaultCpiHandler, linked := [], returns := fun _ _ => none, enough := by decide +kernel
    fits := by
      unfold AgaveTxBounds
      decide +kernel
    opcode := by decide +kernel
    policy := defaultCpiHandler_satisfies_cpiPolicyNested wPid, unlinked := unlinked_nil }

/-- With nothing bid, nothing is asked of the token accounts. -/
private theorem quietly (d : Call) (none_ : d.epoch.before.totalBids = 0) : d.Grants ∧ d.TokensReady :=
  ⟨fun some_ => absurd none_ some_, fun some_ => absurd none_ some_⟩

/-- `works`, with the two premises together: said for any call, the elaborator does not unfold a concrete one. -/
private theorem works_ready (d : Call) (allowed : d.Allowed) (ready : d.Grants ∧ d.TokensReady) : d.ok :=
  works d allowed ready.1 ready.2

theorem settles : quiet.ok ∧ quiet.epoch.before.pot = 100 ∧ quiet.epoch.before.totalBids = 0 ∧ quiet.paid = 0 := by
  have none_ : quiet.epoch.before.totalBids = 0 := by decide +kernel
  have pot : quiet.epoch.before.pot = 100 := by decide +kernel
  have paid : quiet.paid = 0 := by
    unfold Call.paid
    rw [none_, UInt64.toNat_zero, Nat.mul_zero, Nat.zero_div]
  refine ⟨works_ready quiet ?_ (quietly quiet none_), pot, none_, paid⟩
  constructor
  case mintLive => exact fun _ some_ => absurd none_ some_
  case accounts => exact ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩
  all_goals first
    | exact fun some_ => absurd none_ some_
    | facts!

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

private theorem burning_bids : burning.epoch.before.totalBids = 100 := by
  decide +kernel

private theorem burning_paid : burning.paid = 50 := by
  decide +kernel

private theorem ordinary : ¬ burning.sol := by
  unfold Call.sol
  decide +kernel

theorem ready : burning.Grants ∧ burning.TokensReady := by
  refine ⟨fun _ => by facts!, fun _ => ?_⟩
  rw [ite_eq_right ordinary]
  constructor
  all_goals first
    | decide +kernel
    | facts! [IsTokenAccount]

theorem allowed : burning.Allowed := by
  constructor
  case mintLive => exact fun _ _ => by decide +kernel
  case accounts => exact ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩
  all_goals first
    | exact fun _ => by decide +kernel
    | facts!

/-- The same, with the bids in wrapped SOL: the escrow holds 100 wrapped lamports above its rent minimum of 10, and
the burn account is the incinerator, which is not there. -/
def solChain : Chain :=
  WitnessAuto.mkChain 60
    [⟨wConfig, wPid, 1000, ⟨⟨(configData.data.toList.set 4 253).take 168 ++ pubkeyToBytes Audit.InitReward.wrappedSol ++
       configData.data.toList.drop 200⟩⟩, false⟩,
     ⟨wEpoch, wPid, 1000, ⟨⟨epochData.data.toList.take 64 ++ u64ToLeBytes 100 ++ epochData.data.toList.drop 72⟩⟩,
       false⟩,
     ⟨wPda, Pubkey.zero, 0, ByteArray.empty, false⟩,
     ⟨wEscrow, splTokenProgId, 110, ⟨⟨pubkeyToBytes Audit.InitReward.wrappedSol ++ pubkeyToBytes wPda ++ u64ToLeBytes 100 ++
       List.replicate 36 0 ++ [1] ++ [1, 0, 0, 0] ++ u64ToLeBytes 10 ++ List.replicate 44 0⟩⟩, false⟩]

def solMetas : List TxAccMeta := bidMetas.set 4 ⟨incinerator, true⟩

theorem solFits : AgaveTxBounds solChain solMetas [] settleIx := by
  unfold AgaveTxBounds
  decide +kernel

def unwrapping : Call :=
  { c := solChain, pid := wPid, sg := [], ix := settleIx, metas := solMetas, cpi := defaultCpiHandler, linked := []
    returns := fun _ _ => none, enough := by decide +kernel, fits := solFits, opcode := by decide +kernel
    policy := defaultCpiHandler_satisfies_cpiPolicyNested wPid, unlinked := unlinked_nil }

private theorem unwrapping_bids : unwrapping.epoch.before.totalBids = 100 := by
  decide +kernel

private theorem unwrapping_paid : unwrapping.paid = 50 := by
  decide +kernel

private theorem wrapped : unwrapping.sol := by
  unfold Call.sol
  decide +kernel

theorem solReady : unwrapping.Grants ∧ unwrapping.TokensReady := by
  refine ⟨fun _ => by facts!, fun _ => ?_⟩
  rw [ite_eq_left wrapped]
  refine ⟨?_, ?_⟩
  · constructor
    all_goals first
      | decide +kernel
      | facts! [IsTokenAccount]
  · unfold IncineratorInOrder
    refine ⟨?_, ?_, ?_⟩
    all_goals decide +kernel

theorem solAllowed : unwrapping.Allowed := by
  constructor
  case mintLive => exact fun no _ => absurd wrapped no
  case accounts => exact ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩
  all_goals first
    | exact fun _ => by decide +kernel
    | facts!

theorem one_call (d : Call) (ok : d.ok) (some_ : d.epoch.before.totalBids ≠ 0) : d.calls.length = 1 := by
  have calls := burnsTheBids d ok
  rw [ite_eq_right some_] at calls
  obtain ⟨_, is, -⟩ := calls
  rw [is]
  rfl

/-- Half of the pot is owed to the bidders, and there is one call. -/
theorem burns : burning.ok ∧ burning.epoch.before.totalBids = 100 ∧ burning.paid = 50 ∧ burning.calls.length = 1 :=
  have ok : burning.ok := works_ready burning allowed ready
  ⟨ok, burning_bids, burning_paid, one_call _ ok (by rw [burning_bids]; decide)⟩

/-- The same for wrapped SOL. -/
theorem unwraps : unwrapping.ok ∧ unwrapping.sol ∧ unwrapping.epoch.before.totalBids = 100 ∧ unwrapping.paid = 50 ∧
    unwrapping.calls.length = 1 :=
  have ok : unwrapping.ok := works_ready unwrapping solAllowed solReady
  ⟨ok, wrapped, unwrapping_bids, unwrapping_paid, one_call _ ok (by rw [unwrapping_bids]; decide)⟩

end Percolator.Reward.Proofs.SettleEpoch
