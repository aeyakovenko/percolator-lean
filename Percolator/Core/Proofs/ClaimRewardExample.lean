import Percolator.Core.Proofs.ClaimReward
import Percolator.Core.Proofs.PotPayoutExample

/-! # A part and all of the reward, and the same calls without the signature -/
set_option autoImplicit false

namespace Percolator.Core.Audit.ClaimReward
open LeanSVM LeanSVM.Verify LeanSVM.Verify.ConstructiveChainAuto LeanSVM.Verify.ConstructiveAuto
open Percolator Percolator.Core Percolator.Core.Abi Percolator.Core.Audit Percolator.Core.Impl.PotPayout
open Percolator.Core.Impl.ClaimReward
open Percolator.Core.Audit.PotPayout (exampleDex)
open Percolator.Core.Impl (amountIx)

/-- A market that holds 500,000 for its reward recipient. -/
def exampleMarket : ChainAcct :=
  ⟨abiWMktKey, abiVaultPid, 1, ⟨⟨[0x4D, 0x4B, 0x54, 0x50] ++ List.replicate 12 0 ++ pubkeyToBytes abiDexKey ++
    List.replicate 32 0 ++ pubkeyToBytes abiWOwnerKey ++ List.replicate 288 0 ++ u64ToLeBytes 500_000 ++
    List.replicate 16 0⟩⟩, false⟩

def exampleAccounts : List ChainAcct := [exampleDex, exampleMarket, openVaultAcct, openDestAcct, abiMintAcct]

/-- The recipient asks for `asked`; 0 asks for all. -/
def example_ (asked : UInt64) (asks : asked = 40_000 ∨ asked = 0) (signed : Bool) : Call where
  c := WitnessAuto.mkChain 1 exampleAccounts
  pid := abiVaultPid
  sg := if signed then [abiWOwnerKey] else []
  ix := amountIx IxOp.claimReward asked
  metas := [⟨abiDexKey, false⟩, ⟨abiWMktKey, true⟩, ⟨abiWOwnerKey, false⟩, ⟨abiWMintKey, false⟩,
    ⟨abiVaultKey, true⟩, ⟨abiWDestKey, true⟩, ⟨splTokenProgId, false⟩]
  cpi := defaultCpiHandler
  linked := []
  returns := fun _ _ => none
  enough := Nat.le_refl 7
  fits := by
    cases signed
    all_goals
      rcases asks with rfl | rfl
      all_goals exact ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩
  opcode := by rcases asks with rfl | rfl <;> decide
  policy := defaultCpiHandler_satisfies_cpiPolicyNested _
  unlinked := unlinked_nil

private theorem allowed (asked : UInt64) (asks : asked = 40_000 ∨ asked = 0) : (example_ asked asks true).Allowed := by
  rcases asks with rfl | rfl
  all_goals
    unfold Call.Allowed Attempt.Distinct IsRecord
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
      ?_⟩
    all_goals
      first
        | decide +kernel
        | exact List.mem_singleton_self _
        | (change metaIsWritable _ _ = true
           decide +kernel)

private theorem ready (asked : UInt64) (asks : asked = 40_000 ∨ asked = 0) :
    (example_ asked asks true).TokensReady := by
  rcases asks with rfl | rfl
  all_goals
    refine ⟨?_, show ed25519IsOffCurve abiVaultKey = true by decide +kernel, by decide +kernel⟩
    constructor
    all_goals decide +kernel

theorem shown (asked : UInt64) (asks : asked = 40_000 ∨ asked = 0) :
    Shown (example_ asked asks true) (example_ asked asks false) := by
  have setup : LocalTxSetup (example_ asked asks true).c (example_ asked asks true).metas
      (example_ asked asks true).sg (example_ asked asks true).ix (example_ asked asks true).pid := by
    rcases asks with rfl | rfl
    all_goals exact ⟨by decide +kernel, by decide, by decide, by decide +kernel⟩
  have ok := works _ (allowed asked asks) (ready asked asks) setup
  refine ⟨allowed asked asks, ready asked asks, ?_, rfl, ok, rfl, rfl, rfl, rfl, rfl, fun h => ?_⟩
  · rcases asks with rfl | rfl
    all_goals
      unfold FundedTransfer
      decide +kernel
  · have was := allowedOfOk _ h
    exact absurd was.2.2.2.2.2.2.2.2.2.2.1 List.not_mem_nil

theorem promisesNV : PromisesNV :=
  ⟨_, _, _, _, shown 40_000 (.inl rfl), by decide +kernel, shown 0 (.inr rfl), by decide +kernel⟩

end Percolator.Core.Audit.ClaimReward
