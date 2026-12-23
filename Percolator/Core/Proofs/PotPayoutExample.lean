import Percolator.Core.Proofs.PotPayout
import Percolator.Core.Audit.Vocabulary
import Percolator.Core.Abi.Fixtures

/-! # One payout from each pot, and the same call without the signature -/
set_option autoImplicit false

namespace Percolator.Core.Audit.PotPayout
open LeanSVM LeanSVM.Verify LeanSVM.Verify.ConstructiveChainAuto LeanSVM.Verify.ConstructiveAuto
open Percolator Percolator.Core Percolator.Core.Abi Percolator.Core.Audit Percolator.Core.Impl.PotPayout
open Percolator.Core.Impl (amountIx)

/-- A market with 500,000 in each pot; the same key holds both. -/
def exampleMarket : ChainAcct :=
  ⟨abiWMktKey, abiVaultPid, 1, ⟨⟨[0x4D, 0x4B, 0x54, 0x50] ++ List.replicate 12 0 ++ pubkeyToBytes abiDexKey ++
    List.replicate 64 0 ++ pubkeyToBytes abiWOwnerKey ++ pubkeyToBytes abiWOwnerKey ++ List.replicate 192 0 ++
    u64ToLeBytes 500_000 ++ List.replicate 16 0 ++ u64ToLeBytes 500_000 ++ List.replicate 24 0⟩⟩, false⟩

/-- A dex in the form without sums. -/
def exampleDex : ChainAcct :=
  ⟨abiDexKey, abiVaultPid, 1, ⟨⟨[0x50, 0x44, 0x45, 0x58, 255, 6, 0, 0] ++ pubkeyToBytes abiWMintKey ++
    pubkeyToBytes abiVaultKey ++ List.replicate 8 0⟩⟩, false⟩

def exampleAccounts : List ChainAcct := [exampleDex, exampleMarket, openVaultAcct, openDestAcct, abiMintAcct]

/-- The key holder takes 40,000 out of the pot. -/
def example_ (pot : Pot) (signed : Bool) : Call pot where
  c := WitnessAuto.mkChain 1 exampleAccounts
  pid := abiVaultPid
  sg := if signed then [abiWOwnerKey] else []
  ix := amountIx pot.op 40_000
  metas := [⟨abiDexKey, false⟩, ⟨abiWMktKey, true⟩, ⟨abiWOwnerKey, false⟩, ⟨abiWDestKey, true⟩,
    ⟨abiWMintKey, false⟩, ⟨abiVaultKey, true⟩, ⟨splTokenProgId, false⟩]
  cpi := defaultCpiHandler
  linked := []
  returns := fun _ _ => none
  enough := Nat.le_refl 7
  fits := by
    cases signed
    all_goals
      cases pot
      all_goals exact ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩
  opcode := by cases pot <;> decide
  policy := defaultCpiHandler_satisfies_cpiPolicyNested _
  unlinked := unlinked_nil

theorem example_allowed (pot : Pot) : (example_ pot true).Allowed := by
  cases pot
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

theorem example_ready (pot : Pot) : (example_ pot true).TokensReady := by
  cases pot
  all_goals
    refine ⟨?_, show ed25519IsOffCurve abiVaultKey = true by decide +kernel, by decide +kernel⟩
    constructor
    all_goals decide +kernel

theorem example_setup (pot : Pot) : LocalTxSetup (example_ pot true).c (example_ pot true).metas
    (example_ pot true).sg (example_ pot true).ix (example_ pot true).pid := by
  cases pot
  all_goals exact ⟨by decide +kernel, by decide, by decide, by decide +kernel⟩

theorem shown (pot : Pot) : Shown (example_ pot true) (example_ pot false) := by
  have ok := works pot _ (example_allowed pot) (example_ready pot) (example_setup pot)
  refine ⟨example_allowed pot, example_ready pot, ?_, rfl, ok, rfl, rfl, rfl, rfl, rfl,
    fun h => ?_⟩
  · cases pot
    all_goals
      unfold FundedTransfer
      decide +kernel
  · have allowed := allowedOfOk pot _ h
    exact absurd allowed.2.2.2.2.2.2.2.2.2.2.1 List.not_mem_nil

theorem promisesNV : PromisesNV := fun pot => ⟨_, _, shown pot⟩

end Percolator.Core.Audit.PotPayout
