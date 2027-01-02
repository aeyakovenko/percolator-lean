import Percolator.Core.Proofs.PayIn
import Percolator.Core.Proofs.PotPayoutExample

/-! # One payment into each goal, and the same call without the signature -/
set_option autoImplicit false

namespace Percolator.Core.Audit.PayIn
open LeanSVM LeanSVM.Verify LeanSVM.Verify.ConstructiveChainAuto LeanSVM.Verify.ConstructiveAuto
open Percolator Percolator.Core Percolator.Core.Abi Percolator.Core.Audit Percolator.Core.Impl.Deposit
open Percolator.Core.Audit.PotPayout (exampleDex exampleMarket)

/-- A portfolio of the payer with 300,000 of free money and no positions. -/
def examplePortfolio : ChainAcct :=
  ⟨abiWPflKey, abiVaultPid, 1, ⟨⟨[0x50, 0x46, 0x4C, 0x4F] ++ List.replicate 4 0 ++ pubkeyToBytes abiDexKey ++
    pubkeyToBytes abiWOwnerKey ++ List.replicate 32 0 ++ u64ToLeBytes 300_000 ++ List.replicate 856 0⟩⟩, false⟩

/-- The paying account holds 500,000 and belongs to the payer. -/
def exampleSource : ChainAcct := mkTokAcct abiWDestKey abiWOwnerKey 500_000

def exampleAccounts : List ChainAcct :=
  [exampleDex, exampleMarket, examplePortfolio, openVaultAcct, exampleSource, abiMintAcct]

def goalKey : Goal → Pubkey
  | .portfolio => abiWPflKey
  | _ => abiWMktKey

/-- The payer pays 40,000 in. -/
def example_ (kind : Goal) (signed : Bool) : Call kind where
  c := WitnessAuto.mkChain 1 exampleAccounts
  pid := abiVaultPid
  sg := if signed then [abiWOwnerKey] else []
  ix := amountIx kind.op 40_000
  metas := [⟨abiDexKey, false⟩, ⟨goalKey kind, true⟩, ⟨abiWOwnerKey, false⟩, ⟨abiWDestKey, true⟩,
    ⟨abiWMintKey, false⟩, ⟨abiVaultKey, true⟩, ⟨splTokenProgId, false⟩]
  cpi := defaultCpiHandler
  linked := []
  returns := fun _ _ => none
  enough := Nat.le_refl 7
  fits := by
    cases signed
    all_goals
      cases kind
      all_goals exact ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩
  opcode := by cases kind <;> decide
  policy := defaultCpiHandler_satisfies_cpiPolicyNested _
  unlinked := unlinked_nil

theorem example_allowed (kind : Goal) : (example_ kind true).Allowed := by
  cases kind
  all_goals
    unfold Call.Allowed Attempt.Distinct Goal.Takes IsRecord
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ⟨?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    all_goals
      first
        | exact ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩,
            by decide +kernel, .inl (by decide +kernel)⟩
        | exact ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩, by decide +kernel⟩
        | decide +kernel
        | exact List.mem_singleton_self _
        | exact ⟨by decide +kernel, fun _ => by unfold Call.BufferFits; decide +kernel⟩
        | exact ⟨by decide +kernel, fun h => by cases h⟩
        | (change metaIsWritable _ _ = true
           decide +kernel)

theorem example_ready (kind : Goal) : (example_ kind true).TokensReady := by
  cases kind
  all_goals
    unfold Call.TokensReady
    constructor
    all_goals decide +kernel

theorem example_setup (kind : Goal) : LocalTxSetup (example_ kind true).c (example_ kind true).metas
    (example_ kind true).sg (example_ kind true).ix (example_ kind true).pid := by
  cases kind
  all_goals exact ⟨by decide +kernel, by decide, by decide, by decide +kernel⟩

theorem shown (kind : Goal) : Shown (example_ kind true) (example_ kind false) := by
  have ok := works kind _ (example_allowed kind) (example_ready kind) (example_setup kind)
  refine ⟨example_allowed kind, example_ready kind, ?_, rfl, ok, rfl, rfl, rfl, rfl, rfl, fun h => ?_⟩
  · cases kind
    all_goals
      unfold FundedTransfer
      decide +kernel
  · have was := (allowedOfOk kind _ h).2.2.2.2.2.2.2.2.1
    exact absurd was List.not_mem_nil

theorem promisesNV : PromisesNV := fun kind => ⟨_, _, shown kind⟩

end Percolator.Core.Audit.PayIn
