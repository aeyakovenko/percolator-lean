import LeanSVM.Verify.TransactionHandlerTransfer
import LeanSVM.Verify.TokenWords
import LeanSVM.Verify.PromiseWords
import Percolator.Core.Records

/-!
# Paying out of the dex vault

The words that the promises of every instruction with such a payment share (Ops 7, 9, 21, 25).
-/
set_option autoImplicit false

namespace Percolator.Core.Audit.Payment
open LeanSVM LeanSVM.Verify LeanSVM.Verify.ConstructiveChainAuto Percolator

/-- The one condition that refuses Token-2022: the token program is SPL Token. -/
abbrev TokenProgramAllowed (program : Pubkey) : Prop := program = splTokenProgId

/-- What the token program asks for this payment (two accounts of this mint, not frozen, enough tokens), and that the
    vault is at the address of the dex for its stored bump, as InitDex made it. Wrapped SOL is left out: for a dex
    whose token it is, a sentence that assumes this says nothing. -/
def VaultReady (pid dex : Pubkey) (bump decimals : UInt8) (vault mint dest : ChainAcct)
    (vaultKey mintKey : Pubkey) (amount : UInt64) : Prop :=
  SplTransferFacts vault mint dest mintKey vaultKey amount decimals ∧
  ConcreteIsOffCurvePda vaultKey ∧
  pdaDerive (pda3SeedsBytes TAG_DEX_VAULT dex bump) (pubkeyToBytes pid) = pubkeyToBytes vaultKey

/-- The program calls only the token program, once: `amount` from the vault to `dest`, signed by the vault. -/
def PaysOut (calls : List CpiCall) (vault mint dest : Pubkey) (amount : UInt64) (decimals : UInt8) : Prop :=
  ∃ made, calls = [made] ∧ made.Is splTokenProgId
    [(vault, true, false), (mint, false, false), (dest, true, false), (vault, false, true)]
    (CallRecord.transferCheckedData amount decimals)

end Percolator.Core.Audit.Payment
