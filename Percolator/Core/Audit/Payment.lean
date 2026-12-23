import LeanSVM.Verify.TransactionHandlerTransfer
import LeanSVM.Verify.TokenWords
import LeanSVM.Verify.PromiseWords
import Percolator.Core.Records

/-!
# Paying into and out of the dex vault

The words that the promises of every instruction with such a payment share: Ops 6, 8 and 24 pay in; Ops 7, 9, 21 and
25 pay out.

* `TokensReady`, in each of those files: what the token program asks for the payment. The sentence that a call succeeds
  assumes it and nothing else about the called program, which only has to answer the token program's own calls as SPL
  Token does. Paying in, it asks that the payer owns the paying account and is not also its delegate
  (`SplTransferFacts`). A delegate can pay, but that is not promised.
* `FundedTransfer`: of wrapped SOL the paying account has more lamports than the amount, and it goes only to wrapped
  SOL. It says nothing about any other token. Only what speaks of amounts that moved assumes it.
-/
set_option autoImplicit false

namespace Percolator.Core.Audit.Payment
open LeanSVM LeanSVM.Verify LeanSVM.Verify.ConstructiveChainAuto Percolator

/-- The one condition that refuses Token-2022: the token program is SPL Token. -/
abbrev TokenProgramAllowed (program : Pubkey) : Prop := program = splTokenProgId

/-- `TokensReady` of a payment out: two accounts of this mint, not frozen, enough tokens, and the vault is at the
    address of the dex for its stored bump, as InitDex made it. Wrapped SOL is left out: for a dex whose token it is, a
    sentence that assumes this says nothing. -/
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

/-- The program calls only the token program, once: `amount` from `source` to the vault, signed by `authority`. -/
def PaysIn (calls : List CpiCall) (source mint vault authority : Pubkey) (amount : UInt64) (decimals : UInt8) : Prop :=
  ∃ made, calls = [made] ∧ made.Is splTokenProgId
    [(source, true, false), (mint, false, false), (vault, true, false), (authority, false, true)]
    (CallRecord.transferCheckedData amount decimals)

end Percolator.Core.Audit.Payment
