import LeanSVM.Compiler.CertifyDriver

/-!
# A matcher for the tests

It is not deployed. The runner tests use it to give Core a chosen answer, right or wrong: whatever it was asked, it
adds word 216 of its account to the number there and answers the first market with the price in word 200 and the
quantity in word 208. The marker at the start of the account it leaves alone.

An account with less data than that it refuses, so that all it reads and writes lies in the data. The build asks the
compiler to check this (`--require-read-bounds`).
-/
set_option autoImplicit false

namespace Percolator.TestMatcher
open LeanSVM

def entry (input : Ptr) : SolanaM Unit := do
  -- the word before the data is its length
  SolanaM.require (decide ((← loadU64 input 88) >= 224)) Err.accountDataTooSmall
  let account := input + 96
  storeU64 account 8 ((← loadU64 account 8) + (← loadU64 account 216))
  storeU64 account 16 (← loadU64 account 200)
  storeU64 account 24 (← loadU64 account 208)

end Percolator.TestMatcher
