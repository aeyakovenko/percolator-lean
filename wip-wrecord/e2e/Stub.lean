import LeanSVM.Compiler.CertifyDriver
set_option autoImplicit false

/-! A matcher that lies on request: it adds `[216]` to the number in its account and answers the price `[200]` and the
size `[208]`, whatever it was asked. -/
namespace Stub
open LeanSVM

def entry (input : Ptr) : SolanaM Unit := do
  let d := input + 96
  storeU64 d 8 ((← loadU64 d 8) + (← loadU64 d 216))
  storeU64 d 16 (← loadU64 d 200)
  storeU64 d 24 (← loadU64 d 208)

end Stub
