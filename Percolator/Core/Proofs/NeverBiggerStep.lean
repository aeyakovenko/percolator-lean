import Percolator.Core.Proofs.EveryDex
import Percolator.Core.Audit.Headline

/-!
# What each operation owes to `Headline.NeverBigger`

`NeverBiggerOpStep`, one for each `IxOp`: the conclusion of the sentence, for calls with that first byte. Every DEX is
taken to be in order before the call.
-/
set_option autoImplicit false

namespace Percolator.Core.Proofs.NeverBigger

open LeanSVM LeanSVM.Verify Percolator Percolator.Core
open Percolator.Core.Audit Percolator.Core.Audit.Positions Percolator.Core.Audit.Headline

/-- Each position that `p` holds on a side in `c'` was there in `c`, and its exact size is not larger. -/
def Smaller (c c' : Chain) (p : Pubkey) : Prop := ∀ l' ∈ sided c' p, ∃ l ∈ sided c p,
  l.market = l'.market ∧ l.side = l'.side ∧
    exactOn l'.side (marketAt c' l'.market) l' ≤ exactOn l.side (marketAt c l.market) l

def NeverBiggerOpStep (op : UInt8) : Prop := ∀ (dep : Deployment) (dex p : Pubkey) (c c' : Chain) metas sg data calls,
  dep.entrypoint = Percolator.Core.program → (∀ other, Sane c dep.progId other) → (portfolioAt c p).owner ∉ sg →
  (byteArrayRead data 0 = IxOp.tradeWithMatcher → (portfolioAt c p).matcherCtx = Pubkey.zero) →
  byteArrayRead data 0 = op → EntryStep dep c (.ours metas sg data calls) c' → PortfolioOf c dep.progId dex p →
  Smaller c c' p

end Percolator.Core.Proofs.NeverBigger
