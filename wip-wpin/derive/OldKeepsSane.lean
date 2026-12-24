import Percolator.Core.Proofs.EveryDex

/-! Ten sentences of the operations' pages, with their old texts, from `Headline.KeepsSane` alone. -/
set_option autoImplicit false

namespace Percolator.Core.Derive.OldKeepsSane
open LeanSVM LeanSVM.Verify Percolator Percolator.Core Percolator.Core.Audit
open Percolator.Core.Audit.Positions (Sane)

def Price.KeepsSane : Prop := ∀ d : Cranks.Price, d.ok → ∀ dex, Positions.Sane d.c d.pid dex → Positions.Sane d.after d.pid dex
def NewPfl.KeepsSane : Prop := ∀ d : Cranks.NewPfl, d.ok → ∀ dex,
  Positions.Sane d.c d.pid dex → Positions.Sane d.after d.pid dex
def WindDown.KeepsSane : Prop := ∀ d : Cranks.WindDown, d.ok → ∀ dex,
  Positions.Sane d.c d.pid dex → Positions.Sane d.after d.pid dex
def CreateMarketKeepsSane : Prop := ∀ d : CreateMarket.Call, d.ok → ∀ dex,
  Positions.Sane d.c d.pid dex → Positions.Sane d.after d.pid dex
def InitDexKeepsSane : Prop := ∀ d : InitDex.Call, d.ok → ∀ dex,
  Positions.Sane d.c d.pid dex → Positions.Sane d.after d.pid dex
def PayInStaysSane : Prop := ∀ (kind : PayIn.Goal) (d : PayIn.Call kind) (dex : Pubkey), d.ok → Sane d.c d.pid dex →
  Sane d.after d.pid dex
def PotPayoutStaysSane : Prop := ∀ (pot : PotPayout.Pot) (d : PotPayout.Call pot) (dex : Pubkey), d.ok →
  Sane d.c d.pid dex → Sane d.after d.pid dex
def ResolveCall.KeepsSane : Prop := ∀ d : Resolve.ResolveCall, d.ok → ∀ dex, Positions.Sane d.c d.pid dex →
  Positions.Sane d.after d.pid dex
def ClaimCall.KeepsSane : Prop := ∀ d : Resolve.ClaimCall, d.ok → ∀ dex, Positions.Sane d.c d.pid dex →
  Positions.Sane d.after d.pid dex
def WithdrawKeepsSane : Prop := ∀ d : Withdraw.Call, d.ok → ∀ dex, Sane d.c d.pid dex → Sane d.after d.pid dex

variable (new : Headline.KeepsSane)
include new

/-- A call with its accounts counted is an attempt. -/
theorem of_new {op : UInt8} {n : Nat} (other : op ≠ IxOp.clearDeadLeg) (d : Attempt Percolator.Core.program op n)
    (ok : d.ok) (dex : Pubkey) (sane : Sane d.c d.pid dex) : Sane d.after d.pid dex :=
  new op { d with enough := Nat.zero_le _ } dex ok (fun same => absurd same other) sane

theorem price : Price.KeepsSane := of_new new (by decide)
theorem newPfl : NewPfl.KeepsSane := of_new new (by decide)
theorem windDown : WindDown.KeepsSane := of_new new (by decide)
theorem createMarket : CreateMarketKeepsSane := of_new new (by decide)
theorem initDex : InitDexKeepsSane := of_new new (by decide)
theorem payIn : PayInStaysSane := fun kind d dex ok => of_new new (by cases kind <;> decide) d ok dex
theorem potPayout : PotPayoutStaysSane := fun pot d dex ok => of_new new (by cases pot <;> decide) d ok dex
theorem resolve : ResolveCall.KeepsSane := of_new new (by decide)
theorem claim : ClaimCall.KeepsSane := of_new new (by decide)
theorem withdraw : WithdrawKeepsSane := of_new new (by decide)

end Percolator.Core.Derive.OldKeepsSane

#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Core.Derive.OldKeepsSane."
