import LeanSVM.Verify.TransactionStepFacts
import Percolator.Core.Program
import Percolator.Core.Audit.ClearPosition
import Percolator.Core.Audit.CloseThin
import Percolator.Core.Audit.Cranks
import Percolator.Core.Audit.CreateMarket
import Percolator.Core.Audit.InitDex
import Percolator.Core.Audit.OwnerOps
import Percolator.Core.Audit.PayIn
import Percolator.Core.Audit.Portfolio
import Percolator.Core.Audit.PotPayout
import Percolator.Core.Audit.Resolve
import Percolator.Core.Audit.Takeover
import Percolator.Core.Audit.TradeOp11
import Percolator.Core.Audit.TradeOp23
import Percolator.Core.Audit.WithdrawCollateral

/-!
# The Core program: every successful call is one of the operations on these pages

`Audit/Program.lean` says which first bytes are refused; this page says what the calls that succeed are.
-/
set_option autoImplicit false

namespace Percolator.Core.Audit.Program
open LeanSVM LeanSVM.Verify Percolator Percolator.Core

/-- The instruction `d` is the entry of a history that led from `c` to `c'`. -/
def Ran {op : UInt8} {n : Nat} (d : Attempt program op n) (dep : Deployment) (c : Chain) (entry : TxEntry)
    (c' : Chain) : Prop :=
  d.ok ∧ d.pid = dep.progId ∧ d.c = c ∧ d.committed = c' ∧ entry = .ours d.metas d.sg d.ix d.calls

/-- Every call of the program in a history that succeeds is one of the operations on these pages, with all the accounts
that it takes. So the sentences about them say everything that the program can do. No data, another first byte or too
few accounts are refused. -/
def EveryCallIsDescribed : Prop := ∀ (dep : Deployment) (c c' : Chain) (ms : List TxAccMeta) (signers : List Pubkey)
  (data : ByteArray) (calls : List CpiCall), dep.entrypoint = program →
  EntryStep dep c (.ours ms signers data calls) c' →
  let entry : TxEntry := .ours ms signers data calls
  -- the DEX, a market, its price and its end
  (∃ d : InitDex.Call, Ran d dep c entry c') ∨ (∃ d : CreateMarket.Call, Ran d dep c entry c') ∨
  (∃ d : Cranks.Price, Ran d dep c entry c') ∨ (∃ d : Cranks.WindDown, Ran d dep c entry c') ∨
  (∃ d : Resolve.ResolveCall, Ran d dep c entry c') ∨ (∃ d : Resolve.ClaimCall, Ran d dep c entry c') ∨
  (∃ d : OwnerOps.CloseMkt, Ran d dep c entry c') ∨
  -- money in and out
  (∃ (kind : PayIn.Goal) (d : PayIn.Call kind), Ran d dep c entry c') ∨
  (∃ d : Withdraw.Call, Ran d dep c entry c') ∨
  (∃ (pot : PotPayout.Pot) (d : PotPayout.Call pot), Ran d dep c entry c') ∨
  -- a portfolio and its positions
  (∃ d : Cranks.NewPfl, Ran d dep c entry c') ∨ (∃ d : OwnerOps.Matcher, Ran d dep c entry c') ∨
  (∃ d : TradeOp11.Call, Ran d dep c entry c') ∨ (∃ d : TradeOp23.Call, Ran d dep c entry c') ∨
  (∃ d : PortfolioText.Call IxOp.refreshLeg, Ran d dep c entry c') ∨
  (∃ d : PortfolioText.Call IxOp.liquidate, Ran d dep c entry c') ∨
  (∃ d : TakeoverText.Call, Ran d dep c entry c') ∨ (∃ d : ClearPosition.Call, Ran d dep c entry c') ∨
  (∃ d : OwnerOps.ClosePfl, Ran d dep c entry c') ∨ (∃ d : CloseEmptiedText.Call, Ran d dep c entry c')

end Percolator.Core.Audit.Program
