import LeanSVM.Verify.PromiseSyntax
import Percolator.Core.Records
import Percolator.Core.Audit.Positions
import Percolator.Core.Impl.StartWindDown

/-!
# A new price, a new portfolio, and the start of the end (Core Op 14; Ops 4 and 5 follow)

Each operation has one predicate `Allowed`, necessary and sufficient, and then its effect. A refused call changes
nothing: the runtime ensures it.
-/
set_option autoImplicit false

namespace Percolator.Core.Audit.Cranks
open LeanSVM LeanSVM.Verify Percolator Percolator.Core Percolator.Core.Audit
open Percolator.Core.Impl.StartWindDown

svm_call WindDown accounts Down entry windDownEntry opcode IxOp.startWindDown records mkt : Rec.Market

def MarketAt (a : ChainAcct) (pid : Pubkey) : Prop := IsRecord a pid Rec.Market.size Rec.Market.marker

/-! ### Op 14: anybody starts to wind down a market whose price is too old. Data: `[14]`. -/

def WindDown.Allowed (d : WindDown) : Prop :=
  let m := d.mkt.before
  d.metas.length = 1 ∧ d.ix.size = 1 ∧ d.mkt.writable ∧ MarketAt d.mkt.old d.pid ∧ m.status = STATUS_ACTIVE ∧
  -- older than the market allows; a market that never got a price counts from its creation
  m.lastOracleSlot.toNat + m.maxStaleness.toNat < d.c.slot.toNat
def WindDown.Works : Prop := ∀ d : WindDown, d.ok ↔ d.Allowed
def WindDown.Effect : Prop := ∀ d : WindDown, d.ok →
  d.mkt.after = { d.mkt.before with status := STATUS_WINDDOWN } ∧
  d.mkt.OnlyDataChanges ∧ MarketAt d.mkt.new d.pid ∧ d.OnlyChanges [d.mkt.key]

def WindDown.KeepsSane : Prop := ∀ d : WindDown, d.ok → ∀ dex,
  Positions.Sane d.c d.pid dex → Positions.Sane d.after d.pid dex
def WindDown.Example : Prop := ∃ d : WindDown, d.ok

end Percolator.Core.Audit.Cranks
