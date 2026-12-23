import LeanSVM.Verify.PromiseSyntax
import Percolator.Core.Records
import Percolator.Core.Audit.Positions
import Percolator.Core.Impl.NewPortfolio
import Percolator.Core.Impl.StartWindDown

/-!
# A new price, a new portfolio, and the start of the end (Core Ops 5 and 14; Op 4 follows)

Each operation has one predicate `Allowed`, necessary and sufficient, and then its effect. A refused call changes
nothing: the runtime ensures it.
-/
set_option autoImplicit false

namespace Percolator.Core.Audit.Cranks
open LeanSVM LeanSVM.Verify Percolator Percolator.Core Percolator.Core.Audit
open Percolator.Core.Impl.NewPortfolio Percolator.Core.Impl.StartWindDown

svm_call WindDown accounts Down entry windDownEntry opcode IxOp.startWindDown records mkt : Rec.Market

def MarketAt (a : ChainAcct) (pid : Pubkey) : Prop := IsRecord a pid Rec.Market.size Rec.Market.marker

svm_call NewPfl accounts Init entry initEntry opcode IxOp.initPortfolio records dex : Rec.Dex, pfl : Rec.Portfolio

def place (data : ByteArray) (j : Nat) : Rec.Leg :=
  Rec.Leg.readBytesAt data (Rec.Portfolio.size + Rec.Leg.size * UInt64.ofNat j)

/-! ### Op 5: a trader makes an empty portfolio. Accounts: dex, portfolio (writable, signs), owner (signs).

The portfolio account is made before, in the same transaction: the System program gives it the size of a portfolio and
this program as owner. It signs, so nobody else can use the account that you prepared. -/

def NewPfl.Allowed (d : NewPfl) : Prop :=
  d.metas.length = 3 ∧ d.Distinct ∧ d.ix.size = 1 ∧ d.pfl.writable ∧ d.pfl.signed ∧ d.owner.signed ∧
  IsRecord d.dex.old d.pid Rec.Dex.size Rec.Dex.marker ∧
  -- this program's account, of the right size, never used
  d.pfl.old.lamports ≠ 0 ∧ d.pfl.old.owner = d.pid ∧ d.pfl.old.data.size = accountSize.toNat ∧
  byteArrayReadU32 d.pfl.old.data 0 = 0
def NewPfl.Works : Prop := ∀ d : NewPfl, d.ok ↔ d.Allowed
/-- Exactly an empty portfolio of this dex and this owner: no money, no matcher, no position, whatever the account held
before. Header and places are the whole account. -/
def NewPfl.Effect : Prop := ∀ d : NewPfl, d.ok →
  d.pfl.after = { Rec.Portfolio.readBytes ByteArray.empty with dex := d.dex.key, owner := d.owner.key } ∧
  (∀ j < MAX_LEGS.toNat, place d.pfl.new.data j = Rec.Leg.readBytes ByteArray.empty) ∧
  IsRecord d.pfl.new d.pid accountSize Rec.Portfolio.marker ∧
  d.pfl.OnlyDataChanges ∧ d.OnlyChanges [d.pfl.key]

def NewPfl.KeepsSane : Prop := ∀ d : NewPfl, d.ok → ∀ dex,
  Positions.Sane d.c d.pid dex → Positions.Sane d.after d.pid dex
def NewPfl.Example : Prop := ∃ d : NewPfl, d.ok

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
