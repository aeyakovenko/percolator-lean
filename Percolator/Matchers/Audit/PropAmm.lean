import LeanSVM.Math
import LeanSVM.Verify.PromiseSyntax
import LeanSVM.Svm.AccountsMacro
import Percolator.PropAmm

/-!
# The PropAMM (`percolator-lean#278`)

A liquidity provider's context holds the settings that its quotes are computed from.

`UpdatePropAmm`, accounts `context, owner`, instruction `[1, paused, _, _, halfSpreadBps, impactBps, maxFillQty]`:

1. It succeeds exactly when the context's owner signs, the settings are acceptable and the account is a context.
2. It changes only those four settings. The owner, the market list and the answers never change.
-/

set_option autoImplicit false

namespace Percolator.PropAmm.Audit
open LeanSVM LeanSVM.Math LeanSVM.Verify Percolator Percolator.PropAmm

def view (data : ByteArray) : Context := Context.readBytesAt data 0

/-- The account is a context of this program. -/
def IsContext (a : ChainAcct) (pid : Pubkey) : Prop := IsRecord a pid 272 Context.marker

accounts UpdateAcc := context, owner

svm_call Update accounts UpdateAcc entry entry opcode 1

def Update.paused (d : Update) : UInt8 := byteArrayRead d.ix 1
def Update.halfSpread (d : Update) : UInt64 := byteArrayReadU64 d.ix 4
def Update.impact (d : Update) : UInt64 := byteArrayReadU64 d.ix 12
def Update.maxFill (d : Update) : UInt64 := byteArrayReadU64 d.ix 20

def Update.Allowed (d : Update) : Prop :=
  d.metas.length = UpdateAcc.count ∧ d.Distinct ∧ 28 ≤ d.ix.size ∧
  d.context.writable ∧ IsContext d.context.old d.pid ∧
  d.owner.signed ∧ (view d.context.old.data).owner = d.owner.key ∧
  d.paused ≤ 1 ∧ d.halfSpread ≤ BPS_DEN ∧ d.impact ≤ BPS_DEN ∧ 0 < d.maxFill ∧
  -- a quote can never overflow: the fill limit times the impact, plus the half-spread, fits in 64 bits
  d.maxFill.toNat * d.impact.toNat + d.halfSpread.toNat < 2 ^ 64

def Update.Effect (d : Update) : Prop :=
  let old := d.context.old.data
  let new := d.context.new.data
  byteArrayReadU32 new 0 = byteArrayReadU32 old 0 ∧
  view new = { view old with
               paused := d.paused, halfSpreadBps := d.halfSpread, impactBps := d.impact, maxFillQty := d.maxFill } ∧
  (∀ i < 16, byteArrayReadU64 new (16 + 8 * i) = byteArrayReadU64 old (16 + 8 * i))

/-! ### The sentences -/

/-- Success means allowed, and allowed means success. -/
def UpdateExactlyWhenAllowed : Prop := Update.ExactlyThisManyAccounts ∧ ∀ d : Update, d.ok ↔ d.Allowed

/-- A successful update changes the four settings and nothing else, on any account. -/
def UpdateEffect : Prop := ∀ d : Update, d.ok →
  d.Effect ∧ d.context.OnlyDataChanges ∧ d.OnlyChanges [d.context.key] ∧ d.calls = []

/-- There is an update that works. -/
def UpdateWorks : Prop := ∃ d : Update, d.ok

end Percolator.PropAmm.Audit
