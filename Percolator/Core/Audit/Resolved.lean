import LeanSVM.Verify.PromiseSyntax
import Percolator.Core.Records
import Percolator.Core.Audit.Money

/-!
# Two facts about the past that each operation keeps

Every Core operation has one lemma of each shape, so that a history of calls keeps them too.
-/
set_option autoImplicit false

namespace Percolator.Core.Audit
open LeanSVM LeanSVM.Verify Percolator Percolator.Core

/-- A resolved market stays resolved and gets no new position or gain, or it is closed. -/
def keepsResolved (pid : Pubkey) (c c' : Chain) : Prop :=
  ∀ k, IsRecord (c.acctOrEmpty k) pid Rec.Market.size Rec.Market.marker →
    let m := Rec.Market.readBytes (c.acctOrEmpty k).data
    let m' := Rec.Market.readBytes (c'.acctOrEmpty k).data
    m.status = STATUS_RESOLVED →
      (c'.acctOrEmpty k).data.size = 0 ∨
      (m'.status = STATUS_RESOLVED ∧ m'.activeLegs ≤ m.activeLegs ∧ m'.totalPosPnl ≤ m.totalPosPnl)

/-- A flat position of the portfolio with this data holds no locked margin. -/
def FlatUnlocked (data : ByteArray) : Prop :=
  ∀ j < MAX_LEGS.toNat,
    let leg := Rec.Leg.readBytesAt data (Rec.Portfolio.size + Rec.Leg.size * UInt64.ofNat j)
    leg.side = SIDE_FLAT → leg.lockedMm = 0

/-- A portfolio whose flat positions held no locked margin still is one. -/
def keepsFlatUnlocked (pid : Pubkey) (c c' : Chain) : Prop :=
  ∀ k, IsRecord (c'.acctOrEmpty k) pid PflOff.size Rec.Portfolio.marker →
    FlatUnlocked (c.acctOrEmpty k).data → FlatUnlocked (c'.acctOrEmpty k).data

end Percolator.Core.Audit
