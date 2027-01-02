import Percolator.Records
import Percolator.Core.Impl.Settle

/-!
# Money that is new in a cross-margin buffer

What was deposited in this hour or the one before does not count toward what a market may lend (`Settle.poolFunds`).
`newMoney` is that money, `newNow` the part of this hour, `newWindow` the hour: the Unix time of the clock, divided
by 3600, as it was when somebody last moved the three on. Ops 4, 8 and 9 move them.
-/
set_option autoImplicit false

namespace Percolator.Core.Impl
open LeanSVM.Verify.Query

/-- A choice as a call: several choices on one condition do not certify inline. -/
@[noinline] def choose (c : Bool) (a b : UInt64) : UInt64 := if c then a else b

/-- The three words of a market. -/
structure NewMoney where
  (money now window : UInt64)

/-- The words in the hour `hour`. The hour of a market never goes back. In the next hour no more stays new than was
    new: this part of it is never larger than the whole, in any market that the program wrote. -/
@[inline] def NewMoney.rolled (n : NewMoney) (hour : UInt64) : NewMoney :=
  let window := choose (n.window < hour) hour n.window
  let same := window == n.window
  let next := window == n.window + 1
  let kept := choose (n.now < n.money) n.now n.money
  ⟨choose same n.money (choose next kept 0), choose same n.now 0, window⟩

/-- `amount` is deposited. -/
@[inline] def NewMoney.add (n : NewMoney) (amount : UInt64) : NewMoney :=
  ⟨Settle.plus n.money amount, Settle.plus n.now amount, n.window⟩

/-- `amount` is withdrawn: new money leaves first, so taking out a deposit leaves the old money where it was. -/
@[inline] def NewMoney.take (n : NewMoney) (amount : UInt64) : NewMoney :=
  ⟨Settle.excess n.money amount, Settle.excess n.now amount, n.window⟩

end Percolator.Core.Impl
