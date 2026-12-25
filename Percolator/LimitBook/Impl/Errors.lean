/-!
# Error codes of the limit order book
-/
set_option autoImplicit false

namespace Percolator.LimitBook

namespace LErr
  def wrongCaller  : UInt64 := 302
  def badSysvar    : UInt64 := 303
  def badSlot      : UInt64 := 304
  def badOrderType : UInt64 := 305
  def badMarket    : UInt64 := 306
end LErr

end Percolator.LimitBook
