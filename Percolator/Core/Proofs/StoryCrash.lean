import Percolator.Core.Proofs.StoryRest

/-!
# Another end of the history of Core: the price runs away, and the market ends

After the trade the price rises to 1.713822, and nobody is refreshed in between. Ann has won 713.822 then, and the
cross-margin buffer lends all of it. Bob had only 609: he is broke. The bankruptcy buffer pays its 100 for him, so it is
empty and the market winds down. 4.822 of the loan are not paid back. Ann's position is cleared, and the market is
resolved.
-/
set_option autoImplicit false

namespace Percolator.Core.Proofs.Story

open LeanSVM LeanSVM.Verify Percolator Percolator.Core Percolator.Core.Audit

/-! ### The stages -/

/-- The market at this price, while Ann and Bob hold 1000 coins each. -/
def pricedAt (slot price : Nat) : Body := marketOf 1 [(512, 2), (280, price), (288, slot), (296, 2 ^ 62),
  (304, 2 ^ 62 + price * 10000), (312, 2 ^ 62 - price * 10000), (320, 1000000000), (328, 1000000000),
  (336, 1), (344, 1), (352, 2), (368, 1600000000), (392, 100000000), (400, 2000000), (440, 1001)]

/-- In slot `now`, with the price of slot `slot`. -/
def climbed (now : UInt64) (slot price : Nat) : World := { traded with slot := now, market := pricedAt slot price }

def top : World := climbed 1023 1023 1740000

/-- Op 10: Ann has won 740, and the cross-margin buffer lends it. -/
def lent : World := { top with
    market := marketOf 1 [(512, 2), (280, 1740000), (288, 1023), (296, 2 ^ 62),
      (304, 2 ^ 62 + 17400000000), (312, 2 ^ 62 - 17400000000), (320, 1000000000), (328, 1000000000),
      (336, 1), (344, 1), (352, 2), (368, 860000000), (384, 740000000), (392, 100000000),
      (400, 2000000), (440, 1001)]
    ann := portfolioOf 21 [
      (104, 869000000), (112, 870000000), (120, 870000000), (128, 1078800000), (136, 257), (144, 1), (152, 18),
      (184, 1000000000000000), (192, 2 ^ 62 + 17400000000), (208, 870000000), (216, 1078800000), (224, 870000000),
      (232, 10 ^ 18)] }

/-- Op 12: Bob is broke, and his position is closed. The bankruptcy buffer is empty, so the market winds down. -/
def broken : World := { lent with
    market := marketWith 1 1 [(512, 2), (280, 1740000), (288, 1023), (296, 2 ^ 62),
      (304, 2 ^ 62 + 17400000000), (312, 2 ^ 62 - 17400000000), (320, 1000000000), (336, 1), (352, 1),
      (368, 1589000000), (384, 11000000), (400, 2000000), (440, 1001), (456, 1023)]
    bob := ⟨program, 10000000, words 968 [(0, 5625366096), (8, 10), (40, 29)]⟩ }

/-- Op 13: Ann's position is closed too. Her money is free. -/
def cleared : World := { broken with
    market := marketWith 1 1 [(512, 2), (280, 1740000), (288, 1023), (296, 2 ^ 62),
      (304, 2 ^ 62 + 17400000000), (312, 2 ^ 62 - 17400000000), (368, 1589000000), (384, 11000000), (400, 2000000),
      (440, 1001), (456, 1023)]
    ann := portfolioOf 21 [(104, 1739000000)] }

/-- One slot later. A market is not resolved in the slot in which it started to wind down. -/
def slotAfter : World := { cleared with slot := 1024 }

/-- Op 16: the end. What is still lent is written off. -/
def ended : World := { slotAfter with
    market := marketWith 1 2 [(512, 2), (280, 1740000), (288, 1023), (296, 2 ^ 62),
      (304, 2 ^ 62 + 17400000000), (312, 2 ^ 62 - 17400000000), (368, 1589000000), (400, 2000000), (440, 1001),
      (456, 1023)] }

end Percolator.Core.Proofs.Story
