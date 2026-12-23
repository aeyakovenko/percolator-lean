import LeanSVM.Verify.Cpi
import LeanSVM.Verify.DslPubkeyQuery
import Percolator.Layout

/-!
# What Core sends a matcher

One description, imported by Core and by every matcher. A head of 16 bytes,
`[2, how many markets, 0 × 6, number : u64]`, then 48 bytes for each asked market:
`[taker buys, old price, cut, maker's side, 0 × 4, market number, quantity, mark, band, maker's contracts]`, the last
five `u64`. There is no limit of the taker: the matcher names its own price, and Core refuses what is worse.
-/
set_option autoImplicit false

namespace Percolator
open LeanSVM.Verify (u64ToLeBytes byteArrayRead byteArrayReadU32 byteArrayReadU64)

/-- One market of the request. -/
structure MatcherAsk where
  /-- The side: the taker buys, so the maker sells. -/
  takerBuys : Bool
  /-- The market winds down, or its price is not young. -/
  oldPrice : Bool
  /-- A liquidation has cut a side of the market. -/
  cut : Bool
  /-- The maker's position before the call, as Core counts it: `SIDE_FLAT`, `SIDE_LONG` or `SIDE_SHORT`, and the
  contracts. A fill on the other side of at most that many never opens or turns the position.
  WARNING: these two are only as true as the caller. Anyone can call a matcher directly with invented bytes. -/
  makerSide : UInt8
  makerContracts : UInt64
  (marketId qty mark : UInt64)
  /-- A price may differ from the mark by this share of it, in basis points. -/
  bandBps : UInt64

structure MatcherRequest where
  /-- The number that the answer has to carry. -/
  number : UInt64
  asks : List MatcherAsk

def MatcherAsk.bytes (a : MatcherAsk) : List UInt8 :=
  let flag (b : Bool) : UInt8 := if b then 1 else 0
  [flag a.takerBuys, flag a.oldPrice, flag a.cut, a.makerSide, 0, 0, 0, 0] ++
  u64ToLeBytes a.marketId ++ u64ToLeBytes a.qty ++ u64ToLeBytes a.mark ++ u64ToLeBytes a.bandBps ++
  u64ToLeBytes a.makerContracts

def MatcherRequest.bytes (r : MatcherRequest) : List UInt8 :=
  [2, UInt8.ofNat r.asks.length, 0, 0, 0, 0, 0, 0] ++ u64ToLeBytes r.number ++ r.asks.flatMap (·.bytes)

/-! ### Writing it

Core writes each row as six words at the offsets above. -/

/-- The first word of a row. The flags are 0 or 1, the side is `SIDE_FLAT`, `SIDE_LONG` or `SIDE_SHORT`. -/
@[inline] def MatcherRequest.flagsWord (takerBuys oldPrice cut makerSide : UInt64) : UInt64 :=
  takerBuys + (oldPrice <<< (8 : UInt64)) + (cut <<< (16 : UInt64)) + (makerSide <<< (24 : UInt64))

/-- The first word of the head, for `count` rows. The second, at `MatcherHead.number`, is the number. -/
@[inline] def MatcherRequest.headWord (count : UInt64) : UInt64 := (count <<< (8 : UInt64)) + 2

/-- The first word holds the bytes that `MatcherAsk.bytes` begins with. -/
theorem MatcherRequest.flagsWord_bytes (buys old cut : Bool) (side : UInt8) (h : side ≤ 2) :
    let flag (b : Bool) : UInt8 := if b then 1 else 0
    u64ToLeBytes (MatcherRequest.flagsWord (flag buys).toUInt64 (flag old).toUInt64 (flag cut).toUInt64
      side.toUInt64) = [flag buys, flag old, flag cut, side, 0, 0, 0, 0] := by
  have : side = 0 ∨ side = 1 ∨ side = 2 := by
    have := UInt8.le_iff_toNat_le.mp h
    simp only [← UInt8.toNat_inj, UInt8.reduceToNat] at this ⊢; omega
  rcases this with rfl | rfl | rfl <;> cases buys <;> cases old <;> cases cut <;> decide

/-! ### Reading it

Every matcher reads with these offsets and `MatcherRequest.row`, and no others. -/

/-- Where the head's fields are. -/
abbrev MatcherHead.count : UInt64 := 1
abbrev MatcherHead.number : UInt64 := 8
abbrev MatcherHead.size : UInt64 := 16

/-- Where a row's fields are, from its start, and its length. -/
abbrev MatcherAt.takerBuys : UInt64 := 0
abbrev MatcherAt.oldPrice : UInt64 := 1
abbrev MatcherAt.cut : UInt64 := 2
abbrev MatcherAt.makerSide : UInt64 := 3
abbrev MatcherAt.marketId : UInt64 := 8
abbrev MatcherAt.qty : UInt64 := 16
abbrev MatcherAt.mark : UInt64 := 24
abbrev MatcherAt.bandBps : UInt64 := 32
abbrev MatcherAt.makerContracts : UInt64 := 40
abbrev MatcherAt.size : UInt64 := 48

/-- One row as the data holds it: the flags are bytes. -/
structure MatcherRow where
  (takerBuys oldPrice cut makerSide : UInt8)
  (marketId qty mark bandBps makerContracts : UInt64)

/-- Row `i` of the data of a call. -/
def MatcherRequest.row (ix : ByteArray) (i : Nat) : MatcherRow :=
  let at_ := MatcherHead.size.toNat + MatcherAt.size.toNat * i
  ⟨byteArrayRead ix (at_ + MatcherAt.takerBuys.toNat), byteArrayRead ix (at_ + MatcherAt.oldPrice.toNat),
    byteArrayRead ix (at_ + MatcherAt.cut.toNat), byteArrayRead ix (at_ + MatcherAt.makerSide.toNat),
    byteArrayReadU64 ix (at_ + MatcherAt.marketId.toNat), byteArrayReadU64 ix (at_ + MatcherAt.qty.toNat),
    byteArrayReadU64 ix (at_ + MatcherAt.mark.toNat), byteArrayReadU64 ix (at_ + MatcherAt.bandBps.toNat),
    byteArrayReadU64 ix (at_ + MatcherAt.makerContracts.toNat)⟩

/-- The reader reads what `bytes` writes: the second row of a request of two. -/
example : (MatcherRequest.row ⟨(MatcherRequest.bytes
    ⟨7, [⟨false, false, false, 0, 0, 0, 0, 0, 0⟩, ⟨true, false, true, 2, 11, 12, 13, 14, 15⟩]⟩).toArray⟩ 1) =
    ⟨1, 0, 1, 2, 12, 13, 14, 15, 11⟩ := by rfl

/-! ### The answer

The matcher writes it into its own account: a header (`MRET`, status 0, the request's number) and one quote of 16
bytes (price, quantity) for row `j` at `16 + 16 * j`. -/

abbrev MatcherAnswerAt.status : Nat := 4
abbrev MatcherAnswerAt.number : Nat := 8
abbrev MatcherAnswerAt.price (j : Nat) : Nat := 16 + 16 * j
abbrev MatcherAnswerAt.qty (j : Nat) : Nat := 24 + 16 * j
/-- Room for eight quotes. -/
abbrev MatcherAnswerAt.size : Nat := 144

/-- **A good answer**, as a matcher promises it: it carries the number asked for, and for each of the `count` rows a
price that is not 0 and at most `MAX_PRICE` and a quantity from 1 to the one asked. Core also checks who owns the
account. -/
def MatcherRequest.GoodAnswer (answer : ByteArray) (number : UInt64) (count : Nat) (row : Nat → MatcherRow) : Prop :=
  MatcherAnswerAt.size ≤ answer.size ∧ byteArrayReadU32 answer 0 = MAGIC_MRET ∧
  byteArrayReadU32 answer MatcherAnswerAt.status = 0 ∧
  byteArrayReadU64 answer MatcherAnswerAt.number = number ∧
  ∀ j < count, let price := byteArrayReadU64 answer (MatcherAnswerAt.price j)
    let qty := byteArrayReadU64 answer (MatcherAnswerAt.qty j)
    0 < price ∧ price ≤ MAX_PRICE ∧ 0 < qty ∧ qty ≤ (row j).qty

end Percolator
