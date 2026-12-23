import LeanSVM.Verify.PromiseSyntax
import LeanSVM.Verify.TransactionHandlerAccepted
import Percolator.MatcherRequest
import Percolator.Core.Audit.Trade

/-!
# Op 23 `TradeWithMatcher`: what it adds to a trade

Accounts: the dex, the taker's portfolio, the taker (signs), the maker's portfolio, the matcher program, the matcher's
account for this maker, the instructions sysvar (with it a matcher can see which instruction it runs in, so an order
book can refuse everybody but Core), then the markets in ascending order of their numbers: all that are traded or in
which either holds a position, up to 16. Data: `[23, markets]`, then per passed market
`[only reduce, taker buys, largest quantity : u64, limit price : u64]`. Quantity 0: the market is only looked at. At
most 8 markets are traded.

A traded market needs a limit price, also for a seller; who accepts anything signs an extreme number.

The matcher is asked once, with `request`, and answers in its own account. The taker's limit is not told: the matcher
names its price, and Core refuses what is worse than the limit (`Asked`). All markets of one call or none.
WARNING: a matcher may fill each market anywhere from 1 unit to your quantity, so a ratio between markets is not
protected.
WARNING, for makers: your matcher can trade you into anything that 1 and 4 allow, and at any price when both only
close (after a long silence the mark lags, and that is then how anybody gets out). Whoever controls the matcher program
controls your portfolio's free money. A matcher that writes the number but not every quote leaves old quotes standing,
and the program cannot tell; they are still bound by 1, 4 and the taker's limits.
-/
set_option autoImplicit false

namespace Percolator.Core.Audit.TradeOp23
open LeanSVM LeanSVM.Verify Percolator Percolator.Core Percolator.Core.Audit Percolator.Core.Audit.Positions
open Percolator.Core.Audit.TradeText

/-! ### What the taker asks -/

/-- What a call says of one passed market. -/
structure Order where
  (market : Pubkey) (onlyReduce buys : Bool) (qty limit : UInt64)

/-- The orders of the data `ix`, one for each passed market `ms`. -/
def orders (ms : List Pubkey) (ix : ByteArray) : List Order := ms.zipIdx.map fun (m, i) =>
  let at_ := 2 + 18 * i
  ⟨m, byteArrayRead ix at_ ≠ 0, byteArrayRead ix (at_ + 1) ≠ 0, byteArrayReadU64 ix (at_ + 2),
    byteArrayReadU64 ix (at_ + 10)⟩

/-- The markets with a quantity: row `j` of the request and quote `j` of the answer are about the `j`-th. -/
def traded (ms : List Pubkey) (ix : ByteArray) : List Order := (orders ms ix).filter (·.qty ≠ 0)

/-- The taker's orders in the words of `Asked`. -/
def asked (os : List Order) : List Request :=
  os.map fun o => ⟨o.market, o.buys, o.onlyReduce, o.qty.toNat, o.limit.toNat⟩

/-- One fill for each traded market, at the size and price of the quote for it in the matcher's account `answer`.
"Only reduce" is the taker's own: the maker's side does whatever its positions give. -/
def fillsAt (taker maker : Pubkey) (os : List Order) (answer : ByteArray) : List Fill := os.zipIdx.map fun (o, j) =>
  { market := o.market, buyer := if o.buys then taker else maker, seller := if o.buys then maker else taker,
    qty := (byteArrayReadU64 answer (MatcherAnswerAt.qty j)).toNat,
    price := (byteArrayReadU64 answer (MatcherAnswerAt.price j)).toNat,
    buyerOnlyReduces := o.buys && o.onlyReduce, sellerOnlyReduces := !o.buys && o.onlyReduce }

/-- **You never trade more than you asked for, nor at a worse price than your limit, and an order that may only reduce
never opens anything** (`Asked`, with the taker's orders). -/
def NoMoreThanAsked (d : Deal) (ms : List Pubkey) (ix : ByteArray) : Prop := Asked d (asked (traded ms ix))

/-- 13. **The taker's owner signed, the maker's owner chose this matcher account** (it belongs to the program that is
asked), and the two owners are different. The maker signs nothing. -/
def TakerSignedMakerChose (c : Chain) (sg : List Pubkey) (taker maker matcher ctx : Pubkey) : Prop :=
  (portfolioAt c taker).owner ∈ sg ∧ (portfolioAt c maker).matcherCtx = ctx ∧ ctx ≠ Pubkey.zero ∧
  (c.acctOrEmpty ctx).owner = matcher ∧ (c.acctOrEmpty ctx).lamports ≠ 0 ∧ (portfolioAt c taker).owner ≠ (portfolioAt c maker).owner

/-! ### What the matcher is told -/

/-- The number that the answer to this call has to carry: one more than stood in the account before. So an answer that
was already standing there never passes: a matcher that writes nothing is refused. -/
def number (c : Chain) (ctx : Pubkey) : UInt64 :=
  byteArrayReadU64 (c.acctOrEmpty ctx).data MatcherAnswerAt.number + 1

open Classical in
/-- One row of the request, all from the chain before the call. -/
noncomputable def row (c : Chain) (maker : Pubkey) (o : Order) : MatcherAsk :=
  let m := marketAt c o.market
  { takerBuys := o.buys
    oldPrice := decide ¬(m.status = STATUS_ACTIVE ∧ Young c m)
    cut := decide ¬(m.oiLong = m.rawBasisLong ∧ m.oiShort = m.rawBasisShort)
    makerSide := match legsIn c maker o.market with
      | l :: _ => l.side
      | [] => SIDE_FLAT
    makerContracts := UInt64.ofNat (position c maker o.market).natAbs
    marketId := m.marketId, qty := o.qty, mark := m.markPrice, bandBps := m.imBps - m.mmBps }

noncomputable def request (c : Chain) (maker ctx : Pubkey) (os : List Order) : MatcherRequest :=
  ⟨number c ctx, os.map (row c maker)⟩

/-- What the matcher is given: its own account to write, the maker's portfolio and the instructions sysvar to read.
Nobody's signature. -/
def given (ctx maker instructions : Pubkey) : List (Pubkey × Bool × Bool) :=
  [(ctx, true, false), (maker, false, false), (instructions, false, false)]

/-- 14. **The matcher is called once**, with what `given` lists and `request` says. It always sees the maker's
portfolio, so it knows whom it trades for. -/
def AskedOnce (c : Chain) (calls : List CpiCall) (matcher ctx maker instructions : Pubkey) (os : List Order) : Prop :=
  ∃ made, calls = [made] ∧ made.Is matcher (given ctx maker instructions) (request c maker ctx os).bytes

/-! ### What counts as an answer -/

/-- The account's data after the call is a good answer to `request`, as a matcher promises it
(`MatcherRequest.GoodAnswer`). Who owns the account is checked before the call (13). -/
def Answered (c : Chain) (maker ctx : Pubkey) (os : List Order) (answer : ByteArray) : Prop :=
  MatcherRequest.GoodAnswer answer (number c ctx) os.length
    (MatcherRequest.row ⟨(request c maker ctx os).bytes.toArray⟩)

/-- Every quoted price is within the taker's limit. The matcher never sees the limit, so this is Core's side. -/
def WithinLimits (os : List Order) (answer : ByteArray) : Prop := ∀ o ∈ os.zipIdx,
  let price := byteArrayReadU64 answer (MatcherAnswerAt.price o.2)
  if o.1.buys then price ≤ o.1.limit else o.1.limit ≤ price

/-- 15. **Only a good answer to this very call counts**: what stands in the matcher's account after a successful call
(the program does not write it) is one, and the trade is what it says. -/
def OnlyGoodAnswers (d : Deal) (ctx : Pubkey) (os : List Order) : Prop :=
  let answer := (d.after.acctOrEmpty ctx).data
  Answered d.before d.b ctx os answer ∧ WithinLimits os answer ∧ d.fills = fillsAt d.a d.b os answer

/-- **The matcher answers well**: it accepts the call, and whatever it leaves, its account then holds a good answer
within the limits that both can trade. A call whose matcher does this is what "a trade works" (18) is about. -/
def MatcherAnswers (cpi : VerifyCpiHandler) (c : Chain) (matcher ctx taker maker instructions : Pubkey)
    (os : List Order) : Prop :=
  (c.acctOrEmpty ctx).executable = false ∧
  Accepts cpi matcher (request c maker ctx os).bytes (given ctx maker instructions) c ∧
  ∀ c₂, AfterCall cpi matcher (request c maker ctx os).bytes (given ctx maker instructions) c c₂ →
    let answer := (c₂.acctOrEmpty ctx).data
    Answered c maker ctx os answer ∧ WithinLimits os answer ∧
      CanTrade c taker maker (fillsAt taker maker os answer)

/-- 5, for the maker: up to date BEFORE the call in all their markets, the traded ones too. A matcher sees settled
numbers of the portfolio that it trades for, and needs no check of its own for that. -/
def MakerWasUpToDate (d : Deal) : Prop := Fresh d.before d.b []

end Percolator.Core.Audit.TradeOp23
