import LeanSVM.Verify.PromiseSyntax
import LeanSVM.Verify.TransactionHandlerAccepted
import LeanSVM.Verify.DslIxSysvar
import Percolator.Core.Audit.Accounts
import Percolator.Core.Audit.Portfolio
import Percolator.Core.Audit.TradeWords

/-! # Core Op 11 `Trade` and Op 23 `TradeWithMatcher`: what they promise

TEXT ONLY. No handler and no proofs; `PortfolioProgram.Program.entry` stands in for the program's table.

Two portfolios trade, one buys and one sells. In Op 11 both owners sign. In Op 23 only the taker's owner signs, and the
other side is a portfolio whose owner chose a matcher: a program that answers how much it takes and at what price.
The trade itself is the same: sentences 1 to 11 are about both. 12 and 13 are about who may ask, 14 and 15 are what
Op 23 adds, 16 to 18 are what works.

Op 11: accounts dex, buyer, seller, their two owners (sign), then every market that is traded or in which either holds
a position, in ascending market number. Data: `[11, markets]`, then for each passed market `[buyer only reduces, seller
only reduces, quantity : u64, price : u64]`; quantity 0: the market is not traded. The first portfolio buys and the
second sells, in every traded market.
A spread (buy one market, sell another) is two calls in one transaction, the second with the portfolios swapped; if one
fails, both fail. Margins are checked after each call, so a spread that only works as a whole does not go through: two
traders at their limit who swap positions (each closes in one market what they open in the other), or who can pay the
price difference of one market only with what they get in the other.
Op 23: accounts dex, taker, taker's owner (signs), maker, matcher program, matcher account, the instructions sysvar
(with it a matcher can see which instruction it runs in, so an order book can refuse everybody but Core), then every
market that is traded or in which either holds a position, in ascending market number. Data: `[23, markets]`, then
for each passed market `[only reduce, taker buys, largest quantity : u64, limit price : u64]`; quantity 0: the
market is not traded.
A traded market needs a limit price, also for a seller; who accepts anything signs an extreme number.
Price 0 in Op 11 is the mark price. It is the one way to get out that a moving mark cannot spoil: with a stated price
the mark can move before the call lands, then one side pays a difference, and a payer needs more than that (4).

Not repeated here, but they have to follow: the headline page's 1b (what opening asks), 2 (isolation) and 4a, 4c. -/
namespace Percolator.Core.Audit.TradeText
open LeanSVM LeanSVM.Verify LeanSVM.Verify.ConstructiveChainAuto Percolator Percolator.Core Percolator.Core.Impl
open Percolator.Core.Audit Percolator.Core.Audit.Positions
open Percolator.Core.Audit.PortfolioText (resultOf)

/-! ### The two calls -/

accounts PairAccounts := dex, buyer, seller, buyerOwner, sellerOwner
svm_call Pair accounts PairAccounts entry PortfolioProgram.Program.entry opcode IxOp.trade
  records dex : Rec.Dex, buyer : Rec.Portfolio, seller : Rec.Portfolio passed markets : Rec.Market

accounts OfferAccounts := dex, taker, takerOwner, maker, matcher, ctx, instructions
svm_call Offer accounts OfferAccounts entry PortfolioProgram.Program.entry opcode IxOp.tradeWithMatcher
  records dex : Rec.Dex, taker : Rec.Portfolio, maker : Rec.Portfolio passed markets : Rec.Market

/-- What an Op 11 call says of one market. -/
structure Leg where
  (market : Pubkey) (buyerOnlyReduces sellerOnlyReduces : Bool) (qty price : UInt64)
def Pair.legs (d : Pair) : List Leg := d.markets.zipIdx.map fun (m, i) =>
  let at_ := 2 + 18 * i
  ⟨m.key, byteArrayRead d.ix at_ ≠ 0, byteArrayRead d.ix (at_ + 1) ≠ 0, byteArrayReadU64 d.ix (at_ + 2),
    byteArrayReadU64 d.ix (at_ + 10)⟩
def Pair.traded (d : Pair) : List Leg := d.legs.filter (·.qty ≠ 0)
/-- One fill for each traded market. -/
def Pair.fills (d : Pair) : List Fill := d.traded.map fun l =>
  { market := l.market, buyer := d.buyer.key, seller := d.seller.key, qty := l.qty.toNat, price := l.price.toNat,
    buyerOnlyReduces := l.buyerOnlyReduces, sellerOnlyReduces := l.sellerOnlyReduces }

/-- What the taker asks of one market. -/
structure Ask where
  (market : Pubkey) (onlyReduce buys : Bool) (qty limit : UInt64)
def Offer.asks (d : Offer) : List Ask := d.markets.zipIdx.map fun (m, i) =>
  let at_ := 2 + 18 * i
  ⟨m.key, byteArrayRead d.ix at_ ≠ 0, byteArrayRead d.ix (at_ + 1) ≠ 0, byteArrayReadU64 d.ix (at_ + 2),
    byteArrayReadU64 d.ix (at_ + 10)⟩
def Offer.traded (d : Offer) : List Ask := d.asks.filter (·.qty ≠ 0)
/-- One fill for each traded market, at the size and price of the quote for it in the matcher's account `answer`.
    "Only reduce" is the taker's own: the maker's side does whatever its positions give. -/
def Offer.fillsAt (d : Offer) (answer : ByteArray) : List Fill := d.traded.zipIdx.map fun (a, j) =>
  { market := a.market, buyer := if a.buys then d.taker.key else d.maker.key,
    seller := if a.buys then d.maker.key else d.taker.key, qty := (matcherLegQuoteAt answer j).size.toNat,
    price := (matcherLegQuoteAt answer j).price.toNat,
    buyerOnlyReduces := a.buys && a.onlyReduce, sellerOnlyReduces := !a.buys && a.onlyReduce }
/-- The fills of a call that happened. The program does not write the matcher's account. -/
def Offer.fills (d : Offer) : List Fill := d.fillsAt d.ctx.new.data

/-- **A good answer** to this call, in the matcher's account `a`: it carries no error and the number asked for, one
    more than stood there before the call. The account has room for 8 quotes (144 bytes), and every quote is within
    the taker's quantity and limit, at a price that is not 0. An answer that was already standing there has the old
    number, so it never passes: a matcher that writes nothing is refused. A matcher may always answer with the limit
    itself, so expect the limit as your price.
    WARNING, for makers: a matcher that writes the number but not every quote leaves old quotes standing, and the
    program cannot tell. They are still bound by 1, 4 and the taker's limits. -/
def GoodAnswer (t : Offer) (a : ChainAcct) : Prop :=
  a.owner = t.matcher.key ∧ a.lamports ≠ 0 ∧ 144 ≤ a.data.size ∧
  matcherHeaderValid (MatcherRetHeader.readBytes a.data) ((MatcherRetHeader.readBytes t.ctx.old.data).seq + 1) ∧
  ∀ o ∈ t.traded.zipIdx, matcherQuoteValid o.1.qty o.1.limit (if o.1.buys then 1 else 0) (matcherLegQuoteAt a.data o.2)

def Happened (d : Deal) : Prop := Sane d.before d.pid d.dex ∧
  ((∃ t : Pair, t.ok ∧ d = ⟨t.c, t.after, t.pid, t.dex.key, t.buyer.key, t.seller.key, t.fills⟩) ∨
   (∃ t : Offer, t.ok ∧ d = ⟨t.c, t.after, t.pid, t.dex.key, t.taker.key, t.maker.key, t.fills⟩))

/-! ### The trade -/

/-- 1. **Only what order and market allow** (`Fits`), and "only reduce" never turns a position around.
    WARNING: a trader who did not say "only reduce" can open, if their position was closed in between. -/
def OnlyWhatFits : Prop := ∀ d, Happened d → ∀ f ∈ d.fills, f.Fits d.before ∧
  (f.buyerOnlyReduces → position d.after f.buyer f.market ≤ 0) ∧
  (f.sellerOnlyReduces → 0 ≤ position d.after f.seller f.market)

/-- 2. **Positions move by the quantity.** Exactly in a market that no liquidation has cut, otherwise at most 1 of the
    smallest units (0.000001) off. -/
def PositionsMove : Prop := ∀ d, Happened d → ∀ f ∈ d.fills, ∃ slackB slackS : Int,
  position d.after f.buyer f.market = position d.before f.buyer f.market + f.qty + slackB ∧
  position d.after f.seller f.market = position d.before f.seller f.market - f.qty + slackS ∧
  slackB.natAbs ≤ 1 ∧ slackS.natAbs ≤ 1 ∧ (f.Uncut d.before → slackB = 0 ∧ slackS = 0)

/-- 3. **What it costs.** Both sides are first settled in the traded markets, as a refresh would. Then a side pays the
    price difference on the whole quantity and its own fee, nothing else. The fee is on the value at the mark of what
    it opens or takes over; closing and handing over are free. The fees go to the market's reward account. -/
def ExactCost : Prop := ∀ d, Happened d →
  (∀ p ∈ [d.a, d.b], equity d.after p =
    equity d.before p + (d.fills.map (·.result d.before p)).sum - (d.fills.map (·.cost d.before p)).sum) ∧
  ∀ f ∈ d.fills, (f.m d.after).rewardAccrued.toNat =
    (f.m d.before).rewardAccrued.toNat + f.fee d.before f.buyer + f.fee d.before f.seller

/-- `p` needs initial margin for these trades: they open or take over something, or pay a price outside the band. -/
def NeedsInitial (c : Chain) (p : Pubkey) (fills : List Fill) : Prop :=
  ∃ f ∈ fills, 0 < f.adds c p ∨ f.Outside c ∧ 0 < f.cost c p

/-- 4. **At the mark you can always get out.** Otherwise:
    - if the call costs you money, or you open or take over anything: every active market where you have a position,
      before or after, has a young price, and every position has its maintenance margin locked;
    - if you open or take over anything, or pay a price outside the band around the mark: your cash and `credit`
      together also cover all initial margins (both as they are after the call, the traded markets included).

    So who only reduces at a price inside the band needs no initial margin: that frees at least the initial margin that
    it costs, apart from rounding (`close_in_band`). Credit never counts for a loss, a maintenance margin that has to be
    locked, or a withdrawal. A portfolio has eight places: a ninth market is refused.
    WARNING: one silent market stops you from opening anywhere, until its price returns or you leave it at the mark. -/
def MoreNeedsAll : Prop := ∀ d, Happened d → ∀ p ∈ [d.a, d.b],
  (NeedsInitial d.before p d.fills ∨ 0 < (d.fills.map (·.cost d.before p)).sum →
    Priced d.before p ∧ Priced d.after p ∧ ∀ l ∈ positions d.after p, l.cachedMm ≤ l.lockedMm) ∧
  (NeedsInitial d.before p d.fills → (initialMargins d.after p : Int) ≤ cash d.after p + credit d.after p)

/-- 5. **No trade with a hidden loss.** Both were `Ready`: the call settles the traded markets by itself, but if a price
    moved elsewhere, refresh both in the same transaction. Afterwards both are settled everywhere. Who cannot pay the
    losses that the trade books cannot trade: such a position is for a liquidation.
    In Op 23 the maker must be up to date BEFORE the call in all their markets, the traded ones too: a matcher sees
    settled numbers of the portfolio that it trades for, and needs no check of its own for that. -/
def NoHiddenLoss : Prop := (∀ d, Happened d → ∀ p ∈ [d.a, d.b], Ready d.before p d.fills ∧ Settled d.after p) ∧
  ∀ t : Offer, t.ok → Sane t.c t.pid t.dex.key → Fresh t.c t.maker.key []

/-- 6. **Gains: both or none.** After the booking the market pays both traders' gains in it in full, or neither. What it
    owes stays exactly what its traders have not been paid.
    WARNING: if it can pay only one, a refresh of that one right before the trade gets them paid and the other waits. -/
def BothGainsOrNone : Prop := ∀ d, Happened d → ∀ f ∈ d.fills,
  ((∀ p ∈ [d.a, d.b], unpaid d.after p f.market = 0) ∨
   (∀ p ∈ [d.a, d.b], unpaid d.after p f.market = f.gain d.before p)) ∧
  (f.m d.after).totalPosPnl.toNat + unpaid d.before d.a f.market + unpaid d.before d.b f.market =
    (f.m d.before).totalPosPnl.toNat + unpaid d.after d.a f.market + unpaid d.after d.b f.market

/-- 7. **Open interest** changes by what was opened minus what both sides closed. -/
def OpenInterest : Prop := ∀ d, Happened d → ∀ f ∈ d.fills, let m := f.m d.before; let m' := f.m d.after
  m'.oiLong.toNat + f.bothClose d.before = m.oiLong.toNat + f.bothOpen d.before ∧
  m'.oiShort.toNat + f.bothClose d.before = m.oiShort.toNat + f.bothOpen d.before

/-- 8. **The premium average** (it moves the mark while the live feed is down) moves only towards this fill's own
    premium, only in a market with a fee, never when both only close; at most a quarter of the way, and at most the
    share of the contracts handed over or opened in the open contracts.
    WARNING: a limit per fill, not per slot. Somebody who receives the fees can push it for free by self-trading. -/
def PremiumMoves : Prop := ∀ d, Happened d → ∀ f ∈ d.fills,
  let m := f.m d.before; let old : Int := m.premiumEwma.toNat
  let new : Int := (f.m d.after).premiumEwma.toNat
  let far : Int := min (f.far d.before * 1000000 / f.mark d.before) (m.maxMoveBps.toNat * 100)
  let own : Int := PREM_ZERO.toNat + (if f.price = 0 then 0 else if f.mark d.before ≤ f.price then far else -far)
  (m.tradeFeeBps = 0 ∨ f.bothClose d.before = f.qty → new = old) ∧
  min old own ≤ new ∧ new ≤ max old own ∧ 4 * (new - old).natAbs ≤ (own - old).natAbs ∧
  (new - old).natAbs * max (f.m d.after).oiLong.toNat (f.m d.after).oiShort.toNat ≤
    (own - old).natAbs * (f.handedOver d.before + f.bothOpen d.before)

/-- 9. **The money is there.** A trade never lowers the balance of a token account, this DEX's vault or any other. Where
    the balance is as before, what the DEX owes stays covered, because the two portfolios and the traded markets record
    together what they recorded before, and nothing else that the program records changes. -/
def MoneyIsThere : Prop := ∀ d, Happened d → ∀ dex vault, tokens d.before vault ≤ tokens d.after vault ∧
  (tokens d.after vault = tokens d.before vault →
    MoneyBooked d.pid dex vault (d.a :: d.b :: d.fills.map (·.market)) d.before d.after)

/-- 10. **Nobody else loses a contract.** In a cut market a trade can make another's position grow, by at most 2 of the
    smallest units, never above its units; all others on a side together by at most 2.
    WARNING: this adds up, and can be done on purpose with two own accounts. It is worth nothing at the mark, but it
    needs margin; who is very close to the limit can become liquidatable by it. -/
def OthersKeepTheirs : Prop := ∀ d, Happened d → ∀ ps : List Pubkey, ps.Nodup →
  (∀ p ∈ ps, PortfolioOf d.before d.pid d.dex p ∧ p ≠ d.a ∧ p ≠ d.b) → ∀ f ∈ d.fills,
  (∀ p ∈ ps, let old := (position d.before p f.market).natAbs; let new := (position d.after p f.market).natAbs
    old ≤ new ∧ new ≤ old + 2 ∧
    new ≤ onSide d.before SIDE_LONG f.market p + onSide d.before SIDE_SHORT f.market p ∧
    (f.Uncut d.before → new = old)) ∧
  ∀ side ∈ [SIDE_LONG, SIDE_SHORT],
    let all := (ps.map (onSide d.before side f.market)).sum
    let worth (m : Rec.Market) : Nat := contracts { noPosition with side, rawBasis := UInt64.ofNat all } m
    worth (f.m d.after) ≤ worth (f.m d.before) + 2

/-- 11. **Nothing else changes.** Only the two portfolios, the traded markets and, in Op 23, the matcher's account. In a
    portfolio only money, margins and the positions in traded markets; in a market no price, rule, key, status or
    buffer. Insurance is only lent, up to the market's limit. The market's count of open positions and its unit totals
    of both sides change by exactly what the two traders' positions change (otherwise a market could never be resolved).
    What these sentences assume (`Sane`) is true again. -/
def NothingElseChanges : Prop :=
  (∀ t : Pair, t.ok → t.OnlyChanges ([t.buyer.key, t.seller.key] ++ t.fills.map (·.market))) ∧
  (∀ t : Offer, t.ok → t.OnlyChanges ([t.taker.key, t.maker.key, t.ctx.key] ++ t.fills.map (·.market))) ∧
  ∀ d, Happened d → Sane d.after d.pid d.dex ∧
    (∀ p ∈ [d.a, d.b], OnlySums (portfolioAt d.before p) (portfolioAt d.after p) ∧
      ∀ l, l.market ∉ d.fills.map (·.market) → (l ∈ positions d.before p ↔ l ∈ positions d.after p)) ∧
    ∀ f ∈ d.fills, let m := f.m d.before; let m' := f.m d.after; let k := f.market
      m'.activeLegs.toNat + openIn d.before d.a k + openIn d.before d.b k =
        m.activeLegs.toNat + openIn d.after d.a k + openIn d.after d.b k ∧
      m'.rawBasisLong.toNat + onSide d.before SIDE_LONG k d.a + onSide d.before SIDE_LONG k d.b =
        m.rawBasisLong.toNat + onSide d.after SIDE_LONG k d.a + onSide d.after SIDE_LONG k d.b ∧
      m'.rawBasisShort.toNat + onSide d.before SIDE_SHORT k d.a + onSide d.before SIDE_SHORT k d.b =
        m.rawBasisShort.toNat + onSide d.after SIDE_SHORT k d.a + onSide d.after SIDE_SHORT k d.b ∧
      m' = { m with oiLong := m'.oiLong, oiShort := m'.oiShort, rawBasisLong := m'.rawBasisLong,
                    rawBasisShort := m'.rawBasisShort,
                    activeLegs := m'.activeLegs, rewardAccrued := m'.rewardAccrued, premiumEwma := m'.premiumEwma,
                    realizedPool := m'.realizedPool, totalPosPnl := m'.totalPosPnl, insurance := m'.insurance,
                    insFronted := m'.insFronted } ∧
      m'.insurance.toNat + m'.insFronted.toNat = m.insurance.toNat + m.insFronted.toNat ∧
      m'.insFronted.toNat ≤ max m.insFronted.toNat
        ((m.insurance.toNat + m.insFronted.toNat) * m.maxFrontBps.toNat / BPS_DEN.toNat)

/-! ### Who may ask -/

/-- `ms` are exactly the markets of this dex in which `a` or `b` holds a position, or that are in `traded`, without
    `skip`; each once, in ascending market number. -/
def Passed (c : Chain) (pid dex a b : Pubkey) (ms traded skip : List Pubkey) : Prop :=
  (∀ k ∈ ms, MarketOf c pid dex k) ∧ (ms.map fun k => (marketAt c k).marketId.toNat).Pairwise (· < ·) ∧
  ∀ k, k ∈ ms ↔ k ∉ skip ∧ (k ∈ traded ∨ ∃ p ∈ [a, b], ∃ l ∈ positions c p, l.market = k)

/-- What an Op 11 call must be: real accounts of one dex, two different portfolios, both owners signing with two
    different keys, every market that is traded or held, and at most 8 traded.
    Every passed market has to be writable only because the framework asks it: traded ones are written, looked-at ones
    are not. This costs parallelism. -/
def Pair.Allowed (t : Pair) : Prop :=
  2 + 18 * t.markets.length ≤ t.ix.size ∧ t.Distinct ∧ t.buyer.writable ∧ t.seller.writable ∧
  (∀ m ∈ t.markets, m.writable) ∧
  DexOf t.c t.pid t.dex.key ∧
  PortfolioOf t.c t.pid t.dex.key t.buyer.key ∧ PortfolioOf t.c t.pid t.dex.key t.seller.key ∧
  t.buyer.before.owner = t.buyerOwner.key ∧ t.buyerOwner.signed ∧
  t.seller.before.owner = t.sellerOwner.key ∧ t.sellerOwner.signed ∧
  t.traded.length ≤ 8 ∧
  Passed t.c t.pid t.dex.key t.buyer.key t.seller.key (t.markets.map (·.key)) (t.traded.map (·.market)) []

/-- The same for Op 23. The maker signs nothing: its portfolio names the matcher account, and the program that is asked
    is the one that owns that account. It is not a token program: Core never calls one for a matcher, so no vault can be
    named as a matcher account. The two owners are different. 1 to 8 markets are traded. -/
def Offer.Allowed (t : Offer) : Prop :=
  t.ix.size = 2 + 18 * t.markets.length ∧ (byteArrayRead t.ix 1).toNat = t.markets.length ∧ t.Distinct ∧
  t.taker.writable ∧ t.maker.writable ∧ t.ctx.writable ∧ (∀ m ∈ t.markets, m.writable) ∧
  t.instructions.key = DslIxSysvar.sysvarInstructionsId ∧
  DexOf t.c t.pid t.dex.key ∧ PortfolioOf t.c t.pid t.dex.key t.taker.key ∧
  PortfolioOf t.c t.pid t.dex.key t.maker.key ∧
  t.taker.before.owner = t.takerOwner.key ∧ t.takerOwner.signed ∧
  t.maker.before.matcherCtx = t.ctx.key ∧ t.ctx.key ≠ Pubkey.zero ∧ t.ctx.old.owner = t.matcher.key ∧
  t.matcher.old.executable ∧ t.matcher.key ≠ t.pid ∧
  t.matcher.key ≠ splTokenProgId ∧ t.matcher.key ≠ splToken2022ProgId ∧ t.takerOwner.key ≠ t.maker.before.owner ∧
  1 ≤ t.traded.length ∧ t.traded.length ≤ 8 ∧ (∀ a ∈ t.traded, a.limit ≠ 0) ∧
  Passed t.c t.pid t.dex.key t.taker.key t.maker.key (t.markets.map (·.key)) (t.traded.map (·.market)) []

/-- 12. Op 11 succeeds only so: in particular both owners signed, and they are two different keys. -/
def BothSigned : Prop := ∀ t : Pair, t.ok → t.Allowed
/-- 13. Op 23 succeeds only so: the taker's owner signed, the maker's owner chose this matcher account and is somebody
    else than the taker. -/
def TakerSignedMakerChose : Prop := ∀ t : Offer, t.ok → t.Allowed

/-! ### What Op 23 adds -/

/-- What the matcher is given: its own account to write, the maker's portfolio and the instructions sysvar to read. -/
def given (t : Offer) : List (Pubkey × Bool × Bool) :=
  [(t.ctx.key, true, false), (t.maker.key, false, false), (t.instructions.key, false, false)]

/-! #### What Core sends a matcher

For the neutral record file: Core and every matcher import this one description. The answer (`MatcherRetHeader`,
`matcherLegQuoteAt`) belongs next to it. Bytes: a head of 16, `[2, how many markets, 0 × 6, number : u64]`, then 48
for each asked market, `[taker buys, old price, cut, maker's side, 0 × 4, market number, quantity, mark, band,
maker's contracts]`, the last five `u64`.
No limit of the taker: the matcher names its own price, and Core refuses what is worse than the limit. -/

/-- One market of the request. -/
structure MatcherAsk where
  /-- The side: the taker buys, so the maker sells. -/
  takerBuys : Bool
  /-- The market winds down, or its price is not young. -/
  oldPrice : Bool
  /-- A liquidation has cut a side of the market. -/
  cut : Bool
  /-- The maker's position before the call, as Core counts it: `SIDE_FLAT`, `SIDE_LONG` or `SIDE_SHORT`, and the
      contracts. A fill on the other side of at most that many never opens or turns the position, so a matcher can keep
      its own "only reduce". Core does not check it for the maker. -/
  makerSide : UInt8
  makerContracts : UInt64
  (marketId qty mark : UInt64)
  /-- A price may differ from the mark by this share of it, in basis points, unless both sides only close. -/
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

open Classical in
/-- What a call asks, all from the chain before it. The markets are in the order of the passed ones. -/
noncomputable def request (t : Offer) : List UInt8 :=
  MatcherRequest.bytes
    { number := (MatcherRetHeader.readBytes t.ctx.old.data).seq + 1
      asks := t.traded.map fun a =>
        let m := marketAt t.c a.market; let had := position t.c t.maker.key a.market
        { makerSide := if 0 < had then SIDE_LONG else if had < 0 then SIDE_SHORT else SIDE_FLAT,
          makerContracts := UInt64.ofNat had.natAbs, takerBuys := a.buys,
          oldPrice := decide ¬(m.status = STATUS_ACTIVE ∧ Young t.c m),
          cut := decide ¬(m.oiLong = m.rawBasisLong ∧ m.oiShort = m.rawBasisShort),
          marketId := m.marketId, qty := a.qty, mark := m.markPrice, bandBps := m.imBps - m.mmBps } }

/-- 14. The matcher is called once, gets nobody's signature, and may write only its own account. It always sees the
    maker's portfolio, so it knows whom it trades for.
    WARNING, for makers: your matcher can trade you into anything that 1 and 4 allow, and at any price when both only
    close (after a long silence the mark lags, and that is then how anybody gets out). Whoever controls the matcher
    program controls your portfolio's free money. -/
def AskedOnce : Prop := ∀ t : Offer, t.ok →
  ∃ made, t.calls = [made] ∧ made.Is t.matcher.key (given t) (request t)

/-- 15. **Only a good answer to this very call counts.** All markets of one call or none: one market without room or
    without a price stops the whole order, and margins are checked once, after all fills.
    WARNING: a matcher may fill each market anywhere from 1 unit to your quantity, so a ratio between markets is not
    protected. -/
def OnlyGoodAnswers : Prop := ∀ t : Offer, t.ok → GoodAnswer t t.ctx.new

/-! ### It works -/

/-- 16. **Two owners who only reduce at the mark always can.** Both hold the quantity and are ready. Then the call
    succeeds, however old the price is and however short they stay. Nothing is needed from anybody else.
    It covers markets that a liquidation has cut. -/
def ReducingAtTheMarkWorks : Prop := ∀ (t : Pair) (vault : Pubkey), t.Allowed → Sane t.c t.pid t.dex.key →
  VaultCovers t.c t.pid t.dex.key vault → LocalTxSetup t.c t.metas t.sg t.ix t.pid →
  (∀ f ∈ t.fills, f.price = 0 ∧ 0 < (f.m t.c).markPrice ∧
    ((f.m t.c).status = STATUS_ACTIVE ∨ (f.m t.c).status = STATUS_WINDDOWN) ∧
    (f.qty : Int) ≤ -position t.c f.buyer f.market ∧ (f.qty : Int) ≤ position t.c f.seller f.market) →
  Ready t.c t.buyer.key t.fills → Ready t.c t.seller.key t.fills → t.ok

/-- The margin at the rate `bps` of `size` contracts in a market that no liquidation has cut: of the value at the mark,
    rounded up, and at least the market's `minMm`. -/
def marginFor (m : Rec.Market) (size : Nat) (bps : UInt64) : Nat :=
  if size = 0 then 0
  else max (divUp (divUp (size * m.markPrice.toNat) POS_SCALE.toNat * bps.toNat) BPS_DEN.toNat) m.minMm.toNat

/-- What `p` needs to pay for these trades and to carry the positions that they leave: the losses, the costs, and the
    margins of all positions, the traded ones at their new size. Unpaid gains help with initial margins only, as
    `credit` does, and are asked only if `p` needs them (`NeedsInitial`). `a` and `b` are the two traders. Nothing, if
    `p` adds nothing and pays nothing. -/
def Affords (c : Chain) (a b p : Pubkey) (fills : List Fill) : Prop :=
  let cost := (fills.map (·.cost c p)).sum
  NeedsInitial c p fills ∨ 0 < cost →
    let others := (positions c p).filter (·.market ∉ fills.map (·.market))
    let here := (positions c p).filter (·.market ∈ fills.map (·.market))
    let size (f : Fill) : Nat :=
      (position c p f.market + if p = f.buyer then (f.qty : Int) else -(f.qty : Int)).natAbs
    let newIm : Int := (fills.map fun f => (marginFor (f.m c) (size f) (f.m c).imBps : Int)).sum
    let newMm : Int := (fills.map fun f => (marginFor (f.m c) (size f) (f.m c).mmBps : Int)).sum
    let lost : Int := (fills.map (·.loss c p)).sum + cost
    let margins (rate : Rec.Leg → Rec.Market → Nat) (ls : List Rec.Leg) : Int :=
      (ls.map fun l => rate l (marketAt c l.market)).sum
    Priced c p ∧ (∀ l ∈ others, l.lockedMm = l.cachedMm) ∧
    -- credit: of the other positions as they are; in a traded market of the gain that the booking leaves unpaid
    let otherCredit : Nat := (others.map fun l =>
      share (marketAt c l.market) l.posPnl.toNat (marketAt c l.market).totalPosPnl.toNat).sum
    let tradedCredit : Nat := (fills.map fun f => share (f.m c) (f.gain c p)
      ((f.m c).totalPosPnl.toNat - unpaid c a f.market - unpaid c b f.market + f.gain c a + f.gain c b).toNat).sum
    (NeedsInitial c p fills → lost + margins im others + newIm ≤ cash c p + otherCredit + tradedCredit) ∧
    lost + newMm ≤ (portfolioAt c p).capital.toNat + (here.map (·.lockedMm.toNat)).sum

/-- **Both traders can do these trades.** More may be possible than this says. Markets that a
    liquidation has cut are left out (`Uncut`): there the new size is not exactly known beforehand. -/
def CanTrade (c : Chain) (a b : Pubkey) (fills : List Fill) : Prop :=
  (∀ f ∈ fills, f.Uncut c ∧ f.Fits c) ∧
  -- one sum for the whole call fits in 64 bits: the money of both and of the traded markets, price differences, fees
  cash c a + cash c b + (fills.map fun f => ((f.m c).realizedPool.toNat + (f.m c).insurance.toNat +
    (f.m c).rewardAccrued.toNat + (f.priceDiff c).natAbs + f.fee c f.buyer + f.fee c f.seller : Int)).sum < 2 ^ 64 ∧
  -- no count or margin sum is near 64 bits (never the case in practice)
  (∀ f ∈ fills, (f.m c).activeLegs.toNat ≤ 2 ^ 62) ∧
  (∀ p ∈ [a, b], (portfolioAt c p).totalMm.toNat ≤ 2 ^ 62 ∧ (portfolioAt c p).totalIm.toNat ≤ 2 ^ 62) ∧
  ∀ p ∈ [a, b], Ready c p fills ∧ Affords c a b p fills ∧
    ((positions c p).map (·.market) ++ fills.map (·.market)).eraseDups.length ≤ 8

/-- 17. **Every other Op 11 trade works too**, with the same credit (`CanTrade`). -/
def TradingWorks : Prop := ∀ (t : Pair) (vault : Pubkey), t.Allowed → Sane t.c t.pid t.dex.key →
  VaultCovers t.c t.pid t.dex.key vault → LocalTxSetup t.c t.metas t.sg t.ix t.pid →
  t.fills ≠ [] → CanTrade t.c t.buyer.key t.seller.key t.fills → t.ok

/-- The matcher accepts the call, and whatever it leaves, its account then holds a good answer that both can trade. -/
def MatcherAnswers (t : Offer) : Prop :=
  t.ctx.old.executable = false ∧ Accepts t.cpi t.matcher.key (request t) (given t) t.c ∧
  ∀ c₂, AfterCall t.cpi t.matcher.key (request t) (given t) t.c c₂ → let a := c₂.acctOrEmpty t.ctx.key
    GoodAnswer t a ∧ CanTrade t.c t.taker.key t.maker.key (t.fillsAt a.data)

/-- 18. **An Op 23 call succeeds if the matcher answers well.** -/
def AnsweredTradesWork : Prop := ∀ (t : Offer) (vault : Pubkey), t.Allowed → Sane t.c t.pid t.dex.key →
  VaultCovers t.c t.pid t.dex.key vault → LocalTxSetup t.c t.metas t.sg t.ix t.pid → Fresh t.c t.maker.key [] →
  MatcherAnswers t → t.ok

/-- 19. **At any one moment the credit is there**: the credits of all portfolios in one market add up to at most what
    the market can pay. (Over time it is not reserved, see `credit`.) -/
def CreditIsThere : Prop := ∀ c pid dex k, Sane c pid dex → MarketOf c pid dex k →
  ∀ ps : List Pubkey, ps.Nodup → (∀ p ∈ ps, PortfolioOf c pid dex p) →
  (ps.map fun p => ((legsIn c p k).map fun l =>
    share (marketAt c k) l.posPnl.toNat (marketAt c k).totalPosPnl.toNat).sum).sum ≤ funds (marketAt c k)

def Promises : Prop := OnlyWhatFits ∧ PositionsMove ∧ ExactCost ∧ MoreNeedsAll ∧ NoHiddenLoss ∧ BothGainsOrNone ∧
  OpenInterest ∧ PremiumMoves ∧ MoneyIsThere ∧ OthersKeepTheirs ∧ NothingElseChanges ∧ BothSigned ∧
  TakerSignedMakerChose ∧ AskedOnce ∧ OnlyGoodAnswers ∧ ReducingAtTheMarkWorks ∧ TradingWorks ∧
  AnsweredTradesWork ∧ CreditIsThere

/-- Trades happen, at a price off the mark with a fee: both open, both close, and a position is handed over; one call
    with "only reduce"; one that trades two markets; one trade that needs the credit; and one Op 23 call that closes in
    one market and opens in another. -/
def PromisesNV : Prop :=
  (∀ part ∈ [Fill.bothOpen, Fill.bothClose, Fill.handedOver], ∃ t : Pair, t.ok ∧ Sane t.c t.pid t.dex.key ∧
    ∃ f ∈ t.fills, 0 < part f t.c ∧ f.price ≠ 0 ∧ f.price ≠ f.mark t.c ∧ 0 < (f.m t.c).tradeFeeBps) ∧
  (∃ t : Pair, t.ok ∧ Sane t.c t.pid t.dex.key ∧ ∃ f ∈ t.fills, f.buyerOnlyReduces) ∧
  (∃ t : Pair, t.ok ∧ Sane t.c t.pid t.dex.key ∧ 2 ≤ t.fills.length) ∧
  (∃ t : Pair, t.ok ∧ Sane t.c t.pid t.dex.key ∧ (∃ f ∈ t.fills, 0 < f.adds t.c t.buyer.key) ∧
    cash t.after t.buyer.key < initialMargins t.after t.buyer.key) ∧
  ∃ t : Offer, t.ok ∧ Sane t.c t.pid t.dex.key ∧
    (∃ f ∈ t.fills, 0 < f.bothClose t.c) ∧ ∃ f ∈ t.fills, 0 < f.bothOpen t.c

end Percolator.Core.Audit.TradeText
