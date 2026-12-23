import Percolator.Core.Audit.Portfolio
import Percolator.Core.Audit.Withdraw
import Percolator.Core.Impl.TradeFill

/-! # The four headline promises (DRAFT, nothing here is proved)

Every market is paid for by its own capital: its INSURANCE pays winners before the losers have paid, its BUFFER pays
what a loser cannot. Anybody may open a market; it is as good as the capital behind it.
Every sentence is about Core's table AFTER the cut-over to the new trade, takeover and withdraw.
`Sane` here is as decided: a new market has no price (mark 0), and a market without a price has no open position, no
contracts or units, and owes nothing.

1. CAPITAL. All my free money backs all my positions. If at the current prices all my money is at least the sum of my
   maintenance margins, and no gain of mine would have to wait, nobody takes any position of mine that is worth a
   contract in an active market. A new position asks for the initial margins, nothing more. A gain is paid at once, and
   then counts like any money, if the market is active and, with my result booked (the market's fields):
       totalPosPnl <= realizedPool + min(insurance, (insurance + insFronted) * maxFrontBps / 10000 - insFronted)
   Otherwise NOTHING of my gain is paid now.
2. ISOLATION. A market pays only out of its own money. When a loser cannot pay, its buffer pays; when that is empty,
   it winds down. A portfolio with no position in it is not touched.
3. PERMISSIONLESS. Anybody can create a market, whatever markets exist already.
4. SAFE POOLS. Only price risk costs a market's capital, no trader's trick. The buffer pays only the part of a loss
   that is larger than the position's unpaid gain and locked money, and a lock shrinks only by its own loss or with its
   units. Lent insurance is back once every position is settled, while the market is active. With a keeper that
   refreshes and takes over everything at least every 3 price updates, the buffer pays nothing. (5 updates, if nobody
   holds an unpaid gain. An update moves price and funding together at most `maxMoveBps`, half of it in the slot after
   the last one: 3 updates are at least 6 slots at full speed.)
   Insurance is lent against the limit above only, whoever owes the money. It is lost only if the market winds down
   with debts beyond its buffer: resolving writes off what is still lent.
NOT OURS: whether settings, fees and capital are enough for a real asset, including a price that runs away faster than
`maxMoveBps` lets the market follow.
LEAVING: a market's settings never change. Its insurance and buffer authorities may take out what is not lent, at any
time (with an authority of zero it stays until the market is resolved). A trader reduces at the mark at any time if
somebody takes the other side, or claims after the wind-down.

WHAT IS LEFT, and is not a bug:
* Cross margin covers FREE money only. A loss larger than my free money, that position's own lock and its own unpaid
  gain closes that position, even if other locks hold more. Those locks stay with their markets.
* So who trades in A and B and goes broke through B has less free money for A. A scam market can take all free money of
  those who trade in it, and that position's lock. Never another lock. Older markets are paid from free money first.
* An unpaid gain in any active market with a young price (my own market too) holds off a takeover of my other positions
  until that position has less than three fifths of its margin. Traders of that other market carry this.
* A market whose oracle stops blocks my new positions until someone starts its wind-down (its `maxStaleness`).
* At most 8 positions. -/
set_option autoImplicit false

namespace Percolator.Core.Audit.Headline

open LeanSVM LeanSVM.Verify LeanSVM.Verify.ConstructiveChainAuto Percolator Percolator.Core Percolator.Core.Impl
open Percolator.Core.Audit
open Percolator.Core.Audit.Positions
open Percolator.Core.Audit.PortfolioText (resultOf)

/-! ## Histories -/

/-- One thing that happens: a successful call of Core (any accounts, signers and data), time passing, or anything
    outside Core, which leaves every account of Core as it is. -/
inductive Happens (pid : Pubkey) : Chain → Chain → Prop where
  | call (c : Chain) (metas : List TxAccMeta) (sg : List Pubkey) (ix : ByteArray) :
      LocalTxSetup c metas sg ix pid → coreOk c pid metas sg ix = true → Happens pid c (runCore c pid metas sg ix)
  | later (c : Chain) (slot : UInt64) : c.slot ≤ slot → Happens pid c { c with slot }
  | outside (c c' : Chain) : c'.slot = c.slot → (∀ k a, c.accts k = some a → a.owner = pid → c'.accts k = some a) →
      Happens pid c c'

/-- What can become of `c`. -/
inductive Reaches (pid : Pubkey) (c : Chain) : Chain → Prop where
  | now : Reaches pid c c
  | step {d e : Chain} : Reaches pid c d → Happens pid d e → Reaches pid c e

/-- What every history keeps. MISSING: proved only for refresh, closing, ClearPosition, resolve and claim. -/
def StaysSane : Prop := ∀ (pid dex vault : Pubkey) (c c' : Chain),
  Sane c pid dex → Backed c pid dex vault → Reaches pid c c' → Sane c' pid dex ∧ Backed c' pid dex vault

/-! ## 1. Capital -/

def money (c : Chain) (p : Pubkey) : Nat :=
  (portfolioRec c p).capital.toNat + (portfolioRec c p).totalLockedMm.toNat
def open_ (c : Chain) (p : Pubkey) : List Leg := (positions c p).filter (·.side ≠ SIDE_FLAT)

/-- A position's result at the current price, not yet booked. -/
def result (c : Chain) (l : Leg) : Int :=
  resultOf (marketRec c l.market) (marketRec c l.market).totalPosPnl.toNat l
/-- All my money if every result were booked and every gain paid. -/
def worthNow (c : Chain) (p : Pubkey) : Int :=
  money c p + ((positions c p).map fun l => (l.posPnl.toNat : Int) + result c l).sum
def marginNow (c : Chain) (p : Pubkey) : Nat := ((open_ c p).map fun l => mm l (marketRec c l.market)).sum
/-- Each gain that I have, or would have, can be paid by its market. -/
def NoGainWaits (c : Chain) (p : Pubkey) : Prop := ∀ l ∈ positions c p, 0 < (l.posPnl.toNat : Int) + result c l →
  let m := marketRec c l.market
  let gain := ((l.posPnl.toNat : Int) + result c l).toNat
  CanPay { m with totalPosPnl := (UInt64.ofNat (m.totalPosPnl.toNat - l.posPnl.toNat + gain)) }
/-- My positions that stand for a contract in an active market. -/
def live (c : Chain) (p : Pubkey) : List Leg := (open_ c p).filter fun l =>
  (marketRec c l.market).status = STATUS_ACTIVE ∧ contracts l (marketRec c l.market) ≠ 0

/-- **1a.** If my money covers my margins at the current prices and no gain waits, a call that I did not sign keeps
    every live position. A portfolio with a matcher is left out: its matcher may trade for it. -/
def NobodyTakesWhatIsCovered : Prop := ∀ (pid dex p : Pubkey) (c : Chain) metas sg ix,
  Sane c pid dex → IsPortfolio c pid dex p → LocalTxSetup c metas sg ix pid → coreOk c pid metas sg ix = true →
  (portfolioRec c p).owner ∉ sg → (portfolioRec c p).matcherCtx = Pubkey.zero →
  NoGainWaits c p → (marginNow c p : Int) ≤ worthNow c p →
  ∀ l ∈ live c p, ∃ l' ∈ positions (runCore c pid metas sg ix) p,
    l'.market = l.market ∧ l'.side = l.side ∧ l'.rawBasis = l.rawBasis

/-- **1b.** What a trade asks of each trader, over all his markets: nothing if he only reduces and pays nothing;
    otherwise young prices, every lock full, and money for all initial margins. Unpaid gains do not appear.
    (On the calculation; the trade handler that calls it is MISSING.) -/
def OpeningAsksInitialMargins : Prop := ∀ (p : TradeFill.Purse) (young : Bool), p.free.toNat + p.locked.toNat < 2 ^ 64 →
  ((p.check young).eval = .ok () ↔
    (p.sum.adds = false ∧ p.sum.pays ≤ p.sum.gets) ∨
    (young = true ∧ p.locked = p.allMm ∧ p.allIm.toNat ≤ p.free.toNat + p.locked.toNat))

/-- **1c.** When a gain is paid at once. `CanPay` of `Positions` is the condition above. (Proved for refresh and
    closing: `GainsPaidOrKept`.) -/
def GainPaidAtOnce : Prop := ∀ {op : UInt8} (r : PortfolioText.Call op), r.isRefresh → r.Happened → ∀ l ∈ r.mine,
  0 < r.gain l → CanPay { r.m l with totalPosPnl := UInt64.ofNat ((r.m l).totalPosPnl.toNat - l.posPnl.toNat +
    r.gain l) } → r.paid l = r.gain l

/-! ## 2. Isolation -/

def marketKeys (c : Chain) (p : Pubkey) : List Pubkey := (positions c p).map (·.market)

/-- **2a.** A portfolio that I did not sign for, without a matcher, and with no position in a market of the call, keeps
    its positions and does not lose money. -/
def Untouched : Prop := ∀ (pid dex p : Pubkey) (c : Chain) metas sg ix,
  Sane c pid dex → IsPortfolio c pid dex p → LocalTxSetup c metas sg ix pid → coreOk c pid metas sg ix = true →
  (portfolioRec c p).owner ∉ sg → (portfolioRec c p).matcherCtx = Pubkey.zero →
  (∀ k ∈ marketKeys c p, ∀ m ∈ metas, m.key ≠ k) →
  positions (runCore c pid metas sg ix) p = positions c p ∧ money c p ≤ money (runCore c pid metas sg ix) p

/-- **2b.** A market's money (pool, insurance, fees, buffer) falls only to pay somebody with a position in it, or at
    the request of its insurance, buffer or reward owner. Its money is never negative, so with 2b and `Backed` it
    pays out no more than was paid into it, and never another market's money. -/
def PaysOnlyItsOwn : Prop := ∀ (pid dex k : Pubkey) (c : Chain) metas sg ix,
  Sane c pid dex → IsMarket c pid dex k → LocalTxSetup c metas sg ix pid → coreOk c pid metas sg ix = true →
  recorded (runCore c pid metas sg ix) pid dex k < recorded c pid dex k →
  (∃ m ∈ metas, IsPortfolio c pid dex m.key ∧ k ∈ marketKeys c m.key) ∨
  (marketRec c k).insuranceAuth ∈ sg ∨ (marketRec c k).bufferAuth ∈ sg ∨ (marketRec c k).rewardRecipient ∈ sg

/-! ## 3. Permissionless -/

/-- What the creator chooses, in the words of CreateMarket's own checks OF TODAY (no fee here). Two agreed changes will
    alter it: a new market starts without a price (if CreateMarket then takes none, `price` and the last condition go),
    and needs an insurance key or a reward recipient. -/
def GoodParameters (ix : ByteArray) : Prop :=
  let at_ := byteArrayReadU64 ix
  let price := at_ 1; let im := at_ 9; let mm := at_ 17; let liq := at_ 25; let fee := at_ 33
  let move := at_ 41; let maxOi := at_ 49; let stale := at_ 65; let minMm := at_ 73
  let swing := 5 * move.toNat + (move.toNat * move.toNat * 12 + 9999) / 10000
  ix.size = 81 ∧ 0 < price ∧ price ≤ MAX_PRICE ∧ 0 < minMm ∧ fee = 0 ∧ 1 ≤ stale ∧ stale ≤ MAX_STALENESS ∧
  0 < mm ∧ mm < im ∧ im ≤ BPS_DEN ∧ liq ≤ mm ∧ move ≤ 1500 ∧
  swing + (liq.toNat + (liq.toNat * swing + 9999) / 10000) ≤ mm.toNat ∧ mm.toNat + move.toNat ≤ im.toNat ∧
  0 < maxOi ∧ maxOi ≤ MAX_OI ∧ (maxOi.toNat * price.toNat + 999999) / 1000000 ≤ MAX_MKT_NOTIONAL.toNat

/-- **3.** Nobody signs, no admin is asked, and no market that exists can stop it. Make the account and call this in
    one transaction, or somebody else can fill the empty account first. -/
def AnybodyCanCreate : Prop := ∀ (pid dex mkt mint oracle : Pubkey) (c : Chain) (ix : ByteArray),
  let metas : List TxAccMeta := [⟨dex, true⟩, ⟨mkt, true⟩, ⟨mint, false⟩, ⟨oracle, false⟩]
  IsDex c pid dex → (c.acctOrEmpty dex).lamports ≠ 0 → (Dex.readBytes (c.acctOrEmpty dex).data).quoteMint = mint →
  (Dex.readBytes (c.acctOrEmpty dex).data).nextMarketId.toNat + 1 < 2 ^ 64 →
  (c.acctOrEmpty mkt).owner = pid → (c.acctOrEmpty mkt).data = ⟨Array.replicate Market.size.toNat 0⟩ →
  (c.acctOrEmpty mkt).lamports ≠ 0 → [dex, mkt, mint, oracle].Nodup → LocalTxSetup c metas [] ix pid →
  0 < ix.size → byteArrayRead ix 0 = IxOp.createMarket → GoodParameters ix →
  coreOk c pid metas [] ix = true

/-! ## 4. Safe pools -/

/-- What a position in `m` loses beyond the money that only it can use: its unpaid gain and its lock. -/
def shortBy (m : Market) (l : Leg) : Nat :=
  (-(l.posPnl.toNat + PortfolioText.resultOf m m.totalPosPnl.toNat l)).toNat - l.lockedMm.toNat
def shortIn (c : Chain) (k p : Pubkey) : Nat :=
  (((positions c p).filter (·.market = k)).map (shortBy (marketRec c k))).sum

/-- **4a.** A market's buffer falls only by its owner, or by no more than what the positions in the call have lost
    beyond their own money. No order of trades, withdrawals, accounts or markets adds to that: free money and other
    positions can only make it smaller. -/
def BufferPaysOnlyPriceRisk : Prop := ∀ (pid dex k : Pubkey) (c : Chain) metas sg ix,
  Sane c pid dex → IsMarket c pid dex k → LocalTxSetup c metas sg ix pid → coreOk c pid metas sg ix = true →
  (marketRec c k).bufferAuth ∉ sg → (metas.map (·.key)).Nodup →
  -- a resolved market owes nobody a loss; what is left then goes home
  (marketRec (runCore c pid metas sg ix) k).status ≠ STATUS_RESOLVED →
  (marketRec c k).buffer.toNat - (marketRec (runCore c pid metas sg ix) k).buffer.toNat ≤
    (metas.map fun m => if IsPortfolio c pid dex m.key then shortIn c k m.key else 0).sum

/-- **4b.** Lent insurance is back once every position of an active market is settled. From a market's creation on. -/
def LentInsuranceComesBack : Prop := ∀ (pid dex k : Pubkey) (c0 c : Chain),
  Sane c0 pid dex → IsMarket c0 pid dex k → (marketRec c0 k).insFronted = 0 → Reaches pid c0 c →
  (marketRec c k).status = STATUS_ACTIVE →
  (∀ p, IsPortfolio c pid dex p → ∀ l ∈ positions c p, l.market = k → l.side ≠ SIDE_FLAT →
    l.entryK = index (marketRec c k) l.side) →
  (marketRec c k).insFronted = 0

/-- **4c.** What stands behind a position does not get less: its lock shrinks only by its own loss, or together with
    its units (a takeover's fee comes out of the units taken). Without this, 4a would say nothing. -/
def LockStaysWithUnits : Prop := ∀ (pid dex p : Pubkey) (c : Chain) metas sg ix,
  Sane c pid dex → IsPortfolio c pid dex p → LocalTxSetup c metas sg ix pid → coreOk c pid metas sg ix = true →
  ∀ l ∈ open_ c p, ∀ l' ∈ open_ (runCore c pid metas sg ix) p, l'.market = l.market → l'.side = l.side →
    min ((l.lockedMm.toNat - (-(l.posPnl.toNat + result c l)).toNat) * l'.rawBasis.toNat / l.rawBasis.toNat)
      l'.cachedMm.toNat ≤ l'.lockedMm.toNat

/-- **4d.** CreateMarket's margin rule makes a full lock cover five full price moves, and three fifths of it three.
    So a keeper that acts at least every N updates (3, or 5 as above) leaves the buffer untouched; that last step over
    histories is MISSING. -/
def MarginCoversMoves : Prop := ∀ (move mm liq : Nat), move ≤ 1500 → liq ≤ mm →
  let swing := 5 * move + (move * move * 12 + 9999) / 10000
  swing + (liq + (liq * swing + 9999) / 10000) ≤ mm →
  (10000 + move) ^ 5 ≤ (10000 + mm) * 10000 ^ 4 ∧ 5 * (10000 + move) ^ 3 ≤ (50000 + 3 * mm) * 10000 ^ 2

end Percolator.Core.Audit.Headline
