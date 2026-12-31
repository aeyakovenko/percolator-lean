import LeanSVM.Verify.PromiseHistory
import Percolator.Core.Audit.CreateMarket
import Percolator.Core.Audit.Cranks
import Percolator.Core.Audit.Portfolio
import Percolator.Core.Program
import Percolator.OnlyItSigns

/-! # Read this first: what Core promises

The sentences written out as a `def` are proved in `Proofs`. Where a point is proved only in part, it says so.

Every market is paid for by its own capital. Its CROSS-MARGIN BUFFER pays winners before the losers have paid, its
BANKRUPTCY BUFFER pays what a loser cannot. Anybody may open a market; it is as good as the capital behind it.

**NO RUG.** While a position is open, nobody can withdraw the money it needs: not its owner, not another trader, and not
whoever funded the cross-margin buffer or the bankruptcy buffer. That money can only go through price moves, trades and
fees, or when a market ends. (`NoRug`, on the page `Audit/NoRug.lean`.)
NOT PROMISED: that the bankruptcy buffer is large enough. Its key cannot take it below the share of the open positions'
worth that the market's creator chose (0 protects nothing). It can start below the share, and positions can open or the
price can rise while it is below: they are not refused.
NOT COVERED: the part above the maintenance margin can be lost through price moves in another market, also one that the
trader runs.

1. CAPITAL, cross margin. Paid money (free money and all locks) is shared by all my positions.
   a) Book every result at the current prices. If my paid money then covers all my maintenance margins, nobody takes
      over or closes a position of mine, whatever each single market did.
   b) Unpaid gains count too. Take my paid money and add the result of every position at the current prices: a loss
      always, a gain only in an active market with a young price. While that covers all my maintenance margins, a
      call that I did not sign can take or close a live position of mine only if the position's own money is below
      three fifths of its margin. Its own money: my free money after my other losses, its lock and its own result
      (`CoveredByGains`).
   c) A new position asks for the initial margins, nothing more: my money and my credit must cover them.
   d) If every position is in an active market and every trader's paid money covers that trader's losses, anybody
      can turn every gain into cash, over all markets together (`EveryGainBecomesCash`). After a
      bankruptcy a market may stay short by its ROUNDING WON (below), which stays booked.
   A gain is paid at once and in full, and then counts like any money, if the market is active and (fields of the
   market):
       totalPosPnl <= realizedPool + min(crossMarginBuffer, (crossMarginBuffer + crossMarginLent) * maxFrontBps /
       10000 - crossMarginLent)
   Otherwise an active market pays what its pool holds beyond what it owes everybody else:
       my gain - (totalPosPnl - realizedPool), or nothing if that is not above 0
   What is not paid stays booked for me (`PortfolioText.GainsPaidOrKept`). Until it is paid it counts as credit for
   opening, up to what its market can pay now, and never for a withdrawal.
2. ISOLATION. A market pays only out of its own money. When a loser cannot pay, its bankruptcy buffer pays; a bankruptcy
   ends the market only if its bankruptcy buffer is empty afterwards: then it winds down. A portfolio with no position
   in it is not touched, except one that a bankruptcy emptied: anybody may close it and keep its rent (`CloseEmptied`).
NO FREE RIDE. Below its required margin, anybody can take a position over. Once less than one price step is left at
   stake, anybody can close it (`Takeover.Works`, sentence 2, with `CanBeTaken`; `CloseThin.NoFreeRide`).
   A takeover needs a lock that is not full, and too little money and unpaid gain behind it (`CanBeTaken`); money or a
   gain elsewhere cannot hold it off once free money, the lock and the position's own unpaid gain are below three fifths
   of its margin. It also needs somebody with the money for it.
   A close (Op 12) needs no money. It happens only if no money is left free and the position has no unpaid gain. "One
   price step" is the smaller of one price step and the takeover fee, of the position's value. The price is young, and
   the close does not leave the bankruptcy buffer empty. The lock goes to that bankruptcy buffer and the other side
   gives up as many contracts, as at a bankruptcy. A lock this small is far below three fifths of the margin, so 1a and
   1b stay true.
3. PERMISSIONLESS. Anybody can create a market, whatever markets exist already (`CreateMarket.Works`: the call succeeds
   exactly when allowed, and what is allowed asks nothing about any other market or any admin's key).
ROUNDING WON, the one term of the three exceptions (1d, 4b, 4g). In a market that never had a bankruptcy it is not
there: nothing is lent or owed beyond what these sentences say without it. A bankruptcy takes the same share from every
position of the other side, and writes none of them. A position is written when it is traded or taken over, with its
size in millionths of a contract: at most a millionth is dropped. Its REST under one contract is dropped when a trade or
takeover takes all its whole contracts, when it is cleared, and when it is closed. The market still counts what was
dropped: these are its CONTRACTS WITHOUT A HOLDER, at most a millionth for each write of a position on a cut side and
under one contract for each dropped rest. They stay until neither side has a position. The other side's
contracts still have holders, so at each price update some results have nobody to meet them. ROUNDING WON is the sum of
those over all price updates: what the holders, all together, won more than they lost. It is 0 if every contract has a
holder, and below 0 when the price moved against the holders. (Formally: `RoundingWon`.)
4. SAFE POOLS. Only price risk and this rounding cost a market's capital, no trader's trick. The bankruptcy buffer
   pays only the part of
   a loss that is larger than the position's unpaid gain and locked money, and a lock shrinks only by its own loss or
   with its size. Lent cross-margin buffer is back once every position is settled, while the market is active, and
   when every portfolio is up to date, no active market owes a gain (4g). After a bankruptcy, both hold up to the
    ROUNDING
   WON (above), and 4b has one more exception. The loser's own money pays
   first. The bankruptcy buffer pays only for the price moves after that money is gone, and each price update adds at
   most one step of the market's larger side (4a, 4h). So the later the keeper, the more it can cost. (An update moves
   price and funding together at most `maxMoveBps`, half of it in the slot after the last one. A trade or takeover in
   between charges the funding that added up since the last charge, also at most one step; with frequent calls that is a
   tiny part of one.)
   The cross-margin buffer is lent against the limit above only, whoever owes the money. It is lost only if the market
   winds down with debts beyond its bankruptcy buffer.
   WARNING: a market's losers may not be able to pay its winners in full. What a loser cannot pay from their own
   money, the bankruptcy buffer pays first, as far as it reaches. While the market is active, cross-margin buffer may
   also be lent, up to the market's limit, so that winners are paid early, in full. No cross-margin buffer is lent to
   pay a part. When a market is resolved, every unpaid gain gets the same share of what is in the pool. The pool holds
   what losers and the bankruptcy buffer paid in and no winner has got yet, less what repaid the loan. Cross-margin
   buffer that was not lent is not shared out.

FUNDING IS FOR THE TIME YOU HOLD (4k). What added up before you opened is not yours to pay, and what added up before
you closed is. Time is that of Solana's clock, in seconds.
FUNDING HAS A CEILING (4j). Example: a position of $10,000, a funding cap of 0.1%. Over 8 hours of Solana's clock
funding costs at most $10, or a little more if the price rises on the way. The rule: over any time, funding costs a
contract at most the market's cap for that time, on the highest price of that time. The cap is the smaller of the
funding cap and `maxMoveBps`. NOT COVERED: a market in which a bankruptcy has cut a side.

A PORTFOLIO WITH A MATCHER: only its own matcher can trade for it without its owner's signature, in Op 23. In every
other call 1a, 1b and 2a hold for it too (`CallWithout`). 2b and 4 hold for every portfolio.
Every trade of the matcher writes its portfolio's position anew, and anybody can trade with it. What rounding can cost
it is `CostsAtMostAMillionth`, with its warning.
What Op 23 can cost a user of the PropAMM: `Matchers/Audit/PropAmmWithCore`.
NOT OURS: whether settings, fees and capital are enough for a real asset, including a price that runs away faster than
`maxMoveBps` lets the market follow.
LEAVING: a market's settings never change. Its bankruptcy buffer key may take out the bankruptcy buffer at any time,
above the market's share of the open positions' worth, and all of it once no position is open. Its cross-margin buffer
key may take out cross-margin buffer at any time, as far as the market does not need it for the gains it owes (NO RUG),
and all that is not lent once the market is resolved.
A trader reduces at the mark at any time if somebody takes the other side, or claims after the wind-down, or,
when every market is over, with everything at once (`Exit.EverybodyLeavesTheDex`).

WHAT IS LEFT, and is not a bug:
* A market that cannot pay everybody pays in the order of the refreshes, and anybody may refresh any winner. Who is
  refreshed early is paid a part at once if they are owed more than what is missing; who is owed less is paid
  nothing for now. A winner whose gain is not booked yet is not counted at all: who is refreshed
  first can take the whole pool. All of them can get less for it if the market is resolved without having collected
  enough for everybody. If it collects enough, everybody is paid in full.
* Cross margin covers FREE money only. A loss larger than my free money, that position's own lock and its own unpaid
  gain closes that position, even if other locks hold more. Those locks stay with their markets. So I keep the money
  locked in A, while B's bankruptcy buffer, or its other traders if the bankruptcy buffer is empty, bear the rest of my
  loss in B. This happens only while my paid money does not cover my margins (1a).
* For when a position can be taken or closed, the one difference to one account for everything is the three fifths
  floor of 1b, and that an unpaid gain elsewhere
  pays no loss: it can hold off a takeover, not the closing of a broke position. Both matter only while a gain is
  unpaid.
* So who trades in A and B and goes broke through B has less free money for A. A scam market can take all free money of
  those who trade in it, and that position's lock. Never another lock. Older markets are paid from free money first.
* An unpaid gain in any active market with a young price (my own market too) holds off a takeover of my other positions
  until that position has less than three fifths of its margin. Traders of that other market carry this.
* The ROUNDING WON (above) can stay out of the cross-margin buffer, leave a gain booked, or make the winners' share of
  a resolved market smaller. When the price moves against the holders, it stays in the pool. Anybody with positions of
  their own on a cut side can add to the contracts without a holder by trading them.
* If a closed broke position held every contract of its side, the other side is out too: its positions are worth
  nothing, and the market takes no new position until every one of them is cleared. Anybody may clear them, after a
  refresh. A side on which nobody holds a position is whole again.
* A market whose oracle stops blocks my new positions until someone starts its wind-down (its `maxStaleness`).
* At most 8 positions. -/
set_option autoImplicit false

namespace Percolator.Core.Audit.Exit
open LeanSVM LeanSVM.Verify

/-- So many successful calls of the program in one slot, each the only instruction of its transaction, and NOBODY signs
    any of them. (A transaction has a fee payer who signs for the fee; the program does not look at that signature
    here.) -/
inductive Unsigned (pid : Pubkey) : Chain → Nat → Chain → Prop where
  | done (c : Chain) : Unsigned pid c 0 c
  | step {op : UInt8} {n : Nat} {c' : Chain} (d : Attempt Percolator.Core.program op 0) (mine : d.pid = pid)
      (nobody : d.sg = []) (ok : d.ok) (rest : Unsigned pid d.after n c') : Unsigned pid d.c (n + 1) c'

end Percolator.Core.Audit.Exit

namespace Percolator.Core.Audit.Headline

open LeanSVM LeanSVM.Verify Percolator Percolator.Core Percolator.Core.Impl
open Percolator.Core.Audit Percolator.Core.Audit.Positions
open Percolator.Core.Audit.PortfolioText (resultOf)

/-- One instruction of Core that succeeded, in a sane DEX. Any accounts, signers and data, matchers included. -/
def Call (dep : Deployment) (dex : Pubkey) (c : Chain) (metas : List TxAccMeta) (sg : List Pubkey) (c' : Chain) :
    Prop :=
  dep.entrypoint = Percolator.Core.program ∧ Sane c dep.progId dex ∧
  ∃ data calls, EntryStep dep c (.ours metas sg data calls) c'

/-- `Call`, and `p` had no part in it: `p`'s owner did not sign, and if `p` names a matcher, it is not a trade with a
    matcher (Op 23). -/
def CallWithout (dep : Deployment) (dex p : Pubkey) (c : Chain) (metas : List TxAccMeta) (sg : List Pubkey)
    (c' : Chain) : Prop :=
  dep.entrypoint = Percolator.Core.program ∧ Sane c dep.progId dex ∧ (portfolioAt c p).owner ∉ sg ∧
  ∃ data calls, EntryStep dep c (.ours metas sg data calls) c' ∧
    (byteArrayRead data 0 = IxOp.tradeWithMatcher → (portfolioAt c p).matcherCtx = Pubkey.zero)

/-- The DEX's vault is there, and nobody but the program can take out of it: a token account of the DEX's mint that
    owns itself, with no allowance and no close authority, and not a wrapped SOL account. The mint's freeze authority
    may have frozen it: then nothing can be paid in or out until it is thawed, and nothing is lost. -/
def VaultIsThere (c : Chain) (dex : Pubkey) : Prop :=
  let d := dexAt c dex
  let v := c.acctOrEmpty d.vaultPda
  IsLiveSplAccount v ∧ v.splMint = d.quoteMint ∧ v.splOwner = d.vaultPda ∧ v.splDelegateOpt = 0 ∧ v.splCloseAuthOpt
    = 0 ∧
  v.splIsNative = 0

/-- 0. In every history, whatever anybody does, every DEX is sane. Where no outsider can sign for its vault, the vault
    also stays usable and holds what the DEX owes. -/
def StaysSane : Prop := ∀ (dep : Deployment) (c : Chain) (dex : Pubkey), Reached Percolator.Core.program dep c →
  DexOf c dep.progId dex →
  let vault := (dexAt c dex).vaultPda
  Sane c dep.progId dex ∧ (OnlyItSigns dep vault → VaultIsThere c dex ∧ VaultCovers c dep.progId dex vault)

/-- 0b. One call at a time, on any chain: no operation spoils a sane DEX, not even with records of a DEX that is not
    sane. Op 13 needs more: it takes the market that the position names, and does not look which DEX that market is of.
    So for Op 13 every DEX must be sane before, as sentence 0 says they are. -/
def KeepsSane : Prop := ∀ (op : UInt8) (d : Attempt Percolator.Core.program op 0) (dex : Pubkey), d.ok →
  (op = IxOp.clearDeadLeg → ∀ other, Sane d.c d.pid other) → Sane d.c d.pid dex → Sane d.after d.pid dex

/-! ## 1. Capital -/

def money (c : Chain) (p : Pubkey) : Nat :=
  (portfolioAt c p).capital.toNat + (portfolioAt c p).totalLockedMm.toNat
def sided (c : Chain) (p : Pubkey) : List Rec.Leg := (positions c p).filter (·.side ≠ SIDE_FLAT)
/-- No position in market `k` has lost more, since it was last settled, than one booking can take. -/
def LossesFit (c : Chain) (pid dex k : Pubkey) : Prop := ∀ p, PortfolioOf c pid dex p →
  ∀ l ∈ sided c p, l.market = k →
    -(Impl.Settle.most.toNat : Int) ≤ (l.qty.toNat : Int) * moved l (index (marketAt c k) l.side) /
      (POS_SCALE.toNat * K_SCALE.toNat * PARTS)

/-- `Reached`, on a way where before every step every loss in market `k` still fits (`LossesFit`). -/
def ReachedWithLossesInFull (dep : Deployment) (dex k : Pubkey) (c : Chain) : Prop :=
  dep.entrypoint = Percolator.Core.program ∧ dep.progId ≠ systemProgId ∧
  ∃ c₀ history, StartsNew dep.progId c₀ ∧
    HistoryPath (fun a e b => LossesFit a dep.progId dex k ∧ EntryStep dep a e b) c₀ history c

/-- A position's result at the current price, not yet booked. -/
def result (c : Chain) (l : Rec.Leg) : Int :=
  resultOf (marketAt c l.market) (marketAt c l.market).totalPosPnl.toNat l
/-- The gain of a position with its result booked, or what is left of a loss after it (negative). -/
def booked (c : Chain) (l : Rec.Leg) : Int := l.posPnl.toNat + result c l
def worthNow (c : Chain) (p : Pubkey) : Int := money c p + ((positions c p).map (booked c)).sum
def marginNow (c : Chain) (p : Pubkey) : Nat := ((sided c p).map fun l => mm l (marketAt c l.market)).sum
def NoGainWaits (c : Chain) (p : Pubkey) : Prop := ∀ l ∈ positions c p, 0 < booked c l →
  let m := marketAt c l.market
  let owed := m.totalPosPnl.toNat - l.posPnl.toNat + (booked c l).toNat
  CanPay { m with totalPosPnl := UInt64.ofNat owed }

/-- **1a.** I am covered at the current prices and no gain waits: a call without me keeps every live position. -/
def NobodyTakesWhatIsCovered : Prop := ∀ (dep : Deployment) (dex p : Pubkey) (c c' : Chain) metas sg,
  CallWithout dep dex p c metas sg c' → PortfolioOf c dep.progId dex p →
  NoGainWaits c p → (marginNow c p : Int) ≤ worthNow c p →
  ∀ l ∈ sided c p, (marketAt c l.market).status = STATUS_ACTIVE → contracts l (marketAt c l.market) ≠ 0 →
    ∃ l' ∈ positions c' p, l'.market = l.market ∧ l'.side = l.side ∧ l'.qty = l.qty ∧ l'.factor = l.factor

/-! **1a** is proved (`nobodyTakesWhatIsCovered` in `Proofs/CoveredRows.lean`). **1b** is at the end of this page.

**1c.** What a trade asks of a trader over all markets, unpaid gains included as credit, is the sentence
`MoreNeedsAll` of the trade page (`Audit/Trade.lean`). -/

/-! ## 2. Isolation -/

def marketKeys (c : Chain) (p : Pubkey) : List Pubkey := (positions c p).map (·.market)

/-- **2a.** A call without me that names no market of mine leaves my positions and takes no money. -/
def Untouched : Prop := ∀ (dep : Deployment) (dex p : Pubkey) (c c' : Chain) metas sg,
  CallWithout dep dex p c metas sg c' → PortfolioOf c dep.progId dex p →
  (∀ k ∈ marketKeys c p, ∀ m ∈ metas, m.key ≠ k) →
  positions c' p = positions c p ∧ money c p ≤ money c' p

/-- **2b.** A market's money (pool, cross-margin buffer, fees, bankruptcy buffer) falls only to pay somebody with a
    position in it, or at the request of its cross-margin buffer, bankruptcy buffer or reward key. -/
def PaysOnlyItsOwn : Prop := ∀ (dep : Deployment) (dex k : Pubkey) (c c' : Chain) metas sg,
  Call dep dex c metas sg c' → MarketOf c dep.progId dex k →
  owedBy c' dep.progId dex k < owedBy c dep.progId dex k →
  (∃ m ∈ metas, PortfolioOf c dep.progId dex m.key ∧ k ∈ marketKeys c m.key) ∨
  (marketAt c k).crossMarginBufferAuth ∈ sg ∨ (marketAt c k).bankruptcyBufferAuth ∈ sg ∨
      (marketAt c k).rewardRecipient ∈ sg

/-! ## 4. Safe pools -/

/-- An update of the price of the market at `k`. -/
def UpdatesPrice (k : Pubkey) : TxEntry → Bool
  | .ours metas _ data _ => byteArrayRead data 0 = IxOp.updateOracle ∧ ∃ m ∈ metas, m.key = k
  | _ => false

/-- No side of the market is cut: both factors are one. -/
def Uncut (m : Rec.Market) : Prop := m.factorLong.toNat = FACTOR_ONE ∧ m.factorShort.toNat = FACTOR_ONE

/-- What the positions of `p` in market `k` have won (negative: lost) since each was last settled, at the current index,
not rounded. 0 for an account that is no portfolio of this DEX. -/
def unrounded (c : Chain) (pid dex k p : Pubkey) : Rat :=
  if ¬ PortfolioOf c pid dex p then 0 else (((positions c p).filter (·.market = k)).map fun l =>
  (l.qty.toNat * FACTOR_ONE : Rat) / l.factor.toNat *
    (((index (marketAt c k) l.side).toNat : Int) - l.entryK.toNat : Int) /
      (POS_SCALE.toNat * K_SCALE.toNat * PARTS)).sum

/-- `w` is what all holders together have won (negative: lost) at the price updates of market `k` on the way from `c` to
`c'`. `ps` are all portfolios that hold a position in it on the way. If every contract had a holder, the gains and the
losses of one update would cancel, because both sides count the same contracts. What is left is the short side's
contracts without a holder (`Positions.withoutHolder`) minus the long side's, times what a long contract won. -/
inductive Won (dep : Deployment) (dex k : Pubkey) (ps : List Pubkey) : Chain → List TxEntry → Chain → Rat → Prop where
  | nil (c : Chain) : Won dep dex k ps c [] c 0
  | entry {c c' c'' e es w} (step : EntryStep dep c e c')
      (all : ∀ p, PortfolioOf c dep.progId dex p → (∃ l ∈ positions c p, l.market = k) → p ∈ ps)
      (rest : Won dep dex k ps c' es c'' w) : Won dep dex k ps c (e :: es) c''
        ((if UpdatesPrice k e then
          (ps.map (unrounded c' dep.progId dex k)).sum - (ps.map (unrounded c dep.progId dex k)).sum else 0) + w)
  | reap {c c'' es w} (rest : Won dep dex k ps (reapZeroLamportAccounts c) es c'' w) : Won dep dex k ps c es c'' w
  | time {c c' c'' es w} (slot : c.slot.toNat ≤ c'.slot.toNat) (accts : c'.accts = c.accts)
      (rest : Won dep dex k ps c' es c'' w) : Won dep dex k ps c es c'' w

/-- **Rounding won** in market `k`, on a way that leads from a new chain to `c`. It is 0 in a market that never had a
bankruptcy. -/
def RoundingWon (dep : Deployment) (dex k : Pubkey) (c : Chain) (w : Rat) : Prop :=
  ∃ ps c₀ history, ps.Nodup ∧ StartsNew dep.progId c₀ ∧ Won dep dex k ps c₀ history c w

/-- While there is a market at `k`, no side of it is cut. -/
def Whole (pid dex k : Pubkey) (c : Chain) : Prop := MarketOf c pid dex k → Uncut (marketAt c k)

/-- **The market never had a bankruptcy**: there is a way from a new chain to `c` on which no side of it was ever
    cut. -/
def NeverCut (dep : Deployment) (dex k : Pubkey) (c : Chain) : Prop :=
  ∃ c₀ history, StartsNew dep.progId c₀ ∧
    HistoryPath (fun a e b => EntryStep dep a e b ∧ Whole dep.progId dex k a ∧ Whole dep.progId dex k b) c₀ history c

/-- What a position has lost beyond the money that only it can use: its unpaid gain and its lock. -/
def shortBy (c : Chain) (l : Rec.Leg) : Nat := (-(booked c l)).toNat - l.lockedMm.toNat
def shortIn (c : Chain) (k p : Pubkey) : Nat := (((positions c p).filter (·.market = k)).map (shortBy c)).sum

/-- **What others do never makes your position bigger.** A call without me leaves each of my positions with at most as
    many contracts as before, fraction and all, on the same side. Takeovers, closings and clearings can make it smaller,
    and so can a bankruptcy on my side, which takes the same share from everybody there.
    What rounding can cost in such a call is the next sentence. -/
def NeverBigger : Prop := ∀ (dep : Deployment) (dex p : Pubkey) (c c' : Chain) metas sg,
  CallWithout dep dex p c metas sg c' → PortfolioOf c dep.progId dex p →
  ∀ l' ∈ sided c' p, ∃ l ∈ sided c p, l.market = l'.market ∧ l.side = l'.side ∧
    exactOn l'.side (marketAt c' l'.market) l' ≤ exactOn l.side (marketAt c l.market) l

/-- The fraction of a contract of a position: its exact size beyond its whole contracts. -/
def fraction (c : Chain) (l : Rec.Leg) : Rat :=
  exactOn l.side (marketAt c l.market) l - (contracts l (marketAt c l.market) : Rat)

/-- **A call by others costs your position at most a millionth of a contract**, except that a call which takes all your
    whole contracts, or clears what is under one, drops that rest. Every call that my owner did not sign counts here,
    also a trade of my matcher. A position that stays open on its side keeps its fraction, up to a millionth, unless a
    bankruptcy on that side cuts it in this call.
    WARNING: a matcher portfolio can be traded empty and filled again, once after each bankruptcy on its side, and lose
    the rest, under one contract, each time. The same holds for a takeover, below the margin. -/
def CostsAtMostAMillionth : Prop := ∀ (dep : Deployment) (dex p : Pubkey) (c c' : Chain) metas sg data calls,
  dep.entrypoint = Percolator.Core.program → Sane c dep.progId dex → PortfolioOf c dep.progId dex p →
  (portfolioAt c p).owner ∉ sg → EntryStep dep c (.ours metas sg data calls) c' →
  ∀ l ∈ sided c p, ∀ l' ∈ sided c' p, l'.market = l.market → l'.side = l.side →
    sideFactor l' (marketAt c' l'.market) = sideFactor l (marketAt c l.market) →
    fraction c l - 1 / (PARTS : Rat) ≤ fraction c' l'

/-- **4a.** A bankruptcy buffer falls only by its key, or by no more than the positions in the call have lost beyond
    their own money, each portfolio counted once. Free money and other positions can only make that smaller. The same
    bound holds in the call that resolves a market, if the bankruptcy buffer has a key. Once a market is resolved, such
    a bankruptcy buffer falls only by its key. A bankruptcy buffer without a key goes to the cross-margin buffer or the
    rewards when a resolved market owes no gain any more. -/
def BankruptcyBufferPaysOnlyPriceRisk : Prop := ∀ (dep : Deployment) (dex k : Pubkey) (c c' : Chain) metas sg,
  Call dep dex c metas sg c' → MarketOf c dep.progId dex k → (marketAt c k).bankruptcyBufferAuth ∉ sg →
  (((marketAt c' k).status = STATUS_RESOLVED → (marketAt c k).bankruptcyBufferAuth ≠ Pubkey.zero) →
    (marketAt c k).bankruptcyBuffer.toNat - (marketAt c' k).bankruptcyBuffer.toNat ≤
      ((metas.map (·.key)).eraseDups.map fun p => if PortfolioOf c dep.progId dex p then shortIn c k p else 0).sum) ∧
  ((marketAt c k).status = STATUS_RESOLVED → (marketAt c k).bankruptcyBufferAuth ≠ Pubkey.zero →
    (marketAt c k).bankruptcyBuffer ≤ (marketAt c' k).bankruptcyBuffer)

/-- **4b.** In a market that never had a bankruptcy (`NeverCut`), lent cross-margin buffer is back once every position
    of an active market is settled. Except in a market where one position once lost more than 18 trillion dollars
    (2^64 - 1 units) between two settlings; what is above
    that is dropped, see `resultOf`. -/
def LentCrossMarginBufferComesBack : Prop := ∀ (dep : Deployment) (dex k : Pubkey) (c : Chain),
  ReachedWithLossesInFull dep dex k c → MarketOf c dep.progId dex k → (marketAt c k).status = STATUS_ACTIVE →
  NeverCut dep dex k c →
  (∀ p, PortfolioOf c dep.progId dex p → ∀ l ∈ sided c p, l.market = k →
    l.entryK = index (marketAt c k) l.side) →
  (marketAt c k).crossMarginLent = 0

/-- **4b, after a bankruptcy.** What is still lent once every position of an active market is settled is at most the
    ROUNDING WON. A ROUNDING WON below 0 counts as 0: if the holders won nothing that way, all of it is back. What is
    out
    comes back as the price moves against the holders, as long as no contract without a holder is added. The same
    exception for losses above 18 trillion dollars as in 4b. -/
def LentCrossMarginBufferComesBackUpToRounding : Prop := ∀ (dep : Deployment) (dex k : Pubkey) (c : Chain),
  ReachedWithLossesInFull dep dex k c → MarketOf c dep.progId dex k → (marketAt c k).status = STATUS_ACTIVE →
  (∀ p, PortfolioOf c dep.progId dex p → ∀ l ∈ sided c p, l.market = k →
    l.entryK = index (marketAt c k) l.side) →
  ∀ w, RoundingWon dep dex k c w → ((marketAt c k).crossMarginLent.toNat : Rat) ≤ max w 0

/-- **4c.** A lock shrinks only by its position's own loss, or together with its contracts (a takeover's fee comes
    out of
    the contracts taken). -/
def LockStaysWithUnits : Prop := ∀ (dep : Deployment) (dex p : Pubkey) (c c' : Chain) metas sg,
  Call dep dex c metas sg c' → PortfolioOf c dep.progId dex p →
  ∀ l ∈ sided c p, ∀ l' ∈ sided c' p, l'.market = l.market → l'.side = l.side →
    min ((l.lockedMm.toNat - (-(booked c l)).toNat) * l'.qty.toNat * l.factor.toNat /
        (l.qty.toNat * l'.factor.toNat)) l'.cachedMm.toNat ≤
      l'.lockedMm.toNat

/-- What an update `gap` slots after the last one may move: half of `maxMoveBps` in the very next slot. -/
def limit (m : Rec.Market) (gap : Nat) : Nat :=
  if gap = 1 ∧ 1 < m.maxMoveBps.toNat then m.maxMoveBps.toNat / 2 else m.maxMoveBps.toNat
/-- What these updates may take from a position, from price `p` to price `q`. Update `i` moves the price by at most
    `limits[i]` parts in 10000, and the position loses at most as much, price move and funding together. `loss` is
    the sum, per unit. -/
def Takes : List Nat → Nat → Nat → Nat → Prop
  | [], p, q, loss => q = p ∧ loss = 0
  | e :: es, p, q, loss => ∃ p' now rest, (p' - p) + (p - p') ≤ p * e / 10000 ∧ now ≤ p * e / 10000 ∧
      loss = now + rest ∧ Takes es p' q rest
/-- A position outlasts these updates: whatever the price and the funding do within them, the margin that it needed at
    the start pays what they take and the liquidation fee at the end, rounding included. -/
def Outlasts (m : Rec.Market) (limits : List Nat) : Prop := ∀ p q loss units fee : Nat, Takes limits p q loss →
  fee ≤ units * q / POS_SCALE.toNat * m.liqFeeBps.toNat / 10000 →
  units * loss / POS_SCALE.toNat + fee ≤
    (units * p + POS_SCALE.toNat - 1) / POS_SCALE.toNat * m.mmBps.toNat / 10000
/-- A market's margin covers `slots` slots without anybody acting: the first update in them may move the price fully,
    and then any updates come, each `gap` slots after the one before. -/
def Covers (m : Rec.Market) (slots : Nat) : Prop := ∀ gaps : List Nat, (∀ g ∈ gaps, 0 < g) → gaps.sum < slots →
  Outlasts m (m.maxMoveBps.toNat :: gaps.map (limit m))

/-- A margin covers `slots` slots and not one more: with one slot more there is a price path on which loss and fee
    exceed the margin. -/
def CoversExactly (m : Rec.Market) (slots : Nat) : Prop := Covers m slots ∧ ¬ Covers m (slots + 1)

/-- **4d.** How long a margin lasts. (a) Every market that Op 2 creates outlasts five full price moves (updates with a
    pause between them), and three fifths of its margin covers three moves. (b) A margin covers `slots` slots, with an
    update in every one of them, whenever `slots + 1` half moves, enlarged by the room itself, fit into the room for the
    price that the margin leaves after the fee. (c) With 10% margin and 0.5% fee, a move limit of 0.25 / 0.20 / 0.12 /
    0.08% covers 71 / 89 / 149 / 224 slots. These windows cannot be longer: with one slot more there is a price path
    on which loss and fee exceed the margin. In these numbers funding counts within the limit of an update (`Takes`).
    What trades and takeovers charge between two updates comes on top: at most the funding cap for that time, at a cap
    of 5 bps 0.01 bps of the position a minute. A margin with no room to spare is short by that much. -/
def MarginCoversMoves : Prop := ∀ (m : Rec.Market),
  (MarginRule m → Outlasts m (List.replicate 5 m.maxMoveBps.toNat) ∧
    5 * (10000 + m.maxMoveBps.toNat) ^ 3 ≤ (50000 + 3 * m.mmBps.toNat) * 10000 ^ 2) ∧
  (∀ slots room : Nat, m.maxMoveBps.toNat ≠ 1 →
    (10000 + room) * (10000 + m.liqFeeBps.toNat) ≤ (10000 + m.mmBps.toNat) * 10000 →
    (slots + 1) * m.maxMoveBps.toNat * (10000 + room) ≤ room * 20000 → Covers m slots) ∧
  (m.mmBps = 1000 → m.liqFeeBps = 50 →
    (m.maxMoveBps = 25 → CoversExactly m 71) ∧ (m.maxMoveBps = 20 → CoversExactly m 89) ∧
    (m.maxMoveBps = 12 → CoversExactly m 149) ∧ (m.maxMoveBps = 8 → CoversExactly m 224))

/-- What a market's cross-margin buffer is worth to those who put it in: what lies there, and what it has lent. LENT
    money has already gone to winners. It comes back when their losers pay. -/
def crossMarginTotal (m : Rec.Market) : Nat := m.crossMarginBuffer.toNat + m.crossMarginLent.toNat
/-- Without the cross-margin buffer key, or in a market that has none: until a market is resolved, its cross-margin
    buffer with what it has lent does not fall. Resolving writes off what is still lent, because the losers never paid
    it back. That is the risk whoever funds the cross-margin buffer is paid for. The cross-margin buffer that lies there
    does not fall then either, nor later, if it has a key. Without a key it is nobody's, and goes to the rewards when
    the last gain of the resolved market is claimed. -/
def CrossMarginBufferStays (sg : List Pubkey) (m m' : Rec.Market) : Prop :=
  (m.crossMarginBufferAuth ≠ Pubkey.zero → m.crossMarginBufferAuth ∉ sg) →
  (m'.status ≠ STATUS_RESOLVED → crossMarginTotal m ≤ crossMarginTotal m') ∧
  (m'.status = STATUS_RESOLVED → m.crossMarginBufferAuth ≠ Pubkey.zero →
      m.crossMarginBuffer.toNat ≤ m'.crossMarginBuffer.toNat)

/-- **4e.** That holds in every call. So over every history without the key's signature, as long as the market is not
    resolved, lying and lent cross-margin buffer together do not fall
    (`Proofs.CrossMarginTotal.crossMarginBufferStays_ever`). A history with a resolving in it compares nothing: what was
    still lent is written off there. A market can only be closed with nothing in it. -/
def CrossMarginBufferFallsOnlyByItsKey : Prop := ∀ (dep : Deployment) (dex k : Pubkey) (c c' : Chain) metas sg,
  Call dep dex c metas sg c' → MarketOf c dep.progId dex k → CrossMarginBufferStays sg (marketAt c k) (marketAt c' k)

/-- Between two settlings: the portfolio `p` of the DEX has a position with the market, side, size, factor and
settled index
    of `l`. -/
def Unsettled (c : Chain) (pid dex p : Pubkey) (l : Rec.Leg) : Prop := PortfolioOf c pid dex p ∧ ∃ l' ∈ sided c p,
  l'.market = l.market ∧ l'.side = l.side ∧ l'.qty = l.qty ∧ l'.factor = l.factor ∧ l'.entryK = l.entryK

/-- **4f.** A position that is settled at least once within 1229 price updates never loses more than 2^64 - 1 units
    between two settlings. So the exception in 4b needs a market where nobody refreshed a position for that long. The
    number is for the largest market: 100 billion dollars, moved by 15% in every update, always against the position.
    A price that makes the open contracts worth more is refused, so a rising price does not raise the loss per update.
    With a smaller `maxMoveBps` the number is larger in proportion. -/
def SettledInTimeLosesInFull : Prop := ∀ (dep : Deployment) (dex p : Pubkey) (c c' : Chain) (es : List TxEntry),
  dep.entrypoint = Percolator.Core.program → Reached Percolator.Core.program dep c → PortfolioOf c dep.progId dex p →
  ∀ l ∈ sided c p, l.entryK = index (marketAt c l.market) l.side →
  HistoryPath (fun a e b => EntryStep dep a e b ∧ Unsettled b dep.progId dex p l) c es c' →
  (es.filter (UpdatesPrice l.market)).length ≤ 1229 →
  -(Impl.Settle.most.toNat : Int) ≤ (l.qty.toNat : Int) * moved l (index (marketAt c' l.market) l.side) /
    (POS_SCALE.toNat * K_SCALE.toNat * PARTS)

/-- The paid money of `p` alone pays all losses of `p` at the current prices: no gain elsewhere is needed. -/
def PaysOwnLosses (c : Chain) (p : Pubkey) : Prop :=
  ((positions c p).map (shortBy c)).sum ≤ (portfolioAt c p).capital.toNat

/-- **1d. Every gain becomes cash.** All positions are in active markets that never had a bankruptcy (`NeverCut`), and
    every trader's own paid money covers
    that trader's losses. Then at most two refreshes per trader, in one slot, which nobody has to sign, pay every gain
    in full. After them each trader's cash is all that the trader is worth, over all markets together: gains in one
    market have paid losses and margins in the others. The positions stay.
    Asked of every market where one of them has a position: what it owes its winners and all tokens in the vault
    together are at most 2^64 - 1. Close to 2^64-1 a market caps the gains it books; below that no gain is cut. -/
def EveryGainBecomesCash : Prop := ∀ (dep : Deployment) (c : Chain) (dex : Pubkey) (traders : List Pubkey),
  Reached Percolator.Core.program dep c → DexOf c dep.progId dex →
  let vault := (dexAt c dex).vaultPda
  OnlyItSigns dep vault → tokens c vault < most →
  (∀ k, (c.acctOrEmpty k).data.size ≤ MAX_PERMITTED_DATA_LENGTH) →
  traders.Nodup → (∀ p ∈ traders, PortfolioOf c dep.progId dex p) →
  (∀ p, PortfolioOf c dep.progId dex p → positions c p ≠ [] → p ∈ traders) →
  (∀ p ∈ traders, PaysOwnLosses c p ∧ ∀ l ∈ positions c p, (marketAt c l.market).status = STATUS_ACTIVE ∧
    ReachedWithLossesInFull dep dex l.market c ∧ NeverCut dep dex l.market c ∧ LossesFit c dep.progId dex l.market) →
  (∀ p ∈ traders, ∀ l ∈ positions c p, (marketAt c l.market).totalPosPnl.toNat + tokens c vault ≤ most) →
  ∃ calls c', calls ≤ 2 * traders.length ∧ Exit.Unsigned dep.progId c calls c' ∧ ∀ p ∈ traders,
    UpToDate c' p ∧ (∀ l ∈ positions c' p, l.posPnl = 0) ∧ (money c' p : Int) = worthNow c p ∧
    ∀ l ∈ sided c p, ∃ l' ∈ positions c' p, l'.market = l.market ∧ l'.side = l.side ∧ l'.qty = l.qty ∧ l'.factor =
    l.factor

/-- **1d, after a bankruptcy.** As 1d, in any active market. A market may then stay short by its ROUNDING WON, which
    stays booked. Where the holders won nothing that way, every gain is paid. -/
def EveryGainBecomesCashUpToRounding : Prop := ∀ (dep : Deployment) (c : Chain) (dex : Pubkey) (traders : List Pubkey),
  Reached Percolator.Core.program dep c → DexOf c dep.progId dex →
  let vault := (dexAt c dex).vaultPda
  OnlyItSigns dep vault → tokens c vault < most →
  (∀ k, (c.acctOrEmpty k).data.size ≤ MAX_PERMITTED_DATA_LENGTH) →
  traders.Nodup → (∀ p ∈ traders, PortfolioOf c dep.progId dex p) →
  (∀ p, PortfolioOf c dep.progId dex p → positions c p ≠ [] → p ∈ traders) →
  (∀ p ∈ traders, PaysOwnLosses c p ∧ ∀ l ∈ positions c p, (marketAt c l.market).status = STATUS_ACTIVE ∧
    ReachedWithLossesInFull dep dex l.market c ∧ LossesFit c dep.progId dex l.market) →
  (∀ p ∈ traders, ∀ l ∈ positions c p, (marketAt c l.market).totalPosPnl.toNat + tokens c vault ≤ most) →
  ∃ calls c', calls ≤ 2 * traders.length ∧ Exit.Unsigned dep.progId c calls c' ∧ ∀ p ∈ traders,
    UpToDate c' p ∧ (money c' p + ((positions c' p).map (·.posPnl.toNat)).sum : Int) = worthNow c p ∧
    (∀ l ∈ positions c' p, ∀ w, RoundingWon dep dex l.market c' w →
      ((marketAt c' l.market).totalPosPnl.toNat : Rat) ≤ (marketAt c' l.market).realizedPool.toNat + max w 0 ∧
      (w ≤ 0 → l.posPnl = 0)) ∧
    ∀ l ∈ sided c p, ∃ l' ∈ positions c' p,
      l'.market = l.market ∧ l'.side = l.side ∧ l'.qty = l.qty ∧ l'.factor = l.factor

/-- **4g. Once every portfolio is up to date, no active market that never had a bankruptcy owes a gain.** A
    portfolio is up to date when a refresh
    now would change nothing (`UpToDate`). So when EVERY portfolio of the DEX is, the losers' too, everybody's losses
    are booked, and every gain of an active market has been paid: nobody's profit waits there.
    ASSUMED: a chain that the program can reach (`Reached`), and, as in 4b, no market where one position once lost
    more than 18 trillion dollars (2^64 - 1 units) between two settlings; what is above that is dropped, see
    `resultOf`.
    It says nothing while one portfolio is not up to date, and nothing about markets that wind down or are resolved.
    An example where all premises hold, after a gain was paid with lent cross-margin buffer: `Proofs.Story.shown4g`. -/
def AllUpToDateOwesNoGain : Prop := ∀ (dep : Deployment) (dex : Pubkey) (c : Chain),
  Reached Percolator.Core.program dep c →
  (∀ k, MarketOf c dep.progId dex k → ReachedWithLossesInFull dep dex k c) →
  (∀ p, PortfolioOf c dep.progId dex p → UpToDate c p) →
  ∀ p, PortfolioOf c dep.progId dex p → ∀ l ∈ positions c p,
    (marketAt c l.market).status = STATUS_ACTIVE → NeverCut dep dex l.market c → l.posPnl = 0

/-- **4g, after a bankruptcy.** Once every portfolio is up to date, an active market owes at most what its pool holds
    plus its ROUNDING WON. If the holders won nothing that way, every gain has been paid. Assumptions as in 4g. -/
def AllUpToDateOwesUpToRounding : Prop := ∀ (dep : Deployment) (dex : Pubkey) (c : Chain),
  Reached Percolator.Core.program dep c →
  (∀ k, MarketOf c dep.progId dex k → ReachedWithLossesInFull dep dex k c) →
  (∀ p, PortfolioOf c dep.progId dex p → UpToDate c p) →
  ∀ p, PortfolioOf c dep.progId dex p → ∀ l ∈ positions c p, (marketAt c l.market).status = STATUS_ACTIVE →
    ∀ w, RoundingWon dep dex l.market c w →
      ((marketAt c l.market).totalPosPnl.toNat : Rat) ≤ (marketAt c l.market).realizedPool.toNat + max w 0 ∧
      (w ≤ 0 → l.posPnl = 0)

/-- The bankruptcy buffer's key signs nothing in this history. -/
def KeySignsNothing (key : Pubkey) (es : List TxEntry) : Prop :=
  ∀ metas sg data calls, .ours metas sg data calls ∈ es → key ∉ sg

/-- What the larger side of the market is worth at the mark. -/
def sideValue (m : Rec.Market) : Nat :=
  max m.oiLong.toNat m.oiShort.toNat * m.markPrice.toNat / POS_SCALE.toNat + 1

/-- One step; whenever the market `k` gets a price, its larger side is worth at most `value`. -/
def StepWithin (dep : Deployment) (k : Pubkey) (value : Nat) (a : Chain) (e : TxEntry) (b : Chain) : Prop :=
  EntryStep dep a e b ∧ (UpdatesPrice k e → sideValue (marketAt a k) ≤ value)

/-- The most that one price update takes from a side that is worth `value`. -/
def oneStep (value : Nat) (m : Rec.Market) : Nat := value * m.maxMoveBps.toNat / 10000 + 1
/-- The most that funding takes from a side that is worth `value`, from the last charge of `m` to the time `latest`: the
largest premium (the funding cap, at most `maxMoveBps`) for that time. -/
def fundingFor (value : Nat) (m : Rec.Market) (latest : Nat) : Nat :=
  value * Funding.top m * (latest - m.premiumTime.toNat) / (PREM_FULL.toNat * SECONDS_PER_8H.toNat) + 1

/-- **4h. Each price update costs the bankruptcy buffer at most one step, and funding costs it at most the cap for the
    time that passed.** Start where no position of the market owes
    more than its unpaid gain and locked money: for example right after every position was refreshed, or in a new
    market. From there, whatever anybody does or leaves undone, the bankruptcy buffer pays at most, per price update,
    `maxMoveBps` of what the larger side is worth at the mark, plus one smallest unit per instruction, and over the
    whole history the funding cap on that worth for the time that the clock moved on. Funding that a price update
    charges is part of its step; the funding term is for what trades and takeovers charge between updates. With $1M a
    side and a cap of 5 bps that is at most about $1 a minute. A market takes one update per slot. So with $1M a side
    at the mark and 5 bps, an update costs the bankruptcy buffer at most $500, and $10,000 in it last about 20
    updates.
    `value` is a bound on the larger side at every step of the history.
    What a keeper saves the bankruptcy buffer is 4i.
    ASSUMED: the bankruptcy buffer's key signs nothing, and the market is not resolved.
    An example where all premises hold, with a price update: `Proofs.Story.shown4h`. -/
def OneStepPerUpdate : Prop :=
  ∀ (dep : Deployment) (dex k : Pubkey) (c c' : Chain) (es : List TxEntry) (value latest : Nat),
  Reached Percolator.Core.program dep c → MarketOf c dep.progId dex k →
  (∀ p, PortfolioOf c dep.progId dex p → shortIn c k p = 0) →
  let m := marketAt c k
  HistoryPath (fun a e b => StepWithin dep k value a e b ∧ a.unixTimestamp.toNat ≤ latest ∧
      sideValue (marketAt a k) ≤ value) c es c' →
  KeySignsNothing m.bankruptcyBufferAuth es →
  MarketOf c' dep.progId dex k → (marketAt c' k).marketId = m.marketId → (marketAt c' k).status ≠ STATUS_RESOLVED →
  m.bankruptcyBuffer.toNat ≤ (marketAt c' k).bankruptcyBuffer.toNat + (es.filter (UpdatesPrice k)).length * oneStep
      value m + es.length +
      fundingFor value m latest

/-- A margin pays for `n` updates: `n` full moves of the price, each on top of the one before, take at most the
maintenance margin. With 2.5% margin and moves of at most 0.05%, that is 49 updates. -/
def MarginPays (m : Rec.Market) (n : Nat) : Prop :=
  10000 * (10000 + m.maxMoveBps.toNat) ^ n ≤ (10000 + m.mmBps.toNat) * 10000 ^ n
/-- The same, and also the funding of `seconds` at the largest premium. -/
def MarginPaysWithFunding (m : Rec.Market) (n seconds : Nat) : Prop :=
  let whole := PREM_FULL.toNat * SECONDS_PER_8H.toNat
  10000 * (10000 + m.maxMoveBps.toNat) ^ n * (whole + Funding.top m * seconds) ≤
    (10000 + m.mmBps.toNat) * 10000 ^ n * whole

/-- Every position of the market is settled, and its lock is full. -/
def LocksFull (c : Chain) (pid dex k : Pubkey) : Prop := ∀ p, PortfolioOf c pid dex p →
  ∀ l ∈ sided c p, l.market = k → l.entryK = index (marketAt c k) l.side ∧ mm l (marketAt c k) ≤ l.lockedMm.toNat

/-- **4i. The first updates after a keeper's visit cost the bankruptcy buffer nothing.** A keeper refreshed everybody
    and took over every position whose lock was not full, so all locks are full. `quick` is what happens next: at most
    `free` price updates, as many as a margin pays for, and no side of the market is cut before any of its steps. `late`
    is all that happens after that, whatever it is. Then only the updates in `late` can cost the bankruptcy buffer
    something, each at most one step as in 4h. Rounding can add eight of the smallest units for each instruction.
    For who creates a market: after a visit, keepers have this many updates to come back before the bankruptcy buffer
    can lose, apart from the rounding. With 2.5% margin and moves of at most 0.05% that is 49, so at least 49 slots.
    Funding counts too: what an update charges is within its `maxMoveBps`, and what trades and takeovers charge between
    updates is at most the funding cap for the time that passed. So the keepers' updates are free only as far as the
    margin pays for them and for that funding (`MarginPaysWithFunding`): a little less than the 49 above.
    If a side is cut early, `quick` ends there, and all later updates count as late.
    ASSUMED: as in 4h, the bankruptcy buffer's key signs nothing, and the market is not resolved.
    An example where all premises hold, with a price update: `Proofs.Story.shown4i`. -/
def AQuickKeeperSavesTheBankruptcyBuffer : Prop :=
  ∀ (dep : Deployment) (dex k : Pubkey) (c c₁ c' : Chain) (quick late : List TxEntry) (free value latest : Nat),
  Reached Percolator.Core.program dep c → MarketOf c dep.progId dex k → LocksFull c dep.progId dex k →
  let m := marketAt c k
  let updates (es : List TxEntry) := (es.filter (UpdatesPrice k)).length
  MarginPaysWithFunding m free (latest - m.premiumTime.toNat) →
  HistoryPath (fun a e b => StepWithin dep k value a e b ∧ Uncut (marketAt a k) ∧ a.unixTimestamp.toNat ≤ latest ∧
      sideValue (marketAt a k) ≤ value)
    c quick c₁ → updates quick ≤ free →
  HistoryPath (fun a e b => StepWithin dep k value a e b ∧ a.unixTimestamp.toNat ≤ latest ∧
      sideValue (marketAt a k) ≤ value) c₁ late c' →
  KeySignsNothing m.bankruptcyBufferAuth (quick ++ late) →
  MarketOf c' dep.progId dex k → (marketAt c' k).marketId = m.marketId → (marketAt c' k).status ≠ STATUS_RESOLVED →
  m.bankruptcyBuffer.toNat ≤ (marketAt c' k).bankruptcyBuffer.toNat + updates late * oneStep value m + 8 * (quick ++
      late).length + fundingFor value m latest

open Classical in
/-- What the positions of `p` add to the money or take from it, with every result booked at the current prices. A gain
counts only in an active market with a young price, a loss always. -/
noncomputable def resultsThatCount (c : Chain) (p : Pubkey) : Int := ((positions c p).map fun l =>
  if booked c l < 0 ∨ ((marketAt c l.market).status = STATUS_ACTIVE ∧ Young c (marketAt c l.market))
  then booked c l else 0).sum

/-- What pays for the position `l` of `p`: its lock, its own result, and the free money that the losses of the other
positions leave. Negative if that is not enough for its loss. -/
def ownMoney (c : Chain) (p : Pubkey) (l : Rec.Leg) : Int :=
  (portfolioAt c p).capital.toNat - (((positions c p).map (shortBy c)).sum - shortBy c l : Nat) + l.lockedMm.toNat +
    booked c l

/-- 1 for the long side, -1 for the short side: above 0, what is owed in funding is paid by the longs. -/
def sideSign (side : UInt8) : Int := if side = SIDE_LONG then 1 else -1
/-- What funding has taken from one contract of this side, in index units (10,000 are one unit of price), plus a
    number that stays the same all the market's life: only the change from one time to a later one says something. Below
    0 it has given. While no side is cut, the index of a side moves with the price and with funding only (`Cranks`,
    `Price.gain`), so this is the price minus the index. -/
def fundingTaken (m : Rec.Market) (side : UInt8) : Int :=
  sideSign side * (K_SCALE.toNat * m.markPrice.toNat : Nat) - (index m side).toNat
/-- **4j. Funding has a ceiling.** Over any history, with whatever trades and however many or few price updates: what
    funding takes from a contract is at most the highest price of that time, times the largest premium (`Funding.top`:
    the smaller of the funding cap and `maxMoveBps`) for every second that the clock moved on, plus the remainder
    that was owed at the start (less than one step of the
    index at the price then). `latest` is any time that the clock showed no time above, from `c` to `c'`.
    This is about what funding takes through the index. What a position is charged when it is settled is rounded to the
    smallest units of money, which this sentence does not count.
    ASSUMED: no side is cut. After a bankruptcy has cut one, an index there moves by less than a full step for each
    written contract (`Cranks`, `Price.exact`), and this sentence says nothing about the market any more. -/
def FundingUnderTheCap : Prop := ∀ (dep : Deployment) (dex k : Pubkey) (c c' : Chain) (es : List TxEntry)
  (highest latest : Nat) (side : UInt8), Reached Percolator.Core.program dep c → MarketOf c dep.progId dex k →
  HistoryPath (fun a e b => EntryStep dep a e b ∧ Uncut (marketAt a k) ∧ (marketAt a k).markPrice.toNat ≤ highest ∧
      a.unixTimestamp.toNat ≤ latest) c es c' →
  MarketOf c' dep.progId dex k → (marketAt c' k).marketId = (marketAt c k).marketId →
  (fundingTaken (marketAt c' k) side - fundingTaken (marketAt c k) side) * (Cranks.Price.perUnit : Int) ≤
    highest * ((Funding.owed (marketAt c k)).natAbs +
      Funding.top (marketAt c k) * (latest - (marketAt c k).premiumTime.toNat) : Nat)

/-- The positions of `p` in market `k` that are worth a contract: their side and their written size. -/
def held (c : Chain) (p k : Pubkey) : List (UInt8 × UInt64) :=
  ((sided c p).filter fun l => l.market = k ∧ contracts l (marketAt c k) ≠ 0).map fun l => (l.side, l.qty)

/-- **4k. You pay funding only for the time you hold the position.** Every successful step that changes what somebody
    holds in an active market has first charged what had added up until then: afterwards the market owes less than
    one step of the index, and it counts from the time of the step on. So what a position pays from then on added up
    while it was held, but for that remainder.
    What does not fit into one price step is dropped, not kept for later (`Funding.Charged`). -/
def NothingOldIsOwed : Prop := ∀ (dep : Deployment) (dex k p : Pubkey) (c c' : Chain) (e : TxEntry),
  Reached Percolator.Core.program dep c → EntryStep dep c e c' → MarketOf c dep.progId dex k →
  MarketOf c' dep.progId dex k → (marketAt c' k).status = STATUS_ACTIVE → held c p k ≠ held c' p k →
  (Funding.owed (marketAt c' k)).natAbs * (marketAt c' k).markPrice.toNat < Funding.perUnit ∧
  c.unixTimestamp ≤ (marketAt c' k).premiumTime ∧
  -- the index moved by what was charged, and every position of `p` there is booked at the index after the charge
  (∃ ch, Funding.Charged (marketAt c k) ch c.unixTimestamp ∧
    (marketAt c' k).kLong = ch.kLong ∧ (marketAt c' k).kShort = ch.kShort) ∧
  ∀ l ∈ sided c' p, l.market = k → l.entryK = index (marketAt c' k) l.side

/-- **1b.** A call without me succeeds, and my paid money with the results that count covers all my maintenance
    margins. Then each position of mine that holds contracts in an active market is still there
    afterwards, or what paid for it before the call was less than three fifths of its margin. Proved: `coveredByGains`
    in `Proofs/CoveredByGains.lean`;
    example: `premises` in `Proofs/CoveredByGains.lean`; there paid money alone covers the margins. -/
def CoveredByGains : Prop := ∀ (dep : Deployment) (dex p : Pubkey) (c c' : Chain) metas sg,
  CallWithout dep dex p c metas sg c' → PortfolioOf c dep.progId dex p →
  (marginNow c p : Int) ≤ money c p + resultsThatCount c p →
  ∀ l ∈ sided c p, (marketAt c l.market).status = STATUS_ACTIVE → contracts l (marketAt c l.market) ≠ 0 →
    (∃ l' ∈ positions c' p, l'.market = l.market ∧ l'.side = l.side ∧ l'.qty = l.qty ∧ l'.factor = l.factor) ∨
    ownMoney c p l * 5 < mm l (marketAt c l.market) * 3

end Percolator.Core.Audit.Headline
