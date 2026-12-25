/-!
# What a keeper can and cannot decide (DRAFT, no proofs)

A keeper is anybody who sends a call that nobody else has to sign for. This page is about all such calls, in all
programs. The names in brackets are sentences of the other pages; they are proved there.

## The calls

Core: refresh a portfolio (10), close a broken position (12), clear a dead position (13), start a wind-down (14),
resolve a market (16), pay out a resolved gain (17), close a finished market (26), take over a position (15: the taker
signs, the loser does not). Price oracles: record a feed, crank a price. Reward auction: start an epoch, settle it.
Governance: finalize, veto, close a proposal. Incentives: apply a passed proposal, apply a veto, open a pool.
Order book: move the watermark of a trailing order. Prop AMM: ask for a quote (a trade asks again and reads only its
own answer). Anybody may also pay their own money into any portfolio or market, and open an insurance or buffer pool.

## The promise

**What a keeper chooses does not decide who is paid, how much, or to which account.** Each of these calls reads that
from the accounts of the programs. The exceptions below are all there are. No sentence here is new: each is on the page
of its call, which the names in brackets give as examples.

1. **Who calls does not matter,** except for what C pays the caller, and who pays the rent of a new account.
   (`Portfolio.OnlyTheStateDecides`, and the `Allowed` of each call. Anybody else can send the same call, but the first
   one counts.)
2. **A call changes only the accounts that it is about.** (`Portfolio.OnlyTheseAccounts`,
   `SettleEpoch.NothingElseChanges`, `Finalize.Effect`, and so on.)
3. **Doing it twice at once does nothing more.** A portfolio that is up to date stays as it is, a market takes one
   price in a slot, a resolved gain is paid once, an epoch is settled once, a proposal applies once.

## The exceptions

**A. When.** A call takes the prices, the slot and the accounts as they are when it lands. Whoever lands first
decides that moment, also between two of your own transactions.
* Anybody can close a broke position at a dip (12). It would have lived if nobody had called, and a later price does
  not bring it back.
* A refresh at a dip takes the loss out of your money and lock then. What comes back later is a gain like any other,
  which the market may not be able to pay. So an extra refresh is not always harmless.
* When a price is older than the market allows, anybody may start the wind-down, and the oracle's price may still
  come. The first of the two counts, and a wind-down cannot be undone.
* A price crank moves the price by a limited step, so more cranks reach the feed's price sooner. A keeper can also
  trade before or after a crank, in one transaction.
* A recorder picks which publications the price average sees. (Accepted risk, `AdapterRecord`.)
* An auction epoch holds what has accrued when it is started, and ends a fixed number of slots later.
* A trailing order remembers only prices that somebody showed to it.
* A stranger's payment into your portfolio can end a takeover.
* A proposal is counted against the coin supply at the moment of the call. A veto of a pending change works only
  before the change takes force. An epoch for which nobody opens a pool mints no reward.

**B. Which first, when there is not enough for all.**
* A market that cannot pay every gain pays in the order of the refreshes. Who is refreshed early gets more, and if the
  market resolves short, the others may get less for good. (`Headline`, "WHAT IS LEFT".)
* Not said on any other page: passed incentive proposals that need more weight, or more places for targets, than
  are left apply first come, first served. The keeper picks which of them gets the room.
* Of two passed proposals for the same rate or weight, applying the newer one first ends the older one. Applying
  the older one first can put it in force for some epochs. (`ApplyRate.Allowed`)

**C. What the keeper is paid.** Only two things.
* The fee of a takeover, out of the lock of the position that is taken over (`Takeover.TheFee`). The taker chooses
  whom to take over, which of their positions, and how many contracts up to what is needed. So the taker chooses which
  position of a hedge the loser loses. Pieces cost no more fee (`Takeover.PiecesCostNoMore`).
* The rent of a governance proposal that failed or was a veto, to whoever closes it (`CloseProposal.Effect`).

No other call pays for being sent. But a keeper who is also a trader has B for itself. And the order of refreshes
can decide whether a takeover is possible at all: refreshing the losers of your winning market first protects you
(`Takeover.CanBeTaken`, WARNING). So a taker's order of calls can make the taker's own fee.

**D. Rounding.** A refresh after a new price rounds against the holder, by less than 0.000001 for each position
(`Portfolio.BooksOnlyTheResults`). More refreshes round more often: at one new price in every slot, up to about
0.2 USDC for each position in a day. It stays in the market: the caller is not paid it, but winners and insurance of
a market that is short are helped by it.

## What this page does not say

* That the order of two keeper calls never matters: see A and B. A winner who is refreshed before the losers gets
  the rest only when somebody refreshes the winner again after them.
* Anything about a matcher or an outside program that a user chose. It can trade within that user's limits.
