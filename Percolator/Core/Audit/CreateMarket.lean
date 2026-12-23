import LeanSVM.Verify.PromiseSyntax
import Percolator.Core.Impl.CreateMarket
import Percolator.Core.Audit.Positions

/-!
# Core Op 2 `CreateMarket`

Anybody can create a market in a dex, with rules that then never change. Nobody has to agree.
Accounts: dex (writable), market (writable, signs), mint, price key. Data: `Terms`, 209 bytes.
The market account exists already: it belongs to this program, has the size of a market, and its first four bytes are
0, which no record of this program has. Whatever stood in the rest before, sentence 2 says every byte after the call. It
signs, so nobody else can use the account that you prepared.
-/
set_option autoImplicit false

namespace Percolator.Core.Audit

/-- The maintenance margin covers five price moves, each by the largest step, and then the fee of a takeover. What a
    position outlasts because of it: sentence 4d in `Audit/Headline.lean`. -/
def MarginRule (m : Rec.Market) : Prop :=
  let swing := 5 * m.maxMoveBps.toNat + (m.maxMoveBps.toNat * m.maxMoveBps.toNat * 12 + 9999) / 10000
  m.maxMoveBps.toNat ≤ 1500 ∧ swing + (m.liqFeeBps.toNat + (m.liqFeeBps.toNat * swing + 9999) / 10000) ≤ m.mmBps.toNat

end Percolator.Core.Audit

namespace Percolator.Core.Audit.CreateMarket
open LeanSVM LeanSVM.Verify Percolator Percolator.Core

open Percolator.Core.Impl.CreateMarket

svm_call Call accounts Create entry createEntry opcode IxOp.createMarket
  records dex : Rec.Dex, market : Rec.Market
/-- What the creator asks for, one field after the other. A key of 32 zero bytes means "nobody". -/
def Call.terms (d : Call) : Terms where
  imBps := byteArrayReadU64 d.ix 1
  mmBps := byteArrayReadU64 d.ix 9
  liqFeeBps := byteArrayReadU64 d.ix 17
  tradeFeeBps := byteArrayReadU64 d.ix 25
  maxMoveBps := byteArrayReadU64 d.ix 33
  maxOi := byteArrayReadU64 d.ix 41
  maxStaleness := byteArrayReadU64 d.ix 49
  minMm := byteArrayReadU64 d.ix 57
  fundingCfg := byteArrayReadU64 d.ix 65
  maxFrontBps := byteArrayReadU64 d.ix 73
  rewardRecipient := byteArrayReadPubkey d.ix 81
  insuranceAuth := byteArrayReadPubkey d.ix 113
  bufferAuth := byteArrayReadPubkey d.ix 145
  rentTo := byteArrayReadPubkey d.ix 177

/-! ### When it works -/

/-- Five price moves in a row, each by the largest step, change the value of a position by at most this (in parts of
    10,000, rounded up). Funding is part of a step. -/
def fiveMoves (t : Terms) : Nat := 5 * t.maxMoveBps.toNat + divUp (12 * t.maxMoveBps.toNat ^ 2) 10000

/-- The rules of the market are sound. Every limit is here, none is somewhere else. -/
def Sound (t : Terms) : Prop :=
  -- the maintenance margin covers five moves and then the fee of a takeover, see sentence 3
  fiveMoves t + t.liqFeeBps.toNat + divUp (t.liqFeeBps.toNat * fiveMoves t) 10000 ≤ t.mmBps.toNat ∧
  -- a new position is not taken over after one move
  t.mmBps.toNat + t.maxMoveBps.toNat ≤ t.imBps.toNat ∧ t.imBps ≤ 10000 ∧
  -- the price can move, at most by 15% in one update
  1 ≤ t.maxMoveBps ∧ t.maxMoveBps ≤ 1500 ∧
  1 ≤ t.maxStaleness ∧ t.maxStaleness ≤ MAX_STALENESS ∧
  0 < t.minMm ∧ t.minMm ≤ MAX_MKT_NOTIONAL ∧
  0 < t.maxOi ∧ t.maxOi ≤ MAX_OI ∧
  t.tradeFeeBps ≤ 1000 ∧ t.maxFrontBps ≤ 10000 ∧
  -- no funding, or between 0.01% and 10% in eight hours
  (t.fundingCfg = 0 ∨ (let most := (t.fundingCfg >>> 32) &&& 0xFFFF; 1 ≤ most ∧ most ≤ MAX_FUND_8H_BPS)) ∧
  -- somebody receives the trading fees, and somebody receives what is left when the market ends
  (t.tradeFeeBps = 0 ∨ t.rewardRecipient ≠ Pubkey.zero) ∧
  (t.insuranceAuth ≠ Pubkey.zero ∨ t.rewardRecipient ≠ Pubkey.zero) ∧
  -- somebody gets the SOL of the market account back
  t.rentTo ≠ Pubkey.zero

def Call.Allowed (d : Call) : Prop :=
  d.metas.length = Create.count ∧ d.Distinct ∧ d.ix.size = 209 ∧
  d.dex.writable ∧ d.market.writable ∧ d.market.signed ∧
  IsRecord d.dex.old d.pid Rec.Dex.size Rec.Dex.marker ∧ d.mint.key = d.dex.before.quoteMint ∧
  -- the market account is this program's and was never used: every record starts with four bytes that are not 0
  IsRecord d.market.old d.pid Rec.Market.size 0 ∧
  -- the dex still has a number to give, and it is not 0
  0 < d.dex.before.nextMarketId ∧ d.dex.before.nextMarketId.toNat + 1 < 2 ^ 64 ∧
  Sound d.terms

/-- 1. Exactly these calls succeed. No other program is called, so nothing else can stop it. -/
def Works : Prop := (∀ d : Call, d.ok ↔ d.Allowed) ∧ Call.ExactlyThisManyAccounts

/-! ### What it does -/

/-- 2. The new market is exactly what you asked for, with the next number of the dex. Every field is listed here; the
    others are 0, the price too. -/
def ExactlyAsAsked : Prop := ∀ d : Call, d.ok → d.market.OnlyDataChanges ∧
  IsRecord d.market.new d.pid Rec.Market.size Rec.Market.marker ∧
  d.market.after = { Rec.Market.readBytes ByteArray.empty with
    status := STATUS_ACTIVE, marketId := d.dex.before.nextMarketId, dex := d.dex.key, oracleAuth := d.oracle.key
    lastOracleSlot := d.c.slot, maxStaleness := d.terms.maxStaleness, rentTo := d.terms.rentTo
    imBps := d.terms.imBps, mmBps := d.terms.mmBps, liqFeeBps := d.terms.liqFeeBps
    tradeFeeBps := d.terms.tradeFeeBps, maxMoveBps := d.terms.maxMoveBps, maxOi := d.terms.maxOi
    minMm := d.terms.minMm, fundingCfg := d.terms.fundingCfg, maxFrontBps := d.terms.maxFrontBps.toUInt16
    rewardRecipient := d.terms.rewardRecipient, insuranceAuth := d.terms.insuranceAuth
    bufferAuth := d.terms.bufferAuth
    -- nothing has moved yet
    kLong := K_ZERO, kShort := K_ZERO, premiumEwma := PREM_ZERO }

/-- 3. **The maintenance margin covers five price moves in a row, each by the largest step, and then the fee of a
    takeover. Three fifths of it cover three moves.** Funding is inside a step: one update cannot do more than one step
    with both together. A position can be taken over once its lock is not full if nobody's gains are unpaid: then
    keepers have five updates. A trader with unpaid gains elsewhere can be taken over only below three fifths: then
    three. -/
def MarginCoversFiveMoves : Prop := ∀ d : Call, d.ok → let m := d.market.after
  MarginRule m ∧
  (10000 + m.maxMoveBps.toNat) ^ 5 * (10000 + m.liqFeeBps.toNat) ≤ 10000 ^ 5 * (10000 + m.mmBps.toNat) ∧
  5 * (10000 + m.maxMoveBps.toNat) ^ 3 ≤ 10000 ^ 2 * (5 * 10000 + 3 * m.mmBps.toNat)

/-- 4. A new market has no price, and nobody has a position in it. `lastOracleSlot` is the slot of its creation, so
    nobody can wind it down at once, and anybody can if no price comes for `maxStaleness` slots. The oracle can give the
    first price from the next slot on (Op 4), not in the same transaction. Until then the market never counts as one
    with a young price (`Young`); that a trade needs one is a promise of Trade. No step limits the first price. -/
def NoPriceYet : Prop := ∀ d : Call, d.ok → let m := d.market.after
  m.markPrice = 0 ∧ m.lastOracleSlot = d.c.slot ∧ m.activeLegs = 0 ∧ m.oiLong = 0 ∧ m.oiShort = 0 ∧
  ∀ c, ¬ Positions.Young c m

/-- 5. The dex counts on by one. Nothing else in the dex changes, and no other account does. -/
def NothingElseChanges : Prop := ∀ d : Call, d.ok → d.OnlyChanges [d.dex.key, d.market.key] ∧ d.calls = [] ∧
  d.dex.OnlyDataChanges ∧ d.dex.after = { d.dex.before with nextMarketId := d.dex.before.nextMarketId + 1 }

/-- 6. Two markets created in one dex never have the same number, and none has 0, if nothing turned the counter of the
    dex back in between. That nothing does is a sentence about the whole program. -/
def NumbersNeverRepeat : Prop := ∀ first second : Call, first.ok → second.ok → first.dex.key = second.dex.key →
  first.dex.after.nextMarketId ≤ second.dex.before.nextMarketId →
  0 < first.market.after.marketId ∧ first.market.after.marketId < second.market.after.marketId

/-- 7. What is always true in a dex stays true, in this dex and in every other. -/
def KeepsSane : Prop := ∀ d : Call, d.ok → ∀ dex, Positions.Sane d.c d.pid dex → Positions.Sane d.after d.pid dex

/-- 8. The new market owes nothing and holds nothing, so every dex is as well backed as before. -/
def TheMoneyIsThere : Prop := ∀ d : Call, d.ok → ∀ dex vault, vault ≠ d.market.key →
  MoneyBooked d.pid dex vault [d.market.key] d.c d.after

/-- 9. An example that must exist. -/
def Example : Prop := ∃ d : Call, d.ok

/-!
### Before you use somebody's market

These are choices of the creator, and the program does not judge them:
- The price key decides the price. Nobody checks that it can work, and nothing limits its
  first price. `EwmaOracle` serves only a market with `maxMoveBps` of at least 2, funding, and a trading fee that is
  high enough for it.
- The insurance key and the buffer key can take that money out completely at any time, also while positions are open. A
  pool with a waiting time does not protect against a run: who asked early can leave just before a loss.
  Without a buffer, the next bankrupt position that is closed puts the market into wind-down.
- `maxStaleness`: for this long the last price counts, for trades, takeovers and withdrawals, and nobody can wind the
  market down. A long one also lets somebody who holds both sides keep a gain at the buffer's expense.
  After a long silence the price returns in steps of at most `maxMoveBps`. Until it has caught up, trades and takeovers
  happen at a price that is behind the real one. Funding is charged for at most 80 hours of a silence.
- `maxMoveBps` against `mmBps`: the faster the price may move compared with the margin, the less time there is to take
  a position over before it is broke.
- `minMm` is the smallest margin of a position. A large one keeps small traders and small liquidators out.
-/
def Promises : Prop := Works ∧ ExactlyAsAsked ∧ MarginCoversFiveMoves ∧ NoPriceYet ∧ NothingElseChanges ∧
  NumbersNeverRepeat ∧ KeepsSane ∧ TheMoneyIsThere ∧ Example

end Percolator.Core.Audit.CreateMarket
