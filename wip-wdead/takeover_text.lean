import Percolator.Core.Impl.PortfolioProgram
import Percolator.Core.Impl.Takeover
import Percolator.Core.Audit.TradeWords
import LeanSVM.Verify.PromiseSyntax
import LeanSVM.Verify.TransactionHandlerTransfer
/-! # Takeover (Op 15)
DRAFT, nothing is proved about the call yet.

Whoever finds a position whose lock is not full may take over a part of it, or all of it, at the last price, and gets a
fee out of that lock. A takeover settles nothing: both portfolios are up to date before, so the two refreshes and the
takeover go into one transaction.
Accounts: dex, loser, taker, the taker's owner (signs), then every market in which one of the two has a position, in
ascending market number. Data: `[15]`, then for each passed market 8 bytes: 0 in all but one, and there the contracts
asked for. Exactly one market may have a number that is not 0. Nobody gets more than needed: for everything needed, ask
for the largest number.

WHO TAKES OVER MUST NOT HOLD THE OPPOSITE SIDE IN THIS MARKET. Use a portfolio without that position.
A position worth less than one contract cannot be taken over. Anybody closes it with ClearDeadLeg (Op 13), which needs
nothing else from it (sentence 6 there). A position whose owner is broke is closed by Op 12.

There is one predicate `Allowed`: every successful call meets it (1), and a call that meets it succeeds if the taker has
the money (2). Then what the call does. -/
set_option autoImplicit false
namespace Percolator.Core.Audit.TakeoverText
open LeanSVM LeanSVM.Verify LeanSVM.Verify.ConstructiveChainAuto Percolator Percolator.Core Percolator.Core.Impl
open Percolator.Core.Audit Percolator.Core.Audit.Positions
open Percolator.Core.Audit.TradeText (onSide openIn position)

accounts Accounts := dex, loser, taker, owner
-- TODO: the entry of Core's table.
svm_call Call accounts Accounts entry PortfolioProgram.Program.entry opcode 15
  records dex : Rec.Dex, loser : Rec.Portfolio, taker : Rec.Portfolio passed markets : Rec.Market

instance (c : Chain) (m : Rec.Market) : Decidable (Young c m) := by
  unfold Young
  infer_instance

namespace Call
variable (r : Call)
/-- The passed markets with what is asked there, without the zeros. An allowed call has exactly one. -/
def asked : List (Pubkey × Nat) := (r.markets.zipIdx.map fun (m, i) =>
  (m.key, (byteArrayReadU64 r.ix (1 + 8 * i)).toNat)).filter (·.2 ≠ 0)
def market : Pubkey := (r.asked.map (·.1)).headD Pubkey.zero
def asks : Nat := (r.asked.map (·.2)).headD 0
def m : Rec.Market := marketAt r.c r.market
def m' : Rec.Market := marketAt r.after r.market
/-- The position of a portfolio in this market, empty if it has none. -/
def at_ (c : Chain) (p : Pubkey) : Rec.Leg := ((positions c p).find? (·.market = r.market)).getD noPosition
def x : Rec.Leg := r.at_ r.c r.loser.key
def x' : Rec.Leg := r.at_ r.after r.loser.key
def y : Rec.Leg := r.at_ r.c r.taker.key
def y' : Rec.Leg := r.at_ r.after r.taker.key
/-- Contracts of the position before, and how many units of it are gone. -/
def held : Nat := contracts r.x r.m
def gone : Nat := r.x.rawBasis.toNat - r.x'.rawBasis.toNat
/-- Money that its lock lacks. -/
def lacks (l : Rec.Leg) : Nat := l.cachedMm.toNat - l.lockedMm.toNat
def cash (h : Rec.Portfolio) : Nat := h.capital.toNat + h.totalLockedMm.toNat
def Happened : Prop := r.ok ∧ Sane r.c r.pid r.dex.key

/-! How much is taken. The two numbers come from the program's own calculation. -/

def terms : TradeStep.Terms := {
  mark := r.m.markPrice, imBps := r.m.imBps, mmBps := r.m.mmBps, minMargin := r.m.minMm, lendBps := 0, active := true
  feeBps := 0, maxContracts := 0, maxMoveBps := 0, premium := false }
def side : Settle.Side := ⟨0, sideContracts r.x r.m, sideUnits r.x r.m⟩
def number (n : Query.Scalar UInt64) : Nat := match n.eval with
  | .ok n => n.toNat
  | .error _ => most
/-- **The smallest piece.** The market's settings say what it is worth in dollars. -/
def smallest : Nat := number (Takeover.smallestPiece r.terms r.m.liqFeeBps r.side)
/-- The contracts that fill the lock and pay the fee: what the lock lacks and the rounding, divided by the
    `mmBps - liqFeeBps` that each dollar taken brings. -/
def enough : Nat := number (Takeover.enoughFor r.terms r.m.liqFeeBps r.side (r.x.cachedMm - r.x.lockedMm))
/-- **What is needed**: enough, but not less than the smallest piece; the whole position if no more than that is
    left. -/
def needed : Nat := let n := max r.smallest r.enough; if r.held - n ≤ r.smallest then r.held else n
/-- **What is taken**: what the taker asks for, but never more than needed. -/
def qty : Nat := min r.asks r.needed

/-- An unpaid gain counts here if its market is active and has a young price. -/
def gains (ls : List Rec.Leg) : Nat := (ls.map fun l =>
  let m := marketAt r.c l.market; if m.status = STATUS_ACTIVE ∧ Young r.c m then l.posPnl.toNat else 0).sum

/-! ## When it works -/

/-- The accounts: exactly the four and all markets of both portfolios. The markets have to be writable only because the
    framework asks it; just one of them is written. -/
def TheseAccounts : Prop :=
  r.metas.length = Accounts.count + r.markets.length ∧ r.Distinct ∧
  r.loser.writable ∧ r.taker.writable ∧ (∀ m ∈ r.markets, m.writable) ∧
  DexOf r.c r.pid r.dex.key ∧
  PortfolioOf r.c r.pid r.dex.key r.loser.key ∧ PortfolioOf r.c r.pid r.dex.key r.taker.key ∧
  (∀ k ∈ r.markets.map (·.key), MarketOf r.c r.pid r.dex.key k) ∧
  (r.markets.map (·.before.marketId.toNat)).Pairwise (· < ·) ∧
  ∀ k, k ∈ r.markets.map (·.key) ↔ ∃ p ∈ [r.loser.key, r.taker.key], ∃ l ∈ positions r.c p, l.market = k

/-- Who can be taken over: the lock of this position is not full, and one of these two holds.
    - All your money and all your unpaid gains, in full, in active markets with a young price, are less than your
      maintenance margins together.
    - Your free money, this position's lock and its own unpaid gain are less than three fifths of its margin.
    Opening counts only what a market can pay now, because opening can wait. Here the whole gain counts, because a
    takeover cannot be undone, and the gain is usually paid as soon as the losers are refreshed.
    WARNING: a gain in another market protects you down to three fifths of this margin, not further, and only while that
    market is active and has a young price. So a hedge can lose its losing side while your worth is positive. Anybody
    may refresh the losers of the winning market first and then you. Once that market can pay, your gain is free money,
    and free money counts in full. -/
def CanBeTaken : Prop := let h := r.loser.before
  r.x.side ≠ SIDE_FLAT ∧ r.x.lockedMm < r.x.cachedMm ∧
  (cash h + r.gains (positions r.c r.loser.key) < h.totalMm.toNat ∨
    h.capital.toNat + r.x.lockedMm.toNat + r.x.posPnl.toNat < r.x.cachedMm.toNat * 3 / 5)

def Allowed : Prop :=
  r.TheseAccounts ∧ r.ix.size = 1 + 8 * r.markets.length ∧ r.asked.length = 1 ∧
  -- the taker's owner signs, nobody else has to
  r.owner.signed ∧ r.taker.before.owner = r.owner.key ∧
  UpToDate r.c r.loser.key ∧ UpToDate r.c r.taker.key ∧
  -- WARNING: you can be taken over at a price as old as the market's creator allows (`maxStaleness`)
  r.m.status = STATUS_ACTIVE ∧ Young r.c r.m ∧ Priced r.c r.taker.key ∧
  r.CanBeTaken ∧ 0 < r.held ∧
  -- the taker holds nothing in this market, or a position on the same side
  (r.y.side = SIDE_FLAT ∨ r.y.side = r.x.side) ∧
  -- who asks for less than needed: neither the piece nor half of the rest may be too small
  (r.qty = r.needed ∨ (r.smallest ≤ r.qty ∧ r.smallest ≤ (r.held - r.qty) / 2))

/-- Enough to take over, not the exact limit (that is 11): nothing in this market yet, a free place, all locks full,
    and money without any credit for the initial margin that the whole position needs now. -/
def TakerIsReady : Prop := let h := r.taker.before
  r.y = noPosition ∧ (positions r.c r.taker.key).length < 8 ∧ h.totalLockedMm = h.totalMm ∧
  h.totalIm.toNat + r.x.cachedIm.toNat ≤ cash h
end Call

/-- 1. A takeover succeeds only if it is allowed. -/
def OnlyIf : Prop := ∀ r : Call, r.Happened → r.Allowed

/-- 2. **Nobody is blocked.** A position that can be taken over is taken over by anybody who has the money, whatever its
    size and whatever its owner does. The number of positions in the market has 64 bits: it never gets near 2^63,
    because each one needs an account that somebody pays for. -/
def Works : Prop := ∀ (r : Call) (vault : Pubkey), Sane r.c r.pid r.dex.key → VaultCovers r.c r.pid r.dex.key vault →
  r.Allowed → r.TakerIsReady → r.m.activeLegs.toNat < 2 ^ 63 → LocalTxSetup r.c r.metas r.sg r.ix r.pid → r.ok

/-! ## What it does to the one who is taken over -/

/-- 3. Exactly `qty` contracts go. On a side that was cut, what is left can be one contract off. -/
def TakesWhatIsNeeded : Prop := ∀ r : Call, r.Happened → r.qty ≤ r.held ∧
  r.held ≤ contracts r.x' r.m' + r.qty + 1 ∧ contracts r.x' r.m' + r.qty ≤ r.held + 1 ∧
  (r.x'.side = SIDE_FLAT ↔ r.qty = r.held)

/-- 4. Every takeover leaves you closer to a full lock: the position is gone, or less is missing than before, also after
    the fee. If the taker asked for everything needed, nothing is missing. -/
def EveryPieceHelps : Prop := ∀ r : Call, r.Happened →
  r.x'.side = SIDE_FLAT ∨ (Call.lacks r.x' < Call.lacks r.x ∧ (r.needed ≤ r.asks → r.x'.lockedMm = r.x'.cachedMm))

/-- 5. Nothing too small is taken and nothing too small is left, unless the whole position goes. "Up to one contract" is
    the rounding on a side that was cut.
    The creator sets `minMm` so that the fee on the smallest piece, about `minMm * liqFeeBps / mmBps`, pays for a
    liquidator's transaction. If it is set lower, small pieces are allowed but nobody has a reason to take them. -/
def NoTinyPieces : Prop := ∀ r : Call, r.Happened → r.x'.side ≠ SIDE_FLAT →
  r.smallest ≤ r.qty ∧ r.smallest ≤ contracts r.x' r.m'

/-- 6. The fee is the market's share of the value taken, but no larger part of the lock than the part of the units that
    goes. Both are rounded down. You pay it out of the lock, the taker gets it as free money, and nobody else is paid.
    WARNING: an empty or nearly empty lock pays no fee. Then nobody has a reason to come. -/
def TheFee : Prop := ∀ r : Call, r.Happened →
  let fee := min (r.qty * r.m.markPrice.toNat / 10 ^ 6 * r.m.liqFeeBps.toNat / 10 ^ 4)
    (r.x.lockedMm.toNat * r.gone / r.x.rawBasis.toNat)
  Call.cash r.loser.after + fee = Call.cash r.loser.before ∧
  Call.cash r.taker.after = Call.cash r.taker.before + fee

/-- 7. **Pieces cost no more fee.** Two takeovers, one after the other, cost together at most the market's share of the
    value of all contracts taken, and at most the part of the first lock that all units taken were of the position. So
    it is with any number of pieces. -/
def PiecesCostNoMore : Prop := ∀ r s : Call, r.Happened → s.Happened →
  s.c = r.after → s.pid = r.pid → s.market = r.market → s.loser.key = r.loser.key →
  let fees := Call.cash r.loser.before - Call.cash s.loser.after
  fees ≤ (r.qty + s.qty) * r.m.markPrice.toNat / 10 ^ 6 * r.m.liqFeeBps.toNat / 10 ^ 4 ∧
  fees * r.x.rawBasis.toNat ≤ r.x.lockedMm.toNat * (r.gone + s.gone)

/-! ## What it does to everybody else -/

/-- 8. The taker gets the contracts that you lose, on your side, up to one contract of rounding on a side that was cut,
    and never more units than you lose. What you both held in other markets stays, to the last byte. Neither of you
    gets an unpaid gain or a loss from the takeover. -/
def OnlyThisPositionMoves : Prop := ∀ r : Call, r.Happened →
  r.y'.side = r.x.side ∧ r.y'.rawBasis.toNat ≤ r.y.rawBasis.toNat + r.gone ∧
  contracts r.y' r.m' ≤ contracts r.y r.m + r.qty + 1 ∧ contracts r.y r.m + r.qty ≤ contracts r.y' r.m' + 1 ∧
  r.x'.posPnl = r.x.posPnl ∧ r.y'.posPnl = r.y.posPnl ∧
  ∀ p ∈ [r.loser.key, r.taker.key], ∀ l, l.market ≠ r.market → (l ∈ positions r.c p ↔ l ∈ positions r.after p)

/-- 9. The market keeps its contracts, prices, rules and money. Only the units of your side can fall, by the rounding.
    Its count of open positions and its units change by exactly what your two positions change; otherwise it could never
    be closed. -/
def MarketStays : Prop := ∀ r : Call, r.Happened →
  let k := r.market; let a := r.loser.key; let b := r.taker.key
  r.m' = { r.m with rawBasisLong := r.m'.rawBasisLong, rawBasisShort := r.m'.rawBasisShort
                    activeLegs := r.m'.activeLegs } ∧
  r.m'.rawBasisLong ≤ r.m.rawBasisLong ∧ r.m'.rawBasisShort ≤ r.m.rawBasisShort ∧
  r.m'.activeLegs.toNat + openIn r.c a k + openIn r.c b k =
    r.m.activeLegs.toNat + openIn r.after a k + openIn r.after b k ∧
  r.m'.rawBasisLong.toNat + onSide r.c SIDE_LONG k a + onSide r.c SIDE_LONG k b =
    r.m.rawBasisLong.toNat + onSide r.after SIDE_LONG k a + onSide r.after SIDE_LONG k b ∧
  r.m'.rawBasisShort.toNat + onSide r.c SIDE_SHORT k a + onSide r.c SIDE_SHORT k b =
    r.m.rawBasisShort.toNat + onSide r.after SIDE_SHORT k a + onSide r.after SIDE_SHORT k b

/-- 10. Nobody else loses a contract: on a side that was cut, the position of anybody else can grow by the rounding, at
    most 2 of the smallest units, and never above its units. -/
def OthersKeepTheirs : Prop := ∀ r : Call, r.Happened → ∀ p, PortfolioOf r.c r.pid r.dex.key p →
  p ≠ r.loser.key → p ≠ r.taker.key →
  let old := (position r.c p r.market).natAbs; let new := (position r.after p r.market).natAbs
  old ≤ new ∧ new ≤ old + 2 ∧
    new ≤ onSide r.c SIDE_LONG r.market p + onSide r.c SIDE_SHORT r.market p

/-- 11. The taker needs what somebody who opens a position needs: afterwards all the taker's locks are full with paid
    money, and the initial margins of all positions are covered by money and by the credit for unpaid gains, the same
    `credit` as in a trade. -/
def TakerCanCarryIt : Prop := ∀ r : Call, r.Happened → let h := r.taker.after
  h.totalLockedMm = h.totalMm ∧
  TradeText.initialMargins r.after r.taker.key ≤ Call.cash h + TradeText.credit r.after r.taker.key

/-- 12. Only the market and the two portfolios change, and of them only the data: they keep their SOL, their owner and
    their size. No tokens move. The rest of both portfolios stays: owner, dex and matcher. What these sentences assume
    is true again afterwards. -/
def OnlyTheseAccounts : Prop := ∀ r : Call, r.Happened →
  r.OnlyChanges [r.market, r.loser.key, r.taker.key] ∧
  (∀ m ∈ r.markets, m.OnlyDataChanges) ∧ r.loser.OnlyDataChanges ∧ r.taker.OnlyDataChanges ∧
  OnlySums r.loser.before r.loser.after ∧ OnlySums r.taker.before r.taker.after ∧ Sane r.after r.pid r.dex.key ∧
  ∀ dex vault, vault ∉ [r.market, r.loser.key, r.taker.key] →
    MoneyBooked r.pid dex vault [r.market, r.loser.key, r.taker.key] r.c r.after

end Percolator.Core.Audit.TakeoverText
