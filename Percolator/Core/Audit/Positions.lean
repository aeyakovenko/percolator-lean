import Percolator.Core.Audit.InitPortfolio
import Percolator.Core.Audit.Money

/-! # Words for the promises about positions

What a position holds, when a portfolio is up to date, and what is always true in a DEX. -/
namespace Percolator.Core.Audit.Positions
open LeanSVM LeanSVM.Verify Percolator Percolator.Core Percolator.Core.Impl

/-! ### Words -/

/-- The positions of a portfolio. One without units (flat) can still hold an unpaid gain. -/
def positions (c : Chain) (p : Pubkey) : List Leg :=
  ((List.range 8).map (legAt (c.acctOrEmpty p).data)).filter (·.active ≠ 0)
/-- The market's value index for one side: it moves with the price and with funding. -/
def index (m : Market) (side : UInt8) : UInt64 := if side = SIDE_LONG then m.kLong else m.kShort
/-- Contracts that the units of a position stand for, rounded down. Fewer than the units on a side that was cut. -/
def contracts (l : Leg) (m : Market) : Nat :=
  if legRaw l m ≤ legOi l m then l.rawBasis.toNat else l.rawBasis.toNat * (legOi l m).toNat / (legRaw l m).toNat
def mm (l : Leg) (m : Market) : Nat := legMarginNat l m m.mmBps
def im (l : Leg) (m : Market) : Nat := legMarginNat l m m.imBps

/-- **Settled**: the market has not moved since the position was last settled. The value index and both margins
    stored in the position are what the market gives now; a cut of the side changes the margins too. Nothing is
    stamped. -/
def Settled (c : Chain) (p : Pubkey) : Prop := ∀ l ∈ positions c p, l.side ≠ SIDE_FLAT →
  let m := marketRec c l.market
  l.entryK = index m l.side ∧ l.cachedMm.toNat = mm l m ∧ l.cachedIm.toNat = im l m
/-- The largest amount that a field holds: 18 trillion dollars. -/
def most : Nat := 2 ^ 64 - 1
/-- What the market can pay winners: the money that losers paid, and insurance that it may still lend. -/
def funds (m : Market) : Nat := m.realizedPool.toNat + min m.insurance.toNat
  (min (m.insurance.toNat + m.insFronted.toNat) most * m.maxFrontBps.toNat / BPS_DEN.toNat - m.insFronted.toNat)
/-- The market can pay all gains that it owes now. -/
def CanPay (m : Market) : Prop := m.status = STATUS_ACTIVE ∧ m.totalPosPnl.toNat ≤ funds m

/-- **Up to date: a refresh now would change nothing** (sentence 1a). As a comparison: every position is settled; a gain
    is still unpaid only if its market cannot pay now; every lock is full, or no free money is left. This is the only
    definition, for every handler that needs it.
    So a deposit makes a portfolio with a short lock not up to date, until the next refresh fills the lock.
    And so does somebody else's loss, if it lets the market pay my gain.
    WARNING: it says nothing about the AGE of the price. Each handler that needs a young price asks for it itself. -/
def UpToDate (c : Chain) (p : Pubkey) : Prop := Settled c p ∧
  (∀ l ∈ positions c p, (l.posPnl = 0 ∨ ¬ CanPay (marketRec c l.market)) ∧ l.lockedMm ≤ l.cachedMm) ∧
  ((portfolioRec c p).capital = 0 ∨ ∀ l ∈ positions c p, l.lockedMm = l.cachedMm)
/-- The index of a side that was cut: the share of its units that still are contracts, in parts of 10^9. -/
def cutIndex (contracts units : UInt64) : Nat :=
  if units ≤ contracts then ADL_ONE.toNat else ADL_ONE.toNat * contracts.toNat / units.toNat
/-- `m'` is `m`, except for the money that settling moves. -/
def OnlyMoneyMoved (m m' : Market) : Prop :=
  m' = { m with realizedPool := m'.realizedPool, totalPosPnl := m'.totalPosPnl, insurance := m'.insurance,
                insFronted := m'.insFronted, cumFronted := m'.cumFronted, cumRepaid := m'.cumRepaid }
/-- `m'` is `m`, except for that money, the buffer, both sides and the status. -/
def OnlyMoneyAndSides (m m' : Market) : Prop :=
  m' = { m with realizedPool := m'.realizedPool, totalPosPnl := m'.totalPosPnl, insurance := m'.insurance,
                insFronted := m'.insFronted, cumFronted := m'.cumFronted, cumRepaid := m'.cumRepaid,
                buffer := m'.buffer, cumBadDebtPaid := m'.cumBadDebtPaid, status := m'.status,
                oiLong := m'.oiLong, oiShort := m'.oiShort, rawBasisLong := m'.rawBasisLong,
                rawBasisShort := m'.rawBasisShort, adlLong := m'.adlLong, adlShort := m'.adlShort,
                activeLegs := m'.activeLegs }
/-- `h'` is `h`, except for the sums. -/
def OnlySums (h h' : PortfolioHeader) : Prop :=
  h' = { h with capital := h'.capital, totalLockedMm := h'.totalLockedMm, totalMm := h'.totalMm,
                totalIm := h'.totalIm }
/-- With `n` contracts left in the market, `own` units on the closed position's side and `other` units on the other:
    contracts are gone while the own side still has units, or a side keeps too small a share of its contracts. -/
def CutTooFar (n own other : Nat) : Prop :=
  (n = 0 ∧ 0 < own) ∨ (0 < n ∧ (n * ADL_ONE.toNat < ADL_MIN.toNat * own ∨ n * ADL_ONE.toNat < ADL_MIN.toNat * other))
/-- How many units one contract of a side may at most be split into. -/
def UNITS_PER_CONTRACT : Nat := 1000
/-- A side has at most `UNITS_PER_CONTRACT` units for a contract, unless it has no contract left at all. -/
@[reducible] def ShareKept (contracts units : Nat) : Prop := contracts = 0 ∨ units ≤ UNITS_PER_CONTRACT * contracts
/-- The market has a price, and it is young enough. A new market has none yet: its `markPrice` is 0. -/
def Young (c : Chain) (m : Market) : Prop :=
  m.markPrice ≠ 0 ∧ c.slot.toNat ≤ m.lastOracleSlot.toNat + m.maxStaleness.toNat
/-- **Priced**: every active market where the portfolio has a position has a young price. A market that winds down needs
    none: its last price stays. -/
def Priced (c : Chain) (p : Pubkey) : Prop := ∀ l ∈ positions c p, l.side ≠ SIDE_FLAT →
  let m := marketRec c l.market
  m.status = STATUS_ACTIVE → Young c m

/-! ### What is always true in a DEX -/

def units (side : UInt8) (l : Leg) : Nat := if l.side = side then l.rawBasis.toNat else 0
/-- Sum over the positions that these portfolios hold in one market. -/
def heldIn (c : Chain) (ps : List Pubkey) (mkt : Pubkey) (f : Leg → Nat) : Nat :=
  (ps.map fun p => (((positions c p).filter (·.market = mkt)).map f).sum).sum

/-- A place of a portfolio that holds no position. Opening a position there may rely on the zeros. -/
def noPosition : Leg := ⟨0, 0, 0, 0, 0, Pubkey.zero, 0, 0, 0, 0, 0, 0, 0⟩

/-- The limits of the program for one market: its two sides, its rules, its price, and its premium average, where 10^6
    is a premium of 100%. -/
def Limits (m : Market) : Prop :=
  (m.status = STATUS_ACTIVE → m.oiLong = m.oiShort) ∧ m.oiLong ≤ MAX_OI ∧ m.oiShort ≤ MAX_OI ∧
  m.oiLong ≤ m.rawBasisLong ∧ m.oiShort ≤ m.rawBasisShort ∧ m.rawBasisLong ≤ MAX_RAW ∧ m.rawBasisShort ≤ MAX_RAW ∧
  max m.oiLong.toNat m.oiShort.toNat * m.markPrice.toNat ≤ MAX_MKT_NOTIONAL.toNat * POS_SCALE.toNat ∧
  m.mmBps ≤ m.imBps ∧ m.imBps ≤ BPS_DEN ∧ m.tradeFeeBps ≤ 1000 ∧ m.maxFrontBps.toNat ≤ BPS_DEN.toNat ∧
  m.minMm ≤ MAX_MKT_NOTIONAL ∧ m.maxMoveBps ≤ 1500 ∧ m.markPrice ≤ MAX_PRICE ∧
  PREM_ZERO.toNat ≤ m.premiumEwma.toNat + 10 ^ 6 ∧ m.premiumEwma.toNat ≤ PREM_ZERO.toNat + 10 ^ 6 ∧
  -- while a market has no price, nobody has a position there, and it owes no gains
  (m.markPrice = 0 → m.oiLong = 0 ∧ m.oiShort = 0 ∧ m.rawBasisLong = 0 ∧ m.rawBasisShort = 0 ∧ m.activeLegs = 0 ∧
    m.totalPosPnl = 0) ∧
  -- a resolved market has lent nothing: resolving writes it off
  (m.status = STATUS_RESOLVED → m.insFronted = 0) ∧
  -- in an active market a unit is worth at least a thousandth of a contract, unless its whole side has no contract
  -- left; so nobody's position can shrink to nothing by rounding
  (m.status = STATUS_ACTIVE →
    ShareKept m.oiLong.toNat m.rawBasisLong.toNat ∧ ShareKept m.oiShort.toNat m.rawBasisShort.toNat)

/-- **Sane**: true of everything the program made; every sentence here assumes it before a call and promises it after.
    TO BE PROVED for the other instructions. The sums are about ALL portfolios and markets of the DEX together: if it
    were said only for mine, a call for somebody else could break it for me. -/
def Sane (c : Chain) (pid dex : Pubkey) : Prop :=
  -- a sum in a market is at least the sum of its parts
  (∀ ps : List Pubkey, ps.Nodup → (∀ p ∈ ps, IsPortfolio c pid dex p) →
    ∀ k, IsMarket c pid dex k → let m := marketRec c k
      heldIn c ps k (units SIDE_LONG) ≤ m.rawBasisLong.toNat ∧
      heldIn c ps k (units SIDE_SHORT) ≤ m.rawBasisShort.toNat ∧
      heldIn c ps k (·.posPnl.toNat) ≤ m.totalPosPnl.toNat ∧
      heldIn c ps k (fun l => if l.side = SIDE_FLAT then 0 else 1) ≤ m.activeLegs.toNat) ∧
  -- a free place is all zeros; each market is held at most once
  -- no position is empty, and it names its real market (so that market is not closed)
  (∀ p, IsPortfolio c pid dex p → pflTotalsExact (c.acctOrEmpty p).data ∧
    (∀ j < 8, (legAt (c.acctOrEmpty p).data j).active = 0 → legAt (c.acctOrEmpty p).data j = noPosition) ∧
    ((positions c p).map (·.marketId)).Nodup ∧ ∀ l ∈ positions c p,
      IsMarket c pid dex l.market ∧ l.marketId = (marketRec c l.market).marketId ∧
      (l.side ≠ SIDE_FLAT ∨ 0 < l.posPnl) ∧
      (l.side = SIDE_FLAT ∨ l.side = SIDE_LONG ∨ l.side = SIDE_SHORT) ∧ (l.side = SIDE_FLAT ↔ l.rawBasis = 0) ∧
      (l.side ≠ SIDE_FLAT → (marketRec c l.market).status ≠ STATUS_RESOLVED)) ∧
  -- markets are within the program's limits
  (∀ k, IsMarket c pid dex k → Limits (marketRec c k)) ∧
  -- each of these accounts holds SOL: Solana removes an account without any
  ∀ k, IsMarket c pid dex k ∨ IsPortfolio c pid dex k → (c.acctOrEmpty k).lamports ≠ 0

end Percolator.Core.Audit.Positions
