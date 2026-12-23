import Percolator.Core.Audit.InitPortfolio
import Percolator.Core.Audit.Positions
import Percolator.Core.Impl.ClearPositionDsl

/-!
# ClearDeadLeg (Op 13)

It closes one position without a counterparty: one that is worth no contract any more, or any position in a market that
winds down. Anybody may call it for anybody. Accounts: market, portfolio, both writable, and no others. Data: `[13]`.
-/
namespace Percolator.Core.Audit.ClearPosition
open LeanSVM LeanSVM.Verify Percolator Percolator.Core Percolator.Core.Impl Percolator.Core.Audit.Positions

/-- Did the call succeed, and the chain after it. TO BE REPLACED by `coreOk` and `runCore` when the program sends Op 13
    to this handler. -/
def clearOk (c : Chain) (pid : Pubkey) (ms : List TxAccMeta) (sg : List Pubkey) (ix : ByteArray) : Bool :=
  HandlerContract.Contract.succeeded (Impl.ClearPosition.handle ACC_MEM_LO (serializeTx c ms sg ix pid))
def runClear (c : Chain) (pid : Pubkey) (ms : List TxAccMeta) (sg : List Pubkey) (ix : ByteArray) : Chain :=
  executeChainTxn c pid Impl.ClearPosition.handle ms sg ix

/-- One call that succeeded: any chain, program id and signers. -/
structure Clear where
  (c : Chain) (pid dex : Pubkey) (sg : List Pubkey) (ix : ByteArray) (mkt pfl : TxAccMeta)
  bounds : AgaveTxBounds c [mkt, pfl] sg ix
  isClear : byteArrayRead ix 0 = IxOp.clearDeadLeg
  ok : clearOk c pid [mkt, pfl] sg ix = true
  sane : Sane c pid dex
  ours : PortfolioOf c pid dex pfl.key
namespace Clear
variable (r : Clear)
def after : Chain := runClear r.c r.pid [r.mkt, r.pfl] r.sg r.ix
def m : Rec.Market := marketAt r.c r.mkt.key
def m' : Rec.Market := marketAt r.after r.mkt.key
def h : Rec.Portfolio := portfolioAt r.c r.pfl.key
def h' : Rec.Portfolio := portfolioAt r.after r.pfl.key
end Clear

/-- 1. Which position can be closed: mine in this market, if it is worth no contract at all, or if the market winds
    down. What the price did must be booked already. Otherwise refresh first, in the same transaction. If I am broke,
    only mode 0 of Liquidate closes the position. My other positions do not matter.
    WARNING: a stranger may choose the moment at which my position ends. That costs me nothing in this market: its price
    does not move any more, or my position is worth no contract. But the money locked here becomes free, and free money
    pays my losses in other markets. While it was locked here, it did not. -/
def OnlyDeadOrWindingDown (r : Clear) (l : Rec.Leg) : Prop :=
  r.ix = ⟨#[IxOp.clearDeadLeg]⟩ ∧ MarketOf r.c r.pid r.dex r.mkt.key ∧
  l ∈ positions r.c r.pfl.key ∧ l.market = r.mkt.key ∧ l.side ≠ SIDE_FLAT ∧ l.entryK = index r.m l.side ∧
  (r.m.status = STATUS_WINDDOWN ∨ (r.m.status = STATUS_ACTIVE ∧ contracts l r.m = 0))

/-- 2. What I have afterwards: the money locked for the position is free. A gain that was not paid yet stays booked for
    me. Without one, nothing is left of the position, and its place is free. My other positions stay as they are.
    The freed money does not go into my other locks by itself. If one of them is not full, I need a refresh before I can
    withdraw or trade. -/
def MyMoneyIsFree (r : Clear) (l : Rec.Leg) : Prop :=
  r.h'.capital.toNat = r.h.capital.toNat + l.lockedMm.toNat ∧ OnlySums r.h r.h' ∧
  let flat := { l with side := SIDE_FLAT, rawBasis := 0, lockedMm := 0, cachedMm := 0, cachedIm := 0 }
  ∀ x, x ∈ positions r.after r.pfl.key ↔
    (x ∈ positions r.c r.pfl.key ∧ x.marketId ≠ l.marketId) ∨ (x = flat ∧ 0 < l.posPnl)

/-- 3. What the others in the market notice: my side has fewer units, by mine. In an active market it keeps all its
    contracts. In a market that winds down it has fewer, by those that I held. The other side, all money, the price, the
    rules and the status stay. -/
def OthersKeepTheirs (r : Clear) (l : Rec.Leg) : Prop :=
  let m := r.m
  let m' := r.m'
  let long := l.side = SIDE_LONG
  let gone := if m.status = STATUS_WINDDOWN then contracts l m else 0
  m' = { m with oiLong := m'.oiLong, oiShort := m'.oiShort, rawBasisLong := m'.rawBasisLong,
                rawBasisShort := m'.rawBasisShort, adlLong := m'.adlLong, adlShort := m'.adlShort,
                activeLegs := m'.activeLegs } ∧
  m'.activeLegs.toNat + 1 = m.activeLegs.toNat ∧
  (if long then m'.oiLong.toNat + gone = m.oiLong.toNat ∧
      m'.rawBasisLong.toNat + l.rawBasis.toNat = m.rawBasisLong.toNat ∧
      m'.adlLong.toNat = cutIndex m'.oiLong m'.rawBasisLong ∧
      m'.oiShort = m.oiShort ∧ m'.rawBasisShort = m.rawBasisShort ∧ m'.adlShort = m.adlShort
    else m'.oiShort.toNat + gone = m.oiShort.toNat ∧ m'.rawBasisShort.toNat + l.rawBasis.toNat = m.rawBasisShort.toNat
      ∧ m'.adlShort.toNat = cutIndex m'.oiShort m'.rawBasisShort ∧
      m'.oiLong = m.oiLong ∧ m'.rawBasisLong = m.rawBasisLong ∧ m'.adlLong = m.adlLong)

/-- **What a call that succeeded did**: sentences 1 to 3 about one position. 4. The money that the DEX owes stays in its
    vault. The two accounts are still a market and a portfolio of this DEX and keep their SOL, no other account changes,
    and what these sentences assume is true again. -/
def ClosesOnePosition : Prop := ∀ r : Clear,
  (∃ l, OnlyDeadOrWindingDown r l ∧ MyMoneyIsFree r l ∧ OthersKeepTheirs r l) ∧
  (∀ dex vault, vault ∉ [r.mkt.key, r.pfl.key] → MoneyBooked r.pid dex vault [r.mkt.key, r.pfl.key] r.c r.after) ∧
  MarketOf r.after r.pid r.dex r.mkt.key ∧ PortfolioOf r.after r.pid r.dex r.pfl.key ∧
  (∀ k ∈ [r.mkt.key, r.pfl.key], (r.after.acctOrEmpty k).lamports = (r.c.acctOrEmpty k).lamports) ∧
  (∀ k ∉ [r.mkt.key, r.pfl.key], r.after.accts k = r.c.accts k) ∧ Sane r.after r.pid r.dex

/-- 5. A refused call changes nothing. Refused is every call with fewer or more than two accounts, with a market that is
    neither active nor winding down, or where the accounts are not a market and a portfolio of this program. -/
def RefusedChangesNothing : Prop := ∀ c pid ms sg ix, AgaveTxBounds c ms sg ix →
  (clearOk c pid ms sg ix = false → (runClear c pid ms sg ix).accts = c.accts) ∧
  (clearOk c pid ms sg ix = true → ∃ mkt pfl, ms = [mkt, pfl] ∧
    (∃ dex, MarketOf c pid dex mkt.key) ∧ (∃ dex, PortfolioOf c pid dex pfl.key) ∧
    ((marketAt c mkt.key).status = STATUS_ACTIVE ∨ (marketAt c mkt.key).status = STATUS_WINDDOWN))

/-- 6. It works for every position that sentence 1 allows, for anybody and without a signature. So nobody can keep a
    market from being resolved by staying in it. It needs that the DEX's vault holds the money that the DEX owes, which
    every instruction keeps true. -/
def ItWorks : Prop := ∀ (c : Chain) (pid dex : Pubkey) (mkt pfl : TxAccMeta) (l : Rec.Leg) (vault : Pubkey),
  let m := marketAt c mkt.key
  let ix := ⟨#[IxOp.clearDeadLeg]⟩
  AgaveTxBounds c [mkt, pfl] [] ix → Live c [mkt, pfl] → Sane c pid dex → VaultCovers c pid dex vault →
  MarketOf c pid dex mkt.key → PortfolioOf c pid dex pfl.key → mkt.isWritable = true → pfl.isWritable = true →
  l ∈ positions c pfl.key → l.market = mkt.key → l.side ≠ SIDE_FLAT → l.entryK = index m l.side →
  (m.status = STATUS_WINDDOWN ∨ (m.status = STATUS_ACTIVE ∧ contracts l m = 0)) →
  clearOk c pid [mkt, pfl] [] ix = true

/-- 7. Examples that must exist: a dead position in an active market; the winding-down market with a gain that stays,
    and without one. -/
def Examples : Prop :=
  (∃ r : Clear, r.sg = [] ∧ r.m.status = STATUS_ACTIVE) ∧
  (∃ r : Clear, r.sg = [] ∧ r.m.status = STATUS_WINDDOWN ∧ positions r.after r.pfl.key ≠ []) ∧
  (∃ r : Clear, r.sg = [] ∧ r.m.status = STATUS_WINDDOWN ∧ positions r.after r.pfl.key = [])

end Percolator.Core.Audit.ClearPosition
