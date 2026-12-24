import LeanSVM.Verify.PromiseSyntax
import Percolator.Core.Audit.Resolved
import Percolator.Records
import Percolator.Core.Audit.Accounts
import Percolator.Core.Audit.Positions
import Percolator.Core.Program

/-!
# The end of a market (Core Ops 16 and 17)

Each operation has one predicate `Allowed`, necessary and sufficient, and then its effect. A refused call changes
nothing: the runtime ensures it.

A position that is flat holds no locked margin. Op 17 refuses one that does; every operation that closes a position
has to show that it leaves none (`pflMarginHeaderLedger` for today's operations).
-/
set_option autoImplicit false

namespace Percolator.Core.Audit.Resolve
open LeanSVM LeanSVM.Verify Percolator Percolator.Core Percolator.Core.Audit
open Percolator.Core.Impl.Resolve Percolator.Core.Impl.Claim

svm_call ResolveCall accounts Resolve entry Core.program opcode IxOp.resolveMarket records mkt : Rec.Market
svm_call ClaimCall accounts Claim entry Core.program opcode IxOp.claimResolved records mkt : Rec.Market,
  pfl : Rec.Portfolio

def Fits (n : Nat) : Prop := n < 2 ^ 64
def PortfolioAt (a : ChainAcct) (pid : Pubkey) : Prop := IsRecord a pid Rec.Portfolio.accountSize Rec.Portfolio.marker
def MarketAt (a : ChainAcct) (pid : Pubkey) : Prop := IsRecord a pid Rec.Market.size Rec.Market.marker
/-! ### Shared by ops 16 and 17: when no gain is left, what is left in the market goes home

Home is the insurance if the market has an insurance key, else the rewards. What goes: the pool, a buffer that has no
key, and an insurance that has no key. (Op 2 will refuse a market with neither an insurance key nor a reward
recipient.) -/
def looseBuffer (m : Rec.Market) : UInt64 := if m.bufferAuth = Pubkey.zero then m.buffer else 0

/-- The part of the loose buffer that goes to the insurance: all of it if there is no reward recipient to take it. -/
def looseToInsurance (m : Rec.Market) : UInt64 := if m.rewardRecipient = Pubkey.zero then looseBuffer m else 0

def handOn (m : Rec.Market) : Rec.Market :=
  if m.insuranceAuth ≠ Pubkey.zero then
    { m with realizedPool := 0, buffer := m.buffer - looseBuffer m,
             insurance := m.insurance + (m.realizedPool + looseToInsurance m),
             rewardAccrued := m.rewardAccrued + (looseBuffer m - looseToInsurance m) }
  else
    { m with realizedPool := 0, buffer := m.buffer - looseBuffer m, insurance := 0,
             rewardAccrued := m.rewardAccrued + (m.realizedPool + looseBuffer m + m.insurance) }

/-- The market's own sums stay within 64 bits. -/
def Room (m : Rec.Market) : Prop :=
  if m.insuranceAuth ≠ Pubkey.zero then
    Fits (m.insurance.toNat + m.realizedPool.toNat + (looseToInsurance m).toNat) ∧
      Fits (m.rewardAccrued.toNat + (looseBuffer m - looseToInsurance m).toNat)
  else Fits (m.rewardAccrued.toNat + m.realizedPool.toNat + (looseBuffer m).toNat + m.insurance.toNat)

/-- The market after a step that leaves `m`. -/
def settled (m : Rec.Market) : Rec.Market := if m.totalPosPnl = 0 then handOn m else m

/-- The money left in a resolved market covers all gains that are left, at the fixed ratio. -/
def Covered (m : Rec.Market) : Prop :=
  m.totalPosPnl.toNat * m.resolvedNum.toNat ≤ m.realizedPool.toNat * m.resolvedDen.toNat ∧
  m.resolvedNum ≤ m.resolvedDen

/-! ### Op 16: resolve a market -/

def ResolveCall.resolved (d : ResolveCall) : Rec.Market :=
  let m := d.mkt.before
  { m with status := STATUS_RESOLVED, insFronted := 0,
           resolvedNum := min m.realizedPool m.totalPosPnl, resolvedDen := m.totalPosPnl }
def ResolveCall.Allowed (d : ResolveCall) : Prop :=
  let m := d.mkt.before
  d.metas.length = 1 ∧ d.ix.size = 1 ∧ d.mkt.writable ∧ MarketAt d.mkt.old d.pid ∧ m.status = STATUS_WINDDOWN ∧
  m.oiLong = 0 ∧ m.oiShort = 0 ∧ m.rawBasisLong = 0 ∧ m.rawBasisShort = 0 ∧ m.activeLegs = 0 ∧
  (m.totalPosPnl = 0 → Room d.resolved)
def ResolveCall.OnlyIf : Prop := ∀ d : ResolveCall, d.ok → d.Allowed
def ResolveCall.Works : Prop := ∀ d : ResolveCall, d.Allowed → d.ok
def ResolveCall.Effect : Prop := ∀ d : ResolveCall, d.ok →
  d.mkt.after = settled d.resolved ∧ d.mkt.OnlyDataChanges ∧ MarketAt d.mkt.new d.pid ∧ d.OnlyChanges [d.mkt.key]
def ResolveCall.Covers : Prop := ∀ d : ResolveCall, d.ok → Covered d.mkt.after
def ResolveCall.TheMoneyIsThere : Prop := ∀ d : ResolveCall, d.ok →
  ∀ dex vault, MoneyBooked d.pid dex vault [d.mkt.key] d.c d.after

def ResolveCall.KeepsSane : Prop := ∀ d : ResolveCall, d.ok → ∀ dex, Positions.Sane d.c d.pid dex →
  Positions.Sane d.after d.pid dex

/-! ### Op 17: pay the gain of one position of a resolved market. Data: `[17, place : u8]`. -/

def ClaimCall.index (d : ClaimCall) : Nat := (byteArrayRead d.ix 1).toNat
def ClaimCall.leg (d : ClaimCall) : Rec.Leg := positionIn d.pfl.old.data d.index
/-- The gain at the fixed ratio, rounded down. -/
def ClaimCall.pay (d : ClaimCall) : Nat :=
  if d.mkt.before.resolvedDen = 0 then 0
  else d.leg.posPnl.toNat * d.mkt.before.resolvedNum.toNat / d.mkt.before.resolvedDen.toNat
def ClaimCall.paid (d : ClaimCall) : Rec.Market :=
  let m := d.mkt.before
  { m with realizedPool := m.realizedPool - UInt64.ofNat d.pay, totalPosPnl := m.totalPosPnl - d.leg.posPnl }
def ClaimCall.Allowed (d : ClaimCall) : Prop :=
  let m := d.mkt.before
  d.metas.length = 2 ∧ d.Distinct ∧ d.ix.size = 2 ∧ d.mkt.writable ∧ d.pfl.writable ∧
  MarketAt d.mkt.old d.pid ∧ PortfolioAt d.pfl.old d.pid ∧ d.pfl.before.dex = m.dex ∧ m.status = STATUS_RESOLVED ∧
  -- the place is one of the portfolio, is taken, and is this market's
  d.index < MAX_LEGS.toNat ∧ d.leg.active ≠ 0 ∧ d.leg.market = d.mkt.key ∧
  -- the position is closed and holds no locked margin
  d.leg.side = SIDE_FLAT ∧ d.leg.rawBasis = 0 ∧ d.leg.lockedMm = 0 ∧
  -- the books cover it
  d.pay ≤ m.realizedPool.toNat ∧ d.leg.posPnl ≤ m.totalPosPnl ∧ Fits (d.pfl.before.capital.toNat + d.pay) ∧
  (d.paid.totalPosPnl = 0 → Room d.paid)
def ClaimCall.OnlyIf : Prop := ∀ d : ClaimCall, d.ok → d.Allowed
def ClaimCall.Works : Prop := ∀ d : ClaimCall, d.Allowed → d.ok
def ClaimCall.Effect : Prop := ∀ d : ClaimCall, d.ok →
  d.pfl.after = { d.pfl.before with capital := d.pfl.before.capital + UInt64.ofNat d.pay } ∧
  d.mkt.after = settled d.paid ∧
  positionIn d.pfl.new.data d.index = noPosition ∧
  (∀ j < MAX_LEGS.toNat, j ≠ d.index → positionIn d.pfl.new.data j = positionIn d.pfl.old.data j) ∧
  d.mkt.OnlyDataChanges ∧ d.pfl.OnlyDataChanges ∧ MarketAt d.mkt.new d.pid ∧ PortfolioAt d.pfl.new d.pid ∧
  d.OnlyChanges [d.mkt.key, d.pfl.key]
/-- A gain is paid once: after a claim, a claim on the same place of the same portfolio is refused. -/
def ClaimCall.PaidOnce : Prop := ∀ d e : ClaimCall, d.ok → e.c = d.after → e.pfl.key = d.pfl.key →
  e.index = d.index → ¬ e.ok
def ClaimCall.KeepsCovered : Prop := ∀ d : ClaimCall, d.ok → Covered d.mkt.before → Covered d.mkt.after
/-- Whoever has a gain gets it: in a covered market the pool holds every pay. -/
def PoolCoversEveryPay : Prop := ∀ (m : Rec.Market) (gain : UInt64), Covered m → gain ≤ m.totalPosPnl →
  m.resolvedDen ≠ 0 → gain.toNat * m.resolvedNum.toNat / m.resolvedDen.toNat ≤ m.realizedPool.toNat
def ClaimCall.TheMoneyIsThere : Prop := ∀ d : ClaimCall, d.ok →
  ∀ vault, MoneyBooked d.pid d.mkt.before.dex vault [d.mkt.key, d.pfl.key] d.c d.after
def ClaimCall.KeepsSane : Prop := ∀ d : ClaimCall, d.ok → ∀ dex, Positions.Sane d.c d.pid dex →
  Positions.Sane d.after d.pid dex

/-- The sentences are about something: a market is resolved while gains are owed, and a gain is paid. Nobody signs. -/
def Examples : Prop := (∃ d : ResolveCall, d.ok ∧ d.sg = [] ∧ d.mkt.after.totalPosPnl ≠ 0) ∧
  ∃ d : ClaimCall, d.ok ∧ d.sg = [] ∧ 0 < d.pay

end Percolator.Core.Audit.Resolve
