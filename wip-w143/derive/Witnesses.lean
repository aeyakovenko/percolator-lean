import Percolator.Core.Proofs.OwnerOps
import Percolator.Core.Proofs.Resolve
import Percolator.Core.Proofs.Claim
import Percolator.Core.Proofs.PortfolioExamples
import Percolator.Core.Proofs.ClearPositionExamples
import Percolator.Core.Proofs.WithdrawExample
import Percolator.Core.Proofs.Cranks
/-! The old witnesses: every one of these operations really succeeds on some chain. Ops 7, 10, 13 and 14 have an example
on their page. Ops 16, 17 and 19 have none, so their calls are here.
Which old name each one stands for is in the headers of `Clear`, `Cranks`, `Withdraw` and `Histories`. -/
set_option autoImplicit false
namespace OldWitnesses
open LeanSVM LeanSVM.Verify Percolator Percolator.Core Percolator.Core.Audit

def keyOf (n : UInt64) : Pubkey := ⟨n, 0, 0, 0⟩
/-- An account of the program `keyOf 1` with `size` bytes: these words of 8 bytes and these single bytes, the rest 0. -/
def record (k : Pubkey) (size : Nat) (words : List (Nat × UInt64)) (bytes : List (Nat × UInt8)) : ChainAcct :=
  let all := words.flatMap fun (at_, w) => (u64ToLeBytes w).zipIdx.map fun (b, i) => (at_ + i, b)
  ⟨k, keyOf 1, 7, ⟨⟨(List.range size).map fun i => ((bytes ++ all).lookup i).getD 0⟩⟩, false⟩
def chain (accts : List ChainAcct) : Chain where
  slot := 77
  accts := fun k => accts.find? (·.key == k)
  keysConsistent := fun k a found => beq_iff_eq.mp (by have := List.find?_some found; exact this)
def tag (marker : UInt32) : Nat × UInt64 := (0, marker.toUInt64)

/-! ### Op 16: a market that winds down, nobody in it, a gain of 1 is owed and the pool is empty, as in the old one -/
def winding : ChainAcct := record (keyOf 11) Rec.Market.size.toNat
  [tag Rec.Market.marker, (Rec.Market.totalPosPnlOff.toNat, 1)] [(Rec.Market.statusOff.toNat, STATUS_WINDDOWN)]
def resolveCall : Resolve.ResolveCall where
  c := chain [winding]
  pid := keyOf 1
  sg := []
  ix := ⟨#[IxOp.resolveMarket]⟩
  metas := [⟨keyOf 11, true⟩]
  cpi := defaultCpiHandler
  linked := []
  returns := fun _ _ => none
  enough := by decide
  fits := by
    unfold AgaveTxBounds
    decide +kernel
  opcode := by decide
  policy := defaultCpiHandler_satisfies_cpiPolicyNested _
  unlinked := unlinked_nil

/-- For any call, so that Lean compares no concrete account. -/
theorem canResolve (d : Resolve.ResolveCall) (one : d.metas.length = 1) (size : d.ix.size = 1) (w : d.mkt.writable)
    (is : Resolve.MarketAt d.mkt.old d.pid) (owed : d.mkt.before.totalPosPnl ≠ 0)
    (rest : d.mkt.before.status = STATUS_WINDDOWN ∧ d.mkt.before.oiLong = 0 ∧ d.mkt.before.oiShort = 0 ∧
      d.mkt.before.rawBasisLong = 0 ∧ d.mkt.before.rawBasisShort = 0 ∧ d.mkt.before.activeLegs = 0) : d.ok :=
  Resolve.resolve_works d ⟨one, size, w, is, rest.1, rest.2.1, rest.2.2.1, rest.2.2.2.1, rest.2.2.2.2.1,
    rest.2.2.2.2.2, fun zero => absurd zero owed⟩
theorem resolve : ∃ d : Resolve.ResolveCall, d.ok ∧ d.sg = [] ∧ d.mkt.after.status = STATUS_RESOLVED ∧
    d.mkt.after.resolvedDen = 1 := by
  have ok : resolveCall.ok := by
    have owed : resolveCall.mkt.before.totalPosPnl ≠ 0 := by decide +kernel
    have writable : resolveCall.mkt.writable := by exact rfl
    have isMarket : Resolve.MarketAt resolveCall.mkt.old resolveCall.pid := by
      unfold Resolve.MarketAt IsRecord
      decide +kernel
    have rest : resolveCall.mkt.before.status = STATUS_WINDDOWN ∧ resolveCall.mkt.before.oiLong = 0 ∧
        resolveCall.mkt.before.oiShort = 0 ∧ resolveCall.mkt.before.rawBasisLong = 0 ∧
        resolveCall.mkt.before.rawBasisShort = 0 ∧ resolveCall.mkt.before.activeLegs = 0 := by decide +kernel
    exact canResolve resolveCall (by decide) (by decide) writable isMarket owed rest
  have after := (Resolve.resolve_effect resolveCall ok).1
  have result : (Resolve.settled resolveCall.resolved).status = STATUS_RESOLVED ∧
      (Resolve.settled resolveCall.resolved).resolvedDen = 1 := by decide +kernel
  rw [← after] at result
  exact ⟨resolveCall, ok, rfl, result⟩

/-! ### Op 17: a gain of 5, for which the pool has 4. The owner gets 4, as in the old one. -/
def ended : ChainAcct := record (keyOf 11) Rec.Market.size.toNat
  [tag Rec.Market.marker, (Rec.Market.totalPosPnlOff.toNat, 5), (Rec.Market.realizedPoolOff.toNat, 4),
    (Rec.Market.resolvedNumOff.toNat, 4), (Rec.Market.resolvedDenOff.toNat, 5), (Rec.Market.insuranceAuthOff.toNat, 9)]
  [(Rec.Market.statusOff.toNat, STATUS_RESOLVED)]
def winner : ChainAcct :=
  let place := Rec.Portfolio.size.toNat
  record (keyOf 12) Rec.Portfolio.accountSize.toNat
    [tag Rec.Portfolio.marker, (place + Rec.Leg.posPnlOff.toNat, 5), (place + Rec.Leg.marketOff.toNat, 11)]
    [(place + Rec.Leg.activeOff.toNat, 1), (place + Rec.Leg.sideOff.toNat, SIDE_FLAT)]
def claimCall : Resolve.ClaimCall where
  c := chain [ended, winner]
  pid := keyOf 1
  sg := []
  ix := ⟨#[IxOp.claimResolved, 0]⟩
  metas := [⟨keyOf 11, true⟩, ⟨keyOf 12, true⟩]
  cpi := defaultCpiHandler
  linked := []
  returns := fun _ _ => none
  enough := by decide
  fits := by
    unfold AgaveTxBounds
    decide +kernel
  opcode := by decide
  policy := defaultCpiHandler_satisfies_cpiPolicyNested _
  unlinked := unlinked_nil

theorem canClaim (d : Resolve.ClaimCall) (two : d.metas.length = 2) (apart : d.Distinct) (size : d.ix.size = 2)
    (w : d.mkt.writable ∧ d.pfl.writable) (is : Resolve.MarketAt d.mkt.old d.pid ∧ Resolve.PortfolioAt d.pfl.old d.pid)
    (rest : d.pfl.before.dex = d.mkt.before.dex ∧ d.mkt.before.status = STATUS_RESOLVED ∧ d.index < MAX_LEGS.toNat ∧
      d.leg.active ≠ 0 ∧ d.leg.market = d.mkt.key ∧ d.leg.side = SIDE_FLAT ∧ d.leg.rawBasis = 0 ∧
      d.leg.lockedMm = 0 ∧ d.pay ≤ d.mkt.before.realizedPool.toNat ∧ d.leg.posPnl ≤ d.mkt.before.totalPosPnl)
    (fits : Resolve.Fits (d.pfl.before.capital.toNat + d.pay)) (room : Resolve.Room d.paid) : d.ok := by
  obtain ⟨a, b, c, e, f, g, h, i, j, k⟩ := rest
  exact Resolve.claim_works d ⟨two, apart, size, w.1, w.2, is.1, is.2, a, b, c, e, f, g, h, i, j, k, fits,
    fun _ => room⟩
theorem claim : ∃ d : Resolve.ClaimCall, d.ok ∧ d.sg = [] ∧ d.pfl.after.capital = 4 := by
  have ok : claimCall.ok := by
    have apart : claimCall.Distinct := by
      unfold Attempt.Distinct
      decide +kernel
    have writable : claimCall.mkt.writable ∧ claimCall.pfl.writable :=
      ⟨by exact rfl, by exact rfl⟩
    have records : Resolve.MarketAt claimCall.mkt.old claimCall.pid ∧
        Resolve.PortfolioAt claimCall.pfl.old claimCall.pid := by
      unfold Resolve.MarketAt Resolve.PortfolioAt IsRecord
      decide +kernel
    have rest : claimCall.pfl.before.dex = claimCall.mkt.before.dex ∧
        claimCall.mkt.before.status = STATUS_RESOLVED ∧ claimCall.index < MAX_LEGS.toNat ∧ claimCall.leg.active ≠ 0 ∧
        claimCall.leg.market = claimCall.mkt.key ∧ claimCall.leg.side = SIDE_FLAT ∧ claimCall.leg.rawBasis = 0 ∧
        claimCall.leg.lockedMm = 0 ∧ claimCall.pay ≤ claimCall.mkt.before.realizedPool.toNat ∧
        claimCall.leg.posPnl ≤ claimCall.mkt.before.totalPosPnl := by decide +kernel
    have fits : Resolve.Fits (claimCall.pfl.before.capital.toNat + claimCall.pay) := by
      unfold Resolve.Fits
      decide +kernel
    exact canClaim claimCall (by decide) apart (by decide) writable records rest fits (by
      unfold Resolve.Room Resolve.Fits
      decide +kernel)
  have after := congrArg Rec.Portfolio.capital (Resolve.claim_effect claimCall ok).1
  have result : claimCall.pfl.before.capital + UInt64.ofNat claimCall.pay = 4 := by decide +kernel
  exact ⟨claimCall, ok, rfl, after.trans result⟩

/-! ### Op 19: an empty portfolio, closed by its owner -/
def empty : ChainAcct := record (keyOf 12) Rec.Portfolio.accountSize.toNat
  [tag Rec.Portfolio.marker, (Rec.Portfolio.ownerOff.toNat, 5)] []
def closeCall : OwnerOps.ClosePfl where
  c := chain [empty]
  pid := keyOf 1
  sg := [keyOf 5]
  ix := ⟨#[IxOp.closeAccount]⟩
  metas := [⟨keyOf 12, true⟩, ⟨keyOf 5, true⟩]
  cpi := defaultCpiHandler
  linked := []
  returns := fun _ _ => none
  enough := by decide
  fits := by
    unfold AgaveTxBounds
    decide +kernel
  opcode := by decide
  policy := defaultCpiHandler_satisfies_cpiPolicyNested _
  unlinked := unlinked_nil

theorem close : ∃ d : OwnerOps.ClosePfl, d.ok ∧ d.pfl.Closed := by
  have ok : closeCall.ok := by
    refine OwnerOps.portfolio_works _ ?_
    unfold OwnerOps.ClosePfl.Allowed OwnerOps.PortfolioAt IsRecord Attempt.Distinct OwnerOps.Fits
    repeat' apply And.intro
    all_goals first
      | decide +kernel
      | exact rfl
      | exact List.mem_cons_self
      | skip
  exact ⟨closeCall, ok, (OwnerOps.portfolio_effect _ ok).1⟩

/-! ### From the pages -/
theorem windDown : ∃ d : Percolator.Core.Audit.Cranks.WindDown, d.ok :=
  Percolator.Core.Audit.Cranks.windDown_example
theorem refresh : ∃ r : PortfolioText.Call IxOp.refreshLeg, r.ok ∧ r.sg = [] :=
  let ⟨⟨r, happened, nobody, _⟩, _⟩ := Percolator.Core.Proofs.PortfolioExamples.examples
  ⟨r, happened.1, nobody⟩
/-- `globalInv_nonzero_cachedIm_witness`: a sane DEX with eight positions in one portfolio. -/
theorem sane_with_positions : ∃ (c : Chain) (pid dex p : Pubkey), Positions.Sane c pid dex ∧
    (Positions.positions c p).length = 8 :=
  let ⟨⟨r, happened, _, eight⟩, _⟩ := Percolator.Core.Proofs.PortfolioExamples.examples
  ⟨r.c, r.pid, r.dex.key, r.portfolio.key, happened.2, eight⟩
theorem clear : ∃ r : ClearPosition.Call, r.ok ∧ r.sg = [] :=
  let ⟨⟨r, happened, nobody, _⟩, _⟩ := Percolator.Core.Proofs.ClearPosition.Examples.examples
  ⟨r, happened.1, nobody⟩
theorem withdraw : ∃ d : Withdraw.Call, d.ok ∧ d.positions = [] :=
  let ⟨⟨d, _, _, _, empty, _, ok⟩, _⟩ := Percolator.Core.Proofs.Withdraw.examples
  ⟨d, ok, empty⟩

end OldWitnesses
#print axioms OldWitnesses.resolve
#print axioms OldWitnesses.claim
#print axioms OldWitnesses.close
#print axioms OldWitnesses.windDown
#print axioms OldWitnesses.refresh
#print axioms OldWitnesses.clear
#print axioms OldWitnesses.withdraw
#print axioms OldWitnesses.sane_with_positions
