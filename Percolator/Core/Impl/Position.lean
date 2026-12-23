import Percolator.Core.Impl.Core
import Percolator.Core.Impl.Portfolio
import Percolator.Records
import LeanSVM.Verify.DslArith
import LeanSVM.Verify.DslGenericEntry
import LeanSVM.Verify.QueryTrailingDecode

/-!
# One position of a portfolio, checked against its market

The markets are passed after the declared accounts, in any order.
-/
namespace Percolator.Core.Impl
open LeanSVM LeanSVM.Verify LeanSVM.Verify.Query LeanSVM.Verify.VerifiedHandler
open LeanSVM.Verify.DslArith (mulDivCeil)
open Percolator
variable {ι : Type} {l : Nat}

/-- The units that a position of `raw` still has, rounded up: its side may have been cut. -/
@[inline, dsl_unroll] def unitsLeft (raw sideOi sideRaw : UInt64) : Scalar UInt64 :=
  if sideRaw == 0 then pure 0 else if sideOi >= sideRaw then pure raw else mulDivCeil raw sideOi sideRaw

/-- The margin of `units` at `price`, for `bps`, at least `least`. A side that was cut adds one part in two millions. -/
@[inline, dsl_unroll] def marginOf (raw units sideOi sideRaw price bps least : UInt64) : Scalar UInt64 := do
  if units == 0 then return if raw > 0 then least else 0
  let value ← mulDivCeil units price POS_SCALE
  let part ← mulDivCeil value bps BPS_DEN
  let extra := if sideRaw == 0 || sideOi >= sideRaw then 0 else (units - 1) / 2_000_000 + 1
  let sum ← Scalar.add part extra
  return if sum < least then least else sum

/-- The position that starts at byte `at` of the portfolio is settled, its lock is full, and the price of its market is
    young. Role `none` is the market. -/
@[inline, dsl_unroll] def positionReady (pfl : ι) (now start : UInt64) : Query (Option ι) l Unit := do
  let side ← Query.byte (some pfl) (start + Rec.Leg.sideOff)
  let long := side == SIDE_LONG
  let index ← Query.word none (if long then Rec.Market.kLongOff else Rec.Market.kShortOff)
  let entry ← Query.word (some pfl) (start + Rec.Leg.entryKOff)
  Query.check (entry == index) PErr.stalePortfolioLeg
  let price ← Query.word none Rec.Market.markPriceOff
  let last ← Query.word none Rec.Market.lastOracleSlotOff
  let limit ← Query.word none Rec.Market.maxStalenessOff
  let status ← Query.byte none Rec.Market.statusOff
  Query.check (status != STATUS_ACTIVE || Portfolio.young price now last limit) PErr.stalePortfolioLeg
  let sideOi ← Query.word none (if long then Rec.Market.oiLongOff else Rec.Market.oiShortOff)
  let sideRaw ← Query.word none (if long then Rec.Market.rawBasisLongOff else Rec.Market.rawBasisShortOff)
  let raw ← Query.word (some pfl) (start + Rec.Leg.rawBasisOff)
  let least ← Query.word none Rec.Market.minMmOff
  let mmBps ← Query.word none Rec.Market.mmBpsOff
  let imBps ← Query.word none Rec.Market.imBpsOff
  let units ← (unitsLeft raw sideOi sideRaw).query
  let mm ← (marginOf raw units sideOi sideRaw price mmBps least).query
  let im ← (marginOf raw units sideOi sideRaw price imBps least).query
  let mmNow ← Query.word (some pfl) (start + Rec.Leg.cachedMmOff)
  let imNow ← Query.word (some pfl) (start + Rec.Leg.cachedImOff)
  let locked ← Query.word (some pfl) (start + Rec.Leg.lockedMmOff)
  Query.check (mmNow == mm) PErr.stalePortfolioLeg
  Query.check (imNow == im) PErr.stalePortfolioLeg
  Query.check (locked >= mm) PErr.insufficientMargin

/-- Nothing to check in an empty place. An open position needs its market. -/
@[inline, dsl_unroll] def placeReady (pfl : ι) (now start : UInt64) : Query ι l Unit := do
  let active ← Query.byte pfl (start + Rec.Leg.activeOff)
  let side ← Query.byte pfl (start + Rec.Leg.sideOff)
  Query.branch (active != 0 && side != SIDE_FLAT)
    (findTrailing (.field pfl (start + Rec.Leg.marketOff)) PErr.stalePortfolioLeg PErr.aliasedAccounts
      (Rec.Market.account {}) (positionReady pfl now start))
    (Query.pure ())

/-! ### One compiled copy for all eight places -/

/-- Only account `i` and the accounts after the declared ones. -/
@[inline, dsl_unroll] def onlyCursor (p : Cursor ι) (i : ι) : Cursor Unit :=
  ⟨fun _ => p.slot i, ⟨0, 0⟩, p.pid, p.rest⟩
def onlyInputs (x : Inputs ι) (i : ι) : Inputs Unit :=
  ⟨fun _ => x.key i, fun _ => x.acct i, fun _ => x.writable i, fun _ => x.signer i, ByteArray.empty, x.pid, x.rest⟩

theorem decodes_only {x : Inputs ι} {p : Cursor ι} {s : SvmState} (h : Decodes l x p s) (i : ι) :
    Decodes 0 (onlyInputs x i) (onlyCursor p i) s where
  key k fit := by
    cases k with
    | program => exact h.key .program trivial
    | account _ => exact h.key (.account i) trivial
    | owner _ => exact h.key (.owner i) trivial
    | field _ o => exact h.key (.field i o) fit
  writable _ := h.writable i
  signer _ := h.signer i
  size _ := h.size i
  byte _ := h.byte i
  tag _ := h.tag i
  word _ := h.word i
  arg o fit := by omega
  ixLen := rfl
  argByteAt o fit := by
    change o.toNat + 1 ≤ 0 at fit
    omega
  argAt o fit := by
    change o.toNat + 8 ≤ 0 at fit
    omega
  lamports _ := h.lamports i
  restCount := h.restCount
  restWalk := h.restWalk

/-- `spec` about account `i`, where the program calls the one compiled copy `run`. -/
@[inline, dsl_unroll] def shared {α : Type} (i : ι) (spec : Query Unit 0 α)
    (run : (account pid first count : UInt64) → SolanaM α)
    (same : ∀ a pid first count, run a pid first count = spec.run ⟨fun _ => a, ⟨0, 0⟩, pid, ⟨first, count⟩⟩) :
    Query ι l α :=
  ⟨fun p => run (p.slot i) p.pid p.rest.start p.rest.count, fun x => spec.eval (onlyInputs x i),
    fun x => spec.bounded (onlyInputs x i),
    fun h bound => (congrFun (same ..) _).trans (spec.valid (decodes_only h i) bound)⟩

/-! `placeSpec` and `placesSpec` carry no `dsl_unroll`: where they are used, the program calls the compiled copy. -/

def placeSpec (now start : UInt64) : Query Unit 0 Unit := placeReady () now start

@[noinline] def placeRun (now start pfl pid first count : UInt64) : SolanaM Unit :=
  unroll_entry_flat [LeanSVM.Math.mulDiv64Ceil]
    ((placeReady (l := 0) () now start).run ⟨fun _ => pfl, ⟨0, 0⟩, pid, ⟨first, count⟩⟩)

theorem placeRun_eq (now start pfl pid first count : UInt64) :
    placeRun now start pfl pid first count = (placeSpec now start).run ⟨fun _ => pfl, ⟨0, 0⟩, pid, ⟨first, count⟩⟩ := by
  unfold placeRun placeSpec
  exact DslEvent.verifiedBody_eq _ _

@[inline, dsl_unroll] def onePlace (now start : UInt64) : Query Unit 0 Unit :=
  shared () (placeSpec now start) (placeRun now start) (placeRun_eq now start)

/-- All eight places. -/
def placesSpec (now : UInt64) : Query Unit 0 Unit := do
  onePlace now (Rec.Portfolio.placeOff 0)
  onePlace now (Rec.Portfolio.placeOff 1)
  onePlace now (Rec.Portfolio.placeOff 2)
  onePlace now (Rec.Portfolio.placeOff 3)
  onePlace now (Rec.Portfolio.placeOff 4)
  onePlace now (Rec.Portfolio.placeOff 5)
  onePlace now (Rec.Portfolio.placeOff 6)
  onePlace now (Rec.Portfolio.placeOff 7)

@[noinline] def placesRun (now pfl pid first count : UInt64) : SolanaM Unit :=
  unroll_entry_flat [placesSpec] ((placesSpec now).run ⟨fun _ => pfl, ⟨0, 0⟩, pid, ⟨first, count⟩⟩)

theorem placesRun_eq (now pfl pid first count : UInt64) :
    placesRun now pfl pid first count = (placesSpec now).run ⟨fun _ => pfl, ⟨0, 0⟩, pid, ⟨first, count⟩⟩ := by
  unfold placesRun
  exact DslEvent.verifiedBody_eq _ _

/-- Every open position of the portfolio is ready. -/
@[inline, dsl_unroll] def positionsReady (pfl : ι) (now : UInt64) : Query ι l Unit :=
  shared pfl (placesSpec now) (placesRun now) (placesRun_eq now)

end Percolator.Core.Impl
