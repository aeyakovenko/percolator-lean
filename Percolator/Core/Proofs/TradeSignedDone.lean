import Percolator.Core.Audit.TradeOp11
import Percolator.Core.Proofs.TradeBefore
import Percolator.Core.Proofs.TradeBridge
import Percolator.Core.Proofs.PortfolioMoney
import Percolator.Core.Proofs.TradeCame
import Percolator.Core.Proofs.TradeFine
import Percolator.Core.Proofs.TradeSignedAfter
import Percolator.Core.Proofs.TradeSignedRead
import Percolator.Core.Proofs.TradeViews

/-!
# An accepted Op 11 is `Done`

`done`: from a successful `Call` in a sane DEX, the first pass (`TradeBefore`), the second pass (`TradeAfter`) and the
accounts that are written (`TradeCame`). `signed`: both owners signed.
-/
set_option autoImplicit false

namespace Percolator.Core.Proofs.TradeSignedDone

open LeanSVM LeanSVM.Verify LeanSVM.Verify.Query LeanSVM.Verify.VerifiedHandler LeanSVM.Verify.DslArith
open LeanSVM.Verify.OfferCall (OfferCall)
open LeanSVM.Verify.OfferCall.OfferCall (Replied)
open Percolator Percolator.Core Percolator.Core.Audit Percolator.Core.Audit.Positions
open Percolator.Core.Audit.TradeText
open Percolator.Core.Audit.TradeOp11 (Call)
open Percolator.Core.Impl.Trade (call Order)
open Percolator.Core.Impl.TradeFill (Position Purse)
open Percolator.Core.Impl.TradeRecords (holdings)
open Percolator.Core.Proofs.TradeDone (positionOf read termsOf bookOf purseOf YoungFor Header Written)
open Percolator.Core.Proofs.TradeFolds (idAt One ok_bind)
open Percolator.Core.Proofs.TradeRows (Good Rows held)
open Percolator.Core.Proofs.TradeBefore (Checked before_ok guard)
open Percolator.Core.Proofs.TradeSignedRead (Read read_ok)

/-! ### What the handler saw -/

/-- The inputs of the call, as the handler reads them. -/
def seen (t : Call) (count : 5 ≤ t.metas.length) : Query.Inputs (Fin 5) :=
  trailingInputs t.c t.metas t.sg t.ix t.pid (prefixIndex 5 count) 5

theorem ran (t : Call) (ok : t.ok) : ∃ count : 5 ≤ t.metas.length, ∃ b out,
    call.before (seen t count) t.c.slot = .ok b ∧ t.calls = [] ∧
    call.after (seen t count) (seen t count) b () = .ok out ∧ Replied t.c t.c t.committed t.pid out := by
  obtain ⟨post, run⟩ := ok
  have committed : t.committed = commitIx t.c t.metas t.sg post := by
    unfold Attempt.committed
    rw [run]
  have calls : t.calls = post.cpiCalls := by
    unfold Attempt.calls
    rw [run]
  exact Percolator.Core.Impl.Trade.ran t.c t.committed t.metas t.sg t.ix t.pid t.calls t.start.cpiHandler t.fits
    (by decide) ⟨t.start, post, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, t.policy, t.unlinked, run,
      committed, calls.symm⟩

theorem before_read {x : Query.Inputs (Fin 5)} {slot : UInt64}
    {b : OfferCall.Asked Impl.TradeRecords.Read Impl.TradeRecords.St} (ok : call.before x slot = .ok b) :
    ∃ a, (guardedRead call.reads.specs Err.invalidAccountData call.reads.distinct call.reads.read).eval x = .ok a := by
  unfold OfferCall.OfferCall.before at ok
  obtain ⟨-, ok⟩ := guard ok
  obtain ⟨-, ok⟩ := guard ok
  obtain ⟨a, read, -⟩ := ok_bind ok
  exact ⟨a, read⟩

theorem size_lt (t : Call) (i : Fin t.metas.length) : (t.c.acctOrEmpty t.metas[i].key).data.size < 2 ^ 64 := by
  have room := t.fits.2.1 _ (List.getElem_mem i.isLt)
  exact Nat.lt_of_le_of_lt (Nat.le_add_right _ _) room

theorem size_is {size : Nat} {n : UInt64} (small : size < 2 ^ 64) (is : UInt64.ofNat size = n) : size = n.toNat := by
  have := congrArg UInt64.toNat is
  rwa [UInt64.toNat_ofNat', Nat.mod_eq_of_lt small] at this

/-- A passed account: what it held, and it is a market of this DEX. -/
structure Passed_ (t : Call) (x : Query.Inputs (Fin 5)) (e : TrailEntry) : Prop where
  acct : e.acct = t.c.acctOrEmpty e.key
  market : MarketOf t.c t.pid (x.key 0) e.key

theorem passed_ok (t : Call) (count : 5 ≤ t.metas.length) {e : TrailEntry} (mem : e ∈ (seen t count).rest)
    (admit : call.admit (seen t count) e = .ok ()) : Passed_ t (seen t count) e := by
  obtain ⟨j, -, is⟩ := mem_trailingEntries mem
  have acct : e.acct = t.c.acctOrEmpty e.key := by
    rw [is]
    rfl
  have small : e.acct.data.size < 2 ^ 64 := by
    rw [is]
    exact size_lt t j
  unfold OfferCall.OfferCall.admit at admit
  split at admit
  · cases admit
  obtain ⟨_, check, admit⟩ := ok_bind admit
  have sat := (AccountSpec.check_eval_ok_iff ..).mp check
  have size : e.acct.data.size = Rec.Market.size.toNat := size_is small (sat.exactSize Rec.Market.size rfl)
  have marker : byteArrayReadU32 e.acct.data 0 = MAGIC_MARKET := sat.tag 0 MAGIC_MARKET rfl
  have owner : e.acct.owner = t.pid := by exact sat.owner
  have dex : byteArrayReadPubkey e.acct.data Rec.Market.dexOff.toNat = (seen t count).key 0 := by
    refine Decidable.byContradiction fun no => ?_
    have refs : call.reads.backRefs = [(Rec.Market.dexOff, 0)] := rfl
    have ne : (byteArrayReadPubkey e.acct.data Rec.Market.dexOff.toNat != (seen t count).key 0) = true :=
      bne_iff_ne.mpr no
    rw [refs, List.forIn_cons] at admit
    simp only [ne, ite_true] at admit
    cases admit
  exact ⟨acct, by rw [← acct]; exact owner, by rw [← acct]; exact size, by rw [← acct]; exact marker,
    by unfold marketAt; rw [← acct]; exact dex⟩

theorem portfolio_ok (t : Call) (count : 5 ≤ t.metas.length) {a : Impl.TradeRecords.Read}
    (r : Read (seen t count) a) (i : Fin 5) (is : i = 1 ∨ i = 2) :
    PortfolioOf t.c t.pid ((seen t count).key 0) ((seen t count).key i) := by
  have sat : Impl.TradeRecords.portfolioSpec.Sat (seen t count) i := by
    have one : (1, Impl.TradeRecords.portfolioSpec) ∈ call.reads.specs :=
      List.mem_cons_of_mem _ List.mem_cons_self
    have two : (2, Impl.TradeRecords.portfolioSpec) ∈ call.reads.specs :=
      List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)
    rcases is with h | h <;> rw [h]
    · exact r.specs _ one
    · exact r.specs _ two
  have owner : ((seen t count).acct i).owner = t.pid := sat.owner
  have marker : byteArrayReadU32 ((seen t count).acct i).data 0 = Rec.Portfolio.marker := sat.tag 0 MAGIC_PORTFOLIO rfl
  have dex : byteArrayReadPubkey ((seen t count).acct i).data Rec.Portfolio.dexOff.toNat = (seen t count).key 0 := by
    rcases is with h | h <;> rw [h]
    · exact r.dex.1
    · exact r.dex.2
  have at_ : (seen t count).acct i = t.c.acctOrEmpty t.metas[(prefixIndex 5 count i).val].key := rfl
  have small : ((seen t count).acct i).data.size < 2 ^ 64 := by
    rw [at_]
    exact size_lt t ⟨(prefixIndex 5 count i).val, (prefixIndex 5 count i).isLt⟩
  have size : ((seen t count).acct i).data.size = Rec.Portfolio.accountSize.toNat :=
    size_is small (sat.exactSize Rec.Portfolio.accountSize rfl)
  exact ⟨owner, size, marker, dex⟩

/-! ### What the sane state says -/

/-- The side and the units of a record belong together. -/
theorem kind_of {c : Chain} {pid dex p : Pubkey} (sane : Sane c pid dex) (is : PortfolioOf c pid dex p)
    {l : Rec.Leg} (mem : l ∈ positions c p) : TradeLook.Kind (marketAt c l.market) l := by
  obtain ⟨-, -, -, each⟩ := sane.2.1 p is
  obtain ⟨isM, -, -, side, flat, -⟩ := each l mem
  refine ⟨side, flat, fun some => ?_⟩
  have sums := sane.1 [p] (by simp) (fun q hq => by rwa [List.mem_singleton.mp hq]) l.market isM
  have here : l ∈ (positions c p).filter (·.market = l.market) := List.mem_filter.mpr ⟨mem, by simp⟩
  have part (s : UInt8) (side_ : l.side = s) : l.rawBasis.toNat ≤
      (((positions c p).filter (·.market = l.market)).map (Positions.units s)).sum := by
    have one : Positions.units s l = l.rawBasis.toNat := by
      unfold Positions.units
      rw [ite_eq_left side_]
    exact one ▸ PortfolioMoney.le_sum (f := Positions.units s) here
  unfold heldIn at sums
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero] at sums
  unfold sideUnits
  rcases side.resolve_left some with h | h
  · rw [ite_eq_left (beq_iff_eq.mpr h)]
    exact Nat.le_trans (part _ h) sums.1
  · rw [ite_eq_right (by rw [h]; decide)]
    exact Nat.le_trans (part _ h) sums.2.1

theorem within_of {c : Chain} {pid dex k : Pubkey} (sane : Sane c pid dex) (isM : MarketOf c pid dex k) :
    TradeFine.Within (termsOf (marketAt c k)) (bookOf (marketAt c k)) := by
  obtain ⟨-, oiL, oiS, -, -, -, -, notional, ⟨-, mmim⟩, imb, -, -, minm, -⟩ := sane.2.2.1 k isM
  have maxOi : MAX_OI.toNat = 10 ^ 13 := by decide
  have most : MAX_MKT_NOTIONAL.toNat = 10 ^ 17 := by decide
  have pos : POS_SCALE.toNat = 1000000 := by decide
  have bps : BPS_DEN.toNat = 10000 := by decide
  have l := UInt64.le_iff_toNat_le.mp oiL
  have s := UInt64.le_iff_toNat_le.mp oiS
  have mm := UInt64.le_iff_toNat_le.mp minm
  have i := UInt64.le_iff_toNat_le.mp imb
  have m := UInt64.le_iff_toNat_le.mp mmim
  rw [most, pos] at notional
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact ⟨by change (marketAt c k).oiLong.toNat ≤ _; omega, by change (marketAt c k).oiShort.toNat ≤ _; omega⟩
  · exact notional
  · change (marketAt c k).minMm.toNat ≤ _
    omega
  · exact ⟨by change (marketAt c k).mmBps.toNat ≤ _; omega, by change (marketAt c k).imBps.toNat ≤ _; omega⟩

end Percolator.Core.Proofs.TradeSignedDone
