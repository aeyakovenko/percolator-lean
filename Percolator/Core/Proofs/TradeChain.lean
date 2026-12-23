import Percolator.Core.Proofs.TradeBefore
import Percolator.Core.Proofs.TradeBridge
import Percolator.Core.Proofs.PortfolioAttempt
import LeanSVM.Verify.OfferCallChecked

/-!
# The accounts of a trade are those of the chain

`FromChain`: what the program reads is what the chain holds. `markets_ok`: the passed accounts that the program admits
are different markets of this DEX.
-/
set_option autoImplicit false

namespace Percolator.Core.Proofs.TradeChain

open LeanSVM LeanSVM.Verify LeanSVM.Verify.Query LeanSVM.Verify.VerifiedHandler
open LeanSVM.Verify.OfferCall (OfferCall)
open Percolator Percolator.Core Percolator.Core.Audit Percolator.Core.Audit.Positions
open Percolator.Core.Impl.TradeRecords (holdings marketSpec)
open Percolator.Core.Proofs.TradeFolds (Trade idAt ok_bind)

variable {n : Nat} {len : UInt64} {la : Nat} {L A γ o : Type}
variable {h : Trade n len la L A γ o} {a b : Fin n} {both : Bool}

structure FromChain (c : Chain) (x : Query.Inputs (Fin n)) : Prop where
  acct : ∀ i, x.acct i = c.acctOrEmpty (x.key i)
  rest : ∀ e ∈ x.rest, e.acct = c.acctOrEmpty e.key
  small : (∀ i, (x.acct i).data.size < 2 ^ 64) ∧ ∀ e ∈ x.rest, e.acct.data.size < 2 ^ 64
  /-- No passed account is listed twice, if none is marked so. -/
  apart : (∀ e ∈ x.rest, e.dup = false) → (x.rest.map (·.key)).Nodup ∧ ∀ e ∈ x.rest, ∀ i, e.key ≠ x.key i

theorem from_inputs {c : Chain} {ms : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray} (pid : Pubkey)
    (bounds : AgaveTxBounds c ms sg ix) (count : n ≤ ms.length) :
    FromChain c (trailingInputs c ms sg ix pid (prefixIndex n count) n) := by
  have first (j : Fin ms.length) (once : (trailingEntry c ms sg j).dup = false) (i : Nat) (lt : i < j.val) :
      ms[i].key ≠ ms[j].key := fun same => by
    refine of_decide_eq_false once (List.mem_map.mpr ⟨ms[i], ?_, same⟩)
    exact List.mem_iff_getElem.mpr ⟨i, by
      rw [List.length_take]
      omega, List.getElem_take ..⟩
  refine ⟨fun _ => rfl, fun e he => ?_, ⟨fun i => ?_, fun e he => ?_⟩, fun once => ⟨?_, fun e he i => ?_⟩⟩
  · obtain ⟨j, -, rfl⟩ := mem_trailingEntries he
    rfl
  · exact PortfolioAttempt.small bounds (List.getElem_mem (prefixIndex n count i).isLt)
  · obtain ⟨j, -, rfl⟩ := mem_trailingEntries he
    exact PortfolioAttempt.small bounds (List.getElem_mem j.isLt)
  · change ((trailingEntries c ms sg n).map (·.key)).Nodup
    change ∀ e ∈ trailingEntries c ms sg n, e.dup = false at once
    unfold trailingEntries at once ⊢
    rw [List.map_map, List.Nodup, List.pairwise_map, List.pairwise_iff_getElem]
    intro i j hi hj lt same
    have mem := once _ (List.mem_map_of_mem (List.getElem_mem hj))
    refine first _ mem _ ?_ same
    rw [List.getElem_drop, List.getElem_drop, List.getElem_finRange, List.getElem_finRange]
    exact Nat.add_lt_add_left lt n
  · have full := once e he
    obtain ⟨j, le, rfl⟩ := mem_trailingEntries he
    exact (first j full i.val (Nat.lt_of_lt_of_le i.isLt le)).symm

/-- What Op 11 and Op 23 ask of a passed market. Account 0 is the DEX. -/
structure Markets (h : Trade n len la L A γ o) (dex : Fin n) : Prop where
  spec : h.reads.market = marketSpec
  refs : h.reads.backRefs = [(Rec.Market.dexOff, dex)]

theorem market_ok {dex : Fin n} (is : Markets h dex) {c : Chain} {x : Query.Inputs (Fin n)} (from_ : FromChain c x)
    {e : TrailEntry} (he : e ∈ x.rest) (admitted : h.admit x e = .ok ()) :
    e.dup = false ∧ e.writable = true ∧ MarketOf c x.pid (x.key dex) e.key := by
  obtain ⟨once, sat⟩ := OfferCall.Join.admit_ok h admitted
  rw [is.spec] at sat
  have acct := from_.rest e he
  refine ⟨once, sat.writable rfl, ?_, ?_, ?_, ?_⟩
  · rw [← acct]
    exact sat.owner
  · rw [← acct]
    exact PortfolioAttempt.size_eq (from_.small.2 e he) (sat.exactSize _ rfl)
  · rw [← acct]
    exact sat.tag 0 _ rfl
  · rw [OfferCall.Ask.admit_eq h x e once] at admitted
    split at admitted
    · cases admitted
    · split at admitted
      · next refs =>
        have back := refs (Rec.Market.dexOff, dex) (is.refs ▸ List.mem_cons_self)
        rw [acct] at back
        exact back
      · cases admitted

end Percolator.Core.Proofs.TradeChain
