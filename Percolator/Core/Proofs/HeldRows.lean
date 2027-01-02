import Percolator.Core.Proofs.HeldClear
import Percolator.Core.Proofs.HeldClose
import Percolator.Core.Proofs.HeldRefresh
import Percolator.Core.Proofs.HeldHistory
import Percolator.Core.Proofs.InitDex
import Percolator.Core.Proofs.WithdrawSane

/-!
# The rows of the table keep a holder for every contract

`HeldOpStep` for the operations that leave sizes and counts alone, for `NothingWonWithoutABankruptcy`.
-/
set_option autoImplicit false

namespace Percolator.Core.Proofs.Lent

open LeanSVM LeanSVM.Verify Percolator Percolator.Core
open Percolator.Core.Audit Percolator.Core.Audit.Positions Percolator.Core.Audit.Headline

/-- A handler keeps it in the whole transaction if it does so before empty accounts are removed. -/
theorem held_of_committed {op : UInt8} {run : Ptr → SolanaM Unit}
    (routed : Attempt.Routes Percolator.Core.program op run)
    (each : ∀ (d : Attempt run op 0), d.ok → ∀ dex k, (∀ x, Sane d.c d.pid x) → (∀ x, Sane d.committed d.pid x) →
      Listed d.c d.pid dex k → (MarketOf d.c d.pid dex k → Uncut (marketAt d.c k)) →
      (MarketOf d.after d.pid dex k → Uncut (marketAt d.after k)) → Held d.c d.pid dex k → Held d.after d.pid dex k) :
    HeldOpStep op := by
  intro dep dex k c c' metas sg data calls entry sane sane' byte step listed old new was
  refine Pays.of_call routed (Q := fun b => (∀ x, Sane b dep.progId x) →
    (MarketOf b dep.progId dex k → Uncut (marketAt b k)) → Held b dep.progId dex k) entry byte step
    (fun d ok pid same _ _ saneAfter new => ?_) sane' new
  -- the market after the removal is the market the handler left
  have back : MarketOf (removeEmptied c d.committed) dep.progId dex k →
      Uncut (marketAt (removeEmptied c d.committed) k) := by
    intro is
    have eq := committed_acct (c := c) (saneAfter dex) (.inr (.inr (.inl is)))
    have record : marketAt d.committed k = marketAt (removeEmptied c d.committed) k := by
      unfold marketAt
      rw [eq]
    rw [← record]
    refine new ?_
    unfold MarketOf at is ⊢
    rwa [eq, record]
  have held_ := each d ok dex k (fun x => by rw [pid, same]; exact sane x) (fun x => by rw [pid]; exact saneAfter x) (by rw [pid, same]; exact listed)
    (by rw [pid, same]; exact old)
  rw [d.after_eq ok, pid, same] at held_
  exact held_committed (saneAfter dex) back (held_ back was)

theorem held_of_listed {op : UInt8} {run : Ptr → SolanaM Unit}
    (routed : Attempt.Routes Percolator.Core.program op run)
    (each : ∀ (d : Attempt run op 0), d.ok → ∀ dex k, (∀ x, Sane d.c d.pid x) →
      Listed d.c d.pid dex k → (MarketOf d.c d.pid dex k → Uncut (marketAt d.c k)) →
      (MarketOf d.after d.pid dex k → Uncut (marketAt d.after k)) → Held d.c d.pid dex k → Held d.after d.pid dex k) :
    HeldOpStep op :=
  held_of_committed routed fun d ok dex k sane _ => each d ok dex k sane

theorem held_of_handler {op : UInt8} {run : Ptr → SolanaM Unit}
    (routed : Attempt.Routes Percolator.Core.program op run)
    (each : ∀ (d : Attempt run op 0), d.ok → ∀ dex k, (∀ x, Sane d.c d.pid x) →
      (MarketOf d.c d.pid dex k → Uncut (marketAt d.c k)) →
      (MarketOf d.after d.pid dex k → Uncut (marketAt d.after k)) → Held d.c d.pid dex k → Held d.after d.pid dex k) :
    HeldOpStep op :=
  held_of_listed routed fun d ok dex k sane _ old new was => each d ok dex k sane old new was

/-- So does every handler that leaves sizes and counts alone. -/
theorem held_of_still {op : UInt8} {run : Ptr → SolanaM Unit}
    (routed : Attempt.Routes Percolator.Core.program op run)
    (each : ∀ (d : Attempt run op 0), d.ok → ∀ dex k, (∀ x, Sane d.c d.pid x) → Still d.c d.after d.pid dex k) :
    HeldOpStep op :=
  held_of_handler routed fun d ok dex k sane old new was => (each d ok dex k sane).held was old new

/-- A withdrawal writes the free money of one portfolio, not a position. -/
theorem withdraw_still (d : Audit.Withdraw.Call) (ok : d.ok) (dex k : Pubkey) : Still d.c d.after d.pid dex k := by
  have p := Proofs.Withdraw.did ok
  have new := p.pflAfter ok
  have pflSize : d.pfl.old.data.size = Rec.Portfolio.accountSize.toNat := p.isPortfolio.2.2.1
  have size : d.pfl.new.data.size = d.pfl.old.data.size := by
    rw [new]
    exact Words.put_size ..
  have cases_ : ∀ a, a = d.pfl.key ∨ ((¬ MarketOf d.c d.pid dex a ∧ ¬ PortfolioOf d.c d.pid dex a) ∧
      ¬ MarketOf d.after d.pid dex a ∧ ¬ PortfolioOf d.after d.pid dex a) ∨
      d.after.acctOrEmpty a = d.c.acctOrEmpty a := fun a => by
    by_cases one : a = d.pfl.key
    · exact .inl one
    by_cases two : a = d.dest.key ∨ a = d.vault.key
    · exact .inr (.inl (p.noRecord ok two))
    refine .inr (.inr (d.after_of_onlyChanges ok p.only ?_))
    simpa only [List.mem_cons, List.not_mem_nil, or_false, not_or] using ⟨one, not_or.mp two⟩
  have places : positions d.after d.pfl.key = positions d.c d.pfl.key := by
    unfold positions
    exact congrArg _ (List.map_congr_left fun j hj =>
      (Proofs.Withdraw.yourFreeMoneyPays d ok).2.2.1 j (List.mem_range.mp hj))
  have mine : held d.after d.pfl.key k = held d.c d.pfl.key k := held_of places
  have noMarket {c : Chain} (s : (c.acctOrEmpty d.pfl.key).data.size = Rec.Portfolio.accountSize.toNat) :
      ¬ MarketOf c d.pid dex d.pfl.key := fun h => absurd (s.symm.trans h.2.1) (by decide)
  have header : portfolioAt d.after d.pfl.key =
      { portfolioAt d.c d.pfl.key with capital := d.pfl.before.capital - d.amount, bankrupt := 0 } := by
    change Rec.Portfolio.readBytes d.pfl.new.data = _
    rw [new]
    exact Proofs.Withdraw.capital_written pflSize
  have iff : PortfolioOf d.after d.pid dex d.pfl.key ↔ PortfolioOf d.c d.pid dex d.pfl.key := by
    have owner : d.pfl.new.owner = d.pfl.old.owner := by rw [new]
    unfold PortfolioOf
    rw [header, show (d.after.acctOrEmpty d.pfl.key).owner = _ from owner,
      show (d.after.acctOrEmpty d.pfl.key).data.size = _ from size,
      show byteArrayReadU32 (d.after.acctOrEmpty d.pfl.key).data 0 = _ from
        Proofs.Withdraw.capital_marker new p.isPortfolio.2.2.1,
      show byteArrayReadU32 (d.c.acctOrEmpty d.pfl.key).data 0 = _ from p.isPortfolio.2.2.2]
    exact Iff.rfl
  refine ⟨fun is => ?_, fun a => ?_⟩
  · rcases cases_ k with rfl | ⟨-, no⟩ | same
    · exact absurd is (noMarket (size.trans pflSize))
    · exact absurd is no.1
    · exact Counts.unchanged same is
  · rcases cases_ a with rfl | ⟨no, no'⟩ | same
    · exact ⟨fun was _ => ⟨iff.mpr was, mine⟩, fun now _ => ⟨iff.mp now, mine⟩⟩
    · exact ⟨fun was => absurd was no.2, fun now => absurd now no'.2⟩
    · exact Keeps.unchanged same

theorem withdraw_heldStep : HeldOpStep IxOp.withdrawCollateral :=
  held_of_still Percolator.Core.itself fun d ok dex k _ =>
    withdraw_still { d with enough := Proofs.Withdraw.atLeast d ok } ok dex k

open Percolator.Core.Audit.InitDex in
theorem initDex_still (d : Audit.InitDex.Call) (ok : d.ok) (dex k : Pubkey) : Still d.c d.after d.pid dex k := by
  refine ⟨fun is => ?_, fun a => ?_⟩
  · rcases Proofs.InitDex.untouched d ok k with same | ⟨-, now⟩
    · exact Counts.unchanged same is
    · exact absurd is.2.1 now.not_record.1
  rcases Proofs.InitDex.untouched d ok a with same | ⟨before, now⟩
  · exact Keeps.unchanged same
  · exact ⟨fun was => absurd was.2.1 before.not_record.2, fun is => absurd is.2.1 now.not_record.2⟩

theorem initDex_heldStep : HeldOpStep IxOp.initDex :=
  held_of_still Percolator.Core.itself fun d ok dex k _ =>
    initDex_still { d with enough := Nat.le_of_eq (Proofs.InitDex.exact_count d ok).symm } ok dex k

theorem clear_heldStep : HeldOpStep IxOp.clearDeadLeg :=
  held_of_handler Percolator.Core.itself fun d ok dex k sane old _ was =>
    clear_held { d with enough := Nat.le_of_eq (Proofs.ClearPosition.exactCount d ok).symm } ⟨ok, sane _⟩ dex k
      (sane dex) old was

theorem refresh_heldStep : HeldOpStep IxOp.refreshLeg :=
  held_of_handler Percolator.Core.itself fun d ok dex k sane old new was => by
    let r : PortfolioText.Call IxOp.refreshLeg := { d with enough := Proofs.PortfolioRan.refresh_count ok }
    exact refresh_held r ⟨ok, sane _⟩ dex k (sane dex) old new was

theorem liquidate_heldStep : HeldOpStep IxOp.liquidate :=
  held_of_listed Percolator.Core.itself fun d ok dex k sane listed old new was => by
    let r : PortfolioText.Call IxOp.liquidate := { d with enough := Proofs.PortfolioRan.close_count ok }
    exact close_held r ⟨ok, sane _⟩ dex k (sane dex) listed old new was

theorem deposit_held (kind : Audit.PayIn.Goal) : HeldOpStep kind.op :=
  held_of_still Percolator.Core.itself fun d ok dex k _ =>
    payIn_still (kind := kind) { d with enough := Nat.le_of_eq (Audit.PayIn.exactCount kind d ok).symm } ok dex k

theorem potPayout_held (pot : Audit.PotPayout.Pot) : HeldOpStep pot.op :=
  held_of_still Percolator.Core.itself fun d ok dex k _ =>
    potPayout_still (pot := pot) { d with enough := Nat.le_of_eq (Audit.PotPayout.exactCount pot d ok).symm } ok dex k

theorem createMarket_heldStep : HeldOpStep IxOp.createMarket :=
  held_of_handler Percolator.Core.itself fun d ok dex k sane old new was =>
    createMarket_held { d with enough := Nat.le_of_eq (Proofs.CreateMarket.exactlyFour d ok).symm } ok dex k (sane dex)
      was old new

open Percolator.Core.Audit.Cranks Percolator.Core.Audit.OwnerOps Percolator.Core.Audit.Resolve in
theorem newPfl_heldStep : HeldOpStep IxOp.initPortfolio :=
  held_of_still Percolator.Core.itself fun d ok dex k _ => by
    obtain ⟨st, post, mem, _, _, _, _, _, _, _, _, _, _, ran, _, _⟩ := d.ran_routed routes_init ok
    have count := (CheckedDispatch.exactly_ok d.fits mem ran).1
    exact newPfl_still { d with enough := Nat.le_of_eq count.symm } ok dex k

open Percolator.Core.Audit.Cranks Percolator.Core.Audit.OwnerOps Percolator.Core.Audit.Resolve in
theorem windDown_heldStep : HeldOpStep IxOp.startWindDown :=
  held_of_still Percolator.Core.itself fun d ok dex k _ => by
    obtain ⟨st, post, mem, _, _, _, _, _, _, _, _, _, _, ran, _, _⟩ := d.ran_routed routes_windDown ok
    have count := (CheckedDispatch.exactly_ok d.fits mem ran).1
    exact windDown_still { d with enough := Nat.le_of_eq count.symm } ok dex k

open Percolator.Core.Audit.Cranks Percolator.Core.Audit.OwnerOps Percolator.Core.Audit.Resolve in
theorem matcher_heldStep : HeldOpStep IxOp.setPortfolioMatcher :=
  held_of_still Percolator.Core.itself fun d ok dex k _ => by
    obtain ⟨st, post, mem, _, _, _, _, _, _, _, _, _, _, ran, _, _⟩ := d.ran_routed routes_matcher ok
    have count := (CheckedDispatch.exactly_ok d.fits mem ran).1
    exact matcher_still { d with enough := Nat.le_of_eq count.symm } ok dex k

open Percolator.Core.Audit.Cranks Percolator.Core.Audit.OwnerOps Percolator.Core.Audit.Resolve in
theorem closePortfolio_heldStep : HeldOpStep IxOp.closeAccount :=
  held_of_still Percolator.Core.itself fun d ok dex k _ => by
    obtain ⟨st, post, mem, _, _, _, _, _, _, _, _, _, _, ran, _, _⟩ := d.ran_routed routes_portfolio ok
    have count := (CheckedDispatch.exactly_ok d.fits mem ran).1
    exact closePortfolio_still { d with enough := Nat.le_of_eq count.symm } ok dex k

open Percolator.Core.Audit in
theorem closeEmptied_heldStep : HeldOpStep IxOp.closeEmptied :=
  held_of_still Percolator.Core.itself fun d ok dex k _ => by
    obtain ⟨st, post, mem, _, _, _, _, _, _, _, _, _, _, ran, _, _⟩ := d.ran_routed CloseEmptiedText.routes ok
    have count := (CheckedDispatch.exactly_ok d.fits mem ran).1
    exact closeEmptied_still { d with enough := Nat.le_of_eq count.symm } ok dex k

open Percolator.Core.Audit.Cranks Percolator.Core.Audit.OwnerOps Percolator.Core.Audit.Resolve in
theorem closeMarket_heldStep : HeldOpStep IxOp.closeMarket :=
  held_of_still Percolator.Core.itself fun d ok dex k _ => by
    obtain ⟨st, post, mem, _, _, _, _, _, _, _, _, _, _, ran, _, _⟩ := d.ran_routed routes_market ok
    have count := (CheckedDispatch.exactly_ok d.fits mem ran).1
    exact closeMarket_still { d with enough := Nat.le_of_eq count.symm } ok dex k

open Percolator.Core.Audit.Cranks Percolator.Core.Audit.OwnerOps Percolator.Core.Audit.Resolve in
theorem resolve_heldStep : HeldOpStep IxOp.resolveMarket :=
  held_of_still Percolator.Core.itself fun d ok dex k _ => by
    obtain ⟨st, post, mem, _, _, _, _, _, _, _, _, _, _, ran, _, _⟩ := d.ran_routed routes_resolve ok
    have count := (CheckedDispatch.exactly_ok d.fits mem ran).1
    exact resolve_still { d with enough := Nat.le_of_eq count.symm } ok dex k

open Percolator.Core.Audit.Cranks Percolator.Core.Audit.OwnerOps Percolator.Core.Audit.Resolve in
theorem claim_heldStep : HeldOpStep IxOp.claimResolved :=
  held_of_still Percolator.Core.itself fun d ok dex k _ => by
    obtain ⟨st, post, mem, _, _, _, _, _, _, _, _, _, _, ran, _, _⟩ := d.ran_routed routes_claim ok
    have count := (CheckedDispatch.exactly_ok d.fits mem ran).1
    exact claim_still { d with enough := Nat.le_of_eq count.symm } ok dex k

end Percolator.Core.Proofs.Lent
