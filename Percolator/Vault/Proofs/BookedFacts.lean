import Percolator.Vault.Proofs.QueueFresh
import Percolator.Vault.Impl.VaultPause

/-!
# Percolator.Vault.Proofs.BookedFacts

What the check of one position (`booked`) says about the portfolio and the position's market, and that it reads only
inside them.
-/
namespace Percolator.PercolatorVault.Queue

open LeanSVM LeanSVM.Verify LeanSVM.Verify.Query LeanSVM.Verify.DslLoop LeanSVM.Verify.VerifiedHandler
open LeanSVM.Verify.ConstructiveChainAuto
open Percolator Percolator.PercolatorVault Percolator.Vault.Audit.Queue

private theorem except_bind {α β : Type} {m : Except UInt64 α} {f : α → Except UInt64 β} {b : β}
    (ok : (m >>= f) = .ok b) : ∃ a, m = .ok a ∧ f a = .ok b := by
  cases m with
  | error e => cases ok
  | ok a => exact ⟨a, rfl, ok⟩

/-- What the last check of `booked` passed. -/
private theorem inOrder_of {gains : Bool} {status : UInt8} {k entry : UInt64} (b : Bool)
    (is : (if gains then status == STATUS_RESOLVED || decide (k ≤ entry) else decide (entry ≤ k)) = b)
    (holds : b = true) : if gains then status = STATUS_RESOLVED ∨ k ≤ entry else entry ≤ k := by
  subst holds
  cases gains
  · exact of_decide_eq_true is
  · simp only [↓reduceIte, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq] at is ⊢
    exact is

/-- An open position that passed `booked` has its market among the trailing accounts, of the vault's Core, and the two
    indexes are in the order asked for. -/
theorem booked_open {x : Inputs (Fin 5)} {gains : Bool} {i : Fin 8}
    (ok : (booked (l := 1) true gains i).eval x = .ok ())
    (live : (byteArrayRead (x.acct 1).data (legOff i LegOff.active) != 0 &&
      byteArrayRead (x.acct 1).data (legOff i LegOff.side) != SIDE_FLAT) = true) :
    ∃ e ∈ x.rest, e.key = byteArrayReadPubkey (x.acct 1).data (legOff i LegOff.market) ∧
      e.acct.owner = byteArrayReadPubkey (x.acct 0).data PvOff.percProg.toNat ∧ e.acct.lamports ≠ 0 ∧
      UInt64.ofNat e.acct.data.size = Market.size ∧
      byteArrayReadU32 e.acct.data MktOff.magic.toNat = MAGIC_MARKET ∧
      (let k := byteArrayReadU64 e.acct.data
          (if byteArrayRead (x.acct 1).data (legOff i LegOff.side) = SIDE_LONG then MktOff.kLong
            else MktOff.kShort).toNat
       let entry := byteArrayReadU64 (x.acct 1).data (legOff i LegOff.entryK)
       if gains then byteArrayRead e.acct.data MktOff.status.toNat = STATUS_RESOLVED ∨ k ≤ entry
       else entry ≤ k) := by
  dsl_unpack booked at ok
  obtain ⟨a, active, side, isSide, ok⟩ := ok
  obtain rfl : byteArrayRead (x.acct 1).data (legOff i LegOff.active) = a := Except.ok.inj active
  obtain rfl : byteArrayRead (x.acct 1).data (legOff i LegOff.side) = side := Except.ok.inj isSide
  simp only [Bool.true_and] at ok
  rw [ite_eq_left live] at ok
  dsl_unpack findTrailing at ok
  dsl_unpack withTrailing at ok
  obtain ⟨e, found, ok⟩ := except_bind ok
  obtain ⟨_, checked, ok⟩ := except_bind ok
  obtain ⟨owned, ownedRead, ok⟩ := except_bind ok
  obtain ⟨_, ownerCheck, ok⟩ := except_bind ok
  obtain ⟨_, lamports, ok⟩ := except_bind ok
  obtain ⟨_, sized, ok⟩ := except_bind ok
  obtain ⟨k, kRead, ok⟩ := except_bind ok
  obtain ⟨entry, entryRead, ok⟩ := except_bind ok
  obtain ⟨status, statusRead, last⟩ := except_bind ok
  obtain ⟨member, key, -⟩ := findEval_ok found
  have sat := (AccountSpec.check_eval_ok_iff (l := 1) none positionMarketSpec (x.extend e)).mp checked
  obtain rfl : byteArrayReadU64 e.acct.data
      (if byteArrayRead (x.acct 1).data (legOff i LegOff.side) = SIDE_LONG then MktOff.kLong
        else MktOff.kShort).toNat = k := Except.ok.inj kRead
  obtain rfl : byteArrayReadU64 (x.acct 1).data (legOff i LegOff.entryK) = entry := Except.ok.inj entryRead
  obtain rfl : byteArrayRead e.acct.data MktOff.status.toNat = status := Except.ok.inj statusRead
  obtain rfl : decide (e.acct.owner = byteArrayReadPubkey (x.acct 0).data PvOff.percProg.toNat) = owned :=
    Except.ok.inj ownedRead
  refine ⟨e, member, key, ?_, ?_, exactSize_ok sized, sat.tag _ _ rfl, ?_⟩
  · change (if _ then _ else _) = _ at ownerCheck
    split at ownerCheck
    next holds => exact of_decide_eq_true holds
    next => cases ownerCheck
  · change (if (e.acct.lamports != 0) = true then _ else _) = _ at lamports
    split at lamports
    next holds => simpa using holds
    next => cases lamports
  · generalize is : (if gains = true then
        byteArrayRead e.acct.data MktOff.status.toNat == STATUS_RESOLVED ||
          decide (byteArrayReadU64 e.acct.data (if byteArrayRead (x.acct 1).data (legOff i LegOff.side) = SIDE_LONG then
            MktOff.kLong else MktOff.kShort).toNat ≤ byteArrayReadU64 (x.acct 1).data (legOff i LegOff.entryK))
      else decide (byteArrayReadU64 (x.acct 1).data (legOff i LegOff.entryK) ≤ byteArrayReadU64 e.acct.data
        (if byteArrayRead (x.acct 1).data (legOff i LegOff.side) = SIDE_LONG then
          MktOff.kLong else MktOff.kShort).toNat)) = b
    change (if (if gains = true then
        byteArrayRead e.acct.data MktOff.status.toNat == STATUS_RESOLVED ||
          decide (byteArrayReadU64 e.acct.data (if byteArrayRead (x.acct 1).data (legOff i LegOff.side) = SIDE_LONG then
            MktOff.kLong else MktOff.kShort).toNat ≤ byteArrayReadU64 (x.acct 1).data (legOff i LegOff.entryK))
      else decide (byteArrayReadU64 (x.acct 1).data (legOff i LegOff.entryK) ≤ byteArrayReadU64 e.acct.data
        (if byteArrayRead (x.acct 1).data (legOff i LegOff.side) = SIDE_LONG then
          MktOff.kLong else MktOff.kShort).toNat)) = true
      then (Except.ok () : Except UInt64 Unit) else .error PErr.stalePortfolioLeg) = .ok () at last
    rw [is] at last
    refine inOrder_of b is ?_
    cases b
    · cases last
    · rfl

/-- A position's check reads only the vault, the eight positions and the market it looks up. -/
theorem booked_bounded (on gains : Bool) (i : Fin 8) (x : Inputs (Fin 5))
    (vault : UInt64.ofNat (x.acct 0).data.size = PvOff.size)
    (size : UInt64.ofNat (x.acct 1).data.size = PflOff.size) : (booked (l := 1) on gains i).bounded x := by
  unfold booked
  refine ⟨legFits size i _ 1 (by decide), fun active _ => ⟨legFits size i _ 1 (by decide), fun side _ => ?_⟩⟩
  dsimp only
  split
  case isFalse => trivial
  refine ⟨legFits size i _ 32 (by decide), fun e _ =>
    ⟨AccountSpec.check_bounded none positionMarketSpec (by decide) _, fun _ _ => ?_⟩⟩
  have vaultFits : Query.Fits (x.extend e) (some 0) PvOff.percProg 32 := by
    unfold Query.Fits AccountRegion.fits
    change _ ≤ (UInt64.ofNat (x.acct 0).data.size).toNat
    rw [vault]
    decide
  have leg : UInt64.ofNat ((x.extend e).acct (some 1)).data.size = PflOff.size := size
  have fits : ∀ off : UInt64, ∀ w, UInt64.ofNat ((x.extend e).acct none).data.size = Market.size →
      off.toNat + w ≤ Market.size.toNat → Query.Fits (x.extend e) none off w := by
    intro off w sized h
    unfold Query.Fits AccountRegion.fits
    rw [sized]
    exact h
  refine ⟨⟨trivial, vaultFits⟩, fun _ _ => ⟨trivial, fun _ _ =>
    ⟨⟨trivial, fun _ _ => trivial⟩, fun _ _ => ⟨⟨trivial, fun _ _ => trivial⟩, fun _ sized => ?_⟩⟩⟩⟩
  have market := exactSize_ok sized
  refine ⟨fits _ _ market (by split <;> decide), fun _ _ => ⟨legFits leg i _ 8 (by decide), fun _ _ =>
    ⟨fits _ _ market (by decide), fun _ _ => trivial⟩⟩⟩

end Percolator.PercolatorVault.Queue
