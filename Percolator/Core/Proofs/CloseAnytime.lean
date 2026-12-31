import Percolator.Core.Proofs.EverybodyOutOne
import Percolator.Core.Proofs.OwnerOps

/-! # You can always close your account: `Exit.AlwaysCanClose` (`Audit/Exit.lean`) -/
set_option autoImplicit false

namespace Percolator.Core.Proofs.EverybodyOut

open LeanSVM LeanSVM.Verify Percolator Percolator.Core
open Percolator.Core.Audit Percolator.Core.Audit.Positions
open Percolator.Core.Audit.Never (vaultOf)
open Percolator.Core.Audit.Exit (free NoOpenPosition TokenInOrder CanReceive AlwaysCanClose)
open Percolator.Core.Audit.OwnerOps (ClosePfl)

/-- With no position nothing is left of the margins. -/
private theorem no_maintenance {c : Chain} {pid dex p : Pubkey} (sane : Sane c pid dex) (is : PortfolioOf c pid dex p)
    (none_ : positions c p = []) :
    (portfolioAt c p).totalMm = 0 ∧ ∀ j < MAX_LEGS.toNat, (positionIn (c.acctOrEmpty p).data j).active = 0 := by
  have idle : ∀ j < 8, (positionIn (c.acctOrEmpty p).data j).active = 0 := fun j small => by
    refine Decidable.byContradiction fun active => ?_
    have member : positionIn (c.acctOrEmpty p).data j ∈ positions c p :=
      List.mem_filter.mpr ⟨List.mem_map_of_mem (List.mem_range.mpr small), decide_eq_true active⟩
    rw [none_] at member
    cases member
  refine ⟨?_, idle⟩
  obtain ⟨-, maintenance, -, flat⟩ := (sane.2.1 p is).1
  have zero : sumOf (·.cachedMm) (c.acctOrEmpty p).data = 0 := by
    unfold sumOf
    rw [List.map_congr_left (g := fun _ => 0) fun j small => by
      dsimp only
      rw [(flat j (List.mem_range.mp small) (.inl (idle j (List.mem_range.mp small)))).2.1]
      exact ite_self _]
    decide
  exact UInt64.toNat_inj.mp (maintenance.trans zero)

theorem alwaysCanClose : AlwaysCanClose := by
  intro dep c dex p to reached is only order mine none_ can owner room fits
  have ready := payable reached is only order
  have closed : NoOpenPosition c p := fun l member => by
    rw [none_] at member
    cases member
  have positive : 0 < Impl.Withdraw.ALL := by decide
  obtain ⟨w, onChain, program, -, pflKey, destKey, signs, -, ok, after, -, arrived, -, record, legs, others, data,
    passed⟩ := takes_all ready mine closed can room positive (.inr rfl)
  obtain ⟨locked, margin⟩ := nothing_locked ready.sane mine closed
  obtain ⟨maintenance, idle⟩ := no_maintenance ready.sane mine none_
  have differ := can.differ
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at differ
  have pflOwner : p ≠ owner := differ.2.1.1
  have ownerTo : owner ≠ to := differ.2.2.1.1
  have pflTo : p ≠ to := differ.2.1.2.1
  have ownerVault : owner ≠ vaultOf c dex := differ.2.2.1.2.2.1
  have ownerStays : w.after.acctOrEmpty owner = c.acctOrEmpty owner :=
    others owner (Ne.symm pflOwner) ownerTo ownerVault
  have shell := (Withdraw.yourFreeMoneyPays w ok)
  have pflLamports : (w.after.acctOrEmpty p).lamports = (c.acctOrEmpty p).lamports := by
    rw [← pflKey, ← onChain]
    have same : w.pfl.new.lamports = w.pfl.old.lamports := congrArg (·.lamports) shell.2.1.2.1
    exact same
  have isRecord : PortfolioAt (w.after.acctOrEmpty p) dep.progId := by
    rw [← pflKey, ← program]
    exact shell.2.2.2
  have recordAfter : Rec.Portfolio.readBytes (w.after.acctOrEmpty p).data =
      { portfolioAt c p with capital := 0, bankrupt := 0 } := record
  have placesAfter : ∀ j < MAX_LEGS.toNat, positionIn (w.after.acctOrEmpty p).data j =
      positionIn (c.acctOrEmpty p).data j := by
    rw [← pflKey, ← onChain]
    exact shell.2.2.1
  have distinct : (([⟨p, true⟩, ⟨owner, true⟩] : List TxAccMeta).map TxAccMeta.key).Nodup := by
    simpa using pflOwner
  let x : ClosePfl := {
    c := w.after
    pid := dep.progId
    sg := [owner]
    ix := ⟨⟨[IxOp.closeAccount]⟩⟩
    metas := [⟨p, true⟩, ⟨owner, true⟩]
    cpi := defaultCpiHandler
    linked := []
    returns := fun _ _ => none
    enough := Nat.le_refl _
    fits := ConstructiveChainAuto.LocalTxSetup.bounds (progId := dep.progId) ⟨fun _ _ => after.order.sizes _, by
      change 2 ≤ MAX_TX_ACCOUNTS
      decide, by
      change 1 ≤ PACKET_DATA_SIZE
      decide, distinct⟩
    opcode := ⟨by
      change 0 < 1
      decide, rfl⟩
    policy := defaultCpiHandler_satisfies_cpiPolicyNested _
    unlinked := unlinked_nil }
  have allowed : x.Allowed := by
    have recordNow : x.pfl.before = { portfolioAt c p with capital := 0, bankrupt := 0 } := recordAfter
    refine ⟨rfl, distinct, rfl, List.any_eq_true.mpr ⟨⟨p, true⟩, .head _, show (p == p && true) = true by simp⟩,
      List.any_eq_true.mpr ⟨⟨owner, true⟩, .tail _ (.head _), show (owner == owner && true) = true by simp⟩, ?_, isRecord, ?_, ?_, ?_, ?_, ?_,
      ?_, ?_⟩
    · exact List.mem_singleton.mpr rfl
    · rw [recordNow]
      rfl
    · rw [recordNow]
    · rw [recordNow]
      exact locked
    · rw [recordNow]
      exact maintenance
    · rw [recordNow]
      exact margin
    · exact fun j small => (congrArg Rec.Leg.active (placesAfter j small)).trans (idle j small)
    · show Fits ((w.after.acctOrEmpty owner).lamports.toNat + (w.after.acctOrEmpty p).lamports.toNat)
      rw [ownerStays, pflLamports]
      exact fits
  have closes : x.ok := OwnerOps.portfolio_works x allowed
  obtain ⟨gone, rent, -, only_⟩ := OwnerOps.portfolio_effect x closes
  refine ⟨w, x, onChain, program, signs, data, passed, rfl, rfl, rfl, rfl, rfl, ok, closes, gone, ?_, ?_⟩
  · have kept : x.after.acctOrEmpty to = w.after.acctOrEmpty to :=
      x.after_of_onlyChanges closes only_ (by
        simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]
        exact ⟨Ne.symm pflTo, Ne.symm ownerTo⟩)
    unfold tokens at arrived ⊢
    rw [kept]
    exact arrived
  · change (x.after.acctOrEmpty owner).lamports.toNat =
      (w.after.acctOrEmpty owner).lamports.toNat + (w.after.acctOrEmpty p).lamports.toNat at rent
    rw [ownerStays, pflLamports] at rent
    exact rent

end Percolator.Core.Proofs.EverybodyOut
