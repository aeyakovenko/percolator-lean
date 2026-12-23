import Percolator.Core.Proofs.EndSane
import Percolator.Core.Proofs.NeverStep
import Percolator.Core.Proofs.Program
import Percolator.Core.Proofs.SaneAfter

/-! # Ops 16 and 17 keep a DEX sane, and they are steps of its history -/
set_option autoImplicit false

namespace Percolator.Core.Proofs.Resolve

open LeanSVM LeanSVM.Verify Percolator Percolator.Core
open Percolator.Core.Audit (MarketOf)
open Percolator.Core.Audit.Never Percolator.Core.Audit.Resolve
open Percolator.Core.Proofs.Never

theorem resolve_keepsSane : ResolveCall.KeepsSane := EndSane.resolve_sane
theorem claim_keepsSane : ClaimCall.KeepsSane := EndSane.claim_sane

theorem resolve_opStep : SaneOpStep IxOp.resolveMarket := by
  refine saneOpStep_of_handler (routes (by simp [rows] : (IxOp.resolveMarket, Impl.Resolve.resolveEntry) ∈ rows)) ?_
  intro dep d ok _ _ numbered sane
  obtain ⟨st, post, same, _, _, _, _, _, _, _, _, _, _, ran, _, _⟩ := d.ran_routed routes_resolve ok
  have count : d.metas.length = 1 := (CheckedDispatch.exactly_ok d.fits same ran).1
  let call : ResolveCall := { d with enough := Nat.le_of_eq count.symm }
  have done : call.ok := ok
  have was := (resolve_onlyIf call done).2.2.2.1
  obtain ⟨_, _, is, only⟩ := resolve_effect call done
  have named := (numbered.markets call.mkt.before.dex call.mkt.key ⟨was.2.1, was.2.2.1, was.2.2.2, rfl⟩).1
  refine sane_step_of_call call done (resolve_kept call done) (noRemains_of call done only fun k member => ?_) named
    fun dex => resolve_keepsSane call done dex (sane dex)
  obtain rfl := List.mem_singleton.mp member
  exact .inl is.1

theorem claim_opStep : SaneOpStep IxOp.claimResolved := by
  refine saneOpStep_of_handler (routes (by simp [rows] : (IxOp.claimResolved, Impl.Claim.claimEntry) ∈ rows)) ?_
  intro dep d ok _ _ numbered sane
  obtain ⟨st, post, same, _, _, _, _, _, _, _, _, _, _, ran, _, _⟩ := d.ran_routed routes_claim ok
  have count : d.metas.length = 2 := (CheckedDispatch.exactly_ok d.fits same ran).1
  let call : ClaimCall := { d with enough := Nat.le_of_eq count.symm }
  have done : call.ok := ok
  have was := (claim_onlyIf call done).2.2.2.2.2.1
  obtain ⟨-, -, -, -, -, -, mktIs, pflIs, only⟩ := claim_effect call done
  have named := (numbered.markets call.mkt.before.dex call.mkt.key ⟨was.2.1, was.2.2.1, was.2.2.2, rfl⟩).1
  refine sane_step_of_call call done (claim_kept call done) (noRemains_of call done only fun k member => ?_) named
    fun dex => claim_keepsSane call done dex (sane dex)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl
  · exact .inl mktIs.1
  · exact .inl pflIs.1

end Percolator.Core.Proofs.Resolve
