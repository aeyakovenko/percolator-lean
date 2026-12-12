import Percolator.Verify.TypedCoreNoninterference
import Percolator.Verify.TypedTradeAndLiqSpecs
import Percolator.Verify.TypedCoreNiRefreshClaimSupport

namespace Percolator.Verify.TypedCoreNiRefreshClaim
open LeanSVM LeanSVM.Verify LeanSVM.Math LeanSVM.Verify.MathSpecs
open Percolator.Core.Kernels Percolator.Core.Kernels.Specs
open TypedChainComposition TypedCoreNoninterference TypedTradeWire1 TypedKernelInvPfl

open TypedCoreNiRefreshClaimSupport

private theorem req_market_pure (p q e : Ptr) : SvmPeel.PureOp (Leg.require_market p q e) :=
  ⟨PureM.requireKeyEq _ _ _⟩
attribute [local instance] req_market_pure

set_option hygiene false in
local macro "prefix_run " handler:ident : tactic => `(tactic|
  (unfold $handler at run
   obtain ⟨⟨dv, mv, pv, slice, pid⟩, parsed, hp, h⟩ := (bind_ok_iff ..).mp run
   dsimp only at h
   obtain ⟨_, s1, hc, h⟩ := (bind_ok_iff ..).mp h
   obtain ⟨_, s2, hd, h⟩ := (bind_ok_iff ..).mp h
   obtain ⟨_, s3, hf, h⟩ := (bind_ok_iff ..).mp h
   obtain ⟨u, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ :=
     dmp_prefix defaultCpiHandler bounds hp hc hd hf
   have pf := u.pf
   refine commit_flat u ?_ flat
   change Effect (serializeTxWithCpi c metas sg ix p defaultCpiHandler) post
     (u.b.dataPtr 0) (u.b.dataPtr 1) (u.b.dataPtr 2)
   generalize hs0 : serializeTxWithCpi c metas sg ix p defaultCpiHandler = s0 at h ⊢))

/-- A successful permissionless resolved claim preserves the protected portfolio. -/
theorem claimResolved_preserves_flat_nondelegated
    {c : AccountDb} {metas : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray}
    {p d o k : Pubkey} {n : Nat} {post : SvmState}
    (flat : FlatNonDelegatedPortfolioAt p d o c k n) (bounds : AgaveTxBounds c metas sg ix)
    (run : Core.TradeAndLiqOps.handleClaimResolved ACC_MEM_LO
      (serializeTx c metas sg ix p) = .ok () post) :
    FlatNonDelegatedPortfolioAt p d o (commitTx c metas sg post) k n := by
  prefix_run Core.TradeAndLiqOps.handleClaimResolved
  svm_peel_all h
  obtain ⟨idx, sf, find, h⟩ := (bind_ok_iff ..).mp h
  obtain ⟨same, _⟩ := findLegLoop_spec (h := find)
  subst sf
  svm_peel_step h
  have hi : idx.toNat < 8 := UInt64.lt_iff_toNat_lt.mp hg
  svm_peel_all h
  rcases dmp_ifRun h with ⟨_, h⟩ | ⟨_, h⟩
  · svm_peel_step h
    exact effect_claim pf hi _ _ h
  · obtain ⟨pay, st, hp, h⟩ := (bind_ok_iff ..).mp h
    have room := TypedCommitAndSplBridge.serializeTxWithCpi_stackRoom c metas sg ix p defaultCpiHandler
      (k := 8) (by omega)
    rw [hs0] at room
    exact effect_trans (effect_stack pf (mulDiv64_step room hp).2.2.2.1) (effect_claim pf hi _ _ h)

/-- A successful refresh preserves flatness, delegation, identity and the capital lower bound. -/
theorem refreshLeg_preserves_flat_nondelegated
    {c : AccountDb} {metas : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray}
    {p d o k : Pubkey} {n : Nat} {post : SvmState}
    (flat : FlatNonDelegatedPortfolioAt p d o c k n) (bounds : AgaveTxBounds c metas sg ix)
    (run : Core.TradeAndLiqOps.handleRefreshLeg ACC_MEM_LO
      (serializeTx c metas sg ix p) = .ok () post) :
    FlatNonDelegatedPortfolioAt p d o (commitTx c metas sg post) k n := by
  prefix_run Core.TradeAndLiqOps.handleRefreshLeg
  svm_peel_step h
  obtain ⟨slot, sc, clock, h⟩ := (bind_ok_iff ..).mp h
  have room := TypedCommitAndSplBridge.serializeTxWithCpi_stackRoom c metas sg ix p defaultCpiHandler
    (k := 96) (by omega)
  rw [hs0] at room
  have step := o13_clock (room.mono (by omega)) clock
  have rs : StackRoom sc 56 := step.2.room_after room
  refine effect_trans (effect_stack pf step.1) ?_
  svm_peel_all h
  obtain ⟨idx, sf, find, h⟩ := (bind_ok_iff ..).mp h
  obtain ⟨same, first⟩ := findLegLoop_spec (h := find)
  subst sf
  svm_peel_step h
  have hi : idx.toNat < 8 := UInt64.lt_iff_toNat_lt.mp hg
  have active := o10_first first hi
  svm_peel_step h
  rcases dmp_ifRun h with ⟨_, h⟩ | ⟨_, h⟩
  all_goals
    svm_peel_step h
    rcases dmp_ifRun h with ⟨_, h⟩ | ⟨_, h⟩
    · svm_peel_step h
      have side := hg
      rcases dmp_ifRun h with ⟨_, h⟩ | ⟨_, h⟩
      all_goals
        svm_peel_step h
        obtain ⟨_, _, hp, h⟩ := (bind_ok_iff ..).mp h
        obtain ⟨_, st⟩ := mulDiv64CeilSat_spec (by decide) (rs.mono (by omega)) hp
        svm_peel_all h
        refine ⟨(o10_probe_cert pf hi _ st.2.1 ((storeU8_ok_iff ..).mpr rfl) h).1, fun fs => ?_⟩
        have flatSide := (fs.1 idx hi).resolve_left active
        exact (side.1 flatSide).elim
    · svm_peel_step h
      obtain ⟨_, settled, hs, hf⟩ := (bind_ok_iff ..).mp h
      exact effect_trans (effect_settle pf hi slot rs active hs) (effect_free pf hi hf)

end Percolator.Verify.TypedCoreNiRefreshClaim

#audit_namespace "Percolator.Verify.TypedCoreNiRefreshClaim."
