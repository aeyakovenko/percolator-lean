import Percolator.Verify.TypedCoreExactRules
import LeanSVM.Verify.Hygiene

/-!
# Astra W92 - accepted `CreateMarket` parameter-safety inequalities

Every risk parameter of a market born from a successful compiled `handleCreateMarket` obeys the
exact guard inequalities of the handler: the oracle staleness window `1 ≤ maxStaleness ≤
MAX_STALENESS`, the strict IM-to-MM gap `0 < mmBps < imBps ≤ BPS_DEN`, the liquidation-fee cap
`liqFeeBps ≤ mmBps`, the movement cap `maxMoveBps ≤ 1500`, the five-move bound
`k5MoveBps + liqAtP5 ≤ mmBps`, and the same-slot sandwich gap `mmBps + maxMoveBps ≤ imBps`.

The record-level birth facts come from the compiled handler specification
`TypedCoreExactRules.handleCreateMarket_birth_rules`. This module extracts the accepted
parameter-safety inequalities from it and names each guard family separately.
-/
namespace Percolator.Verify.TypedMarketCreateRules
open LeanSVM LeanSVM.Verify LeanSVM.Math
open Percolator Percolator.Core.SimpleOps Percolator.TypedAccounts
open TypedCoreExactRules (BirthRules k5MoveBps liqAtP5 handleCreateMarket_birth_rules)

/-- The accepted `CreateMarket` parameter-safety inequalities, read off the created market record:
    oracle staleness / wind-down window bounds, the IM-to-MM gap, the liquidation-fee cap, the
    movement cap, the five-move maintenance/initial-margin relationship and the sandwich gap. -/
def CreateMarketBounds (m : Market) : Prop :=
  1 ≤ m.maxStaleness.toNat ∧ m.maxStaleness.toNat ≤ MAX_STALENESS.toNat ∧
    0 < m.mmBps.toNat ∧ m.mmBps.toNat < m.imBps.toNat ∧ m.imBps.toNat ≤ BPS_DEN.toNat ∧
    m.liqFeeBps.toNat ≤ m.mmBps.toNat ∧ m.maxMoveBps.toNat ≤ 1500 ∧
    k5MoveBps m.maxMoveBps.toNat + liqAtP5 m.maxMoveBps.toNat m.liqFeeBps.toNat ≤ m.mmBps.toNat ∧
    m.mmBps.toNat + m.maxMoveBps.toNat ≤ m.imBps.toNat

/-- Oracle staleness / wind-down window bounds accepted at market birth. -/
theorem accepted_staleness_window {m : Market} (h : CreateMarketBounds m) :
    1 ≤ m.maxStaleness.toNat ∧ m.maxStaleness.toNat ≤ MAX_STALENESS.toNat :=
  ⟨h.1, h.2.1⟩

/-- The strict IM-to-MM gap accepted at market birth (`mmBps < imBps`, both inside `BPS_DEN`). -/
theorem accepted_im_mm_gap {m : Market} (h : CreateMarketBounds m) :
    0 < m.mmBps.toNat ∧ m.mmBps.toNat < m.imBps.toNat ∧ m.imBps.toNat ≤ BPS_DEN.toNat :=
  ⟨h.2.2.1, h.2.2.2.1, h.2.2.2.2.1⟩

/-- The liquidation-fee cap accepted at market birth. -/
theorem accepted_liq_fee_cap {m : Market} (h : CreateMarketBounds m) :
    m.liqFeeBps.toNat ≤ m.mmBps.toNat :=
  h.2.2.2.2.2.1

/-- The movement / price-step cap accepted at market birth. -/
theorem accepted_movement_cap {m : Market} (h : CreateMarketBounds m) :
    m.maxMoveBps.toNat ≤ 1500 :=
  h.2.2.2.2.2.2.1

/-- The five-move maintenance/initial-margin relationship accepted at market birth: the five-slot
    move plus the post-jump liquidation fee stay inside `mmBps`, and `mmBps + maxMoveBps ≤ imBps`. -/
theorem accepted_five_move_margin {m : Market} (h : CreateMarketBounds m) :
    k5MoveBps m.maxMoveBps.toNat + liqAtP5 m.maxMoveBps.toNat m.liqFeeBps.toNat ≤ m.mmBps.toNat ∧
      m.mmBps.toNat + m.maxMoveBps.toNat ≤ m.imBps.toNat :=
  ⟨h.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2⟩

/-- **W92 (accepted parameter bounds).** A successful compiled `handleCreateMarket input s = .ok () s'`
    writes a market record whose parameters satisfy every accepted parameter-safety inequality. -/
theorem createMarket_accepted_parameter_bounds (input : Ptr) (s s' : SvmState)
    (hLo : 400 ≤ s.stackSp.toNat) (hHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (h : handleCreateMarket input s = .ok () s') :
    ∃ (mkt : AccountView) (m : Market),
      m = Market.read s' (AccountView.dataPtr mkt) ∧
        (SpanValid (AccountView.dataPtr mkt) Market.size → CreateMarketBounds m) := by
  obtain ⟨_, mkt, _, _, _, _, _, hB⟩ :=
    handleCreateMarket_birth_rules input s s' hLo hHi h
  refine ⟨mkt, Market.read s' (AccountView.dataPtr mkt), rfl, fun hv => ?_⟩
  have hb := hB hv
  dsimp only [BirthRules, CreateMarketBounds] at hb ⊢
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
    h1, h2, h3, h4, h5, h6, h7, h8, h9, _⟩ := hb
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩

/-- The five accepted guard families, packaged for the compiled handler. -/
theorem accepted_parameter_families (input : Ptr) (s s' : SvmState)
    (hLo : 400 ≤ s.stackSp.toNat) (hHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (h : handleCreateMarket input s = .ok () s') :
    ∃ (mkt : AccountView) (m : Market),
      m = Market.read s' (AccountView.dataPtr mkt) ∧
        (SpanValid (AccountView.dataPtr mkt) Market.size →
          (1 ≤ m.maxStaleness.toNat ∧ m.maxStaleness.toNat ≤ MAX_STALENESS.toNat) ∧
          (0 < m.mmBps.toNat ∧ m.mmBps.toNat < m.imBps.toNat ∧ m.imBps.toNat ≤ BPS_DEN.toNat) ∧
          m.liqFeeBps.toNat ≤ m.mmBps.toNat ∧ m.maxMoveBps.toNat ≤ 1500 ∧
          (k5MoveBps m.maxMoveBps.toNat + liqAtP5 m.maxMoveBps.toNat m.liqFeeBps.toNat ≤
            m.mmBps.toNat ∧ m.mmBps.toNat + m.maxMoveBps.toNat ≤ m.imBps.toNat)) := by
  obtain ⟨mkt, m, hm, hb⟩ := createMarket_accepted_parameter_bounds input s s' hLo hHi h
  exact ⟨mkt, m, hm, fun hv => let hbnd := hb hv
    ⟨accepted_staleness_window hbnd, accepted_im_mm_gap hbnd, accepted_liq_fee_cap hbnd,
      accepted_movement_cap hbnd, accepted_five_move_margin hbnd⟩⟩

open Lean Elab Command in
local elab "#audit_namespace " ns:str : command =>
  liftTermElabM (LeanSVM.Verify.Hygiene.auditNamespace ns.getString)

#audit_namespace "Percolator.Verify.TypedMarketCreateRules."

end Percolator.Verify.TypedMarketCreateRules