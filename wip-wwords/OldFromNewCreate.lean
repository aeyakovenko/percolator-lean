import LeanSVM.Verify.PromiseHandler
import Percolator.Core.Audit.CreateMarket

/-! Old sentence of Op 2 (`AbstractSimpleSpecs.createMarket_effect`), restated over the new call, from the new promises
alone. Read on `core-op2` 448b570b (not yet on `core-landing`: build it there). ADL factors are gone. -/
set_option autoImplicit false

namespace OldFromNewCreate
open LeanSVM LeanSVM.Verify Percolator Percolator.Core
open Percolator.Core.Audit Percolator.Core.Audit.CreateMarket

theorem createMarket_effect (works : Works) (asked : ExactlyAsAsked) (nothing : NothingElseChanges) (d : Call)
    (ok : d.ok) :
    IsRecord d.dex.old d.pid Rec.Dex.size Rec.Dex.marker ∧ IsRecord d.market.old d.pid Rec.Market.size 0 ∧
    d.dex.writable ∧ d.market.writable ∧
    d.dex.after = { d.dex.before with nextMarketId := d.dex.before.nextMarketId + 1 } ∧
    d.dex.after.nextMarketId.toNat = d.dex.before.nextMarketId.toNat + 1 ∧
    IsRecord d.market.new d.pid Rec.Market.size Rec.Market.marker ∧ d.market.after.status = STATUS_ACTIVE ∧
    d.market.after.kLong = Percolator.K_ZERO ∧ d.market.after.kShort = Percolator.K_ZERO ∧ d.market.after.dex = d.dex.key ∧
    ∀ k, k ∉ [d.dex.key, d.market.key] → d.after.acctOrEmpty k = d.c.acctOrEmpty k := by
  obtain ⟨-, -, -, wd, wm, -, dex, -, unused, -, room, -⟩ := (works.1 d).mp ok
  obtain ⟨only, -, -, data⟩ := nothing d ok
  obtain ⟨-, record, fields⟩ := asked d ok
  refine ⟨dex, unused, wd, wm, data, ?_, record, ?_, ?_, ?_, ?_, fun k out => d.after_of_onlyChanges ok only out⟩
  · rw [data]
    show (d.dex.before.nextMarketId + 1).toNat = _
    rw [UInt64.toNat_add, UInt64.toNat_one, Nat.mod_eq_of_lt room]
  all_goals rw [fields]

end OldFromNewCreate
