import Percolator.Core.Audit.CreateMarket
import LeanSVM.Verify.PromiseHandler

/-! The two old promises of Op 2, restated for the new entry, follow from the nine new sentences alone. The clauses about
the cut indices and about the sums in the dex record have no subject any more (#386). -/
namespace Percolator.Scratch
open LeanSVM LeanSVM.Verify Percolator Percolator.Core Percolator.Core.Audit Percolator.Core.Audit.CreateMarket

theorem initAndDexId (P : Promises) (d : Call) (ok : d.ok) :
    d.market.old.data.size = Rec.Market.size.toNat ∧ byteArrayReadU32 d.market.old.data 0 = 0 ∧
    d.dex.after = { d.dex.before with nextMarketId := d.dex.before.nextMarketId + 1 } ∧
    d.dex.after.nextMarketId.toNat = d.dex.before.nextMarketId.toNat + 1 ∧
    d.market.new.owner = d.pid ∧ d.market.new.data.size = Rec.Market.size.toNat ∧
    byteArrayReadU32 d.market.new.data 0 = Rec.Market.marker ∧ d.market.after.status = STATUS_ACTIVE ∧
    d.market.after.kLong = K_ZERO ∧ d.market.after.insFronted = 0 ∧
    (∀ k, k ≠ d.dex.key → k ≠ d.market.key → d.after.acctOrEmpty k = d.c.acctOrEmpty k) := by
  obtain ⟨⟨works, -⟩, asked, -, -, else_, -⟩ := P
  obtain ⟨-, -, -, -, -, -, -, -, old, -, room, -⟩ := (works d).mp ok
  obtain ⟨-, new, record⟩ := asked d ok
  obtain ⟨only, -, -, dex⟩ := else_ d ok
  refine ⟨old.2.2.1, old.2.2.2, dex, ?_, new.2.1, new.2.2.1, new.2.2.2, ?_, ?_, ?_, fun k a b => ?_⟩
  · rw [dex]
    exact (UInt64.toNat_add ..).trans (Nat.mod_eq_of_lt room)
  · rw [record]
  · rw [record]
  · rw [record]
    rfl
  · exact d.after_of_onlyChanges ok only (by simpa using ⟨a, b⟩)

theorem rejectsBadParams (P : Promises) (d : Call)
    (bad : d.ix.size < 81 ∨ byteArrayReadU32 d.market.old.data 0 ≠ 0) : ¬ d.ok ∧ d.after.accts = d.c.accts := by
  have no : ¬ d.ok := fun ok => by
    obtain ⟨-, -, size, -, -, -, -, -, old, -⟩ := (P.1.1 d).mp ok
    exact bad.elim (fun small => by omega) (fun used => used old.2.2.2)
  exact ⟨no, congrArg _ (d.refused no)⟩

end Percolator.Scratch
#print axioms Percolator.Scratch.initAndDexId
#print axioms Percolator.Scratch.rejectsBadParams
