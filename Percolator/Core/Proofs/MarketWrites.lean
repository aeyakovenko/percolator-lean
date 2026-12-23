import LeanSVM.Verify.PassedWalk
import Percolator.Core.Proofs.Words
import Percolator.Core.Proofs.Records

/-! # A market after some of its fields were written -/
set_option autoImplicit false
namespace Percolator.Core.Proofs.Words
open LeanSVM LeanSVM.Verify LeanSVM.Verify.HandlerContract Percolator

theorem put_eq (d : ByteArray) (ws : Contract.Words) : put d ws = DslLifecycle.applyWordsBytes d ws := by
  induction ws generalizing d with
  | nil => rfl
  | cons w ws ih => exact ih _

/-- Writing the fields `ps` changes these fields of the market and no other. -/
theorem set_market {d : ByteArray} (size : d.size = Rec.Market.size.toNat) (ps : List Rec.Market.Put)
    {ws : Contract.Words} (is : ws = (Rec.Market.set ps).words) :
    Rec.Market.readBytes (put d ws) = ps.foldl (fun r q => q.apply r) (Rec.Market.readBytes d) := by
  rw [is, put_eq]
  exact Rec.Market.readBytes_set d ps (Nat.le_of_eq size.symm)

/-- No such list touches the marker. -/
theorem set_marker {d : ByteArray} (size : d.size = Rec.Market.size.toNat)
    (tag : byteArrayReadU32 d 0 = Rec.Market.marker) (ps : List Rec.Market.Put) {ws : Contract.Words}
    (is : ws = (Rec.Market.set ps).words) : byteArrayReadU32 (put d ws) 0 = Rec.Market.marker := by
  rw [is, put_eq]
  exact Rec.Market.set_marker d ps (Nat.le_of_eq size.symm) tag

/-- The first word of a market with another status: marker, status, `reserved` and `maxFrontBps`. -/
theorem header_word {d : ByteArray} (tag : byteArrayReadU32 d 0 = Rec.Market.marker) (st : UInt8) :
    PassedWalk.setByte (byteArrayReadU64 d 0) 4 st = (Rec.Market.marker.toUInt64 ||| st.toUInt64 <<< 32 |||
      (Rec.Market.readBytes d).reserved.toUInt64 <<< 40 ||| (Rec.Market.readBytes d).maxFrontBps.toUInt64 <<< 48) := by
  rw [← tag]
  change _ = (byteArrayReadU32 d 0).toUInt64 ||| st.toUInt64 <<< 32 ||| (byteArrayRead d 5).toUInt64 <<< 40 |||
    (byteArrayReadU16 d 6).toUInt64 <<< 48
  unfold PassedWalk.setByte byteArrayReadU64
  generalize byteArrayReadU32 d 0 = low
  unfold byteArrayReadU32 byteArrayReadU16
  simp only [Nat.zero_add, Nat.reduceAdd]
  generalize byteArrayRead d 4 = b4, byteArrayRead d 5 = b5, byteArrayRead d 6 = b6, byteArrayRead d 7 = b7
  have mask : ((0xFFFFFFFFFFFFFFFF : UInt64) - ((0xFF : UInt64) <<< (8 * 4))) = 0xFFFFFF00FFFFFFFF := by decide
  have shift : (8 * 4 : UInt64) = 32 := by decide
  rw [mask, shift]
  refine UInt64.toBitVec_inj.mp (BitVec.eq_of_getLsbD_eq fun i hi => ?_)
  obtain ⟨q, r, hr, rfl⟩ : ∃ q r, r < 8 ∧ i = 8 * q + r := ⟨i / 8, i % 8, by omega, by omega⟩
  have hq : q = 0 ∨ q = 1 ∨ q = 2 ∨ q = 3 ∨ q = 4 ∨ q = 5 ∨ q = 6 ∨ q = 7 := by omega
  have hr : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 ∨ r = 5 ∨ r = 6 ∨ r = 7 := by omega
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp [-UInt32.toUInt64_shiftLeft, -UInt32.toUInt64_or, -UInt16.toUInt64_shiftLeft, -UInt16.toUInt64_or,
        -UInt8.toUInt64_toUInt32]

end Percolator.Core.Proofs.Words
