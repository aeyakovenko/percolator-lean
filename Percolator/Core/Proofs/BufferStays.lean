import Percolator.Core.Impl.PotPayout
import Percolator.Core.Proofs.Position
import Percolator.Core.Audit.Positions

/-! # The buffer rule of one call

What the program's `bufferStays` asks is the page's `asks`, and one call keeps every floor of it. -/
set_option autoImplicit false

namespace Percolator.Core.Proofs.BufferStays
open LeanSVM LeanSVM.Verify LeanSVM.Verify.DslArith Percolator Percolator.Core.Impl Percolator.Core.Audit.Positions

theorem rule_iff (v : PotPayout.Seen) (m : Rec.Market) (rest : UInt64) (price : v.mark = m.markPrice)
    (long : v.longs = m.oiLong) (short : v.shorts = m.oiShort) (share : v.stayBps = m.minBufferBps) :
    (PotPayout.bufferStays v rest).eval = .ok () ↔ asks m ≤ rest.toNat ∧ worth m ≤ most := by
  have larger : (Settle.greatest m.oiLong m.oiShort).toNat = max m.oiLong.toNat m.oiShort.toNat := by
    unfold Settle.greatest
    simp only [UInt64.le_iff_toNat_le]
    split <;> omega
  have value (q : UInt64) : (mulDivCeil (Settle.greatest m.oiLong m.oiShort) m.markPrice POS_SCALE).eval = .ok q ↔
      q.toNat = worth m := by
    rw [mulDivCeil_iff (by decide), larger]
    rfl
  have part (w q : UInt64) : (bpsCeil w m.minBufferBps).eval = .ok q ↔
      q.toNat = Audit.divUp (w.toNat * m.minBufferBps.toNat) BPS_DEN.toNat := by
    rw [bpsCeil, mulDivCeil_iff (by decide), show BPS_SCALE.toNat = BPS_DEN.toNat from rfl]
  have test {b : Bool} {e : UInt64} : (Query.Scalar.require b e).eval = .ok () ↔ b = true :=
    by
    rw [Query.Scalar.eval_require]
    cases b <;> simp
  simp only [PotPayout.bufferStays, Settle.shareOfValue, price, long, short, share, Query.Scalar.eval_ok_bind, value,
    part, test, decide_eq_true_eq]
  unfold asks most
  constructor
  · rintro ⟨need, ⟨w, hw, hn⟩, le⟩
    rw [hw] at hn
    have := w.toNat_lt
    have := UInt64.le_iff_toNat_le.mp le
    omega
  · rintro ⟨le, fits⟩
    have hw : (UInt64.ofNat (worth m)).toNat = worth m := UInt64.toNat_ofNat_of_lt' (by unfold UInt64.size; omega)
    have hn : (UInt64.ofNat (Audit.divUp (worth m * m.minBufferBps.toNat) BPS_DEN.toNat)).toNat =
        Audit.divUp (worth m * m.minBufferBps.toNat) BPS_DEN.toNat :=
      UInt64.toNat_ofNat_of_lt' (by have := rest.toNat_lt; unfold UInt64.size; omega)
    exact ⟨_, ⟨_, hw, by rw [hn, hw]⟩, UInt64.le_iff_toNat_le.mpr (by omega)⟩

/-- One call. `b`, `b'`: the buffer before and after, `a`, `a'`: what the positions ask. A call takes `paid` for broke
    positions, or nothing. If it takes something of its own, what is left is at least what they ask. -/
theorem floor_kept {b b' a a' paid low : Nat} (before : low ≤ a) (_after : low ≤ a')
    (call : b ≤ b' + paid ∨ a ≤ b') : min b low ≤ b' + paid := by omega

theorem floor_chain {b b' b'' low paid more : Nat} (first : min b low ≤ b' + paid)
    (second : min b' low ≤ b'' + more) : min b low ≤ b'' + (paid + more) := by omega

end Percolator.Core.Proofs.BufferStays
