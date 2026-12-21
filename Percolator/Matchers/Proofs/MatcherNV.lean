import Percolator.Matchers.Proofs.Common
import Percolator.Matchers.Abi.Matcher

/-!
# Percolator.Matchers.Proofs.MatcherNV

Concrete outer-existential (`∃`) non-vacuity witnesses (`*NV`) paired 1-to-1 with all 4
universal security promises for `Percolator.Matcher` (`PropAMM`).
-/
namespace Percolator.Matchers.Proofs

open LeanSVM LeanSVM.Verify
open Percolator Percolator.Matcher
open Percolator.Matchers.Impl Percolator.Matchers.Audit Percolator.Matchers.Abi

private theorem mkBounds {c : Chain} {ms : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray}
    (h1 : ms.length ≤ 255)
    (h2 : ∀ m ∈ ms, (c.acctOrEmpty m.key).data.size + ABI.accStrideRoundAdd.toNat < 2 ^ 64)
    (h3 : ACC_MEM_LO.toNat + 8 + totalAccsBytes (txAccSpecs c ms sg) + 8 + ix.size + 32 < 2 ^ 64) :
    AgaveTxBounds c ms sg ix :=
  ⟨h1, h2, h3⟩

theorem matcherInitPinsAuthorityAndFrameNV_proved : MatcherInitPinsAuthorityAndFrameNV := by
  let c := WitnessAuto.mkChain 10 [mkFreshPropCtx, mkOtherAcct]
  let ix := initPropIx 0 50 20 500 7
  refine ⟨c, mPid, mInitMetas, [mCtxKey, mOwnerKey], ix, ?_, ?_, by decide, by decide, ?_⟩
  · refine mkBounds (by decide) ?_ (by decide +kernel)
    intro m hm
    simp only [mInitMetas, List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl
    · decide +kernel
    · decide +kernel
  · refine live_of_lamports_pos ?_
    intro a ha
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl
    · decide
    · decide
  · decide +kernel

theorem matcherUpdateAuthAndImmutableAllowlistNV_proved :
    MatcherUpdateAuthAndImmutableAllowlistNV := by
  let c := WitnessAuto.mkChain 10 [mkInitPropCtx 0 50 20 500 7]
  let ix := updatePropIx 1 80 10 250
  refine ⟨c, mPid, mInitMetas, [mOwnerKey], ix, ?_, ?_, by decide, by decide, ?_⟩
  · refine mkBounds (by decide) ?_ (by decide +kernel)
    intro m hm
    simp only [mInitMetas, List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl
    · decide +kernel
    · decide +kernel
  · refine live_of_lamports_pos ?_
    intro a ha
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl
    decide
  · decide +kernel

theorem matcherQuoteBoundsReturnAndFrameNV_proved : MatcherQuoteBoundsReturnAndFrameNV := by
  let c := WitnessAuto.mkChain 10 [mkInitPropCtx 0 50 0 500 7]
  let ix := quotePropIx1 42 0 1 0 7 300 0 1_000_000 500
  refine ⟨c, mPid, mQuoteMetas, [], ix, ?_, ?_, by decide, by decide, ?_⟩
  · refine mkBounds (by decide) ?_ (by decide +kernel)
    intro m hm
    simp only [mQuoteMetas, List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl
    decide +kernel
  · refine live_of_lamports_pos ?_
    intro a ha
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl
    decide
  · decide +kernel

theorem matcherRejectsBadAuthOrPausedOrUnknownNV_of_reject
    (hRej : MatcherRejectsBadAuthOrPausedOrUnknown) :
    MatcherRejectsBadAuthOrPausedOrUnknownNV := by
  let c := WitnessAuto.mkChain 10 [mkInitPropCtx 0 50 20 500 7]
  let ix := updatePropIx 1 80 10 250
  have hBGood : AgaveTxBounds c mInitMetas [mOwnerKey] ix := by
    refine mkBounds (by decide) ?_ (by decide +kernel)
    intro m hm
    simp only [mInitMetas, List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl
    · decide +kernel
    · decide +kernel
  have hBBad : AgaveTxBounds c mInitMetas [] ix := ⟨hBGood.1, hBGood.2.1, by decide +kernel⟩
  have hBad := hRej c mPid mInitMetas [] ix hBBad (by decide)
    (Or.inr (Or.inl ⟨by decide, fun ctx owner rest hEq => by
      cases hEq
      exact Or.inl (by simp)⟩))
  exact ⟨c, mPid, ⟨mCtxKey, true⟩, ⟨mOwnerKey, false⟩, [], [mOwnerKey], ix, ix,
    hBGood, hBBad, by decide, by decide, by decide, by decide, by decide +kernel, hBad.1, hBad.2⟩

end Percolator.Matchers.Proofs
