import Percolator.Matchers.Proofs.Common
import Percolator.Matchers.Abi.LimitMatcher

/-!
# Percolator.Matchers.Proofs.LimitMatcherNV

Concrete outer-existential (`∃`) non-vacuity witnesses (`*NV`) paired 1-to-1 with all 6
universal security promises for `Percolator.LimitMatcher`.
-/
namespace Percolator.Matchers.Proofs

open LeanSVM LeanSVM.Verify
open Percolator Percolator.LimitMatcher
open Percolator.Matchers.Impl Percolator.Matchers.Audit Percolator.Matchers.Abi

private theorem mkLBounds {c : Chain} {ms : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray}
    (h1 : ms.length ≤ 255)
    (h2 : ∀ m ∈ ms, (c.acctOrEmpty m.key).data.size + ABI.accStrideRoundAdd.toNat < 2 ^ 64)
    (h3 : ACC_MEM_LO.toNat + 8 + totalAccsBytes (txAccSpecs c ms sg) + 8 + ix.size + 32 < 2 ^ 64) :
    AgaveTxBounds c ms sg ix :=
  ⟨h1, h2, h3⟩

theorem limitInitPinsOwnerDexProgAndFrameNV_proved : LimitInitPinsOwnerDexProgAndFrameNV := by
  let c := WitnessAuto.mkChain 10 [mkFreshLimitCtx, mkLimitDexAcct]
  let ix : ByteArray := ⟨#[0]⟩
  refine ⟨c, lPid, lInitMetas, [lCtxKey, lOwnerKey], ix, ?_, ?_, by decide, by decide, ?_⟩
  · refine mkLBounds (by decide) ?_ (by decide +kernel)
    intro m hm
    simp only [lInitMetas, List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl | rfl | rfl
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
  · refine live_of_lamports_pos ?_
    intro a ha
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl
    · decide
    · decide
  · decide +kernel

theorem limitPlaceOrderAuthValidationAndFrameNV_proved :
    LimitPlaceOrderAuthValidationAndFrameNV := by
  let c := WitnessAuto.mkChain 10 [mkInitLimitCtx]
  let ix := placeOrderIx 0 OrdType.limit 0 0x20 OCO_NONE 1 1_000_000 0 500 0 0
  refine ⟨c, lPid, lOwnMetas, [lOwnerKey], ix, ?_, ?_, by decide, by decide, ?_⟩
  · refine mkLBounds (by decide) ?_ (by decide +kernel)
    intro m hm
    simp only [lOwnMetas, List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl
    · decide +kernel
    · decide +kernel
  · refine live_of_lamports_pos ?_
    intro a ha
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl
    decide
  · decide +kernel

theorem limitFillCallerAuthReturnAndFrameNV_proved : LimitFillCallerAuthReturnAndFrameNV := by
  let ctxA := mkLimitCtxWithSlot 0 OrdType.limit 0 0 OCO_NONE 1 1_000_000 0 500 0 0
  let c := WitnessAuto.mkChain 10 [ctxA, mkLimitSysvarIxAcct, mkLimitPflAcct]
  let ix := fillOrdersIx1 10 77 0 1 0 1 300 1_000_000 1_000_000 500
  refine ⟨c, lPid, lFillMetas, [], ix, ?_, ?_, by decide, by decide, ?_⟩
  · refine mkLBounds (by decide) ?_ (by decide +kernel)
    intro m hm
    simp only [lFillMetas, List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl | rfl
    · decide +kernel
    · decide +kernel
    · decide +kernel
  · refine live_of_lamports_pos ?_
    intro a ha
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl | rfl
    · decide
    · decide
    · decide
  · decide +kernel

theorem limitCancelAuthClearsAndFrameNV_proved : LimitCancelAuthClearsAndFrameNV := by
  let ctxA := mkLimitCtxWithSlot 2 OrdType.limit 0 0 OCO_NONE 1 1_000_000 0 500 0 0
  let c := WitnessAuto.mkChain 10 [ctxA]
  let ix3 : ByteArray := ⟨#[3, 2]⟩
  let ix4 : ByteArray := ⟨#[4]⟩
  have hB3 : AgaveTxBounds c lOwnMetas [lOwnerKey] ix3 := by
    refine mkLBounds (by decide) ?_ (by decide +kernel)
    intro m hm
    simp only [lOwnMetas, List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl
    · decide +kernel
    · decide +kernel
  have hB4 : AgaveTxBounds c lOwnMetas [lOwnerKey] ix4 := ⟨hB3.1, hB3.2.1, by decide +kernel⟩
  have hLive : Live c lOwnMetas := by
    refine live_of_lamports_pos ?_
    intro a ha
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl
    decide
  exact ⟨c, lPid, lOwnMetas, [lOwnerKey], ix3, ix4,
    hB3, hLive, by decide, by decide, by decide +kernel,
    hB4, by decide, by decide, by decide +kernel⟩

theorem limitCrankTrailingMonotoneAndFreshNV_proved : LimitCrankTrailingMonotoneAndFreshNV := by
  let ctxA := mkLimitCtxWithSlot 0 OrdType.trailingStop 0 0 OCO_NONE 1 0 1_000_000 500 0 500
  let mktA := mkLimitMktAcct STATUS_ACTIVE 1 1_200_000 9 10
  let c := WitnessAuto.mkChain 10 [ctxA, mktA]
  let ix : ByteArray := ⟨#[5, 0]⟩
  refine ⟨c, lPid, lCrankMetas, [], ix, ?_, ?_, by decide, by decide, ?_⟩
  · refine mkLBounds (by decide) ?_ (by decide +kernel)
    intro m hm
    simp only [lCrankMetas, List.mem_cons, List.not_mem_nil, or_false] at hm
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

theorem limitRejectsBadAuthOrPausedOrUnknownNV_of_reject
    (hRej : LimitRejectsBadAuthOrPausedOrUnknown) :
    LimitRejectsBadAuthOrPausedOrUnknownNV := by
  let ctxA := mkLimitCtxWithSlot 2 OrdType.limit 0 0 OCO_NONE 1 1_000_000 0 500 0 0
  let c := WitnessAuto.mkChain 10 [ctxA]
  let ix : ByteArray := ⟨#[3, 2]⟩
  have hBGood : AgaveTxBounds c lOwnMetas [lOwnerKey] ix := by
    refine mkLBounds (by decide) ?_ (by decide +kernel)
    intro m hm
    simp only [lOwnMetas, List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl
    · decide +kernel
    · decide +kernel
  have hBBad : AgaveTxBounds c lOwnMetas [] ix := ⟨hBGood.1, hBGood.2.1, by decide +kernel⟩
  have hBad := hRej c lPid lOwnMetas [] ix hBBad (by decide)
    (Or.inr (Or.inl ⟨Or.inr (Or.inl (by decide)), fun ctx owner rest hEq => by
      cases hEq
      exact Or.inl (by simp)⟩))
  exact ⟨c, lPid, ⟨lCtxKey, true⟩, ⟨lOwnerKey, false⟩, [], [lOwnerKey], ix, ix,
    hBGood, hBBad, by decide, by decide, by decide, by decide, by decide +kernel, hBad.1, hBad.2⟩

end Percolator.Matchers.Proofs
