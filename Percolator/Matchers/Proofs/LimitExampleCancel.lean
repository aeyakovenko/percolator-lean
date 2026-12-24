import Percolator.Matchers.Proofs.LimitExample

/-! # A successful `Cancel`, `CancelAll` and `Crank`

A book written by hand: its owner has one resting trailing order to sell 500 of market 1. The chain is not a reached
one; the sentences about these three calls assume none. -/
set_option autoImplicit false

namespace Percolator.LimitBook.Proofs.Example
open LeanSVM LeanSVM.Verify Percolator Percolator.LimitBook Percolator.LimitBook.Audit
open Percolator.Declared

def restingData : ByteArray :=
  let b := patch (List.replicate 896 0) 0 (u32ToLeBytes Head.marker)
  let b := patch b 144 (pubkeyToBytes owner)
  let b := patch b 176 (pubkeyToBytes percolator)
  let b := patch b 208 (pubkeyToBytes dex)
  let b := patch b 256 [1, TRAILING, 0, 0, NONE]
  let b := patch b (256 + 8) (u64ToLeBytes 1)
  let b := patch b (256 + 24) (u64ToLeBytes 900000)
  let b := patch b (256 + 32) (u64ToLeBytes 500)
  ⟨⟨patch b (256 + 48) (u64ToLeBytes 100)⟩⟩

def marketAcct : ChainAcct :=
  let b := patch (List.replicate Rec.Market.size.toNat 0) 0 (u32ToLeBytes Rec.Market.marker)
  let b := patch b 4 [STATUS_ACTIVE]
  let b := patch b 8 (u64ToLeBytes 1)
  let b := patch b 16 (pubkeyToBytes dex)
  let b := patch b 264 (u64ToLeBytes 100)
  let b := patch b 280 (u64ToLeBytes 1000000)
  ⟨⟨7, 0, 0, 0⟩, percolator, 1, ⟨⟨patch b 288 (u64ToLeBytes 10)⟩⟩, false⟩

def resting : Chain := WitnessAuto.mkChain 10 [⟨book, pid, 1, restingData, false⟩, marketAcct]

def cancelCall : Cancel where
  c := resting
  pid := pid
  sg := [owner]
  ix := ⟨#[3, 0]⟩
  metas := [⟨book, true⟩, ⟨owner, false⟩]
  cpi := defaultCpiHandler
  linked := []
  returns := fun _ _ => none
  enough := Nat.le_refl 2
  fits := by
    refine bounds_of (by decide) (fun m hm => ?_) (by decide +kernel)
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl <;> decide +kernel
  opcode := by decide
  policy := defaultCpiHandler_satisfies_cpiPolicyNested _
  unlinked := unlinked_nil

def cancelAllCall : CancelAll where
  c := resting
  pid := pid
  sg := [owner]
  ix := ⟨#[4]⟩
  metas := [⟨book, true⟩, ⟨owner, false⟩]
  cpi := defaultCpiHandler
  linked := []
  returns := fun _ _ => none
  enough := Nat.le_refl 2
  fits := by
    refine bounds_of (by decide) (fun m hm => ?_) (by decide +kernel)
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl <;> decide +kernel
  opcode := by decide
  policy := defaultCpiHandler_satisfies_cpiPolicyNested _
  unlinked := unlinked_nil

def crankCall : Crank where
  c := resting
  pid := pid
  sg := []
  ix := ⟨#[5, 0]⟩
  metas := [⟨book, true⟩, ⟨marketAcct.key, false⟩]
  cpi := defaultCpiHandler
  linked := []
  returns := fun _ _ => none
  enough := Nat.le_refl 2
  fits := by
    refine bounds_of (by decide) (fun m hm => ?_) (by decide +kernel)
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl <;> decide +kernel
  opcode := by decide
  policy := defaultCpiHandler_satisfies_cpiPolicyNested _
  unlinked := unlinked_nil

theorem isBook : IsBook (resting.acctOrEmpty book) pid :=
  ⟨by decide +kernel, rfl, by decide +kernel, by decide +kernel⟩

theorem cancel_allowed : cancelCall.Allowed := by
  refine ⟨rfl, by change [book, owner].Nodup; decide, by change 2 ≤ 2; decide,
    ⟨?_, ?_, isBook, by decide +kernel⟩, by decide +kernel⟩
  · change owner ∈ [owner]; decide
  · change metaIsWritable cancelCall.metas book = true; decide

theorem cancelAll_allowed : cancelAllCall.Allowed := by
  refine ⟨rfl, by change [book, owner].Nodup; decide, ⟨?_, ?_, isBook, by decide +kernel⟩⟩
  · change owner ∈ [owner]; decide
  · change metaIsWritable cancelAllCall.metas book = true; decide

theorem crank_allowed : crankCall.Allowed := by
  refine ⟨rfl, by change [book, marketAcct.key].Nodup; decide, by change 2 ≤ 2; decide, ?_, isBook,
    ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  change metaIsWritable crankCall.metas book = true; decide

theorem cancel_succeeds : cancelCall.Allowed ∧ cancelCall.ok :=
  ⟨cancel_allowed, works.2.1 _ cancel_allowed⟩

theorem cancelAll_succeeds : cancelAllCall.Allowed ∧ cancelAllCall.ok :=
  ⟨cancelAll_allowed, works.2.2.1 _ cancelAll_allowed⟩

theorem crank_succeeds : crankCall.Allowed ∧ crankCall.ok :=
  ⟨crank_allowed, works.2.2.2.2 _ crank_allowed⟩

end Percolator.LimitBook.Proofs.Example
