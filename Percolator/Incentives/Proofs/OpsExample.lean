import Percolator.Incentives.Proofs.Example
import Percolator.Incentives.Proofs.CloseAppliedWorks
import Percolator.Incentives.Proofs.CloseCheckpointWorks
import Percolator.Incentives.Proofs.VetoRateWorks
import Percolator.Incentives.Proofs.VetoWeightEffect

/-!
# Percolator.Incentives.Proofs.OpsExample

The operations that the histories of `Example` and `ExampleLong` do not have, each with one success on a chain of its
own records: the vetoes of a rate and of a weight and the two closes. These records are written by hand; that a history
of the program reaches them is not said here.
-/
set_option autoImplicit false

namespace Percolator.Incentives.OpsExample
open LeanSVM LeanSVM.Verify Percolator.Incentives Percolator.Incentives.ExampleProof

abbrev payerKey : Pubkey := ⟨13, 0, 0, 0⟩

def u64 (n : UInt64) : List UInt8 := u64ToLeBytes n

/-- A config of one distributor whose governance is `gov`: schedule 1000 an epoch of 100 slots from slot 10, delay 1,
at most 4 targets. What the examples vary: the pending rate, the targets and the weight held for them. -/
def cfgBytes (pendingBps pendingEpoch pendingProp targets reserve : UInt64) : List UInt8 :=
  u32ToLeBytes CONFIG ++ zeros 4 ++ pubkeyToBytes mintKey ++ pubkeyToBytes gov ++ pubkeyToBytes gov ++
  u64 1000 ++ u64 0 ++ u64 1000 ++ u64 100 ++ u64 10 ++ u64 1 ++ u64 4 ++ u64 10000 ++ u64 pendingBps ++
  u64 pendingEpoch ++ u64 targets ++ u64 pendingProp ++ u64 reserve

def targetBytes (active pending activate propId : UInt64) : List UInt8 :=
  u32ToLeBytes TARGET ++ zeros 4 ++ pubkeyToBytes cfgKey ++ pubkeyToBytes rewarded ++ pubkeyToBytes receiptProg ++
  u64 active ++ u64 pending ++ u64 activate ++ u64 propId ++ pubkeyToBytes payerKey

def ours (k : Pubkey) (data : List UInt8) : ChainAcct := ⟨k, pid, 10000000, bytes data, false⟩
def payer : ChainAcct := ⟨payerKey, systemProgId, 1000000000000, ByteArray.empty, false⟩

/-! ### The vetoes -/

def vetoRateCall : VetoRate where
  c := WitnessAuto.mkChain 10 [ours cfgKey (cfgBytes 5000 1 7 0 0), propAcct rateProp 2 SET_RATE rewarded 5000]
  pid := pid
  sg := []
  ix := bytes [8]
  metas := [⟨cfgKey, true⟩, ⟨rateProp, false⟩]
  cpi := defaultCpiHandler
  linked := []
  returns := fun _ _ => none
  enough := Nat.le_refl 2
  fits := by
    refine small (by decide) (fun m hm => ?_) (by decide +kernel)
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl <;> decide +kernel
  opcode := by decide +kernel
  policy := defaultCpiHandler_satisfies_cpiPolicyNested _
  unlinked := unlinked_nil

theorem vetoRate_ok : vetoRateCall.ok := by
  refine Percolator.Incentives.vetoRate_works _ ?_
  unfold VetoRate.Allowed Vetoed Attempt.Distinct IsRecord
  refine ⟨?_, rfl, ?_, ⟨?_, ⟨?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩
  all_goals first | decide +kernel | exact List.Mem.head _ | rfl

def vetoWeightCall : VetoWeight where
  c := WitnessAuto.mkChain 10 [ours cfgKey (cfgBytes 0 0 0 1 6000),
    propAcct weightProp 2 SET_WEIGHT targetKey 6000,
    ours targetKey (targetBytes 4000 6000 1 8)]
  pid := pid
  sg := []
  ix := bytes [10]
  metas := [⟨cfgKey, true⟩, ⟨weightProp, false⟩, ⟨targetKey, true⟩]
  cpi := defaultCpiHandler
  linked := []
  returns := fun _ _ => none
  enough := Nat.le_refl 3
  fits := by
    refine small (by decide) (fun m hm => ?_) (by decide +kernel)
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl | rfl <;> decide +kernel
  opcode := by decide +kernel
  policy := defaultCpiHandler_satisfies_cpiPolicyNested _
  unlinked := unlinked_nil

theorem vetoWeight_ok : vetoWeightCall.ok := by
  refine Percolator.Incentives.vetoWeight_works _ ?_
  unfold VetoWeight.Allowed Vetoed StillPending Attempt.Distinct IsRecord
  refine ⟨?_, rfl, ?_, ⟨?_, ⟨?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩,
    ⟨?_, ⟨?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_⟩, ?_⟩
  all_goals first | decide +kernel | exact List.Mem.head _ | rfl

/-! ### The closes -/

/-- The mark of the rate proposal is at its one address. -/
abbrev rateMark : Pubkey :=
  ⟨12070607498463918655, 6386797184873633656, 10106820700609737664, 1291629133102807883⟩

def markerBytes : List UInt8 :=
  u32ToLeBytes MARKER ++ zeros 4 ++ pubkeyToBytes cfgKey ++ pubkeyToBytes rateProp ++ u64 7 ++ u64 310 ++
  pubkeyToBytes payerKey

def closeAppliedCall : CloseApplied where
  c := { WitnessAuto.mkChain 10 [ours rateMark markerBytes, payer] with slot := 400 }
  pid := pid
  sg := []
  ix := bytes [7]
  metas := [⟨rateMark, true⟩, ⟨payerKey, true⟩]
  cpi := defaultCpiHandler
  linked := []
  returns := fun _ _ => none
  enough := Nat.le_refl 2
  fits := by
    refine small (by decide) (fun m hm => ?_) (by decide +kernel)
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl <;> decide +kernel
  opcode := by decide +kernel
  policy := defaultCpiHandler_satisfies_cpiPolicyNested _
  unlinked := unlinked_nil

theorem closeApplied_ok : closeAppliedCall.ok := by
  refine Percolator.Incentives.closeApplied_works _ ?_
  unfold CloseApplied.Allowed Attempt.Distinct IsRecord
  refine ⟨?_, rfl, ?_, ?_, ?_, ⟨?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩
  all_goals first | decide +kernel | exact List.Mem.head _ | rfl

/-- A claimed checkpoint of `payerKey`, for epoch 0. -/
def chkBytes : List UInt8 :=
  u32ToLeBytes CHECKPOINT ++ [1, 0, 0, 0] ++ pubkeyToBytes cfgKey ++ pubkeyToBytes targetKey ++
  pubkeyToBytes receiptKey ++ pubkeyToBytes payerKey ++ u64 0 ++ u64 110 ++ u64 500

def closeCheckpointCall : CloseCheckpoint where
  c := { WitnessAuto.mkChain 10 [ours cfgKey (cfgBytes 0 0 0 1 6000), ours chkKey chkBytes, payer] with slot := 400 }
  pid := pid
  sg := [payerKey]
  ix := bytes [6, 0]
  metas := [⟨cfgKey, false⟩, ⟨chkKey, true⟩, ⟨payerKey, true⟩]
  cpi := defaultCpiHandler
  linked := []
  returns := fun _ _ => none
  enough := Nat.le_refl 3
  fits := by
    refine small (by decide) (fun m hm => ?_) (by decide +kernel)
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl | rfl <;> decide +kernel
  opcode := by decide +kernel
  policy := defaultCpiHandler_satisfies_cpiPolicyNested _
  unlinked := unlinked_nil

theorem closeCheckpoint_ok : closeCheckpointCall.ok := by
  refine Percolator.Incentives.closeCheckpoint_works _ ?_
  unfold CloseCheckpoint.Allowed Attempt.Distinct IsRecord
  refine ⟨?_, rfl, ?_, ?_, ?_, ?_, ⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals first | decide +kernel | exact List.Mem.head _ | rfl | exact .inl (by decide +kernel)

end Percolator.Incentives.OpsExample

#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Incentives.OpsExample."
