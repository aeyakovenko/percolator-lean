import ForfeitPromH
import Percolator.Insurance.Abi.Insurance
set_option autoImplicit false
namespace Percolator.Insurance.New.ExitExamples
open LeanSVM LeanSVM.Verify LeanSVM.Svm.WitnessKit LeanSVM.Verify.ConstructiveChainAuto
open Percolator Percolator.InsuranceModule Percolator.Insurance.Abi

def withKind (a : ChainAcct) (kind : UInt8) : ChainAcct :=
  { a with data := patchBytes a.data Rec.Pool.poolKindOff.toNat [kind] }
/-- A market with this insurance, this much of it lent out, and 5,000 in the buffer. -/
def market (cash lent : UInt64) : ChainAcct :=
  let a := mkInsMktAcct insMktId cash lent
  { a with data := patchBytes a.data MktOff.buffer.toNat (u64ToLeBytes 5_000) }

/-- The markets of the examples: 10,000 with 2,000 more lent out, gone, empty, all lent out. -/
def markets : List (List ChainAcct) := [[market 10_000 2_000], [], [market 0 0], [market 0 2_000]]

/-- A receipt with 1,000 of the pool's 2,000 shares, at slot 50. -/
def held (kind : UInt8) (i : Fin 4) : Chain := mkInsChain 50
  ([withKind (mkInsPoolAcct 2_000 100 insMktId) kind, mkInsReceiptAcct insOwnerKey 1_000 0 0 0 0 10,
    mkSysAcct insOwnerKey 500_000] ++ markets[i])

def metas : List TxAccMeta := [⟨insPoolKey, true⟩, ⟨insReceiptKey, true⟩, ⟨insOwnerKey, false⟩, ⟨insMktKey, false⟩]

def kindOf (second : Bool) : UInt8 := if second then 1 else 0

theorem small (second : Bool) (i : Fin 4) :
    ∀ m ∈ metas, ((held (kindOf second) i).acctOrEmpty m.key).data.size ≤ 10_000 := by
  revert second i
  decide +kernel

def attempt (op : UInt8) (second : Bool) (i : Fin 4) (ix : ByteArray) (short : ix.size ≤ 9)
    (opcode : 0 < ix.size ∧ byteArrayRead ix 0 = op) : Attempt InsuranceModule.dispatchH op 4 where
  c := held (kindOf second) i
  pid := insPid
  sg := [insOwnerKey]
  ix := ix
  metas := metas
  cpi := defaultCpiHandler
  linked := []
  returns := fun _ _ => none
  enough := Nat.le_refl 4
  fits := TxBuilderAuto.agaveTxBounds_of_slot_sizes (show 4 ≤ _ by decide) (Nat.le_trans short (by decide)) fun m member =>
    Nat.le_trans (small second i m member) (by decide)
  opcode := opcode
  policy := defaultCpiHandler_satisfies_cpiPolicyNested insPid
  unlinked := unlinked_nil

def request (second : Bool) (i : Fin 4) (shares : UInt64) : New.Request :=
  attempt 4 second i ⟨(4 :: u64ToLeBytes shares).toArray⟩ (by exact Nat.le_refl 9) (by exact ⟨Nat.succ_pos _, rfl⟩)
def forfeit (i : Fin 4) : New.Forfeit := attempt 6 false i ⟨#[6]⟩ (by decide) (by decide +kernel)

theorem requested (second : Bool) : (request second 0 400).ok := by
  refine (RequestProof.only_and_always.2 _).mpr ?_
  unfold Request.Allowed Request.WellFormed Attempt.Distinct IsRecord IsMarketOf
  cases second
  all_goals exact ⟨⟨rfl, by decide +kernel, by decide +kernel, .head _, rfl, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel⟩, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩

theorem well_formed (i : Fin 4) : (forfeit i).WellFormed := by
  unfold Forfeit.WellFormed Attempt.Distinct IsRecord
  refine ⟨rfl, ?_, .head _, rfl, rfl, ?_, ?_, ?_, ?_, ?_⟩
  all_goals
    revert i
    decide +kernel

theorem gone : (forfeit 1).ok :=
  (ForfeitProof.only_and_always.2 _).mpr ⟨well_formed 1, by decide +kernel, by decide +kernel, by
    unfold Forfeit.worth
    exact ite_eq_right (by
      unfold IsMarketOf
      decide +kernel)⟩

theorem empty : (forfeit 2).ok :=
  (ForfeitProof.only_and_always.2 _).mpr ⟨well_formed 2, by decide +kernel, by decide +kernel, by
    unfold Forfeit.worth
    split
    · decide +kernel
    · rfl⟩

theorem lent_requested : (request false 3 1_000).ok := by
  refine (RequestProof.only_and_always.2 _).mpr ?_
  unfold Request.Allowed Request.WellFormed Attempt.Distinct IsRecord IsMarketOf
  exact ⟨⟨rfl, by decide +kernel, by decide +kernel, .head _, rfl, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel⟩, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩

theorem lent_not_forfeited : ¬ (forfeit 3).ok := by
  refine (ForfeitProof.request_or_forfeit (forfeit 3) (request false 3 1_000) rfl (well_formed 3)
    ((RequestProof.only_and_always.2 _).mp lent_requested).1 ?_ ?_ ?_ ?_ ?_ ?_).mp lent_requested
  all_goals decide +kernel

theorem request_promises : Request.Promises :=
  ⟨RequestProof.only_and_always, RequestProof.is_queued, RequestProof.nothing_else,
    ⟨_, requested false, by decide +kernel, by decide +kernel⟩, _, requested true, by decide +kernel⟩

theorem forfeit_promises : Forfeit.Promises :=
  ⟨ForfeitProof.only_and_always, ForfeitProof.receipt_is_empty, ForfeitProof.pool_has_fewer, ForfeitProof.nothing_else,
    ⟨⟨_, gone, by decide +kernel⟩, _, empty, by
      unfold IsMarketOf
      decide +kernel⟩, ForfeitProof.request_or_forfeit,
    forfeit 3, request false 3 1_000, rfl, by decide +kernel, lent_requested, lent_not_forfeited⟩
end Percolator.Insurance.New.ExitExamples
#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Insurance.New.ExitExamples."
