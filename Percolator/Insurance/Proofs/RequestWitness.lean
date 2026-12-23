import Percolator.Insurance.Abi.Insurance
import Percolator.Insurance.Proofs.RequestPromises
import LeanSVM.Verify.Hygiene

/-!
# Percolator.Insurance.Proofs.RequestWitness

Op 4 `RequestWithdraw`: two requests that work (`Works`). With them every promise of `Audit/InsuranceRequest.lean` is
proved.
-/
set_option autoImplicit false

namespace Percolator.Insurance.Proofs.RequestWitness

open LeanSVM LeanSVM.Verify LeanSVM.Svm.WitnessKit LeanSVM.Verify.ConstructiveChainAuto
open Percolator Percolator.InsuranceModule Percolator.Insurance.Audit Percolator.Insurance.Abi

def poolAcct (kind : UInt8) : ChainAcct :=
  let a := mkInsPoolAcct 2_000 100 insMktId
  { a with data := patchBytes a.data InsPoolOff.poolKind.toNat [kind] }

def mktAcct : ChainAcct :=
  let a := mkInsMktAcct insMktId 10_000 2_000
  { a with data := patchBytes a.data MktOff.buffer.toNat (u64ToLeBytes 5_000) }

/-- A receipt with 1,000 of 2,000 shares, at slot 50. -/
def held (kind : UInt8) : Chain := mkInsChain 50
  [poolAcct kind, mkInsReceiptAcct insOwnerKey 1_000 0 0 0 0 10, mkSysAcct insOwnerKey 500_000, mktAcct]

def metas : List TxAccMeta := [⟨insPoolKey, false⟩, ⟨insReceiptKey, true⟩, ⟨insOwnerKey, false⟩, ⟨insMktKey, false⟩]

/-- Ask for 400 shares. -/
def data : ByteArray := ⟨(4 :: u64ToLeBytes 400).toArray⟩

theorem small (kind : UInt8) (known : kind = 0 ∨ kind = 1) :
    ∀ m ∈ metas, ((held kind).acctOrEmpty m.key).data.size ≤ 10_000 := by
  rcases known with rfl | rfl
  all_goals decide +kernel

theorem held_bounds (kind : UInt8) (known : kind = 0 ∨ kind = 1) :
    AgaveTxBounds (held kind) metas [insOwnerKey] data :=
  TxBuilderAuto.agaveTxBounds_of_slot_sizes (show 4 ≤ _ by decide) (by decide) fun m member =>
    Nat.le_trans (small kind known m member) (by decide)

def attempt (kind : UInt8) (known : kind = 0 ∨ kind = 1) : Request where
  c := held kind
  pid := insPid
  sg := [insOwnerKey]
  ix := data
  cpi := defaultCpiHandler
  linked := []
  pool := ⟨insPoolKey, false⟩
  receipt := ⟨insReceiptKey, true⟩
  owner := ⟨insOwnerKey, false⟩
  mkt := ⟨insMktKey, false⟩
  bounds := held_bounds kind known
  isRequest := by decide +kernel

theorem insurance_ok : (attempt 0 (.inl rfl)).ok := by
  refine RequestPromises.owner_can_request _ (by decide +kernel) (.head _) ?_ (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩

theorem buffer_ok : (attempt 1 (.inr rfl)).ok := by
  refine RequestPromises.owner_can_request _ (by decide +kernel) (.head _) ?_ (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩

theorem works : Request.Works :=
  ⟨⟨_, insurance_ok, by decide +kernel, by decide +kernel⟩, _, buffer_ok, by decide +kernel⟩

theorem request_promises : Request.Promises :=
  ⟨RequestPromises.nothing_left_out, RequestPromises.only_the_owner, RequestPromises.one_request_at_a_time,
    RequestPromises.request_is_queued, RequestPromises.receipt_stays, RequestPromises.nothing_else_changes,
    RequestPromises.owner_can_request, works⟩

end Percolator.Insurance.Proofs.RequestWitness

#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Insurance.Proofs.Request"
