import Percolator.Insurance.Abi.Insurance
import Percolator.Insurance.Proofs.ForfeitPromises
import LeanSVM.Verify.Hygiene

/-!
# Percolator.Insurance.Proofs.ForfeitWitness

Op 6 `Forfeit`: two that work (`Works`). With them every promise of `Audit/InsuranceForfeit.lean` is proved.
-/
set_option autoImplicit false

namespace Percolator.Insurance.Proofs.ForfeitWitness

open LeanSVM LeanSVM.Verify LeanSVM.Svm.WitnessKit LeanSVM.Verify.ConstructiveChainAuto
open Percolator Percolator.InsuranceModule Percolator.Insurance.Audit Percolator.Insurance.Abi

/-- A receipt with 1,000 of 2,000 shares. -/
def held (market : List ChainAcct) : Chain := mkInsChain 50
  ([mkInsPoolAcct 2_000 100 insMktId, mkInsReceiptAcct insOwnerKey 1_000 0 0 0 0 10, mkSysAcct insOwnerKey 500_000] ++
    market)

/-- The market is there, but it has no insurance left. -/
def empty : List ChainAcct := [mkInsMktAcct insMktId 0 0]

/-- All insurance is lent out. -/
def lent : List ChainAcct := [mkInsMktAcct insMktId 0 2_000]

def metas : List TxAccMeta := [⟨insPoolKey, true⟩, ⟨insReceiptKey, true⟩, ⟨insOwnerKey, false⟩, ⟨insMktKey, false⟩]

theorem small (market : List ChainAcct) (known : market = [] ∨ market = empty ∨ market = lent) :
    ∀ m ∈ metas, ((held market).acctOrEmpty m.key).data.size ≤ 10_000 := by
  rcases known with rfl | rfl | rfl
  all_goals decide +kernel

def attempt (market : List ChainAcct) (known : market = [] ∨ market = empty ∨ market = lent) : Forfeit where
  c := held market
  pid := insPid
  sg := [insOwnerKey]
  ix := ⟨#[6]⟩
  cpi := defaultCpiHandler
  linked := []
  pool := ⟨insPoolKey, true⟩
  receipt := ⟨insReceiptKey, true⟩
  owner := ⟨insOwnerKey, false⟩
  mkt := ⟨insMktKey, false⟩
  bounds := TxBuilderAuto.agaveTxBounds_of_slot_sizes (show 4 ≤ _ by decide) (by decide) fun m member =>
    Nat.le_trans (small market known m member) (by decide)
  isForfeit := by decide +kernel

theorem gone_ok : (attempt [] (.inl rfl)).ok := by
  refine ForfeitPromises.owner_can_forfeit _ (.head _) ?_ (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact ⟨by decide +kernel, by decide +kernel⟩

theorem empty_ok : (attempt empty (.inr (.inl rfl))).ok := by
  refine ForfeitPromises.owner_can_forfeit _ (.head _) ?_ (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact ⟨by decide +kernel, by decide +kernel⟩

def lentForfeit : Forfeit := attempt lent (.inr (.inr rfl))

/-- The same owner asks for all 1,000 shares instead. -/
def lentRequest : Request :=
  { lentForfeit with
    ix := ⟨(4 :: u64ToLeBytes 1_000).toArray⟩
    bounds := TxBuilderAuto.agaveTxBounds_of_slot_sizes (show 4 ≤ _ by decide) (by decide) fun m member =>
      Nat.le_trans (small lent (.inr (.inr rfl)) m member) (by decide)
    isRequest := by decide +kernel }

theorem lent_requested : lentRequest.ok := by
  refine RequestPromises.owner_can_request _ (by decide +kernel) (.head _) ?_ (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩

theorem lent_not_forfeited : ¬ lentForfeit.ok := fun ok =>
  absurd (ForfeitPromises.only_worthless _ ok) (by decide +kernel)

theorem lent_is_not_lost : Forfeit.LentIsNotLost :=
  ⟨lentForfeit, lentRequest, rfl, by decide +kernel, lent_requested, lent_not_forfeited⟩

theorem works : Forfeit.Works :=
  ⟨⟨_, gone_ok, rfl⟩, _, empty_ok, by decide +kernel⟩

theorem forfeit_promises : Forfeit.Promises :=
  ⟨ForfeitPromises.nothing_left_out, ForfeitPromises.only_the_owner, ForfeitPromises.only_worthless,
    ForfeitPromises.receipt_is_empty, ForfeitPromises.pool_has_fewer, ForfeitPromises.accounts_stay,
    ForfeitPromises.nothing_else_changes, ForfeitPromises.owner_can_forfeit, works,
    ForfeitPromises.request_or_forfeit, lent_is_not_lost⟩

end Percolator.Insurance.Proofs.ForfeitWitness

#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Insurance.Proofs.Forfeit"
