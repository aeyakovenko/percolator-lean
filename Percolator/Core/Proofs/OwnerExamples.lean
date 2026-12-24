import Percolator.Core.Proofs.OwnerOps

/-! # Ops 22, 19 and 26: one concrete accepted call each, so that no sentence about them is empty -/
set_option autoImplicit false

namespace Percolator.Core.Proofs.OwnerExamples
open LeanSVM LeanSVM.Verify
open Percolator Percolator.Core Percolator.Core.Audit Percolator.Core.Audit.OwnerOps

def key (n : UInt64) : Pubkey := ⟨n, 0, 0, 0⟩

/-- `size` bytes, zero except for the listed ones. -/
def bytes (size : Nat) (at_ : List (Nat × UInt8)) : ByteArray :=
  ⟨⟨(List.range size).map fun i => (at_.lookup i).getD 0⟩⟩

/-- A portfolio of the key `12`: no money, no place taken. Its owner is at byte 40. -/
def portfolio : ChainAcct :=
  ⟨key 11, key 1, 7, bytes 904 [(0, 0x50), (1, 0x46), (2, 0x4C), (3, 0x4F), (40, 12)], false⟩
def owner : ChainAcct := ⟨key 12, systemProgId, 5, ByteArray.empty, false⟩
/-- A resolved market that holds and owes nothing, and names `12` for its lamports. -/
def market : ChainAcct :=
  ⟨key 11, key 1, 7, bytes Rec.Market.size.toNat [(0, 0x4D), (1, 0x4B), (2, 0x54), (3, 0x50), (4, STATUS_RESOLVED),
      (176, 12)], false⟩

def chain (accts : List ChainAcct) : Chain where
  slot := 77
  accts := fun k => accts.find? (·.key == k)
  keysConsistent := fun k a found => by
    have := List.find?_some found
    exact beq_iff_eq.mp this

def meta_ (n : UInt64) (writable : Bool) : TxAccMeta := { key := key n, isWritable := writable }

/-- Op 22: the owner names the account `13`. -/
def matcherCall : Matcher where
  c := chain [portfolio, owner]
  pid := key 1
  sg := [key 12]
  ix := ByteArray.mk #[IxOp.setPortfolioMatcher]
  metas := [meta_ 11 true, meta_ 12 false, meta_ 13 false]
  cpi := defaultCpiHandler
  linked := []
  returns := fun _ _ => none
  enough := by decide
  fits := by
    unfold AgaveTxBounds
    decide +kernel
  opcode := by decide
  policy := defaultCpiHandler_satisfies_cpiPolicyNested _
  unlinked := unlinked_nil

/-- Op 19: the owner closes the portfolio. -/
def closeCall : ClosePfl where
  c := chain [portfolio, owner]
  pid := key 1
  sg := [key 12]
  ix := ByteArray.mk #[IxOp.closeAccount]
  metas := [meta_ 11 true, meta_ 12 true]
  cpi := defaultCpiHandler
  linked := []
  returns := fun _ _ => none
  enough := by decide
  fits := by
    unfold AgaveTxBounds
    decide +kernel
  opcode := by decide
  policy := defaultCpiHandler_satisfies_cpiPolicyNested _
  unlinked := unlinked_nil

/-- Op 26: the market is closed, and its lamports go to `12`. -/
def marketCall : CloseMkt where
  c := chain [market, owner]
  pid := key 1
  sg := []
  ix := ByteArray.mk #[IxOp.closeMarket]
  metas := [meta_ 11 true, meta_ 12 true]
  cpi := defaultCpiHandler
  linked := []
  returns := fun _ _ => none
  enough := by decide
  fits := by
    unfold AgaveTxBounds
    decide +kernel
  opcode := by decide
  policy := defaultCpiHandler_satisfies_cpiPolicyNested _
  unlinked := unlinked_nil

theorem matcher_accepts : matcherCall.ok := by
  refine matcher_works _ ?_
  unfold Matcher.Allowed Attempt.Distinct PortfolioAt IsRecord
  repeat' apply And.intro
  all_goals first
    | decide +kernel
    | exact rfl
    | exact List.mem_cons_self

theorem close_accepts : closeCall.ok := by
  refine portfolio_works _ ?_
  unfold ClosePfl.Allowed Attempt.Distinct PortfolioAt IsRecord Fits
  repeat' apply And.intro
  all_goals first
    | decide +kernel
    | exact rfl
    | exact List.mem_cons_self

theorem closeMarket_accepts : marketCall.ok := by
  refine market_works _ ?_
  unfold CloseMkt.Allowed Attempt.Distinct MarketAt IsRecord Fits
  repeat' apply And.intro
  all_goals first
    | decide +kernel
    | exact rfl
    | exact List.mem_cons_self

theorem examples : Examples := ⟨⟨_, matcher_accepts⟩, ⟨_, close_accepts⟩, ⟨_, closeMarket_accepts⟩⟩

end Percolator.Core.Proofs.OwnerExamples
