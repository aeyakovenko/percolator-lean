import Percolator.HistoryKit
import Percolator.Oracles.Abi.EwmaOracle
import Percolator.Oracles.Audit.EwmaLatch

/-!
# An EWMA oracle from a blank record: `Init`, then `TriggerSettle`

A named example for `SettingsFixed` (there is an oracle) and for `SettlePriceIsFinal` (there is a latched one). The
kernel runs both instructions of the program.
-/
set_option autoImplicit false

namespace Percolator.Oracles.Proofs.EwmaExample
open LeanSVM LeanSVM.Verify LeanSVM.Svm.WitnessKit Percolator Percolator.EwmaOracle
open Percolator.OracleAdapter Percolator.Oracles.Abi Percolator.Oracles.Audit.EwmaLatch Percolator.HistoryKit

/-- A blank record of the program, a market that takes its prices from the record's authority, and a price feed. -/
def start : Chain :=
  mkChain
    [ (ewoCfgKey,  ⟨ewoCfgKey, ewoPid, 1, mkZeroBytes Rec.Oracle.size.toNat, false⟩)
    , (ewoMktKey,  mkEwoMarketAcct 100_000 100)
    , (ewoLiveKey, mkEwoFeedAcct 110_000 10 210)
    , (ewoPdaKey,  ⟨ewoPdaKey, Pubkey.zero, 1, ByteArray.empty, false⟩)
    , (ewoPercKey, ⟨ewoPercKey, Pubkey.zero, 1, ByteArray.empty, true⟩) ]
    100

/-- Terminal mode, custom feeds, expiry at slot 200. -/
def initIx : ByteArray :=
  ⟨#[0, 0, MODE_TERMINAL, FEED_CUSTOM, FEED_CUSTOM] ++
    ([500, 100, 500, 100_000, 200, 10_000, 500_000, 100, 500].flatMap (u64ToLeBytes ·)).toArray ++
    (List.replicate 64 0).toArray⟩

def initMetas : List TxAccMeta :=
  [⟨ewoCfgKey, true⟩, ⟨ewoPdaKey, false⟩, ⟨ewoPercKey, false⟩, ⟨ewoMktKey, false⟩, ⟨ewoLiveKey, false⟩]

def initCall : Attempt EwmaOracle.dispatch 0 5 :=
  call EwmaOracle.dispatch ewoPid 0 5 start initMetas [ewoCfgKey] initIx (by decide)
    ⟨by decide, by decide +kernel, by decide +kernel⟩ (by decide +kernel)

/-- The chain after `Init`, at slot 220. -/
def later : Chain := { initCall.committed with slot := 220 }

def settleCall : Attempt EwmaOracle.dispatch 2 4 :=
  call EwmaOracle.dispatch ewoPid 2 4 later ewoSettleMetas [] ewoSettleIx (by decide)
    ⟨by decide, by decide +kernel, by decide +kernel⟩ (by decide +kernel)

/-- Nobody's address is off the curve here, and everybody can sign. -/
def dep : Deployment := Deployment.anyone ewoPid EwmaOracle.dispatch (fun _ => False) (fun _ => False)

theorem succeeded_ok {op : UInt8} {n : Nat} (d : Attempt EwmaOracle.dispatch op n)
    (good : HandlerContract.Contract.succeeded (EwmaOracle.dispatch ACC_MEM_LO d.start) = true) : d.ok := by
  cases run : EwmaOracle.dispatch ACC_MEM_LO d.start with
  | ok _ post => exact ⟨post, run⟩
  | err _ _ =>
    rw [run] at good
    exact Bool.noConfusion good

theorem init_ok : initCall.ok :=
  succeeded_ok _ (by
    rw [show initCall.start = serializeTx start initMetas [ewoCfgKey] initIx ewoPid from
      serializeTxWithCpi_default ..]
    decide +kernel)

theorem settle_ok : settleCall.ok :=
  succeeded_ok _ (by
    rw [show settleCall.start = serializeTx later ewoSettleMetas [] ewoSettleIx ewoPid from
      serializeTxWithCpi_default ..]
    decide +kernel)

theorem history : ∃ history, HistoryPath (EntryStep dep) start history settleCall.committed := by
  have one := (stepped (dep := dep) initCall rfl init_ok rfl fun _ _ => .inl ⟨trivial, id⟩).2
  have two := (stepped (dep := dep) settleCall rfl settle_ok rfl fun _ _ => .inl ⟨trivial, id⟩).2
  exact ⟨_, .entry one (.time (c' := later) (by decide +kernel) rfl (.entry two (.nil _)))⟩

/-- The premise of `SettingsFixed`: an oracle, made by `Init`. -/
theorem madeOracle : IsOracle dep.progId ewoCfgKey initCall.committed := by
  have holds : (initCall.committed.accts ewoCfgKey).any (fun a => decide (a.owner = ewoPid ∧
      a.data.size = Rec.Oracle.size.toNat ∧ a.lamports ≠ 0 ∧
      byteArrayReadU32 a.data (0 : UInt64).toNat = MAGIC_EWMA_ORACLE)) = true := by
    decide +kernel
  obtain ⟨a, found, good⟩ := (Option.any_eq_true _ _).mp holds
  exact ⟨a, found, of_decide_eq_true good⟩

/-- The premise of `SettlePriceIsFinal`: the same oracle, settled at the feed's price. -/
theorem latched : Latched dep.progId ewoCfgKey 110_000 settleCall.committed := by
  have holds : (settleCall.committed.accts ewoCfgKey).any (fun a => decide (a.owner = ewoPid ∧
      a.data.size = Rec.Oracle.size.toNat ∧ a.lamports ≠ 0 ∧
      byteArrayReadU32 a.data (0 : UInt64).toNat = MAGIC_EWMA_ORACLE ∧
      byteArrayRead a.data Rec.Oracle.stateOff.toNat ≠ STATE_LIVE ∧
      byteArrayReadU64 a.data Rec.Oracle.settledPriceOff.toNat = 110_000)) = true := by
    decide +kernel
  obtain ⟨a, found, good⟩ := (Option.any_eq_true _ _).mp holds
  exact ⟨a, found, of_decide_eq_true good⟩

#print axioms history
#print axioms madeOracle
#print axioms latched

end Percolator.Oracles.Proofs.EwmaExample

#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Oracles.Proofs.EwmaExample."
