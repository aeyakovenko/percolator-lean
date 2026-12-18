import LeanSVM.Verify.HandlerContract
import Percolator.Layout

/-! Permissionless wind-down over the account database. No signature is needed. -/
namespace Percolator.Verify.WindDown
open LeanSVM LeanSVM.Verify HandlerContract

def scope (pid k : Pubkey) : Scope := ⟨pid, [⟨k, true⟩], []⟩

def ready (a : ChainAcct) (slot : UInt64) : Bool :=
  let m := Market.readBytes a.data
  a.data.size == Market.size.toNat && m.magic == MAGIC_MARKET && m.status == STATUS_ACTIVE &&
    decide (m.lastOracleSlot.toNat + m.maxStaleness.toNat < slot.toNat)

def contract (c : Chain) (k : Pubkey) : Contract :=
  .seq (.require (ready (c.acctOrEmpty k) c.slot)) (.store k Market.statusOff.toNat [STATUS_WINDDOWN])

abbrev enabled (c : Chain) (pid k : Pubkey) :=
  (contract c k).Enabled (fun _ _ => False) (scope pid k) c.acctOrEmpty

variable {c : Chain} {pid k : Pubkey} {a : ChainAcct}

theorem eligible :
    enabled c pid k ↔ (c.acctOrEmpty k).owner = pid ∧ ready (c.acctOrEmpty k) c.slot = true := by
  simp only [enabled, contract, Contract.Enabled, Contract.apply, scope, List.length_cons, List.length_nil]
  refine ⟨fun h => ⟨h.2.2.1, h.1⟩, fun ⟨owner, ok⟩ => ⟨ok, ?_, owner, ?_⟩⟩
  · simp [metaIsWritable]
  · simp only [ready, Bool.and_eq_true, beq_iff_eq] at ok
    rw [ok.1.1.1]
    decide

/-- A live, active market with a stale oracle can be wound down by anyone.
    Only the status byte changes. All other data, lamports and metadata survive. -/
theorem permissionless (ha : c.accts k = some a) (owner : a.owner = pid) (live : a.lamports ≠ 0)
    (size : a.data.size = Market.size.toNat) (magic : (Market.readBytes a.data).magic = MAGIC_MARKET)
    (active : (Market.readBytes a.data).status = STATUS_ACTIVE)
    (stale : (Market.readBytes a.data).lastOracleSlot.toNat + (Market.readBytes a.data).maxStaleness.toNat <
      c.slot.toNat) :
    enabled c pid k ∧ (contract c k).commit (scope pid k) c k =
      some { a with data := patch a.data Market.statusOff.toNat [STATUS_WINDDOWN] } := by
  have lookup : c.acctOrEmpty k = a := by simp [Chain.acctOrEmpty, ha]
  rw [eligible]
  simp [lookup, owner, ready, size, magic, active, stale, contract, Contract.commit, scope,
    Contract.apply, metaIsWritable, live]

end Percolator.Verify.WindDown
#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.WindDown."
