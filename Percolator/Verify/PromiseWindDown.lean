import Percolator.Core.SimpleOps

/-! Permissionless wind-down over the account database. No signature is needed. -/
namespace Percolator.Verify.WindDown
open LeanSVM LeanSVM.Verify HandlerContract Core.SimpleOps Query

def scope (pid k : Pubkey) : Scope := ⟨pid, [⟨k, true⟩], []⟩

private theorem age (now last limit : UInt64) :
    ((if now ≥ last then now - last else 0) > limit) ↔ last.toNat + limit.toNat < now.toNat := by
  rw [gt_iff_lt, UInt64.lt_iff_toNat_lt]
  split
  · rw [UInt64.toNat_sub_of_le _ _ ‹_›]
    omega
  · change limit.toNat < 0 ↔ _
    have h := mt UInt64.le_iff_toNat_le.mpr (show ¬last ≤ now from ‹¬now ≥ last›)
    omega

theorem allowed (x : Inputs Unit) (slot : UInt64) (v : UInt8) :
    windDownAction.eval x slot = .ok v ↔
      x.writable () = true ∧ (x.acct ()).owner = x.pid ∧ UInt64.ofNat (x.acct ()).data.size = Market.size ∧
      (Market.readBytes (x.acct ()).data).magic = MAGIC_MARKET ∧
      (Market.readBytes (x.acct ()).data).status = STATUS_ACTIVE ∧
      (Market.readBytes (x.acct ()).data).lastOracleSlot.toNat +
        (Market.readBytes (x.acct ()).data).maxStaleness.toNat < slot.toNat ∧ STATUS_WINDDOWN = v := by
  simp only [ByteUpdate.eval, succeeds_bind, exists_unit]
  svm_query_ok [windDownAction, age, and_assoc]
  exact and_congr Iff.rfl (and_congr ⟨of_decide_eq_true, decide_eq_true⟩ Iff.rfl)

theorem bounded : windDownAction.Bounded := by
  intro x slot
  svm_query_bounds [windDownAction]

theorem layout : windDownAction.Safe := by
  intro x slot v ok
  obtain ⟨wr, owner, size, _⟩ := (allowed ..).mp ok
  refine ⟨wr, owner, Nat.le_trans (by decide : Market.statusOff.toNat + 1 ≤ Market.size.toNat) ?_⟩
  rw [← size, UInt64.toNat_ofNat']
  exact Nat.mod_le _ _

abbrev args (c : Chain) (pid k : Pubkey) (ix : ByteArray) :=
  inputs c (scope pid k).metas [] ix pid (fun _ : Unit => ⟨0, Nat.one_pos⟩)

abbrev contract (c : Chain) (pid k : Pubkey) (ix : ByteArray) :=
  windDownAction.model (args c pid k ix) c.slot

abbrev enabled (c : Chain) (pid k : Pubkey) (ix : ByteArray) :=
  (contract c pid k ix).Enabled (fun _ _ => False) (scope pid k) c.acctOrEmpty

variable {c : Chain} {pid k : Pubkey} {a : ChainAcct}

theorem permissionless (ix : ByteArray) (ha : c.accts k = some a) (owner : a.owner = pid) (live : a.lamports ≠ 0)
    (size : a.data.size = Market.size.toNat) (magic : (Market.readBytes a.data).magic = MAGIC_MARKET)
    (active : (Market.readBytes a.data).status = STATUS_ACTIVE)
    (stale : (Market.readBytes a.data).lastOracleSlot.toNat + (Market.readBytes a.data).maxStaleness.toNat <
      c.slot.toNat) :
    enabled c pid k ix ∧ (contract c pid k ix).commit (scope pid k) c k =
      some { a with data := patch a.data Market.statusOff.toNat [STATUS_WINDDOWN] } := by
  have lookup : c.acctOrEmpty k = a := by simp [Chain.acctOrEmpty, ha]
  have run : windDownAction.eval (args c pid k ix) c.slot = .ok STATUS_WINDDOWN :=
    (allowed ..).mpr ⟨by simp [args, inputs, scope, metaIsWritable], by
      change (c.acctOrEmpty k).owner = pid ∧ _
      simp only [args, inputs, scope, List.getElem_cons_zero, lookup, owner, size, UInt64.ofNat_toNat,
        magic, active, stale, and_self]⟩
  refine ⟨(windDownAction.enabled layout _).mpr ⟨_, run⟩, ?_⟩
  unfold contract ByteUpdate.model
  rw [run]
  simp [args, inputs, lookup, scope, Contract.commit, ByteUpdate.contract, Contract.apply, metaIsWritable, live,
    windDownAction]

end Percolator.Verify.WindDown
#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.WindDown."
