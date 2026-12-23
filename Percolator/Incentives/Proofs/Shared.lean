import LeanSVM.Verify.PromiseHandler
import LeanSVM.Verify.TransactionHandlerWorks
import Percolator.Incentives.Proofs.Records
import Percolator.Incentives.Audit.Vocabulary

/-!
# Percolator.Incentives.Proofs.Shared

Not yet part of the deployed program: the Incentives module still runs the old handlers.

Steps used by the proofs of more than one op.
-/
set_option autoImplicit false

namespace Percolator.Incentives

open LeanSVM LeanSVM.Verify LeanSVM.Verify.Query LeanSVM.Verify.CallRecord LeanSVM.Verify.VerifiedHandler
open LeanSVM.Verify.DslMultiWrite
open ConstructiveChainAuto TxForward

theorem check_true {ι : Type} {l : Nat} {x : Query.Inputs ι} {b : Bool} {e : UInt64} {u : Unit}
    (h : (check b e : Query ι l Unit).eval x = .ok u) : b = true := by
  change (if b then Except.ok () else Except.error e) = .ok u at h
  cases b
  · cases h
  · rfl

theorem add_ok {a b c : UInt64} : (Scalar.add a b).eval = .ok c ↔ a.toNat + b.toNat < 2 ^ 64 ∧ c = a + b := by
  change (if a.toNat + b.toNat < 2 ^ 64 then Except.ok (a + b) else Except.error _) = .ok c ↔ _
  split
  · simp [*, eq_comm]
  · simp [*]

theorem mulOne_ok {a b c : UInt64} : (Scalar.mulDiv a b 1).eval = .ok c ↔
    a.toNat * b.toNat < 2 ^ 64 ∧ c = UInt64.ofNat (a.toNat * b.toNat) := by
  change (if (1 : UInt64) ≠ 0 ∧ a.toNat * b.toNat / (1 : UInt64).toNat < 2 ^ 64
    then Except.ok (UInt64.ofNat (a.toNat * b.toNat / (1 : UInt64).toNat)) else Except.error _) = .ok c ↔ _
  rw [show (1 : UInt64).toNat = 1 from rfl, Nat.div_one]
  have one : (1 : UInt64) ≠ 0 := by decide
  split
  · rename_i h
    simp [h.2, eq_comm]
  · rename_i h
    exact iff_of_false (fun e => by cases e) (fun p => h ⟨one, p.1⟩)

theorem sub_ok {a b c : UInt64} : (Scalar.sub a b).eval = .ok c ↔ b.toNat ≤ a.toNat ∧ c = a - b := by
  change (if b.toNat ≤ a.toNat then Except.ok (a - b) else Except.error _) = .ok c ↔ _
  split
  · simp [*, eq_comm]
  · simp [*]

theorem record_size {n : Nat} {entry : Ptr → SolanaM Unit} {op : UInt8} (d : Attempt entry op n) (i : Fin n)
    (size : UInt64) (held : UInt64.ofNat (d.c.acctOrEmpty (d.key i)).data.size = size) :
    (d.c.acctOrEmpty (d.key i)).data.size = size.toNat := by
  have small : (d.c.acctOrEmpty (d.key i)).data.size < 2 ^ 64 := by
    have := d.fits.2.1 (d.metas[i.val]'(Nat.lt_of_lt_of_le i.isLt d.enough)) (List.getElem_mem _)
    exact Nat.lt_of_le_of_lt (Nat.le_add_right _ _) this
  have := congrArg UInt64.toNat held
  rwa [UInt64.toNat_ofNat', Nat.mod_eq_of_lt small] at this

theorem ix_size {entry : Ptr → SolanaM Unit} {op : UInt8} {n : Nat} (d : Attempt entry op n) (len size : UInt64)
    (l : UInt64.ofNat d.ix.size = len) (is : len = size) : d.ix.size = size.toNat := by
  have small : d.ix.size < 2 ^ 64 := by
    have := d.fits.2.2
    omega
  have := congrArg UInt64.toNat (l.trans is)
  rwa [UInt64.toNat_ofNat', Nat.mod_eq_of_lt small] at this

theorem now_ok {slot genesis len since now : UInt64} (h : (Scalar.sub slot genesis).eval = .ok since)
    (h' : (Scalar.mulDiv since 1 len).eval = .ok now) :
    genesis.toNat ≤ slot.toNat ∧ 0 < len.toNat ∧ now.toNat = (slot.toNat - genesis.toNat) / len.toNat := by
  obtain ⟨le, rfl⟩ := sub_ok.mp h
  change (if len ≠ 0 ∧ (slot - genesis).toNat * (1 : UInt64).toNat / len.toNat < 2 ^ 64
    then Except.ok (UInt64.ofNat ((slot - genesis).toNat * (1 : UInt64).toNat / len.toNat)) else Except.error _) =
      .ok now at h'
  split at h'
  · rename_i ok
    have diff : (slot - genesis).toNat = slot.toNat - genesis.toNat :=
      UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr le)
    rw [show (1 : UInt64).toNat = 1 from rfl, Nat.mul_one, diff] at h' ok
    refine ⟨le, Nat.pos_of_ne_zero fun zero => ok.1 (UInt64.toNat_inj.mp zero), ?_⟩
    cases h'
    rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt ok.2]
  · cases h'

/-! ### The step of one instruction: no record is renamed -/

/-- Every account of this program after the instruction is the config, or has the data it had, or is a target whose
two name fields are unchanged. -/
def NameKept (pid : Pubkey) (c c' : Chain) : Prop := ∀ k, (c'.acctOrEmpty k).owner = pid →
  (c'.acctOrEmpty k).data.size = 208 ∨
  ((c.acctOrEmpty k).owner = pid ∧ (c'.acctOrEmpty k).data = (c.acctOrEmpty k).data) ∨
  (IsRecord (c.acctOrEmpty k) pid 168 0x54434E49 ∧ (c'.acctOrEmpty k).data.size = (c.acctOrEmpty k).data.size ∧
    byteArrayReadPubkey (c'.acctOrEmpty k).data 8 = byteArrayReadPubkey (c.acctOrEmpty k).data 8 ∧
    byteArrayReadPubkey (c'.acctOrEmpty k).data 40 = byteArrayReadPubkey (c.acctOrEmpty k).data 40)

theorem names_close {entry : Ptr → SolanaM Unit} {op : UInt8} {n : Nat} (d : Attempt entry op n) (h : d.ok)
    (other : d.pid ≠ systemProgId) {t e : Pubkey} {a b : ChainAcct}
    (closed : (d.committed.acctOrEmpty t).owner = systemProgId) (isA : d.after.acctOrEmpty e = a)
    (isB : d.c.acctOrEmpty e = b) (paid : a = { b with lamports := a.lamports }) (alive : a.lamports ≠ 0)
    (only : d.OnlyChanges [t, e]) : NameKept d.pid d.c d.committed := by
  intro k own
  by_cases gone : k = t
  · rw [gone, closed] at own
    exact absurd own.symm other
  by_cases payer : k = e
  · subst payer
    have live : (d.after.acctOrEmpty k).lamports ≠ 0 := by
      rw [isA]
      exact alive
    have is : d.committed.acctOrEmpty k = a := (d.after_survivor h live).symm.trans isA
    rw [is] at own
    rw [is, isB]
    have o : a.owner = b.owner := by rw [paid]
    have da : a.data = b.data := by rw [paid]
    exact .inr (.inl ⟨o.symm.trans own, da⟩)
  · have is := only k (by simp [gone, payer])
    rw [is] at own ⊢
    exact .inr (.inl ⟨own, rfl⟩)

theorem alive_of_sum {a b c : UInt64} (sum : a.toNat = b.toNat + c.toNat) (some_ : c ≠ 0) : a ≠ 0 := by
  intro zero
  refine some_ (UInt64.toNat_inj.mp ?_)
  have : a.toNat = 0 := by rw [zero]; rfl
  have z : (0 : UInt64).toNat = 0 := rfl
  omega

/-- The draft's words for what a pair takes of the reserve. -/
theorem reserved_eq {now : Nat} {active pending activate : UInt64} (h : now < activate.toNat) :
    reserved active pending activate = (held active pending).toNat := by
  have ne : activate ≠ 0 := fun zero => by
    rw [zero] at h
    exact Nat.not_lt_zero _ h
  unfold reserved held
  by_cases lt : active < pending
  · rw [ite_eq_left ⟨ne, lt⟩, ite_eq_left lt]
  · rw [ite_eq_right (fun both => lt both.2), ite_eq_right lt]

end Percolator.Incentives
