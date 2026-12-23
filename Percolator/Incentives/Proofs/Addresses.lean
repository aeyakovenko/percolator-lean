import LeanSVM.Verify.RecordAddress
import Percolator.Incentives.Audit.History
import Percolator.Incentives.Proofs.HistoryStep
import Percolator.Incentives.Proofs.Claim

/-!
# Percolator.Incentives.Proofs.Addresses

Every target, checkpoint, pool and marker is at the address of its own fields, at any time.
-/
set_option autoImplicit false

namespace Percolator.Incentives

open LeanSVM LeanSVM.Verify

/-- The records that are at an address of their own fields. -/
inductive Addressed | target | checkpoint | pool | marker

def Addressed.size : Addressed → UInt64
  | .target => IncentiveTarget.size
  | .checkpoint => ReceiptCheckpoint.size
  | .pool => EpochPool.size
  | .marker => AppliedProposal.size

def Addressed.tag : Addressed → UInt32
  | .target => TARGET
  | .checkpoint => CHECKPOINT
  | .pool => POOL
  | .marker => MARKER

def Addressed.seeds : Addressed → ByteArray → List UInt8
  | .target, data =>
    let r := IncentiveTarget.readBytes data
    u32ToLeBytes seedTarget ++ pubkeyToBytes r.cfg ++ pubkeyToBytes r.targetKey
  | .checkpoint, data =>
    let r := ReceiptCheckpoint.readBytes data
    u32ToLeBytes seedCheckpoint ++ pubkeyToBytes r.cfg ++ pubkeyToBytes r.receiptKey
  | .pool, data =>
    let r := EpochPool.readBytes data
    u32ToLeBytes seedPool ++ pubkeyToBytes r.target ++ u64ToLeBytes r.epoch
  | .marker, data =>
    let r := AppliedProposal.readBytes data
    u32ToLeBytes seedMarker ++ pubkeyToBytes r.cfg ++ pubkeyToBytes r.proposalKey

def Addressed.record (kind : Addressed) : RecordKind :=
  { is := fun data => data.size = kind.size.toNat ∧ byteArrayReadU32 data 0 = kind.tag, seeds := kind.seeds }

/-- No two of them have the same size. -/
theorem Addressed.size_inj {a b : Addressed} (same : a.size.toNat = b.size.toNat) : a = b := by
  cases a <;> cases b <;> first | rfl | exact absurd same (by decide)

/-- What one instruction has to show for one account. -/
def Fine (pid : Pubkey) (c c' : Chain) (k : Pubkey) : Prop :=
  (c'.acctOrEmpty k).owner = pid → ∀ kind : Addressed, kind.record.is (c'.acctOrEmpty k).data →
    ((c.acctOrEmpty k).owner = pid ∧ kind.record.is (c.acctOrEmpty k).data ∧
        kind.seeds (c'.acctOrEmpty k).data = kind.seeds (c.acctOrEmpty k).data) ∨
      AtCanonical (kind.seeds (c'.acctOrEmpty k).data) pid k

theorem keeps_of_fine {pid : Pubkey} {c c' : Chain} (notSystem : pid ≠ systemProgId) (fine : ∀ k, Fine pid c c' k)
    (kind : Addressed) : kind.record.KeepsAddresses pid c c' := by
  intro k a' get own
  have now : c'.acctOrEmpty k = a' := by simp only [Chain.acctOrEmpty, get]
  have f := fine k
  unfold Fine at f
  rw [now] at f
  by_cases is : kind.record.is a'.data
  · rcases f own kind is with ⟨mine, was, seeds⟩ | created
    · cases had : c.accts k with
      | none =>
        refine absurd mine fun mine => notSystem ?_
        rw [← mine]
        simp only [Chain.acctOrEmpty, had]
        rfl
      | some a =>
        have old : c.acctOrEmpty k = a := by simp only [Chain.acctOrEmpty, had]
        rw [old] at mine was seeds
        exact .inl ⟨a, rfl, mine, fun _ => ⟨was, seeds⟩⟩
    · exact .inr fun _ => created
  · exact .inr fun h => absurd h is

section
variable {pid : Pubkey} {c c' : Chain} {k : Pubkey}

theorem fine_same (same : c'.acctOrEmpty k = c.acctOrEmpty k) : Fine pid c c' k := by
  intro own kind is
  rw [same] at own is ⊢
  exact .inl ⟨own, is, rfl⟩

theorem fine_other (other : (c'.acctOrEmpty k).owner ≠ pid) : Fine pid c c' k := fun own => absurd own other

/-- An account of a size that no record with an address has. -/
theorem fine_size {n : Nat} (size : (c'.acctOrEmpty k).data.size = n) (none : ∀ kind : Addressed, kind.size.toNat ≠ n) :
    Fine pid c c' k := fun _ kind is => absurd (is.1.symm.trans size) (none kind)

/-- Only lamports change. -/
theorem fine_lamports {l : UInt64} (only : c'.acctOrEmpty k = { c.acctOrEmpty k with lamports := l }) :
    Fine pid c c' k := by
  intro own kind is
  rw [only] at own is ⊢
  exact .inl ⟨own, is, rfl⟩

/-- A record of one kind that stays of its size and keeps its names. -/
theorem fine_kept (kind : Addressed) (record : IsRecord (c.acctOrEmpty k) pid kind.size kind.tag)
    (long : (c'.acctOrEmpty k).data.size = kind.size.toNat)
    (names : kind.seeds (c'.acctOrEmpty k).data = kind.seeds (c.acctOrEmpty k).data) : Fine pid c c' k := by
  intro _ other is
  obtain rfl : other = kind := Addressed.size_inj (is.1.symm.trans long)
  exact .inl ⟨record.2.1, ⟨record.2.2.1, record.2.2.2⟩, names⟩

/-- A new record at its address. -/
theorem fine_new (kind : Addressed) (long : (c'.acctOrEmpty k).data.size = kind.size.toNat)
    (canonical : AtCanonical (kind.seeds (c'.acctOrEmpty k).data) pid k) : Fine pid c c' k := by
  intro _ other is
  obtain rfl : other = kind := Addressed.size_inj (is.1.symm.trans long)
  exact .inr canonical

end

end Percolator.Incentives
