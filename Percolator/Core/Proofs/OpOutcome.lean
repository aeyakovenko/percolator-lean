import Percolator.Core.Audit.Withdraw
import Percolator.Audit.ExitStep

/-!
# Percolator.Core.Proofs.OpOutcome

One generic operation-outcome schema (`CoreOpOutcome`) with a key and byte-range footprint, over
REAL compiled `Percolator.Core.dispatch` (`percolator-lean#333`, B5).

An instance states four things. On every `PrefixWithDup n roles` transaction in the domain, it
passes iff the declared model is enabled, a passing transaction commits exactly the model's effect,
and a failing one leaves the accounts unchanged. A transaction with a `DupViolates roles` alias is
rejected with the accounts unchanged. So is one with fewer than `minLen` accounts. Every store of
the model lies inside the footprint.

The domain is the instance's account-count condition `lenOk` and opcode, under Agave's
serialization bounds. Accounts after the first `n` are unconstrained and may repeat any key.
`minLen` can be smaller than `n` when the same opcode has a shorter arm (Op 22 clear).
Claims are about `.accts`, not the whole `Chain`.

Footprint ranges are `(offset, width)` byte spans. Model stores are 8-byte words, so a span can
cover bytes that a store rewrites with their old value.

`StoresWithin` rejects `transfer` and `invoke`, so this schema cannot yet host lamport-moving ops
(such as account close) or CPI ops. It is not yet one schema for every Core op.
-/

set_option autoImplicit false

namespace Percolator.Core.Proofs

open LeanSVM LeanSVM.Verify LeanSVM.Verify.HandlerContract LeanSVM.Verify.ConstructiveChainAuto
open LeanSVM.Verify.DslTrailAndMatcher
open Percolator Percolator.Core Percolator.Core.Audit Percolator.Audit

/-! ### 1. Footprints -/

/-- The accounts an operation may write, and per account the `(offset, width)` byte spans. -/
structure FieldFootprint where
  keys : List Pubkey
  fields : Pubkey → List (Nat × Nat)

/-- Byte `j` of account `k` is inside the footprint. -/
def FieldFootprint.Covers (fp : FieldFootprint) (k : Pubkey) (j : Nat) : Prop :=
  k ∈ fp.keys ∧ ∃ s ∈ fp.fields k, s.1 ≤ j ∧ j < s.1 + s.2

/-- Every store of the contract lies inside the footprint. Lamport transfers and nested
    invocations are excluded, so only account data can change. -/
def StoresWithin (fp : FieldFootprint) : Contract → Prop
  | .require _ => True
  | .signed _ => True
  | .store k i bytes => k ∈ fp.keys ∧ ∀ j, i ≤ j → j < i + bytes.length → fp.Covers k j
  | .seq a b => StoresWithin fp a ∧ StoresWithin fp b
  | .transfer _ _ _ => False
  | .invoke _ _ => False

theorem apply_untouched {fp : FieldFootprint} {a : Contract} (h : StoresWithin fp a)
    (db : AccountDb) {k : Pubkey} (hk : k ∉ fp.keys) : a.apply db k = db k := by
  induction a generalizing db with
  | require _ => rfl
  | signed _ => rfl
  | store x i v =>
    have hne : k ≠ x := fun e => hk (e ▸ h.1)
    simp [Contract.apply, hne]
  | transfer _ _ _ => exact h.elim
  | invoke _ _ _ => exact h.elim
  | seq a b ha hb => exact (hb h.2 _).trans (ha h.1 db)

theorem apply_framed {fp : FieldFootprint} {a : Contract} (h : StoresWithin fp a)
    (db : AccountDb) (k : Pubkey) :
    ∃ d : ByteArray, a.apply db k = { db k with data := d } ∧ d.size = (db k).data.size ∧
      ∀ j < (db k).data.size, ¬ fp.Covers k j → byteArrayRead d j = byteArrayRead (db k).data j := by
  induction a generalizing db with
  | require _ => exact ⟨_, rfl, rfl, fun _ _ _ => rfl⟩
  | signed _ => exact ⟨_, rfl, rfl, fun _ _ _ => rfl⟩
  | transfer _ _ _ => exact h.elim
  | invoke _ _ _ => exact h.elim
  | store x i v =>
    by_cases hk : k = x
    · subst hk
      refine ⟨patch (db k).data i v, by simp [Contract.apply], patch_size .., fun j hj hc => ?_⟩
      rw [patch_byte hj, byteArrayRead, dite_eq_left hj]
      split
      · rename_i hij
        have hlen : v.length ≤ j - i := Nat.le_of_not_lt fun hlt => hc (h.2 j hij (by omega))
        rw [List.getElem?_eq_none hlen]
        rfl
      · rfl
    · exact ⟨_, by simp [Contract.apply, hk], rfl, fun _ _ _ => rfl⟩
  | seq a b ha hb =>
    obtain ⟨d₁, e₁, s₁, f₁⟩ := ha h.1 db
    obtain ⟨d₂, e₂, s₂, f₂⟩ := hb h.2 (a.apply db)
    rw [e₁] at e₂ s₂ f₂
    refine ⟨d₂, by simpa [Contract.apply] using e₂, s₂.trans s₁, fun j hj hc => ?_⟩
    exact (f₂ j (s₁.symm ▸ hj) hc).trans (f₁ j hj hc)

/-! ### 2. The Schema -/

/-- The compiled program rejects the transaction and leaves every account unchanged. -/
def Rejected (c : Chain) (pid : Pubkey) (ms : List TxAccMeta) (sg : List Pubkey)
    (ix : ByteArray) : Prop :=
  coreOk c pid ms sg ix = false ∧ (runCore c pid ms sg ix).accts = c.accts

/-- Operation outcome with an explicit footprint. `model` is the declared exact effect. -/
def CoreOpOutcome {n : Nat} (op : UInt8) (roles : Fin n → DupRole)
    (model : Query.Inputs (Fin n) → UInt64 → Contract) (slotOf : Chain → UInt64)
    (lenOk : Nat → Prop) (minLen : Nat) (fp : Query.Inputs (Fin n) → FieldFootprint) : Prop :=
  (∀ c pid ms sg ix (S : PrefixWithDup n roles c ms sg ix pid),
    lenOk ms.length → 0 < ix.size → byteArrayRead ix 0 = op →
    (model (Query.inputs c ms sg ix pid (resolvedSlotIdx roles ms S.lenLe)) (slotOf c)).Outcome
      (fun _ _ => False) ⟨pid, ms, sg⟩ c (coreOk c pid ms sg ix) (runCore c pid ms sg ix).accts) ∧
  (∀ c pid ms sg ix, AgaveTxBounds c ms sg ix → 0 < ix.size → byteArrayRead ix 0 = op →
    lenOk ms.length → DupViolates roles ms → Rejected c pid ms sg ix) ∧
  (∀ c pid ms sg ix, AgaveTxBounds c ms sg ix → 0 < ix.size → byteArrayRead ix 0 = op →
    ms.length < minLen → Rejected c pid ms sg ix) ∧
  ∀ x slot, StoresWithin (fp x) (model x slot)

/-- One transaction inside an instance's domain. -/
structure OpTx (n : Nat) (op : UInt8) (roles : Fin n → DupRole) (lenOk : Nat → Prop) where
  c : Chain
  pid : Pubkey
  ms : List TxAccMeta
  sg : List Pubkey
  ix : ByteArray
  hOk : lenOk ms.length
  setup : PrefixWithDup n roles c ms sg ix pid
  pos : 0 < ix.size
  tag : byteArrayRead ix 0 = op

variable {n : Nat} {op : UInt8} {roles : Fin n → DupRole} {lenOk : Nat → Prop} {minLen : Nat}

/-- Decoded model inputs of a transaction. -/
def OpTx.inputs (t : OpTx n op roles lenOk) : Query.Inputs (Fin n) :=
  Query.inputs t.c t.ms t.sg t.ix t.pid (resolvedSlotIdx roles t.ms t.setup.lenLe)

/-- The compiled program accepted the transaction. -/
def OpTx.Passes (t : OpTx n op roles lenOk) : Prop := coreOk t.c t.pid t.ms t.sg t.ix = true

/-- Accounts after running the compiled program. -/
def OpTx.post (t : OpTx n op roles lenOk) : Pubkey → Option ChainAcct :=
  (runCore t.c t.pid t.ms t.sg t.ix).accts

variable {model : Query.Inputs (Fin n) → UInt64 → Contract} {slotOf : Chain → UInt64}
  {fp : Query.Inputs (Fin n) → FieldFootprint}

/-- The model is enabled on the transaction. -/
def OpTx.Enabled (t : OpTx n op roles lenOk) (model : Query.Inputs (Fin n) → UInt64 → Contract)
    (slotOf : Chain → UInt64) : Prop :=
  (model t.inputs (slotOf t.c)).Enabled (fun _ _ => False) ⟨t.pid, t.ms, t.sg⟩ t.c.acctOrEmpty

theorem CoreOpOutcome.outcome (h : CoreOpOutcome op roles model slotOf lenOk minLen fp) (t : OpTx n op roles lenOk) :
    (model t.inputs (slotOf t.c)).Outcome (fun _ _ => False) ⟨t.pid, t.ms, t.sg⟩ t.c
      (coreOk t.c t.pid t.ms t.sg t.ix) t.post :=
  h.1 t.c t.pid t.ms t.sg t.ix t.setup t.hOk t.pos t.tag

/-! ### 3. Generic Corollaries -/

theorem CoreOpOutcome.alias_rejected (h : CoreOpOutcome op roles model slotOf lenOk minLen fp)
    {c : Chain} {pid : Pubkey} {ms : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray}
    (hB : AgaveTxBounds c ms sg ix) (hPos : 0 < ix.size) (hOp : byteArrayRead ix 0 = op)
    (hLen : lenOk ms.length) (hDup : DupViolates roles ms) : Rejected c pid ms sg ix :=
  h.2.1 c pid ms sg ix hB hPos hOp hLen hDup

theorem CoreOpOutcome.short_rejected (h : CoreOpOutcome op roles model slotOf lenOk minLen fp)
    {c : Chain} {pid : Pubkey} {ms : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray}
    (hB : AgaveTxBounds c ms sg ix) (hPos : 0 < ix.size) (hOp : byteArrayRead ix 0 = op)
    (short : ms.length < minLen) : Rejected c pid ms sg ix :=
  h.2.2.1 c pid ms sg ix hB hPos hOp short

theorem CoreOpOutcome.passes_iff (h : CoreOpOutcome op roles model slotOf lenOk minLen fp) (t : OpTx n op roles lenOk) :
    t.Passes ↔ t.Enabled model slotOf := (h.outcome t).1

theorem CoreOpOutcome.exact_effect (h : CoreOpOutcome op roles model slotOf lenOk minLen fp)
    (t : OpTx n op roles lenOk) (hp : t.Passes) :
    t.post = (model t.inputs (slotOf t.c)).commit ⟨t.pid, t.ms, t.sg⟩ t.c :=
  (h.outcome t).2.trans (ite_eq_left hp)

theorem CoreOpOutcome.failed_unchanged (h : CoreOpOutcome op roles model slotOf lenOk minLen fp)
    (t : OpTx n op roles lenOk) (hf : ¬ t.Passes) : t.post = t.c.accts :=
  (h.outcome t).2.trans (ite_eq_right hf)

/-- Keys outside the footprint are unchanged, passing or failing. The premise excludes a
    zero-lamport writable account, which the commit step would delete. -/
theorem CoreOpOutcome.frame_outside_keys (h : CoreOpOutcome op roles model slotOf lenOk minLen fp)
    (t : OpTx n op roles lenOk) (k : Pubkey) (hk : k ∉ (fp t.inputs).keys)
    (live : ∀ a, t.c.accts k = some a → a.lamports ≠ 0) : t.post k = t.c.accts k := by
  rcases (h.outcome t).lookup k with same | ⟨_, _, eq⟩
  · exact same
  dsimp only at eq
  rw [apply_untouched (h.2.2.2 _ _) _ hk] at eq
  rw [eq]
  cases found : t.c.accts k with
  | none => simp [Chain.acctOrEmpty, found]
  | some a =>
    rw [acctOrEmpty_of_lookup found]
    simp [live a found]

/-- A live account keeps its metadata and size, and every byte outside the footprint. -/
theorem CoreOpOutcome.frame_outside_fields (h : CoreOpOutcome op roles model slotOf lenOk minLen fp)
    (t : OpTx n op roles lenOk) (k : Pubkey) (a : ChainAcct) (found : t.c.accts k = some a)
    (live : a.lamports ≠ 0) :
    ∃ d : ByteArray, t.post k = some { a with data := d } ∧ d.size = a.data.size ∧
      ∀ j < a.data.size, ¬ (fp t.inputs).Covers k j → byteArrayRead d j = byteArrayRead a.data j := by
  rcases (h.outcome t).lookup k with same | ⟨_, _, eq⟩
  · exact ⟨a.data, same.trans found, rfl, fun _ _ _ => rfl⟩
  obtain ⟨d, e, size, bytes⟩ := apply_framed (h.2.2.2 t.inputs (slotOf t.c)) t.c.acctOrEmpty k
  rw [acctOrEmpty_of_lookup found] at e size bytes
  dsimp only at eq
  rw [e] at eq
  exact ⟨d, by simpa [live] using eq, size, bytes⟩

/-- Liveness: an enabled transaction passes and commits the exact effect. For a permissionless
    crank the instance shows `Enabled` with no signer condition. -/
theorem CoreOpOutcome.crank_liveness (h : CoreOpOutcome op roles model slotOf lenOk minLen fp)
    (t : OpTx n op roles lenOk) (en : t.Enabled model slotOf) :
    t.Passes ∧ t.post = (model t.inputs (slotOf t.c)).commit ⟨t.pid, t.ms, t.sg⟩ t.c :=
  have hp := (h.passes_iff t).mpr en
  ⟨hp, h.exact_effect t hp⟩

#eval LeanSVM.Verify.Hygiene.auditCurrentModule "Percolator.Core.Proofs."

end Percolator.Core.Proofs
