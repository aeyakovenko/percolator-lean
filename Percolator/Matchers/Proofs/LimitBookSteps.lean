import Percolator.Matchers.Proofs.LimitSentences

/-! # What one step of a history can do to a book -/
set_option autoImplicit false

namespace Percolator.LimitBook.Proofs
open LeanSVM LeanSVM.Verify LeanSVM.Verify.VerifiedHandler Percolator Percolator.LimitBook Percolator.LimitBook.Audit

/-- The call of the program that changed a book's data from `old` to `new`, or nothing did. -/
inductive Change (sg : List Pubkey) (old new : ByteArray) : Prop
  | same (is : new = old)
  | place (d : Place) (allowed : d.Allowed) (effect : d.Effect) (olds : d.book.old.data = old)
      (news : d.book.new.data = new) (signers : d.sg = sg)
  | quoted (d : Quoting) (effect : d.Effect) (olds : d.book.old.data = old) (news : d.book.new.data = new)
  | cancel (d : Cancel) (allowed : d.Allowed) (effect : d.Effect) (olds : d.book.old.data = old)
      (news : d.book.new.data = new) (signers : d.sg = sg)
  | cancelAll (d : CancelAll) (allowed : d.Allowed) (effect : d.Effect) (olds : d.book.old.data = old)
      (news : d.book.new.data = new) (signers : d.sg = sg)
  | crank (d : Crank) (allowed : d.Allowed) (effect : d.Effect) (olds : d.book.old.data = old)
      (news : d.book.new.data = new)

/-- Each call keeps the marker and the three keys of the head. -/
theorem Change.head {sg : List Pubkey} {old new : ByteArray} (change : Change sg old new) :
    byteArrayReadU32 new 0 = byteArrayReadU32 old 0 ∨ byteArrayReadU32 new 0 = Head.marker := by
  cases change with
  | same is => exact .inl (is ▸ rfl)
  | place d _ effect olds news _ => exact .inl (olds ▸ news ▸ effect.1)
  | quoted d effect _ news =>
    obtain ⟨_, _, _, marked, _⟩ := effect
    exact .inr (news ▸ marked)
  | cancel d _ effect olds news _ => exact .inl (olds ▸ news ▸ effect.1)
  | cancelAll d _ effect olds news _ => exact .inl (olds ▸ news ▸ effect.1)
  | crank d _ effect olds news => exact .inl (olds ▸ news ▸ effect.1)

theorem Change.keys {sg : List Pubkey} {old new : ByteArray} (change : Change sg old new) :
    (view new).head.owner = (view old).head.owner ∧
    (view new).head.percolatorProg = (view old).head.percolatorProg ∧ (view new).head.dex = (view old).head.dex := by
  have same : (view new).head = (view old).head → (view new).head.owner = (view old).head.owner ∧
      (view new).head.percolatorProg = (view old).head.percolatorProg ∧ (view new).head.dex = (view old).head.dex :=
    fun h => by rw [h]; exact ⟨rfl, rfl, rfl⟩
  cases change with
  | same is => subst is; exact ⟨rfl, rfl, rfl⟩
  | place d _ effect olds news _ => subst olds news; exact same effect.2.1
  | quoted d effect olds news =>
    obtain ⟨_, _, _, _, headIs, _⟩ := effect
    subst olds news
    rw [headIs]
    exact ⟨rfl, rfl, rfl⟩
  | cancel d _ effect olds news _ => subst olds news; exact same effect.2.1
  | cancelAll d _ effect olds news _ => subst olds news; exact same effect.2.1
  | crank d _ effect olds news => subst olds news; exact same effect.2.1

/-- A call that changes only the data of its account `i` either is about `k`, or leaves `k` as it was. -/
theorem on_key {op : UInt8} {n : Nat} (d : Attempt entry op n) (ok : d.ok) (i : Fin n) (k : Pubkey)
    (data : (d.account i (R := ByteArray) id).OnlyDataChanges) (only : d.OnlyChanges [d.key i]) :
    (k ≠ d.key i ∧ d.committed.acctOrEmpty k = d.c.acctOrEmpty k) ∨
    (k = d.key i ∧ d.committed.acctOrEmpty k =
      { d.c.acctOrEmpty k with data := (d.account i (R := ByteArray) id).new.data } ∧
      (d.account i (R := ByteArray) id).old.data = (d.c.acctOrEmpty k).data) := by
  by_cases same : k = d.key i
  · refine .inr ⟨same, ?_, same ▸ rfl⟩
    obtain ⟨live, new, -⟩ := data
    change d.after.acctOrEmpty (d.key i) = { d.c.acctOrEmpty (d.key i) with
      data := (d.after.acctOrEmpty (d.key i)).data } at new
    have stays : (d.after.acctOrEmpty (d.key i)).lamports ≠ 0 := by rw [new]; exact live
    rw [same, ← committed_after d ok _ stays]
    exact new
  · exact .inl ⟨same, only k (by simpa using same)⟩

/-- A book stays a book, and only a call of the program changes its data. -/
theorem book_step (dep : Deployment) (entryIs : dep.entrypoint = entry) (c c' : Chain) (e : TxEntry) (k : Pubkey)
    (book : IsBook (c.acctOrEmpty k) dep.progId) (step : EntryStep dep c e c') :
    IsBook (c'.acctOrEmpty k) dep.progId ∧
    ∀ sg, (∀ ms sg' ix calls, e = .ours ms sg' ix calls → sg = sg') →
      (∀ p, e = .other p → sg = []) → Change sg (c.acctOrEmpty k).data (c'.acctOrEmpty k).data := by
  obtain ⟨live, owned, size, tagged⟩ := book
  cases e with
  | other p =>
    cases step with
    | other notOurs rules _ =>
      cases get : c.accts k with
      | none => exact absurd (by simp [Chain.acctOrEmpty, get]) live
      | some a =>
        have was : c.acctOrEmpty k = a := by simp only [Chain.acctOrEmpty, get]
        rw [was] at live owned size tagged ⊢
        obtain ⟨lam, more, is⟩ := rules.ownerRule k a get (by rw [owned]; exact notOurs.symm)
        have now : c'.acctOrEmpty k = { a with lamports := lam } := by simp only [Chain.acctOrEmpty, is]
        rw [now]
        refine ⟨⟨fun zero => live (UInt64.toNat_inj.mp ?_), owned, size, tagged⟩, fun _ _ _ => .same rfl⟩
        change lam = 0 at zero
        rw [zero] at more
        exact Nat.le_zero.mp more
  | ours ms sg ix calls =>
    have keep : ∀ (data : ByteArray), c'.acctOrEmpty k = { c.acctOrEmpty k with data := data } →
        data.size = (c.acctOrEmpty k).data.size → Change sg (c.acctOrEmpty k).data data →
        IsBook (c'.acctOrEmpty k) dep.progId ∧
        ∀ sg'', (∀ ms' sg' ix' calls', TxEntry.ours ms sg ix calls = .ours ms' sg' ix' calls' → sg'' = sg') →
          (∀ p, TxEntry.ours ms sg ix calls = .other p → sg'' = []) →
          Change sg'' (c.acctOrEmpty k).data (c'.acctOrEmpty k).data := by
      intro data is length change
      rw [is]
      refine ⟨⟨live, owned, length.trans size, ?_⟩, fun sg'' h _ => h _ _ _ _ rfl ▸ change⟩
      rcases change.head with h | h
      · exact h.trans tagged
      · exact h
    have other : c'.acctOrEmpty k = c.acctOrEmpty k → _ := fun is => keep _ (by rw [is]) rfl (.same rfl)
    rcases step_call dep entryIs c c' ms sg ix calls step with
      ⟨d, ok, cd, done, sd, pd⟩ | ⟨d, ok, cd, done, sd, pd⟩ | ⟨d, ok, cd, done, sd, pd⟩ |
      ⟨d, ok, cd, done, sd, pd⟩ | ⟨d, ok, cd, done, sd, pd⟩ | ⟨d, ok, cd, done, sd, pd⟩
    all_goals subst cd done sd
    · obtain ⟨allowed, -, only, others⟩ := init_both d ok
      rcases on_key d ok 0 k only others with ⟨-, is⟩ | ⟨same, -, -⟩
      · exact other is
      · obtain ⟨-, -, -, -, -, ⟨-, -, -, zero⟩, -⟩ := (allowed : Audit.Init.Allowed d)
        change byteArrayReadU32 (d.c.acctOrEmpty (d.key 0)).data 0 = 0 at zero
        rw [show k = d.key 0 from same] at tagged
        exact absurd (zero.symm.trans tagged) (by decide)
    · obtain ⟨allowed, effect, only, others⟩ := place_both d ok
      rcases on_key d ok 0 k only others with ⟨-, is⟩ | ⟨-, is, olds⟩
      · exact other is
      · exact keep _ is (olds ▸ only.2.2) (.place d allowed effect olds rfl rfl)
    · obtain ⟨-, effect, only, others⟩ := quote_both d ok
      rcases on_key d ok 0 k only others with ⟨-, is⟩ | ⟨-, is, olds⟩
      · exact other is
      · exact keep _ is (olds ▸ only.2.2) (.quoted d effect olds rfl)
    · obtain ⟨allowed, effect, only, others⟩ := cancel_both d ok
      rcases on_key d ok 0 k only others with ⟨-, is⟩ | ⟨-, is, olds⟩
      · exact other is
      · exact keep _ is (olds ▸ only.2.2) (.cancel d allowed effect olds rfl rfl)
    · obtain ⟨allowed, effect, only, others⟩ := cancelAll_both d ok
      rcases on_key d ok 0 k only others with ⟨-, is⟩ | ⟨-, is, olds⟩
      · exact other is
      · exact keep _ is (olds ▸ only.2.2) (.cancelAll d allowed effect olds rfl rfl)
    · obtain ⟨allowed, effect, only, others⟩ := crank_both d ok
      rcases on_key d ok 0 k only others with ⟨-, is⟩ | ⟨-, is, olds⟩
      · exact other is
      · exact keep _ is (olds ▸ only.2.2) (.crank d allowed effect olds rfl)

end Percolator.LimitBook.Proofs
