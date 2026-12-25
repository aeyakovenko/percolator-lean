import LeanSVM.Verify.MintsFunded
import LeanSVM.Verify.TokenWords

/-!
# A mint that nobody can freeze with stays one

Along any history, as far as other programs and the removal of empty accounts go. A mint has lamports (`MintsFunded`),
so it is never removed and never made again with a freeze authority.
-/
set_option autoImplicit false

namespace Percolator
open LeanSVM LeanSVM.Verify

variable {c c' : Chain} {k : Pubkey}

theorem isMint {a : ChainAcct} (none_ : NobodyCanFreeze a) : IsLiveSplMint a := ⟨none_.1, none_.2.1, none_.2.2.1⟩

/-- An account with lamports is no empty one. -/
theorem reap_same (live : (c.acctOrEmpty k).lamports ≠ 0) :
    (reapZeroLamportAccounts c).acctOrEmpty k = c.acctOrEmpty k := by
  cases had : c.accts k with
  | none =>
    simp only [Chain.acctOrEmpty, had] at live
    exact absurd rfl live
  | some a =>
    have old : c.acctOrEmpty k = a := by simp only [Chain.acctOrEmpty, had]
    have kept := reapZeroLamportAccounts_accts_some.mpr ⟨had, old ▸ live⟩
    rw [old]
    simp only [Chain.acctOrEmpty, kept]

theorem reap_mint (funded : MintsFunded c) (none_ : NobodyCanFreeze (c.acctOrEmpty k)) :
    NobodyCanFreeze ((reapZeroLamportAccounts c).acctOrEmpty k) := by
  rw [reap_same (funded k (isMint none_))]
  exact none_

/-- An instruction of another program. -/
theorem other_mint {p : Pubkey} {off : IsOffCurvePda} {pda allowed : Pubkey → Prop}
    (rules : AgaveExternalIxStep p off pda allowed c c') (none_ : NobodyCanFreeze (c.acctOrEmpty k)) :
    NobodyCanFreeze (c'.acctOrEmpty k) := by
  by_cases token : p = splTokenProgId
  · obtain ⟨_, -, rule⟩ := rules.splTokenRule token
    obtain ⟨b, now, kept⟩ := (rule k).mint (isMint none_)
    rw [show c'.acctOrEmpty k = b by simp only [Chain.acctOrEmpty, now]]
    exact ⟨kept.still.1, kept.still.2.1, kept.still.2.2, kept.noFreeze none_.2.2.2⟩
  cases had : c.accts k with
  | none =>
    have owner := none_.1
    simp only [Chain.acctOrEmpty, had] at owner
    exact absurd owner (by decide)
  | some a =>
    have old : c.acctOrEmpty k = a := by simp only [Chain.acctOrEmpty, had]
    rw [old] at none_
    obtain ⟨lam, -, now⟩ := rules.ownerRule k a had fun same => token (same.symm.trans none_.1)
    rw [show c'.acctOrEmpty k = { a with lamports := lam } by simp only [Chain.acctOrEmpty, now]]
    exact none_

/-- A token account of a mint that nobody can freeze with keeps its state, if nobody signed for its owner. -/
theorem state_of_rule {look : Pubkey → ChainAcct} {rentMin : Nat} {signers : List Pubkey} {a b : ChainAcct}
    (rule : TokenAccountRule look rentMin signers a (some b)) (unsigned : ¬ Authorizes look signers a.splOwner)
    (ours : a.splOwner ≠ systemProgId ∧ a.splOwner ≠ incineratorId) (noDelegate : a.splDelegateOpt = 0)
    (noClose : a.splCloseAuthOpt = 0) (none_ : NobodyCanFreeze (look a.splMint)) : b.splState = a.splState := by
  rcases rule with ⟨b', is, kept⟩ | h | ⟨some_, -⟩ | ⟨some_, -⟩ | h | h
  · cases is
    exact kept.state.resolve_right fun frozen => frozen.2.2.1 none_.2.2.2
  · exact absurd h unsigned
  · exact absurd noDelegate some_
  · exact absurd noClose some_
  · exact absurd h ours.1
  · exact absurd h ours.2

end Percolator
