import Percolator.Core.Proofs.StoryRuns

/-!
# One history of Core: which accounts differ between two stages
-/
set_option autoImplicit false

namespace Percolator.Core.Proofs.Story

open LeanSVM LeanSVM.Verify Percolator Percolator.Core.Audit

/-- `w'` has the accounts of `w`, except for `changes`. -/
def Puts (w w' : World) (changes : List ChainAcct) : Prop :=
  (∀ a ∈ allAccounts w', a ∈ allAccounts w ∨ a ∈ changes) ∧ ∀ a ∈ changes, a ∈ allAccounts w'

macro "puts" : tactic => `(tactic| (
  constructor
  · others
  · intro a member
    simp only [List.mem_cons, List.not_mem_nil, or_false] at member
    simp only [allAccounts, List.mem_cons, List.not_mem_nil, or_false]
    rcases member with h | h | h
    all_goals simp only [h, true_or, or_true]))

variable (w : World) (b v p m : Body) (n : UInt64)

theorem put_dex : Puts w { w with dex := b, vault := v, payer := p }
    [b.at_ dex, p.at_ payer, v.at_ vault] := by puts
theorem put_otherDex : Puts w { w with otherDex := b, otherVault := v, payer := p }
    [b.at_ otherDex, p.at_ payer, v.at_ otherVault] := by puts
theorem put_ann : Puts w { w with ann := b, vault := v, annHas := n }
    [b.at_ ann, (tokensOf annKey n).at_ annTokens, v.at_ vault] := by puts
theorem put_bob : Puts w { w with bob := b, vault := v, bobHas := n }
    [b.at_ bob, (tokensOf bobKey n).at_ bobTokens, v.at_ vault] := by puts
theorem put_cleo : Puts w { w with cleo := b, vault := v, cleoHas := n }
    [b.at_ cleo, (tokensOf cleoKey n).at_ cleoTokens, v.at_ vault] := by puts
theorem put_market : Puts w { w with market := b, vault := v, poolHas := n }
    [b.at_ market, (tokensOf insuranceKey n).at_ poolTokens, v.at_ vault] := by puts
theorem put_help : Puts w { w with ann := b, vault := v, cleoHas := n }
    [b.at_ ann, (tokensOf cleoKey n).at_ cleoTokens, v.at_ vault] := by puts
theorem put_trade : Puts w { w with market := m, ann := b, bob := v }
    [m.at_ market, b.at_ ann, v.at_ bob] := by puts
theorem put_crossed : Puts w { w with second := m, ann := b, cleo := v }
    [m.at_ second, b.at_ ann, v.at_ cleo] := by puts
theorem put_takeover : Puts w { w with market := m, bob := b, cleo := v }
    [m.at_ market, b.at_ bob, v.at_ cleo] := by puts

macro "puts2" : tactic => `(tactic| (
  constructor
  · others
  · intro a member
    simp only [List.mem_cons, List.not_mem_nil, or_false] at member
    simp only [allAccounts, List.mem_cons, List.not_mem_nil, or_false]
    rcases member with h | h
    all_goals simp only [h, true_or, or_true]))

theorem put_annFresh : Puts w { w with market := m, ann := b } [m.at_ market, b.at_ ann] := by puts2
theorem put_bobFresh : Puts w { w with market := m, bob := b } [m.at_ market, b.at_ bob] := by puts2

/-! ### Premises that the kernel decides -/

section Decide
variable (a : ChainAcct) (c : Chain) (pid key p : Pubkey) (size : UInt64) (tag : UInt32)

instance : Decidable (IsRecord a pid size tag) := by
  unfold IsRecord
  infer_instance
instance : Decidable (NobodyCanFreeze a) := by
  unfold NobodyCanFreeze
  infer_instance
instance : Decidable (InitDex.Money a key) := by
  unfold InitDex.Money
  infer_instance
instance {R : Type} (a : AttemptAccount R) : Decidable (Unused a) := by
  unfold Unused
  infer_instance
instance : Decidable (Cranks.MarketAt a pid) := by
  unfold Cranks.MarketAt
  infer_instance
instance {entry : Ptr → SolanaM Unit} {op : UInt8} {n : Nat} (d : Attempt entry op n) : Decidable d.Distinct := by
  unfold Attempt.Distinct
  infer_instance
end Decide

/-- An account of a call is writable, or signs, by the lists of the call. Everything else is decided as it stands. -/
macro "decided" : tactic => `(tactic| first
  | decide +kernel
  | (change metaIsWritable _ _ = true
     decide +kernel)
  | (change _ ∈ (_ : List Pubkey)
     decide +kernel))

/-! ### Accounts of a stage -/

variable {w}

theorem vault_in : w.vault.at_ vault ∈ allAccounts w := by stands
theorem otherDex_in : w.otherDex.at_ otherDex ∈ allAccounts w := by stands
theorem otherVault_in : w.otherVault.at_ otherVault ∈ allAccounts w := by stands
theorem annTokens_in : (tokensOf annKey w.annHas).at_ annTokens ∈ allAccounts w := by stands
theorem bobTokens_in : (tokensOf bobKey w.bobHas).at_ bobTokens ∈ allAccounts w := by stands
theorem cleoTokens_in : (tokensOf cleoKey w.cleoHas).at_ cleoTokens ∈ allAccounts w := by stands
theorem poolTokens_in : (tokensOf insuranceKey w.poolHas).at_ poolTokens ∈ allAccounts w := by stands

theorem small_of (h : (allAccounts w).all (fun a => decide (a.data.size ≤ 904)) = true) : Small w :=
  fun a member => of_decide_eq_true (List.all_eq_true.mp h a member)

end Percolator.Core.Proofs.Story

#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Core.Proofs.Story."
