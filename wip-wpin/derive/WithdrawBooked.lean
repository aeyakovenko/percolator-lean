import Percolator.Core.Audit.WithdrawCollateral
import Percolator.Core.Proofs.Booked
import LeanSVM.Verify.Hygiene

/-! `TheMoneyIsThere` of the page WithdrawCollateral, with its old text, from `OnlyIf`, `YourFreeMoneyPays`,
`TokensArrive`, `NothingElseChanges` and one sentence more: the portfolio stays a portfolio of its dex. -/
set_option autoImplicit false

namespace OldWithdraw
open LeanSVM LeanSVM.Verify Percolator Percolator.Core Percolator.Core.Audit Percolator.Core.Audit.Withdraw
open Percolator.Core.Proofs

def TheMoneyIsThere : Prop := ∀ d : Call, d.ok → FundedTransfer d.vault.old d.dest.old d.amount →
  MoneyBooked d.pid d.dex.key d.vault.key [d.pfl.key] d.c d.after ∧
  ∀ dex vault, dex ≠ d.dex.key → vault ≠ d.vault.key → Locked d.c d.pid d.sg vault → vault ≠ d.dest.key →
    MoneyBooked d.pid dex vault [] d.c d.after

/-- What sentence 4 would have to say too. -/
def StaysAPortfolio : Prop := ∀ d : Call, d.ok → PortfolioOf d.after d.pid d.dex.key d.pfl.key

theorem theMoneyIsThere (onlyIf : OnlyIf) (pays : YourFreeMoneyPays) (arrive : TokensArrive)
    (rest : NothingElseChanges) (stays : StaysAPortfolio) : TheMoneyIsThere := by
  intro d ok funded
  obtain ⟨basic, -⟩ := onlyIf.1 d ok
  obtain ⟨-, -, -, -, -, -, record, dexIs, -, -, -, -, -, -, -, -, enough, -⟩ := basic
  have moved := arrive d ok funded
  have only := (rest d ok).1
  have still := stays d ok
  have was : PortfolioOf d.c d.pid d.dex.key d.pfl.key := ⟨record.2.1, record.2.2.1, record.2.2.2, dexIs⟩
  have now : portfolioAt d.after d.pfl.key =
    { portfolioAt d.c d.pfl.key with capital := d.pfl.before.capital - d.amount } := (pays d ok).1
  have none {k : Pubkey} (c : Chain) (z : (c.acctOrEmpty k).data.size = 165) (dx : Pubkey) :
      owedBy c d.pid dx k = 0 := Booked.owedBy_size (z ▸ by decide) (z ▸ by decide)
  have vaultOld := moved.source.2.1
  have destOld := moved.destination.2.1
  have vaultNow := moved.sourceBytes.2.1.trans vaultOld
  have destNow := moved.destinationBytes.2.1.trans destOld
  have others (dx k : Pubkey) (hk : k ≠ d.pfl.key) : owedBy d.after d.pid dx k = owedBy d.c d.pid dx k := by
    by_cases h1 : k = d.vault.key
    · subst h1
      rw [none _ vaultNow, none _ vaultOld]
    by_cases h2 : k = d.dest.key
    · subst h2
      rw [none _ destNow, none _ destOld]
    exact Booked.owedBy_same (d.after_of_onlyChanges ok only (by simp [hk, h1, h2]))
  constructor
  · refine ⟨?_, fun k hk => others _ k (by simpa using hk)⟩
    have tokensOld : tokens d.c d.vault.key = (d.c.acctOrEmpty d.vault.key).splAmount.toNat := by
      unfold tokens
      exact ite_eq_left (.inl moved.source.1)
    have tokensNow : tokens d.after d.vault.key = (d.after.acctOrEmpty d.vault.key).splAmount.toNat := by
      unfold tokens
      exact ite_eq_left (.inl (moved.sourceBytes.1.trans moved.source.1))
    have less := UInt64.toNat_sub_of_le d.pfl.before.capital d.amount enough
    have fit := UInt64.le_iff_toNat_le.mp enough
    have left := moved.left
    simp only [owedByAll, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
    rw [Booked.owedBy_portfolio still, Booked.owedBy_portfolio was, ite_eq_left rfl, ite_eq_left rfl, now,
      tokensOld, tokensNow]
    change (d.pfl.before.capital - d.amount).toNat + d.pfl.before.totalLockedMm.toNat + 0 + _ =
      d.pfl.before.capital.toNat + d.pfl.before.totalLockedMm.toNat + 0 + _
    omega
  · intro dex vault other notVault locked notDest
    have notPfl : vault ≠ d.pfl.key := fun e => locked.1 (e ▸ record.2.1)
    have same : d.after.acctOrEmpty vault = d.c.acctOrEmpty vault :=
      d.after_of_onlyChanges ok only (by simp [notPfl, notVault, notDest])
    refine ⟨by simp only [owedByAll, List.map_nil, List.sum_nil, tokens, same], fun k _ => ?_⟩
    by_cases mine : k = d.pfl.key
    · subst mine
      have zero {c : Chain} (is : PortfolioOf c d.pid d.dex.key d.pfl.key) : owedBy c d.pid dex d.pfl.key = 0 := by
        have notM : ¬ MarketOf c d.pid dex d.pfl.key := fun m => absurd (is.2.1.symm.trans m.2.1) (by decide)
        have notP : ¬ PortfolioOf c d.pid dex d.pfl.key := fun p => other (p.2.2.2.symm.trans is.2.2.2)
        unfold owedBy
        simp only [notM, notP, ↓reduceIte]
      rw [zero still, zero was]
    · exact others dex k mine
end OldWithdraw

#eval LeanSVM.Verify.Hygiene.auditNamespace "OldWithdraw."
