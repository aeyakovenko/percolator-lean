import Percolator.Core.Audit.Vocabulary

/-!
# The money that a DEX owes is in its vault

`Backed` is the promise. `Balanced` is what the text of each instruction says about its own accounts, and it is enough:
`Proofs/Money.lean` proves that every balanced instruction keeps the promise. The sums in the DEX record are not used.
-/
namespace Percolator.Core.Audit
open LeanSVM LeanSVM.Verify Percolator

instance {c : Chain} {pid dex k : Pubkey} : Decidable (IsMarket c pid dex k) := by unfold IsMarket; infer_instance
instance {c : Chain} {pid dex k : Pubkey} : Decidable (IsPortfolio c pid dex k) := by unfold IsPortfolio; infer_instance

/-- The money that one account records for this dex. A market: pool, insurance, trading fees and buffer. A portfolio:
    free and locked money. Anything else records none. Unpaid gains are not money yet, so they do not count. -/
def recorded (c : Chain) (pid dex k : Pubkey) : Nat :=
  let m := marketRec c k; let p := portfolioRec c k
  if IsMarket c pid dex k then m.realizedPool.toNat + m.insurance.toNat + m.rewardAccrued.toNat + m.buffer.toNat
  else if IsPortfolio c pid dex k then p.capital.toNat + p.totalLockedMm.toNat else 0

def recordedIn (c : Chain) (pid dex : Pubkey) (ks : List Pubkey) : Nat := (ks.map (recorded c pid dex)).sum

/-- **The promise.** Whatever accounts you pick, each once: the money they record for this dex is in its vault. -/
def Backed (c : Chain) (pid dex vault : Pubkey) : Prop :=
  ∀ ks : List Pubkey, ks.Nodup → recordedIn c pid dex ks ≤ tokens c vault

/-- **What one instruction promises about its own accounts `mine`.** From `c` to `c'`, what they record changes by
    exactly the tokens that moved in or out of the vault, and what any other account records stays. A trade or a refresh
    moves no tokens, so there the sum stays. -/
def Balanced (pid dex vault : Pubkey) (mine : List Pubkey) (c c' : Chain) : Prop :=
  recordedIn c' pid dex mine + tokens c vault = recordedIn c pid dex mine + tokens c' vault ∧
  ∀ k ∉ mine, recorded c' pid dex k = recorded c pid dex k

/-- **A vault is locked**: it does not belong to this program, it owns itself, gave no allowance, and does not sign. In
    practice every vault is: its owner is an address of the program, and the program signs only with the vault of the
    dex that it was called for. -/
def Locked (c : Chain) (pid : Pubkey) (sg : List Pubkey) (vault : Pubkey) : Prop :=
  let v := c.acctOrEmpty vault
  v.owner ≠ pid ∧ v.splOwner = vault ∧ v.splDelegateOpt = 0 ∧ vault ∉ sg

end Percolator.Core.Audit
