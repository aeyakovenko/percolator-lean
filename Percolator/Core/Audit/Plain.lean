import LeanSVM.Svm.Decl

/-!
# Words of the Core promises that read no record

About token accounts, vaults and plain numbers. A page over the new records can use them.
-/
set_option autoImplicit false

namespace Percolator.Core.Impl

/-- Exact ceiling division `⌈a / d⌉` matching `mulDiv64Ceil` (0 when `a = 0` or `d = 0`). -/
def ceilDiv (a d : Nat) : Nat :=
  if a = 0 ∨ d = 0 then 0 else (a + d - 1) / d

end Percolator.Core.Impl

namespace Percolator.Core.Audit
open LeanSVM LeanSVM.Verify

/-- Tokens in a token account, as a natural number (so a sum excludes overflow). An account that does not belong to a
    token program holds none, whatever its bytes say. -/
def tokens (c : Chain) (k : Pubkey) : Nat :=
  let a := c.acctOrEmpty k
  if a.owner = splTokenProgId ∨ a.owner = splToken2022ProgId then a.splAmount.toNat else 0

/-- **Percolator is not itself a token program.** True of every real deployment: SPL Token and Token-2022 have their own
    addresses. Without it, a record of the program would count as a token account. -/
def NotATokenProgram (pid : Pubkey) : Prop := pid ≠ splTokenProgId ∧ pid ≠ splToken2022ProgId

/-- From `a` to `b` only the data bytes `lo` to `hi - 1` change. The lamports change only for wrapped SOL. -/
def OnlyBytes (lo hi : Nat) (a b : ChainAcct) : Prop :=
  b.owner = a.owner ∧ b.data.size = a.data.size ∧ (a.splIsNative = 0 → b.lamports = a.lamports) ∧
  ∀ i, i < lo ∨ hi ≤ i → byteArrayRead b.data i = byteArrayRead a.data i

/-- Of a token account only the balance changes (data bytes 64 to 71): same mint, same owner, and nobody new may spend
    from it. -/
def OnlyBalance (a b : ChainAcct) : Prop := OnlyBytes 64 72 a b

/-- An account of SPL Token that holds tokens of this mint. -/
def IsTokenAccount (c : Chain) (mint k : Pubkey) : Prop :=
  (c.acctOrEmpty k).owner = splTokenProgId ∧ (c.acctOrEmpty k).data.size = 165 ∧ (c.acctOrEmpty k).splMint = mint

/-- **A vault is locked**: it does not belong to this program, it owns itself, gave no allowance, and does not sign. In
    practice every vault is: its owner is an address of the program, and the program signs only with the vault of the
    dex that it was called for. -/
def Locked (c : Chain) (pid : Pubkey) (sg : List Pubkey) (vault : Pubkey) : Prop :=
  let v := c.acctOrEmpty vault
  v.owner ≠ pid ∧ v.splOwner = vault ∧ v.splDelegateOpt = 0 ∧ vault ∉ sg

end Percolator.Core.Audit
