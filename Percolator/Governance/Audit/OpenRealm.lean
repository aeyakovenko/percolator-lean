import LeanSVM.Verify.PromiseSyntax
import LeanSVM.Verify.TokenWords
import Percolator.GovernanceModule

/-!
# Op 0: InitGovRealm

A realm says which coin votes, how long a vote takes, and in which one vault the locked coins lie. After this
instruction only the number of the next proposal ever changes in it. Data: the op, then the voting period in slots
(8 bytes).
-/
set_option autoImplicit false

namespace Percolator.Governance.Audit
open LeanSVM LeanSVM.Verify Percolator.GovernanceModule

svm_call OpenRealm accounts GovernanceModule.OpenRealm entry dispatch opcode 0 records realm : GovRealm

/-- What the address of a realm's vault authority is made of: "govv" and the realm. -/
def vaultSeeds (realm : Pubkey) : List UInt8 := u32ToLeBytes TAG_GOV_ESCROW ++ pubkeyToBytes realm

/-- How many slots a vote of the new realm takes. -/
def OpenRealm.period (d : OpenRealm) : UInt64 := byteArrayReadU64 d.ix 1

/-- An initialized mint of SPL Token without a freeze authority: nobody can ever freeze an account of this coin. -/
def NobodyCanFreeze (mint : ChainAcct) : Prop :=
  mint.owner = splTokenProgId ∧ mint.data.size = 82 ∧ byteArrayRead mint.data 45 = 1 ∧
  byteArrayReadU32 mint.data 46 = 0

/-- A token account of this mint whose coins belong to `authority` and to nobody else: no delegate can spend them, and
nobody else can close the account. It is not wrapped SOL, so its coins are not its lamports. -/
def OnlyFor (vault : ChainAcct) (mint authority : Pubkey) : Prop :=
  vault.isInitSplTokenV1 ∧ vault.lamports ≠ 0 ∧ vault.splMint = mint ∧ vault.splOwner = authority ∧
  vault.splDelegateOpt = 0 ∧ vault.splCloseAuthOpt = 0 ∧ vault.splIsNative = 0

/-- What the instruction asks for. The vault may already hold coins; they belong to no voter. The mint may still have
a mint authority: whoever holds it can make votes. The voting period is any number above 0. -/
structure OpenRealm.Allowed (d : OpenRealm) : Prop where
  accounts : d.metas.length = 4 ∧ d.Distinct
  data : 9 ≤ d.ix.size ∧ 0 < d.period
  /-- An unused account of this program that signs, so nobody can open a realm in the account of somebody else. -/
  realm : d.realm.signed ∧ d.realm.writable ∧ IsRecord d.realm.old d.pid GovRealm.size 0
  mint : NobodyCanFreeze d.mint.old
  vault : OnlyFor d.vault.old d.mint.key d.authority.key
  /-- Only this program can sign for the owner of the vault, and each realm has its own. So two realms never share a
  vault. -/
  authority : AtCanonical (vaultSeeds d.realm.key) d.pid d.authority.key

/-- 1. A realm can be opened exactly when this holds. -/
def OpenRealm.WhoCan : Prop := ∀ d : OpenRealm, d.ok ↔ d.Allowed

/-- 2. The new realm holds the mint, the vault and the period that were given, and the bump of the vault authority, with
which this program signs later. Its first proposal gets the number 0. Nothing else changes, and no other program is
called. -/
def OpenRealm.Effect : Prop := ∀ d : OpenRealm, d.ok →
  (∃ bump, CanonicalBump (vaultSeeds d.realm.key) d.pid d.authority.key bump ∧ d.realm.after =
    { magic := GOV_REALM_MAGIC, version := 1, escAuthBump := bump, mint := d.mint.key, votingPeriodSlots := d.period
      nextProposalId := 0, escrowVault := d.vault.key }) ∧
  d.realm.OnlyDataChanges ∧ d.OnlyChanges [d.realm.key] ∧ d.calls = []

def OpenRealmPromises : Prop := OpenRealm.WhoCan ∧ OpenRealm.Effect

/-- A realm that is opened exists. -/
def OpenRealmPromisesNV : Prop := ∃ d : OpenRealm, d.ok

end Percolator.Governance.Audit
