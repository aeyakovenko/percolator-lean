import Percolator.Layout
import LeanSVM.Verify.TypedAccounts

/-!
# Typed accounts for Percolator Core

Slots appear in wire order, starting at zero. Each declaration generates an inline
`unpack` returning account views, the instruction slice and the program ID pointer.
Its `unpack_sound` theorem recovers the corresponding `Bundle` from a successful parse.

The attributes encode the handler's unconditional per-slot checks. `readOnly` accepts
either writable flag. The handlers validate relationships between keys, instruction
data, account contents and any trailing accounts.

## Using a bundle

For each named slot, the bundle exposes its account pointer, data pointer and key.
For an owned slot it also supplies the chain account, its owner, its exact data
size and a valid data span. A magic or initialization check supplies the value
of the first four bytes.

`dup_of` accepts either a full account or a duplicate of the designated earlier
slot. The returned view points to the canonical account in both cases. To walk
accounts after a duplicate, advance from the serialized slot's cursor.

`Bundle.disj_data` proves disjointness for distinct nonduplicate slots within
their data bounds. `Bundle.commit_untouched` shows that a key outside the dirty
slots keeps its prior chain account when writes stay within the frame. For a
previously absent account it also requires that the key have no writable meta.
-/

namespace Percolator.TypedAccounts

open LeanSVM

/-- Op 14. A stale oracle permits permissionless wind-down of this market. -/
svm_accounts StartWindDownAccs (dupErr := PErr.aliasedAccounts) where
  | mkt : writable, owned MktOff.size,
          magic MAGIC_MARKET err PErr.invalidMagic

/-! These lifecycle prefixes keep the original error precedence. The handlers
    perform checks that must follow an instruction-length check or occur in an
    order other than wire order. -/
namespace Lifecycle

svm_accounts InitDexAccs (dupErr := PErr.aliasedAccounts) where
  | dex      : readOnly
  | admin    : readOnly
  | mint     : readOnly
  | vaultPda : readOnly
  | tokProg  : readOnly
  | sysProg  : readOnly

svm_accounts CreateMarketAccs (dupErr := PErr.aliasedAccounts) where
  | dex        : readOnly
  | mkt        : readOnly
  | mint       : readOnly
  | oracleAuth : readOnly

svm_accounts UpdateOracleAccs (dupErr := PErr.aliasedAccounts) where
  | mkt        : readOnly
  | oracleAuth : readOnly

svm_accounts InitPortfolioAccs (dupErr := PErr.aliasedAccounts) where
  | dex   : readOnly
  | pfl   : readOnly
  | owner : signer

svm_accounts ResolveMarketAccs (dupErr := PErr.aliasedAccounts) where
  | dex : writable
  | mkt : writable

svm_accounts SetPortfolioMatcherBaseAccs (dupErr := PErr.aliasedAccounts) where
  | pfl   : readOnly
  | owner : signer

end Lifecycle
end Percolator.TypedAccounts
