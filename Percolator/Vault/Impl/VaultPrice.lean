import Percolator.Vault.Impl.VaultQueue
import LeanSVM.Verify.QueryFindPassed

/-!
# Percolator.Vault.Impl.VaultPrice

The mark of an active market has reached its feed: among the accounts passed is the market's own adapter, of the
program the vault was created with, plain, live, looked at in this slot, and at the market's mark. An active market
must also have a price of this slot (asked by the caller), which only that adapter can have written, after checking
the feed's age and confidence; so those are not asked again.

The adapter's offsets are those of its next version, not deployed yet (`Percolator.Oracle.Rec.Adapter`).
-/
namespace Percolator.PercolatorVault

open LeanSVM LeanSVM.Verify LeanSVM.Verify.Query
open Percolator Percolator.PercolatorVault.Queue

namespace Price

/- TEMPORARY until the vault record has them on main. -/
def oracleProgOff : UInt64 := 320
def vaultSize : UInt64 := 352

def adapterSize : UInt64 := 464
def adapterMagic : UInt32 := 0x5044414F

/-- `market` is the active market looked at, `vault` the vault. -/
@[inline] def reached {ι : Type} {l : Nat} (vault market : ι) (now : UInt64) : Query ι l Unit :=
  findPassed (.field (.field vault oracleProgOff) 432 (.field market MktOff.oracleAuth) 464)
    PErr.oracleStale PErr.aliasedAccounts
    { minSize := adapterSize, tag := some (0, adapterMagic), errTag := PErr.invalidMagic } do
    requireLamports none Err.accountNotRentExempt
    exactSize none adapterSize
    check (← same (.field none 40) (.account (some market))) PErr.marketMismatch
    -- Allowed adapters: a standard feed, no quote feed, no after-hours, no smoothing.
    check ((← byte none 5) != 0 && (← byte none 6) == 0 && ((← byte none 7) &&& 8) == 0) PErr.oracleStale
    check ((← word none 288) == 0) PErr.oracleStale
    -- Looked at in this slot, live, and the mark has reached it.
    check ((← word none 368) == now && (← word none 328) != 0) PErr.oracleStale
    -- A new market has no price (0) until its first crank.
    let mark ← word (some market) MktOff.markPrice
    check (mark != 0 && (← word none 344) == mark) PErr.oracleStale

end Price
end Percolator.PercolatorVault
