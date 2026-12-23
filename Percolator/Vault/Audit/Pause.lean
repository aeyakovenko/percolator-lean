import Percolator.Vault.Audit.Queue
import Percolator.Vault.Impl.VaultPause
import LeanSVM.Verify.Transaction

/-!
# Percolator.Vault.Audit.Pause

What pausing a vault (Op 7) does. A vault is paused while the shares waiting to be withdrawn cannot all be paid. Anyone
can pause it then. The slot of the pause is stored in the vault, and the vault's AMM is told to stop taking new
positions. No money moves.

Not stated here: that pausing works whenever the vault is short.
-/
namespace Percolator.Vault.Audit.Pause

open LeanSVM LeanSVM.Verify LeanSVM.Verify.ConstructiveChainAuto
open Percolator Percolator.PercolatorVault Percolator.OracleAmmMatcher
open Percolator.Vault.Audit.Queue (word keyAt IsVault IsVaultPortfolio)
open Percolator.PercolatorVault.Queue (pauseEntry)

/-- One successful pause: any chain, program id, accounts, signers and data. `after` is the chain it left and `calls`
    the calls it made. Accounts: vault, portfolio, authority, matcher program, matcher context. -/
structure Pause where
  (c : Chain) (pid : Pubkey) (metas : List TxAccMeta) (sg : List Pubkey) (ix : ByteArray) (after : Chain)
  (calls : List CpiCall)
  bounds : AgaveTxBounds c metas sg ix
  ran : RanCalling pauseEntry c metas sg ix pid after calls

/-- The key of the account at position `i`. -/
def Pause.key (p : Pause) (i : Nat) : Pubkey := (p.metas.getD i ⟨default, false⟩).key

abbrev Pause.vault (p : Pause) : Pubkey := p.key 0
abbrev Pause.portfolio (p : Pause) : Pubkey := p.key 1
abbrev Pause.authority (p : Pause) : Pubkey := p.key 2
abbrev Pause.amm (p : Pause) : Pubkey := p.key 3
abbrev Pause.ammContext (p : Pause) : Pubkey := p.key 4

/-- The shares waiting, at what they are worth now, are more than the portfolio's free cash, or paying them would
    leave the margin in use above a fifth of what remains. -/
def Short (c : Chain) (vault portfolio : Pubkey) : Prop :=
  let cash := (word c portfolio PflOff.capital).toNat
  let value := cash + (word c portfolio PflOff.totalLockedMm).toNat
  let waiting := (word c vault PvOff.totalPendingShares).toNat * value / (word c vault PvOff.totalShares).toNat
  cash < waiting ∨ (value - waiting) / 5 < (word c portfolio PflOff.totalIm).toNat

/-- The AMM of a liquidation vault never quotes, so there is nothing to tell it. -/
def NeverQuotes (c : Chain) (context : Pubkey) : Prop :=
  byteArrayRead (c.acctOrEmpty context).data AmmOff.paused.toNat = 1

/-- A pause names the vault's own AMM: the matcher program the vault was created with, and the context its portfolio
    is bound to. -/
def OnlyYourOwnAmm : Prop := ∀ p : Pause,
  p.amm = keyAt p.c p.vault PvOff.allowedMatcherProg ∧
  p.ammContext = keyAt p.c p.portfolio PflOff.matcherCtx ∧ (p.c.acctOrEmpty p.ammContext).owner = p.amm ∧
  keyAt p.c p.portfolio PflOff.owner = p.authority

/-- A vault is paused only if it is not paused already, somebody is waiting, and by the numbers stored in its
    portfolio it cannot pay everybody who is. Gains and losses that no refresh has booked yet do not count, and a pause
    does not ask for a refresh first. So after a loss, refresh the portfolio (anyone can) and then pause. After a gain
    that is not booked, somebody can pause a vault that could in fact pay; reopening says how long that lasts. -/
def OnlyWhenShort : Prop := ∀ p : Pause,
  IsVault p.c p.pid p.vault ∧
  IsVaultPortfolio p.c p.vault (keyAt p.c p.vault PvOff.percProg) p.portfolio ∧
  word p.c p.vault PvOff.ammExitEpoch = 0 ∧ word p.c p.vault PvOff.totalPendingShares ≠ 0 ∧
  Short p.c p.vault p.portfolio

/-- The vault remembers the slot of the pause. 0 means "not paused", so there is no pause in slot 0. -/
def RecordsTheSlot : Prop := ∀ p : Pause,
  p.c.slot ≠ 0 ∧ word p.after p.vault PvOff.ammExitEpoch = p.c.slot

/-- The only call is the one that tells the AMM to stop (its operation 3), signed by the vault's authority. -/
def StopsTheAmm : Prop := ∀ p : Pause,
  (NeverQuotes p.c p.ammContext → p.calls = []) ∧
  (¬ NeverQuotes p.c p.ammContext → ∃ made, p.calls = [made] ∧
    made.Is p.amm [(p.ammContext, true, false), (p.portfolio, false, false), (p.authority, false, true)] [3])

/-- Nothing else changes: in the vault only the word of the pause, and no other account except the AMM's context,
    which the AMM is given to write. -/
def NothingElseChanges : Prop := ∀ p : Pause,
  (∀ k, k ≠ p.vault → k ≠ p.ammContext → p.after.acctOrEmpty k = p.c.acctOrEmpty k) ∧
  (NeverQuotes p.c p.ammContext → ∀ k, k ≠ p.vault → p.after.acctOrEmpty k = p.c.acctOrEmpty k) ∧
  (∀ off : UInt64, off.toNat + 8 ≤ PvOff.size.toNat → off.toNat + 8 ≤ PvOff.ammExitEpoch.toNat ∨
      PvOff.ammExitEpoch.toNat + 8 ≤ off.toNat →
    word p.after p.vault off = word p.c p.vault off) ∧
  (p.after.acctOrEmpty p.vault).lamports = (p.c.acctOrEmpty p.vault).lamports ∧
  (p.after.acctOrEmpty p.vault).owner = (p.c.acctOrEmpty p.vault).owner

end Percolator.Vault.Audit.Pause
