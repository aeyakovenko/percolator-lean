import Percolator.Vault.Audit.Pause
import Percolator.Vault.Impl.VaultPause

/-!
# Percolator.Vault.Audit.Reopen

What reopening a paused vault (Op 8) does. Anyone can ask; no signature is needed. It is allowed when nobody is waiting
any more; or a while after the pause, if by its stored numbers the vault can pay everybody who is waiting; or about a
day after the pause, whatever the numbers say. The vault's AMM is told to go on, if it was told to stop. No money moves.

"Can pay" is by the numbers stored in the portfolio. A reopen is refused while a market has booked a loss that the
portfolio has not; anyone can refresh in the same transaction. No price feed is read here. A market's index moves only
when somebody updates its price, so a vault can be reopened on a price that lags; once the market has booked the move it
can be paused again. A vault that is still short can be paused again at once, and the day starts anew.

Accounts: vault, portfolio, authority, matcher program, matcher context. The second way also needs each market of an
open position, once; the first and third need the five alone.

Not stated here: that reopening works whenever one of the three conditions holds.
-/
namespace Percolator.Vault.Audit.Reopen

open LeanSVM LeanSVM.Verify LeanSVM.Verify.ConstructiveChainAuto
open Percolator Percolator.PercolatorVault Percolator.OracleAmmMatcher
open Percolator.Vault.Audit.Queue (word keyAt IsVault IsVaultPortfolio)
open Percolator.Vault.Audit.Pause (Short EveryPosition)
open Percolator.PercolatorVault.Queue (reopenEntry)

/-- One successful reopen, as `Pause` is one successful pause. -/
structure Reopen where
  (c : Chain) (pid : Pubkey) (metas : List TxAccMeta) (sg : List Pubkey) (ix : ByteArray) (after : Chain)
  (calls : List CpiCall)
  bounds : AgaveTxBounds c metas sg ix
  ran : RanCalling reopenEntry c metas sg ix pid after calls

def Reopen.key (r : Reopen) (i : Nat) : Pubkey := (r.metas.getD i ⟨default, false⟩).key
abbrev Reopen.vault (r : Reopen) : Pubkey := r.key 0
abbrev Reopen.portfolio (r : Reopen) : Pubkey := r.key 1
abbrev Reopen.authority (r : Reopen) : Pubkey := r.key 2
abbrev Reopen.amm (r : Reopen) : Pubkey := r.key 3
abbrev Reopen.ammContext (r : Reopen) : Pubkey := r.key 4
/-- The keys passed after the five. -/
def Reopen.passed (r : Reopen) : List Pubkey := (r.metas.drop 5).map (·.key)

/-! ## When -/

/-- The longer of the withdraw delay and the deposit lockup: after this every request made before the pause is due. -/
def waitOf (c : Chain) (vault : Pubkey) : Nat :=
  max (word c vault PvOff.withdrawDelaySlots).toNat (word c vault PvOff.lockupSlots).toNat

/-- `extra` slots have passed since that. -/
def Waited (c : Chain) (vault : Pubkey) (extra : Nat) : Prop :=
  (word c vault PvOff.ammExitEpoch).toNat + waitOf c vault + extra ≤ c.slot.toNat

def NobodyWaits (c : Chain) (vault : Pubkey) : Prop := word c vault PvOff.totalPendingShares = 0

/-- No market has booked a loss the portfolio has not. The mirror of `NoUnbookedGain` of a pause; here every market
    counts, also a resolved one: where a loss cannot be booked, the vault waits for the third way. -/
def NoUnbookedLoss (c : Chain) (core portfolio : Pubkey) (passed : List Pubkey) : Prop :=
  EveryPosition c core portfolio passed fun _ now booked => booked ≤ now

/-! ## What a successful reopen promises -/

/-- A reopen names the vault's own AMM, as a pause does. -/
def OnlyYourOwnAmm : Prop := ∀ r : Reopen,
  r.amm = keyAt r.c r.vault PvOff.allowedMatcherProg ∧
  r.ammContext = keyAt r.c r.portfolio PflOff.matcherCtx ∧ (r.c.acctOrEmpty r.ammContext).owner = r.amm ∧
  keyAt r.c r.portfolio PflOff.owner = r.authority

/-- 1. A paused vault reopens only: if nobody is waiting; or 750 slots (about 5 minutes) after every earlier request is
    due, if it can pay everybody and no loss is left unbooked; or 216000 slots (about a day) after that. So a
    vault that cannot pay stays paused for about a day, unless everybody waiting has been paid or has cancelled. -/
def ReopenOnlyThen : Prop := ∀ r : Reopen,
  IsVault r.c r.pid r.vault ∧ IsVaultPortfolio r.c r.vault (keyAt r.c r.vault PvOff.percProg) r.portfolio ∧
  word r.c r.vault PvOff.ammExitEpoch ≠ 0 ∧
  (NobodyWaits r.c r.vault ∨
   (Waited r.c r.vault 750 ∧ ¬ Short r.c r.vault r.portfolio ∧
     NoUnbookedLoss r.c (keyAt r.c r.vault PvOff.percProg) r.portfolio r.passed) ∨
   Waited r.c r.vault 216000)

/-- 2. The vault is not paused afterwards. -/
def NotPausedAfterwards : Prop := ∀ r : Reopen, word r.after r.vault PvOff.ammExitEpoch = 0

/-- The AMM has been told to stop and has not been told to go on. -/
def Stopping (c : Chain) (context : Pubkey) : Prop := word c context AmmOff.exitRequestSlot ≠ 0

/-- 3. The only call tells a stopping AMM to go on (its operation 4), signed by the vault's authority. -/
def ResumesTheAmm : Prop := ∀ r : Reopen,
  (¬ Stopping r.c r.ammContext → r.calls = []) ∧
  (Stopping r.c r.ammContext → ∃ made, r.calls = [made] ∧
    made.Is r.amm [(r.ammContext, true, false), (r.portfolio, false, false), (r.authority, false, true)] [4])

/-- 4. Nothing else changes: in the vault only the word of the pause, and no other account except the AMM's context,
    which the AMM is given to write. -/
def NothingElseChanges : Prop := ∀ r : Reopen,
  (∀ k, k ≠ r.vault → k ≠ r.ammContext → r.after.acctOrEmpty k = r.c.acctOrEmpty k) ∧
  (¬ Stopping r.c r.ammContext → ∀ k, k ≠ r.vault → r.after.acctOrEmpty k = r.c.acctOrEmpty k) ∧
  (∀ off : UInt64, off.toNat + 8 ≤ PvOff.size.toNat → off.toNat + 8 ≤ PvOff.ammExitEpoch.toNat ∨
      PvOff.ammExitEpoch.toNat + 8 ≤ off.toNat →
    word r.after r.vault off = word r.c r.vault off) ∧
  (r.after.acctOrEmpty r.vault).lamports = (r.c.acctOrEmpty r.vault).lamports ∧
  (r.after.acctOrEmpty r.vault).owner = (r.c.acctOrEmpty r.vault).owner

end Percolator.Vault.Audit.Reopen
