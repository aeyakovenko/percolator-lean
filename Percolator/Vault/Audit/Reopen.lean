import Percolator.Vault.Audit.Pause
import Percolator.Vault.Impl.VaultPause

/-!
# Percolator.Vault.Audit.Reopen

What reopening a paused vault (Op 8) does. Anyone can ask; no signature is needed. It is allowed when nobody is waiting
any more; or a while after the pause, if by its stored numbers the vault can pay everybody who is waiting; or about a
day after the pause, whatever the numbers say. The vault's AMM is told to go on, if it was told to stop. No money moves.

"Can pay" is by the numbers stored in the portfolio, and the portfolio must be up to date in the sense Request uses:
every open position refreshed in this slot, and every active market priced in this slot. Anyone can refresh in the same
transaction. So a price that lags cannot reopen the vault early: in the moments before a price update a market may have
moved while its index has not, and then the second way is refused. The third way does not ask. A vault that is still
short can be paused again at once, and the day starts anew.

Accounts: vault, portfolio, authority, matcher program, matcher context. The second way also needs each market of an
open position, once; the first and third need the five alone.

Not stated here: that reopening works when the AMM has to be told to go on.
-/
namespace Percolator.Vault.Audit.Reopen

open LeanSVM LeanSVM.Verify LeanSVM.Verify.ConstructiveChainAuto
open Percolator Percolator.PercolatorVault Percolator.OracleAmmMatcher
open Percolator.Vault.Audit.Queue (word keyAt IsVault IsVaultPortfolio PositionReady)
open Percolator.Vault.Audit.Pause (Short)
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

/-- The portfolio is up to date, in the word of Request. -/
def UpToDate (c : Chain) (core portfolio : Pubkey) (passed : List Pubkey) : Prop :=
  ∀ i < 8, PositionReady c core portfolio passed i

/-! ## What a successful reopen promises -/

/-- A reopen names the vault's own AMM, as a pause does. -/
def OnlyYourOwnAmm : Prop := ∀ r : Reopen,
  r.amm = keyAt r.c r.vault PvOff.allowedMatcherProg ∧
  r.ammContext = keyAt r.c r.portfolio PflOff.matcherCtx ∧ (r.c.acctOrEmpty r.ammContext).owner = r.amm ∧
  keyAt r.c r.portfolio PflOff.owner = r.authority

/-- 1. A paused vault reopens only: if nobody is waiting; or 750 slots (about 5 minutes) after every earlier request is
    due, if the portfolio is up to date and it can pay everybody; or 216000 slots (about a day) after that. So a
    vault that cannot pay stays paused for about a day, unless everybody waiting has been paid or has cancelled. -/
def ReopenOnlyThen : Prop := ∀ r : Reopen,
  IsVault r.c r.pid r.vault ∧ IsVaultPortfolio r.c r.vault (keyAt r.c r.vault PvOff.percProg) r.portfolio ∧
  word r.c r.vault PvOff.ammExitEpoch ≠ 0 ∧
  (NobodyWaits r.c r.vault ∨
   (Waited r.c r.vault 750 ∧ ¬ Short r.c r.vault r.portfolio ∧
     UpToDate r.c (keyAt r.c r.vault PvOff.percProg) r.portfolio r.passed) ∨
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
  (∀ off : UInt64, off.toNat + 8 ≤ PvOff.fullSize.toNat → off.toNat + 8 ≤ PvOff.ammExitEpoch.toNat ∨
      PvOff.ammExitEpoch.toNat + 8 ≤ off.toNat →
    word r.after r.vault off = word r.c r.vault off) ∧
  (r.after.acctOrEmpty r.vault).lamports = (r.c.acctOrEmpty r.vault).lamports ∧
  (r.after.acctOrEmpty r.vault).owner = (r.c.acctOrEmpty r.vault).owner

/-! ## When it works

Here for an AMM that has not been told to stop, such as one that never quotes: then no call is made. -/

/-- The accounts of a paused vault: its portfolio, and the AMM and context the two name. -/
def Addressed (c : Chain) (pid : Pubkey) (metas : List TxAccMeta) : Prop :=
  let key := fun i => (metas.getD i ⟨default, false⟩).key
  (metas.map (·.key)).Nodup ∧ 5 ≤ metas.length ∧
  (metas.getD 0 ⟨default, false⟩).isWritable = true ∧ (metas.getD 4 ⟨default, false⟩).isWritable = true ∧
  IsVault c pid (key 0) ∧ IsVaultPortfolio c (key 0) (keyAt c (key 0) PvOff.percProg) (key 1) ∧
  key 3 = keyAt c (key 0) PvOff.allowedMatcherProg ∧ key 4 = keyAt c (key 1) PflOff.matcherCtx ∧
  keyAt c (key 1) PflOff.owner = key 2 ∧
  (c.acctOrEmpty (key 4)).owner = key 3 ∧ (c.acctOrEmpty (key 4)).data.size = AmmOff.size.toNat ∧
  byteArrayReadU32 (c.acctOrEmpty (key 4)).data AmmOff.magic.toNat = MAGIC_MRET ∧
  (c.acctOrEmpty (key 0)).lamports ≠ 0 ∧ (c.acctOrEmpty (key 4)).lamports ≠ 0

/-- The vault was paused in a slot that is not in the future. -/
def Paused (c : Chain) (vault : Pubkey) : Prop :=
  word c vault PvOff.ammExitEpoch ≠ 0 ∧ (word c vault PvOff.ammExitEpoch).toNat ≤ c.slot.toNat

/-- 5. A pause always ends: about a day after it (and the wait), or as soon as nobody is waiting, anyone reopens the
    vault with the five accounts alone. No market, no price feed and no signature is needed. Proved here for a vault
    whose AMM never quotes, so that no pause told it to stop. -/
def ReopenAlwaysWorks : Prop := ∀ (c : Chain) (pid : Pubkey) (metas : List TxAccMeta) (sg : List Pubkey)
    (ix : ByteArray), LocalTxSetup c metas sg ix pid →
  let key := fun i => (metas.getD i ⟨default, false⟩).key
  Addressed c pid metas → 0 < ix.size → Paused c (key 0) → (NobodyWaits c (key 0) ∨ Waited c (key 0) 216000) →
  ¬ Stopping c (key 4) → ∃ after, RanCalling reopenEntry c metas sg ix pid after []

/-- 6. When the vault can pay everybody, anyone reopens it 750 slots after every earlier request is due, by passing
    the markets of its open positions, each once, on an up-to-date portfolio. Proved here for a vault whose AMM never
    quotes, so that no pause told it to stop. -/
def ReopenWorksWhenItCanPay : Prop := ∀ (c : Chain) (pid : Pubkey) (metas : List TxAccMeta) (sg : List Pubkey)
    (ix : ByteArray), LocalTxSetup c metas sg ix pid →
  let key := fun i => (metas.getD i ⟨default, false⟩).key
  Addressed c pid metas → 0 < ix.size → Paused c (key 0) → Waited c (key 0) 750 → ¬ Short c (key 0) (key 1) →
  0 < (word c (key 0) PvOff.totalShares).toNat →
  (word c (key 0) PvOff.totalPendingShares).toNat ≤ (word c (key 0) PvOff.totalShares).toNat →
  (word c (key 1) PflOff.capital).toNat + (word c (key 1) PflOff.totalLockedMm).toNat < 2 ^ 64 →
  UpToDate c (keyAt c (key 0) PvOff.percProg) (key 1) ((metas.drop 5).map (·.key)) →
  ¬ Stopping c (key 4) → ∃ after, RanCalling reopenEntry c metas sg ix pid after []

end Percolator.Vault.Audit.Reopen
