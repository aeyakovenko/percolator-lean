import LeanSVM.Verify.TransactionHandlerTransfer
import LeanSVM.Verify.PromiseWords
import LeanSVM.Verify.TokenWords
import Percolator.Core.Audit.Payment
import Percolator.Core.Audit.Positions
import Percolator.Core.Program

/-!
# Core Op 9 `WithdrawInsurance`, Op 25 `WithdrawBuffer` and Op 21 `ClaimReward`

Each market has three pots: the insurance, the buffer, and the part of the trading fees that is kept for the reward
recipient. The key that was chosen for a pot when the market was created takes money out of it, alone. The reward
recipient is usually a program, which signs for itself (Reward `StartEpoch`).
Accounts, exactly these seven:
- Ops 9 and 25: dex, market, key holder (signs), receiving token account, mint, vault, token program.
- Op 21: dex, market, key holder (signs), mint, vault, receiving token account, token program.
Data: `[9, 25 or 21, amount : u64]`. ONLY FOR THE REWARD POT AMOUNT 0 TAKES EVERYTHING; for the other two it is refused.
The dex is only read, so it need not be writable.

THE KEY HOLDER CAN TAKE THE WHOLE POT AT ANY TIME, also while positions are open and in every state of the market. A
trader must not count on a pot that has a key.
How to read `Allowed`: AUDIT.md, part 3.
-/
set_option autoImplicit false

namespace Percolator.Core.Audit.PotPayout
open LeanSVM LeanSVM.Verify LeanSVM.Verify.ConstructiveChainAuto Percolator Percolator.Core
open Percolator.Core.Audit.Positions
open Percolator.Core.Audit.Payment

inductive Pot where
  | insurance | buffer | reward

def Pot.op : Pot → UInt8
  | .insurance => IxOp.withdrawInsurance
  | .buffer => IxOp.withdrawBuffer
  | .reward => IxOp.claimReward
/-- The key that was chosen when the market was created. -/
def Pot.key : Pot → Rec.Market → Pubkey
  | .insurance, m => m.insuranceAuth
  | .buffer, m => m.bufferAuth
  | .reward, m => m.rewardRecipient
def Pot.held : Pot → Rec.Market → UInt64
  | .insurance, m => m.insurance
  | .buffer, m => m.buffer
  | .reward, m => m.rewardAccrued
def Pot.take : Pot → Rec.Market → UInt64 → Rec.Market
  | .insurance, m, a => { m with insurance := m.insurance - a }
  | .buffer, m, a => { m with buffer := m.buffer - a }
  | .reward, m, a => { m with rewardAccrued := m.rewardAccrued - a }

abbrev Call (pot : Pot) := Attempt Core.program pot.op 7

/-! The places of the seven accounts, counted from 0. Three of them differ for the reward pot. -/
def Pot.dest : Pot → Fin 7
  | .reward => 5
  | _ => 3
def Pot.mint : Pot → Fin 7
  | .reward => 3
  | _ => 4
def Pot.vault : Pot → Fin 7
  | .reward => 4
  | _ => 5

abbrev Call.dex {pot : Pot} (d : Call pot) := d.account 0 Rec.Dex.readBytes
abbrev Call.mkt {pot : Pot} (d : Call pot) := d.account 1 Rec.Market.readBytes
abbrev Call.auth {pot : Pot} (d : Call pot) := d.account 2 id
abbrev Call.dest {pot : Pot} (d : Call pot) := d.account pot.dest id
abbrev Call.mint {pot : Pot} (d : Call pot) := d.account pot.mint id
abbrev Call.vault {pot : Pot} (d : Call pot) := d.account pot.vault id
abbrev Call.token {pot : Pot} (d : Call pot) := d.account 6 id

/-- The amount in the data. -/
def Call.asked {pot : Pot} (d : Call pot) : UInt64 := byteArrayReadU64 d.ix 1
/-- What is taken: the amount in the data. Only for the reward pot 0 there means all that the pot holds. -/
def Call.amount : {pot : Pot} → Call pot → UInt64
  | .reward, d => if d.asked = 0 then d.mkt.before.rewardAccrued else d.asked
  | _, d => d.asked

/-! ### When it works -/

def Call.Allowed {pot : Pot} (d : Call pot) : Prop :=
  let m := d.mkt.before
  d.metas.length = 7 ∧ d.Distinct ∧ 9 ≤ d.ix.size ∧
  d.mkt.writable ∧ d.dest.writable ∧ d.vault.writable ∧
  IsRecord d.dex.old d.pid Rec.Dex.size Rec.Dex.marker ∧ IsRecord d.mkt.old d.pid Rec.Market.size Rec.Market.marker ∧
  m.dex = d.dex.key ∧
  -- only the key that the market names for this pot, and it signs; a market that names nobody has none
  pot.key m = d.auth.key ∧ d.auth.signed ∧ pot.key m ≠ Pubkey.zero ∧
  -- the vault and the token of the dex. The receiving account need not be yours: check it before you sign.
  d.vault.key = d.dex.before.vaultPda ∧ d.mint.key = d.dex.before.quoteMint ∧ TokenProgramAllowed d.token.key ∧
  d.dest.old.lamports ≠ 0 ∧ d.vault.old.lamports ≠ 0 ∧
  0 < d.amount ∧ d.amount ≤ pot.held m

/-- `Payment.VaultReady`. That the vault holds enough is sentence 6, kept by every instruction. -/
def Call.TokensReady {pot : Pot} (d : Call pot) : Prop :=
  VaultReady d.pid d.dex.key d.dex.before.vaultBump d.dex.before.decimals d.vault.old d.mint.old d.dest.old
    d.vault.key d.mint.key d.amount

/-- 1. Nothing else succeeds, also not with fewer or more than seven accounts. -/
def OnlyIf : Prop := (∀ (pot : Pot) (d : Call pot), d.ok → d.Allowed) ∧
  ∀ pot : Pot, Attempt.Exactly Core.program pot.op 7

/-- 2. The key holder is paid whenever the amount is in the pot. Nothing here speaks of open positions, of the price or
    of the state of the market. `LocalTxSetup` adds to `Allowed` only Solana's limits on the size of the accounts and
    of the instruction data. -/
def Works : Prop := ∀ (pot : Pot) (d : Call pot), d.Allowed → d.TokensReady →
  LocalTxSetup d.c d.metas d.sg d.ix d.pid → d.ok

/-! ### What it does -/

/-- 3. This one pot of this one market pays all of it. Nothing else in the market changes: no other money, no price, no
    position count, not the status. -/
def OnlyThisPotPays : Prop := ∀ (pot : Pot) (d : Call pot), d.ok →
  d.mkt.after = pot.take d.mkt.before d.amount ∧ d.mkt.OnlyDataChanges ∧
  IsRecord d.mkt.new d.pid Rec.Market.size Rec.Market.marker

/-- 4. No other account changes, so no portfolio and not the dex, and the program calls only the token program, once. -/
def NothingElseChanges : Prop := ∀ (pot : Pot) (d : Call pot), d.ok →
  d.OnlyChanges [d.mkt.key, d.dest.key, d.vault.key] ∧
  PaysOut d.calls d.vault.key d.mint.key d.dest.key d.amount d.dex.before.decimals

/-- 5. Exactly the amount leaves the vault and arrives, in the token of the dex. `Transferred` also says what stays the
    same in both token accounts, of the chain right after the instruction (`committed`), before Solana removes accounts
    without lamports. -/
def TokensArrive : Prop := ∀ (pot : Pot) (d : Call pot), d.ok →
  IsTokenAccount d.c d.dex.before.quoteMint d.vault.key ∧ IsTokenAccount d.c d.dex.before.quoteMint d.dest.key ∧
  Transferred d.c d.committed d.dex.before.quoteMint d.vault.key d.dest.key d.vault.key d.amount

/-- 6. The money stays complete. What the market records goes down by exactly the tokens that leave the vault, and
    nothing else that this program records changes. For every other dex nothing changes, if its own vault is locked and
    is not the receiving account (then it only gets more tokens). -/
def TheMoneyIsThere : Prop := ∀ (pot : Pot) (d : Call pot), d.ok →
  FundedTransfer d.vault.old d.dest.old d.amount →
  MoneyBooked d.pid d.dex.key d.vault.key [d.mkt.key] d.c d.after ∧
  ∀ dex vault, dex ≠ d.dex.key → vault ≠ d.vault.key → Locked d.c d.pid d.sg vault → vault ≠ d.dest.key →
    MoneyBooked d.pid dex vault [] d.c d.after

/-- 7. What is always true in a dex (`Sane`) stays true. -/
def StaysSane : Prop := ∀ (pot : Pot) (d : Call pot) (dex : Pubkey), d.ok → Sane d.c d.pid dex →
  Sane d.after d.pid dex

def Promises : Prop := OnlyIf ∧ Works ∧ OnlyThisPotPays ∧ NothingElseChanges ∧ TokensArrive ∧ TheMoneyIsThere ∧
  StaysSane

/-- `signed` succeeds and nothing stops the payment. `unsigned`, the same call without the signature, is refused. -/
def Shown {pot : Pot} (signed unsigned : Call pot) : Prop :=
  signed.Allowed ∧ signed.TokensReady ∧
  FundedTransfer signed.vault.old signed.dest.old signed.amount ∧ signed.sg = [signed.auth.key] ∧ signed.ok ∧
  unsigned.c = signed.c ∧ unsigned.pid = signed.pid ∧ unsigned.metas = signed.metas ∧ unsigned.ix = signed.ix ∧
  unsigned.sg = [] ∧ ¬ unsigned.ok

/-- For each pot one call that names an amount and succeeds, and one that takes all of the reward with amount 0. Each is
    refused without the signature. -/
def PromisesNV : Prop :=
  (∀ pot : Pot, ∃ signed unsigned : Call pot, Shown signed unsigned ∧ signed.asked ≠ 0) ∧
  ∃ signed unsigned : Call .reward, Shown signed unsigned ∧ signed.asked = 0

end Percolator.Core.Audit.PotPayout
