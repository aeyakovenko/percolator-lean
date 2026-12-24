import LeanSVM.Verify.PromiseSyntax
import LeanSVM.Verify.Hygiene
import Percolator.Core.Audit.PotPayout

/-!
# The two old pages, Ops 9 and 25 `PotPayout` and Op 21 `ClaimReward`, follow from the one page that stays

The old sentences with their old text, each proved from the sentence of the same number on `Audit/PotPayout.lean`.
-/
set_option autoImplicit false

namespace Percolator.Core.Audit.OldPotPayout
open LeanSVM LeanSVM.Verify LeanSVM.Verify.ConstructiveChainAuto Percolator Percolator.Core
open Percolator.Core.Audit.Positions
open Percolator.Core.Audit.Payment
open Percolator.Core.Impl.PotPayout

inductive Pot where
  | insurance | buffer

def Pot.op : Pot → UInt8
  | .insurance => IxOp.withdrawInsurance
  | .buffer => IxOp.withdrawBuffer
/-- The key that was chosen when the market was created. -/
def Pot.key : Pot → Rec.Market → Pubkey
  | .insurance, m => m.insuranceAuth
  | .buffer, m => m.bufferAuth
def Pot.held : Pot → Rec.Market → UInt64
  | .insurance, m => m.insurance
  | .buffer, m => m.buffer
def Pot.take : Pot → Rec.Market → UInt64 → Rec.Market
  | .insurance, m, a => { m with insurance := m.insurance - a }
  | .buffer, m, a => { m with buffer := m.buffer - a }

svm_call Call (pot : Pot) accounts PotPayout entry Core.program opcode pot.op records dex : Rec.Dex, mkt : Rec.Market

def Call.amount {pot : Pot} (d : Call pot) : UInt64 := byteArrayReadU64 d.ix 1

/-! ### When it works -/

def Call.Allowed {pot : Pot} (d : Call pot) : Prop :=
  let m := d.mkt.before
  d.metas.length = PotPayout.count ∧ d.Distinct ∧ 9 ≤ d.ix.size ∧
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
def OnlyIf : Prop := (∀ (pot : Pot) (d : Call pot), d.ok → d.Allowed) ∧ Call.ExactlyThisManyAccounts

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

/-- For each pot one call that succeeds, and the same call without the signature, which is refused. -/
def PromisesNV : Prop := ∀ pot : Pot, ∃ signed unsigned : Call pot, Shown signed unsigned

end Percolator.Core.Audit.OldPotPayout

namespace Percolator.Core.Audit.OldClaimReward
open LeanSVM LeanSVM.Verify LeanSVM.Verify.ConstructiveChainAuto Percolator Percolator.Core
open Percolator.Core.Audit.Positions
open Percolator.Core.Audit.Payment
open Percolator.Core.Impl.PotPayout
open Percolator.Core.Impl.ClaimReward

svm_call Call accounts Claim entry Core.program opcode IxOp.claimReward records dex : Rec.Dex, mkt : Rec.Market

/-- The amount in the data: 0 asks for all. -/
def Call.asked (d : Call) : UInt64 := byteArrayReadU64 d.ix 1
/-- What is taken. -/
def Call.amount (d : Call) : UInt64 := if d.asked = 0 then d.mkt.before.rewardAccrued else d.asked

/-! ### When it works -/

def Call.Allowed (d : Call) : Prop :=
  let m := d.mkt.before
  d.metas.length = Claim.count ∧ d.Distinct ∧ 9 ≤ d.ix.size ∧
  d.mkt.writable ∧ d.dest.writable ∧ d.vault.writable ∧
  IsRecord d.dex.old d.pid Rec.Dex.size Rec.Dex.marker ∧ IsRecord d.mkt.old d.pid Rec.Market.size Rec.Market.marker ∧
  m.dex = d.dex.key ∧
  -- only the recipient that the market names, and it signs; a market that names nobody has none
  m.rewardRecipient = d.auth.key ∧ d.auth.signed ∧ m.rewardRecipient ≠ Pubkey.zero ∧
  -- the vault and the token of the dex. The receiving account need not be the recipient's.
  d.vault.key = d.dex.before.vaultPda ∧ d.mint.key = d.dex.before.quoteMint ∧ TokenProgramAllowed d.token.key ∧
  d.dest.old.lamports ≠ 0 ∧ d.vault.old.lamports ≠ 0 ∧
  -- there is something, and not more is asked than there is
  0 < d.amount ∧ d.amount ≤ m.rewardAccrued

/-- `Payment.VaultReady`. That the vault holds enough is sentence 6, kept by every instruction. -/
def Call.TokensReady (d : Call) : Prop :=
  VaultReady d.pid d.dex.key d.dex.before.vaultBump d.dex.before.decimals d.vault.old d.mint.old d.dest.old
    d.vault.key d.mint.key d.amount

/-- 1. Nothing else succeeds, also not with fewer or more than seven accounts. -/
def OnlyIf : Prop := (∀ d : Call, d.ok → d.Allowed) ∧ Call.ExactlyThisManyAccounts

/-- 2. The recipient is paid whenever the amount is there. Nothing here speaks of open positions, of the price or of
    the state of the market. `LocalTxSetup` adds to `Allowed` only Solana's limits on the size of the accounts and
    of the instruction data. -/
def Works : Prop := ∀ d : Call, d.Allowed → d.TokensReady →
  LocalTxSetup d.c d.metas d.sg d.ix d.pid → d.ok

/-! ### What it does -/

/-- 3. The fees of this one market for the recipient pay all of it. Nothing else in the market changes: no other money,
    no price, no position count, not the status. -/
def OnlyTheRewardPays : Prop := ∀ d : Call, d.ok →
  d.mkt.after = { d.mkt.before with rewardAccrued := d.mkt.before.rewardAccrued - d.amount } ∧ d.mkt.OnlyDataChanges ∧
  IsRecord d.mkt.new d.pid Rec.Market.size Rec.Market.marker

/-- 4. No other account changes, so no portfolio and not the dex, and the program calls only the token program, once. -/
def NothingElseChanges : Prop := ∀ d : Call, d.ok →
  d.OnlyChanges [d.mkt.key, d.dest.key, d.vault.key] ∧
  PaysOut d.calls d.vault.key d.mint.key d.dest.key d.amount d.dex.before.decimals

/-- 5. Exactly the amount leaves the vault and arrives, in the token of the dex. `Transferred` also says what stays the
    same in both token accounts, of the chain right after the instruction (`committed`), before Solana removes accounts
    without lamports. -/
def TokensArrive : Prop := ∀ d : Call, d.ok →
  IsTokenAccount d.c d.dex.before.quoteMint d.vault.key ∧ IsTokenAccount d.c d.dex.before.quoteMint d.dest.key ∧
  Transferred d.c d.committed d.dex.before.quoteMint d.vault.key d.dest.key d.vault.key d.amount

/-- 6. The money stays complete. What the market records goes down by exactly the tokens that leave the vault, and
    nothing else that this program records changes. For every other dex nothing changes, if its own vault is locked and
    is not the receiving account (then it only gets more tokens). -/
def TheMoneyIsThere : Prop := ∀ d : Call, d.ok →
  FundedTransfer d.vault.old d.dest.old d.amount →
  MoneyBooked d.pid d.dex.key d.vault.key [d.mkt.key] d.c d.after ∧
  ∀ dex vault, dex ≠ d.dex.key → vault ≠ d.vault.key → Locked d.c d.pid d.sg vault → vault ≠ d.dest.key →
    MoneyBooked d.pid dex vault [] d.c d.after

/-- 7. What is always true in a dex (`Sane`) stays true. -/
def StaysSane : Prop := ∀ (d : Call) (dex : Pubkey), d.ok → Sane d.c d.pid dex →
  Sane d.after d.pid dex

def Promises : Prop := OnlyIf ∧ Works ∧ OnlyTheRewardPays ∧ NothingElseChanges ∧ TokensArrive ∧ TheMoneyIsThere ∧
  StaysSane

/-- `signed` succeeds and nothing stops the payment. `unsigned`, the same call without the signature, is refused. -/
def Shown (signed unsigned : Call) : Prop :=
  signed.Allowed ∧ signed.TokensReady ∧
  FundedTransfer signed.vault.old signed.dest.old signed.amount ∧ signed.sg = [signed.auth.key] ∧ signed.ok ∧
  unsigned.c = signed.c ∧ unsigned.pid = signed.pid ∧ unsigned.metas = signed.metas ∧ unsigned.ix = signed.ix ∧
  unsigned.sg = [] ∧ ¬ unsigned.ok

/-- One call that asks for a part and one that asks for all; each succeeds, and is refused without the signature. -/
def PromisesNV : Prop := ∃ part part' all all' : Call, Shown part part' ∧ part.asked ≠ 0 ∧
  Shown all all' ∧ all.asked = 0

end Percolator.Core.Audit.OldClaimReward

namespace Percolator.Core.Audit.OldPayoutPages
open LeanSVM LeanSVM.Verify Percolator.Core.Audit

/-- The old name of a pot. -/
def new : OldPotPayout.Pot → PotPayout.Pot
  | .insurance => .insurance
  | .buffer => .buffer

theorem pots (now : PotPayout.Promises) : OldPotPayout.Promises := by
  obtain ⟨⟨only, count⟩, works, pays, other, arrive, money, sane⟩ := now
  refine ⟨⟨fun pot => ?_, fun pot => ?_⟩, fun pot => ?_, fun pot => ?_, fun pot => ?_, fun pot => ?_, fun pot => ?_,
    fun pot => ?_⟩
  all_goals cases pot
  · exact only .insurance
  · exact only .buffer
  · exact count .insurance
  · exact count .buffer
  · exact works .insurance
  · exact works .buffer
  · exact pays .insurance
  · exact pays .buffer
  · exact other .insurance
  · exact other .buffer
  · exact arrive .insurance
  · exact arrive .buffer
  · exact money .insurance
  · exact money .buffer
  · exact sane .insurance
  · exact sane .buffer

theorem reward (now : PotPayout.Promises) : OldClaimReward.Promises := by
  obtain ⟨⟨only, count⟩, works, pays, other, arrive, money, sane⟩ := now
  exact ⟨⟨only .reward, count .reward⟩, works .reward, pays .reward, other .reward, arrive .reward, money .reward,
    sane .reward⟩

theorem potsShown (now : PotPayout.PromisesNV) : OldPotPayout.PromisesNV := by
  intro pot
  cases pot
  · obtain ⟨a, b, shown, -⟩ := now.1 .insurance
    exact ⟨a, b, shown⟩
  · obtain ⟨a, b, shown, -⟩ := now.1 .buffer
    exact ⟨a, b, shown⟩

theorem rewardShown (now : PotPayout.PromisesNV) : OldClaimReward.PromisesNV := by
  obtain ⟨a, b, part, some⟩ := now.1 .reward
  obtain ⟨c, d, all, zero⟩ := now.2
  exact ⟨a, b, c, d, part, some, all, zero⟩

end Percolator.Core.Audit.OldPayoutPages

#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Core.Audit.OldPayoutPages."
