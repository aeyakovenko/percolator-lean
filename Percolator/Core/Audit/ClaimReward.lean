import Percolator.Core.Audit.PotPayout
import Percolator.Core.Impl.ClaimReward

/-!
# Core Op 21 `ClaimReward`

The part of the trading fees that a market keeps for its reward recipient. The recipient that was chosen when the market
was created takes it out, alone and at any time; it is a program in the usual case, which signs for itself
(Reward `StartEpoch`). Nobody else has a claim on this money.
Accounts, exactly these: dex, market, reward recipient (signs), receiving token account, mint, vault, token program.
Data: `[21, amount : u64]`, where amount 0 means all that is there. What is taken is `d.amount`: with 0, what the pot
held before the call. The dex is only read, so it need not be writable.

There is one predicate `Allowed`: every successful call meets it (1), and a call that meets it succeeds if the token
program accepts the payment (2). Then what the call does. A refused call changes nothing: the runtime ensures it.

Token-2022 is refused (`TokenProgramAllowed`).
-/
set_option autoImplicit false

namespace Percolator.Core.Audit.ClaimReward
open LeanSVM LeanSVM.Verify LeanSVM.Verify.ConstructiveChainAuto Percolator Percolator.Core
open Percolator.Core.Audit.Positions
open Percolator.Core.Audit.PotPayout (TokenProgramAllowed)
open Percolator.Core.Impl.PotPayout
open Percolator.Core.Impl.ClaimReward

svm_call Call accounts PotPayout entry claimEntry opcode IxOp.claimReward records dex : Rec.Dex, mkt : Rec.Market

/-- The amount in the data: 0 asks for all. -/
def Call.asked (d : Call) : UInt64 := byteArrayReadU64 d.ix 1
/-- What is taken. -/
def Call.amount (d : Call) : UInt64 := if d.asked = 0 then d.mkt.before.rewardAccrued else d.asked

/-- The called program answers as SPL Token does. Only sentence 2 assumes it. -/
def Call.RealToken (d : Call) : Prop := d.cpi = defaultCpiHandler ∧ d.linked = []

/-! ### When it works -/

def Call.Allowed (d : Call) : Prop :=
  let m := d.mkt.before
  d.metas.length = PotPayout.count ∧ d.Distinct ∧ 9 ≤ d.ix.size ∧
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

/-- What the token program asks for this payment (two accounts of this mint, not frozen, enough tokens), and that the
    vault is at the address of the dex for its stored bump, as InitDex made it. That the vault holds enough is sentence
    6, kept by every instruction. Wrapped SOL is left out here: for a dex whose token it is, sentence 2 says
    nothing. -/
def Call.TokensReady (d : Call) : Prop :=
  SplTransferFacts d.vault.old d.mint.old d.dest.old d.mint.key d.vault.key d.amount d.dex.before.decimals ∧
  ConcreteIsOffCurvePda d.vault.key ∧
  pdaDerive (pda3SeedsBytes TAG_DEX_VAULT d.dex.key d.dex.before.vaultBump) (pubkeyToBytes d.pid) =
    pubkeyToBytes d.vault.key

/-- 1. Nothing else succeeds, also not with fewer or more than seven accounts. -/
def OnlyIf : Prop := (∀ d : Call, d.ok → d.Allowed) ∧ Call.ExactlyThisManyAccounts

/-- 2. The recipient is paid whenever the amount is there. Nothing here speaks of open positions, of the price or of
    the state of the market. `LocalTxSetup` adds to `Allowed` only Solana's limits on the size of the accounts and
    of the instruction data. -/
def Works : Prop := ∀ d : Call, d.RealToken → d.Allowed → d.TokensReady →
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
  ∃ made, d.calls = [made] ∧ made.Is splTokenProgId
    [(d.vault.key, true, false), (d.mint.key, false, false), (d.dest.key, true, false), (d.vault.key, false, true)]
    (CallRecord.transferCheckedData d.amount d.dex.before.decimals)

/-- 5. Exactly the amount leaves the vault and arrives, in the token of the dex. `Transferred` also says what stays the
    same in both token accounts. `FundedTransfer`: of wrapped SOL the vault has more lamports than the amount, and it
    goes only to wrapped SOL. -/
def TokensArrive : Prop := ∀ d : Call, d.ok →
  FundedTransfer d.vault.old d.dest.old d.amount →
  Transferred d.c d.after d.dex.before.quoteMint d.vault.key d.dest.key d.vault.key d.amount

/-- 6. The money stays complete. What the market records goes down by exactly the tokens that leave the vault, and
    nothing else that this program records changes. For every other dex nothing changes, if its own vault is locked and
    is not the receiving account (then it only gets more tokens). -/
def TheMoneyIsThere : Prop := ∀ d : Call, d.ok →
  FundedTransfer d.vault.old d.dest.old d.amount →
  Balanced d.pid d.dex.key d.vault.key [d.mkt.key] d.c d.after ∧
  ∀ dex vault, dex ≠ d.dex.key → vault ≠ d.vault.key → Locked d.c d.pid d.sg vault → vault ≠ d.dest.key →
    Balanced d.pid dex vault [] d.c d.after

/-- 7. What is always true in a dex (`Sane`) stays true. -/
def StaysSane : Prop := ∀ (d : Call) (dex : Pubkey), d.ok → Sane d.c d.pid dex →
  Sane d.after d.pid dex

/-- All seven sentences. -/
def Promises : Prop := OnlyIf ∧ Works ∧ OnlyTheRewardPays ∧ NothingElseChanges ∧ TokensArrive ∧ TheMoneyIsThere ∧
  StaysSane

/-- `signed` succeeds and nothing stops the payment. `unsigned`, the same call without the signature, is refused. -/
def Shown (signed unsigned : Call) : Prop :=
  signed.RealToken ∧ signed.Allowed ∧ signed.TokensReady ∧
  FundedTransfer signed.vault.old signed.dest.old signed.amount ∧ signed.sg = [signed.auth.key] ∧ signed.ok ∧
  unsigned.c = signed.c ∧ unsigned.pid = signed.pid ∧ unsigned.metas = signed.metas ∧ unsigned.ix = signed.ix ∧
  unsigned.sg = [] ∧ ¬ unsigned.ok

/-- One call that asks for a part and one that asks for all; each succeeds, and is refused without the signature. -/
def PromisesNV : Prop := ∃ part part' all all' : Call, Shown part part' ∧ part.asked ≠ 0 ∧
  Shown all all' ∧ all.asked = 0

end Percolator.Core.Audit.ClaimReward
