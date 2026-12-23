import LeanSVM.Verify.TransactionHandlerTransfer
import LeanSVM.Verify.PromiseSyntax
import LeanSVM.Verify.TokenWords
import Percolator.Core.Audit.Money
import Percolator.Core.Audit.Positions
import Percolator.Core.Impl.PotPayout

/-!
# Core Op 9 `WithdrawInsurance` and Op 25 `WithdrawBuffer`

Each market has two pots, the insurance and the buffer. The key that was chosen for a pot takes money out of it.
Accounts, exactly these: dex, market, key holder (signs), receiving token account, mint, vault, token program.
Data: `[9 or 25, amount : u64]`. The dex is only read, so it need not be writable.

THE KEY HOLDER CAN TAKE THE WHOLE POT AT ANY TIME, also while positions are open and in every state of the market. A
trader must not count on a pot that has a key.

There is one predicate `Allowed`: every successful call meets it (1), and a call that meets it succeeds if the token
program accepts the payment (2). Then what the call does. A refused call changes nothing: the runtime ensures it.

Token-2022 is refused (`TokenProgramAllowed`).
-/
set_option autoImplicit false

namespace Percolator.Core.Audit.PotPayout
open LeanSVM LeanSVM.Verify LeanSVM.Verify.ConstructiveChainAuto Percolator Percolator.Core
open Percolator.Core.Audit.Positions
open Percolator.Core.Impl.PotPayout

inductive Pot where
  | insurance | buffer

def Pot.op : Pot → UInt8
  | .insurance => IxOp.withdrawInsurance
  | .buffer => IxOp.withdrawBuffer
/-- The program's code for this pot. -/
def Pot.entry : Pot → Ptr → SolanaM Unit
  | .insurance => insuranceEntry
  | .buffer => bufferEntry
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

svm_call Call (pot : Pot) accounts PotPayout entry pot.entry opcode pot.op records dex : Rec.Dex, mkt : Rec.Market

def Call.amount {pot : Pot} (d : Call pot) : UInt64 := byteArrayReadU64 d.ix 1

/-- The one condition that refuses Token-2022: the token program is SPL Token. -/
abbrev TokenProgramAllowed (program : Pubkey) : Prop := program = splTokenProgId

/-- The called program answers as SPL Token does. Only sentence 2 assumes it: what the other sentences say of a
    successful call holds whatever the called program does. -/
def Call.RealToken {pot : Pot} (d : Call pot) : Prop := d.cpi = defaultCpiHandler ∧ d.linked = []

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

/-- What the token program asks for this payment (two accounts of this mint, not frozen, enough tokens), and that the
    vault is at the address of the dex for its stored bump, as InitDex made it. That the vault holds enough is sentence
    6, kept by every instruction. Wrapped SOL is left out here: for a dex whose token it is, sentence 2 says
    nothing. -/
def Call.TokensReady {pot : Pot} (d : Call pot) : Prop :=
  SplTransferFacts d.vault.old d.mint.old d.dest.old d.mint.key d.vault.key d.amount d.dex.before.decimals ∧
  ConcreteIsOffCurvePda d.vault.key ∧
  pdaDerive (pda3SeedsBytes TAG_DEX_VAULT d.dex.key d.dex.before.vaultBump) (pubkeyToBytes d.pid) =
    pubkeyToBytes d.vault.key

/-- 1. Nothing else succeeds, also not with fewer or more than seven accounts. -/
def OnlyIf : Prop := (∀ (pot : Pot) (d : Call pot), d.ok → d.Allowed) ∧ Call.ExactlyThisManyAccounts

/-- 2. The key holder is paid whenever the amount is in the pot. Nothing here speaks of open positions, of the price or
    of the state of the market. `LocalTxSetup` adds to `Allowed` only Solana's limits on the size of the accounts and
    of the instruction data. -/
def Works : Prop := ∀ (pot : Pot) (d : Call pot), d.RealToken → d.Allowed → d.TokensReady →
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
  ∃ made, d.calls = [made] ∧ made.Is splTokenProgId
    [(d.vault.key, true, false), (d.mint.key, false, false), (d.dest.key, true, false), (d.vault.key, false, true)]
    (CallRecord.transferCheckedData d.amount d.dex.before.decimals)

/-- 5. Exactly the amount leaves the vault and arrives, in the token of the dex. `Transferred` also says what stays the
    same in both token accounts. `FundedTransfer`: of wrapped SOL the vault has more lamports than the amount, and it
    goes only to wrapped SOL. -/
def TokensArrive : Prop := ∀ (pot : Pot) (d : Call pot), d.ok →
  FundedTransfer d.vault.old d.dest.old d.amount →
  Transferred d.c d.after d.dex.before.quoteMint d.vault.key d.dest.key d.vault.key d.amount

/-- 6. The money stays complete. What the market records goes down by exactly the tokens that leave the vault, and
    nothing else that this program records changes. For every other dex nothing changes, if its own vault is locked and
    is not the receiving account (then it only gets more tokens). -/
def TheMoneyIsThere : Prop := ∀ (pot : Pot) (d : Call pot), d.ok →
  FundedTransfer d.vault.old d.dest.old d.amount →
  Balanced d.pid d.dex.key d.vault.key [d.mkt.key] d.c d.after ∧
  ∀ dex vault, dex ≠ d.dex.key → vault ≠ d.vault.key → Locked d.c d.pid d.sg vault → vault ≠ d.dest.key →
    Balanced d.pid dex vault [] d.c d.after

/-- 7. What is always true in a dex (`Sane`) stays true. -/
def StaysSane : Prop := ∀ (pot : Pot) (d : Call pot) (dex : Pubkey), d.ok → Sane d.c d.pid dex →
  Sane d.after d.pid dex

/-- All seven sentences. -/
def Promises : Prop := OnlyIf ∧ Works ∧ OnlyThisPotPays ∧ NothingElseChanges ∧ TokensArrive ∧ TheMoneyIsThere ∧
  StaysSane

/-- `signed` succeeds and nothing stops the payment. `unsigned`, the same call without the signature, is refused. -/
def Shown {pot : Pot} (signed unsigned : Call pot) : Prop :=
  signed.RealToken ∧ signed.Allowed ∧ signed.TokensReady ∧
  FundedTransfer signed.vault.old signed.dest.old signed.amount ∧ signed.sg = [signed.auth.key] ∧ signed.ok ∧
  unsigned.c = signed.c ∧ unsigned.pid = signed.pid ∧ unsigned.metas = signed.metas ∧ unsigned.ix = signed.ix ∧
  unsigned.sg = [] ∧ ¬ unsigned.ok

/-- For each pot one call that succeeds, and the same call without the signature, which is refused. -/
def PromisesNV : Prop := ∀ pot : Pot, ∃ signed unsigned : Call pot, Shown signed unsigned

end Percolator.Core.Audit.PotPayout
