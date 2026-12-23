import Percolator.Core.Audit.Pots
import Percolator.Core.Audit.Money

/-!
# Core Ops 6, 8 and 24: DepositCollateral, DepositInsurance, DepositBuffer

All three pay tokens into the dex: into a portfolio, or into the insurance or the buffer of a market.
Accounts: dex, portfolio or market, payer (signs), token account that pays, mint, vault, token program.
Data: the op, then the amount (8 bytes).
-/
namespace Percolator.Core.Audit.Deposit
open LeanSVM LeanSVM.Verify LeanSVM.Verify.ConstructiveChainAuto Percolator Percolator.Core Percolator.Core.Impl

inductive Goal where
  | portfolio | insurance | buffer

namespace Goal
def op : Goal → UInt8
  | portfolio => IxOp.depositCollateral
  | insurance => IxOp.depositInsurance
  | buffer => IxOp.depositBuffer
/-- The sum of this kind of money, as the dex counts it. -/
def total : Goal → Dex → UInt64
  | portfolio, x => x.totalCapital
  | insurance, x => x.totalInsurance
  | buffer, x => x.totalBuffer
def dexAdds : Goal → Dex → UInt64 → Dex
  | portfolio, x, a => { x with totalCapital := x.totalCapital + a, vaultBalance := x.vaultBalance + a }
  | insurance, x, a => { x with totalInsurance := x.totalInsurance + a, vaultBalance := x.vaultBalance + a }
  | buffer, x, a => { x with totalBuffer := x.totalBuffer + a, vaultBalance := x.vaultBalance + a }
end Goal

/-- One attempted deposit: any chain, program id, signers and data. Accounts may repeat. `goal` is the portfolio or the
    market. The token program is SPL Token. -/
structure Call where
  (kind : Goal) (c : Chain) (pid : Pubkey) (sg : List Pubkey) (ix : ByteArray)
  (dex goal payer from_ mint vault tokProg : TxAccMeta) (rest : List TxAccMeta)
  fits : AgaveTxBounds c (dex :: goal :: payer :: from_ :: mint :: vault :: tokProg :: rest) sg ix
  isDeposit : 0 < ix.size ∧ byteArrayRead ix 0 = kind.op

namespace Call
variable (d : Call)
def metas : List TxAccMeta :=
  d.dex :: d.goal :: d.payer :: d.from_ :: d.mint :: d.vault :: d.tokProg :: d.rest
def ok : Prop := coreOk d.c d.pid d.metas d.sg d.ix = true
def after : Chain := runCore d.c d.pid d.metas d.sg d.ix
def amount : UInt64 := byteArrayReadU64 d.ix 1
def dexNow : Dex := dexRec d.c d.dex.key
def portfolio : PortfolioHeader := portfolioRec d.c d.goal.key
def market : Market := marketRec d.c d.goal.key
/-- The four accounts that change hold lamports, also after wrapped SOL is paid. -/
def funded : Prop :=
  (∀ k ∈ [d.dex.key, d.goal.key, d.from_.key, d.vault.key], (d.c.acctOrEmpty k).lamports ≠ 0) ∧
  ((d.c.acctOrEmpty d.from_.key).splIsNative ≠ 0 →
    tokens d.c d.from_.key < (d.c.acctOrEmpty d.from_.key).lamports.toNat)
/-- The goal is genuine: of this program and of this dex. A market must be active or winding down. -/
def Genuine : Prop := IsDex d.c d.pid d.dex.key ∧ match d.kind with
  | .portfolio => IsPortfolio d.c d.pid d.dex.key d.goal.key
  | _ => IsMarket d.c d.pid d.dex.key d.goal.key ∧
    (d.market.status = STATUS_ACTIVE ∨ d.market.status = STATUS_WINDDOWN)
end Call

/-- 1. Exactly the amount named leaves the paying account and arrives in the vault of the dex, in the token of the
    dex. The program that moves it is the real SPL Token. -/
def TokensArrive : Prop := ∀ d : Call, d.ok → 0 < d.amount ∧
  d.vault.key = d.dexNow.vaultPda ∧ d.mint.key = d.dexNow.quoteMint ∧
  d.tokProg.key = splTokenProgId ∧ (d.c.acctOrEmpty d.mint.key).owner = splTokenProgId ∧
  (∀ k ∈ [d.vault.key, d.from_.key], IsTokenAccount d.c d.dexNow.quoteMint k) ∧
  (d.funded → tokens d.after d.vault.key = tokens d.c d.vault.key + d.amount.toNat ∧
    tokens d.after d.from_.key + d.amount.toNat = tokens d.c d.from_.key)

/-- 2. All of it counts for the goal, and nothing else there changes: the free money of the portfolio, or the insurance
    or the buffer of the market. No position changes. -/
def GoalGetsIt : Prop := ∀ d : Call, d.ok → d.Genuine ∧ (d.funded → match d.kind with
  | .portfolio => d.portfolio.capital.toNat + d.amount.toNat < 2 ^ 64 ∧
      portfolioRec d.after d.goal.key = { d.portfolio with capital := d.portfolio.capital + d.amount } ∧
      ∀ j < MAX_LEGS.toNat,
        legAt (d.after.acctOrEmpty d.goal.key).data j = legAt (d.c.acctOrEmpty d.goal.key).data j
  | .insurance => d.market.insurance.toNat + d.amount.toNat < 2 ^ 64 ∧
      marketRec d.after d.goal.key = { d.market with insurance := d.market.insurance + d.amount }
  | .buffer => d.market.buffer.toNat + d.amount.toNat < 2 ^ 64 ∧
      marketRec d.after d.goal.key = { d.market with buffer := d.market.buffer + d.amount })

/-- 3. The dex counts it: its sum of this kind of money and its vault balance go up by the amount, and nothing else in
    its record changes. -/
def TheDexCounts : Prop := ∀ d : Call, d.ok → d.funded →
  (d.kind.total d.dexNow).toNat + d.amount.toNat < 2 ^ 64 ∧ d.dexNow.vaultBalance.toNat + d.amount.toNat < 2 ^ 64 ∧
  dexRec d.after d.dex.key = d.kind.dexAdds d.dexNow d.amount

/-- 4. Only somebody who may spend from the paying account can pay from it: its owner, or a key that the owner gave an
    allowance. The payer signs. Anybody may pay into any portfolio and any market. The program does not check that the
    portfolio is yours, so check it before you sign: what you pay into a portfolio belongs to its owner, and only they
    can take it out. What you pay into the insurance or the buffer is not yours any more: the key that the market names
    can take it out (see `Pots.lean`). -/
def OnlyWithPermission : Prop := ∀ d : Call, d.ok →
  d.payer.key ∈ d.sg ∧ splV1AuthOk (d.c.acctOrEmpty d.from_.key) d.payer.key d.amount

/-- 5. No other account changes, except that a writable account without lamports is removed. The four that change must
    be writable. Of the goal and the dex only the data changes, not its size. Of the vault only the balance changes, and
    of the paying account the balance and an allowance over it (bytes 72 to 128). -/
def NothingElseChanges : Prop := ∀ d : Call, d.ok →
  (∀ k, k ∉ [d.goal.key, d.dex.key, d.from_.key, d.vault.key] → d.after.accts k = d.c.accts k ∨
    (metaIsWritable d.metas k = true ∧ (d.c.acctOrEmpty k).lamports = 0 ∧ d.after.accts k = none)) ∧
  (∀ k ∈ [d.goal.key, d.dex.key, d.from_.key, d.vault.key], metaIsWritable d.metas k = true) ∧
  (d.funded →
    (∀ k ∈ [d.goal.key, d.dex.key], (d.after.acctOrEmpty k).owner = d.pid ∧
      (d.after.acctOrEmpty k).lamports = (d.c.acctOrEmpty k).lamports ∧
      (d.after.acctOrEmpty k).data.size = (d.c.acctOrEmpty k).data.size) ∧
    OnlyBalance (d.c.acctOrEmpty d.vault.key) (d.after.acctOrEmpty d.vault.key) ∧
    OnlyBytes 64 129 (d.c.acctOrEmpty d.from_.key) (d.after.acctOrEmpty d.from_.key) ∧
    ((d.c.acctOrEmpty d.from_.key).splDelegateOpt = 0 →
      OnlyBalance (d.c.acctOrEmpty d.from_.key) (d.after.acctOrEmpty d.from_.key)))

/-- 6. A refused deposit changes nothing. With fewer than the seven accounts it is always refused. -/
def RefusalChangesNothing : Prop := (∀ d : Call, ¬ d.ok → d.after.accts = d.c.accts) ∧
  ∀ (kind : Goal) c pid ms sg ix, AgaveTxBounds c ms sg ix → 0 < ix.size → byteArrayRead ix 0 = kind.op →
    ms.length < 7 → coreOk c pid ms sg ix = false

/-- What a deposit needs. Nothing here speaks of a price or of open positions. -/
structure Ready (d : Call) : Prop where
  genuine : d.Genuine
  dexTokens : d.vault.key = d.dexNow.vaultPda ∧ d.mint.key = d.dexNow.quoteMint ∧ d.tokProg.key = splTokenProgId
  signed : d.payer.key ∈ d.sg
  data : 9 ≤ d.ix.size ∧ 0 < d.amount
  /-- A usual transaction: no account is listed twice, and all sizes are within the limits of Solana. -/
  usual : LocalTxSetup d.c d.metas d.sg d.ix d.pid
  writable : ∀ k ∈ [d.dex.key, d.goal.key, d.from_.key, d.vault.key], metaIsWritable d.metas k = true
  /-- The usual conditions of SPL Token for this payment. The payer owns the paying account. -/
  transfer : SplTransferFacts (d.c.acctOrEmpty d.from_.key) (d.c.acctOrEmpty d.mint.key)
    (d.c.acctOrEmpty d.vault.key) d.mint.key d.payer.key d.amount d.dexNow.decimals
  /-- The sums fit into 64 bits. -/
  room : (match d.kind with
      | .portfolio => d.portfolio.capital
      | .insurance => d.market.insurance
      | .buffer => d.market.buffer).toNat + d.amount.toNat < 2 ^ 64 ∧
    (d.kind.total d.dexNow).toNat + d.amount.toNat < 2 ^ 64 ∧ d.dexNow.vaultBalance.toNat + d.amount.toNat < 2 ^ 64

/-- 7. You can always pay in: into a portfolio at any time, and into a market until it is resolved. So you can always
    add money to a position that is short. -/
def DepositWorks : Prop := ∀ d : Call, Ready d → d.ok

/-- 8. The money stays complete. What the goal records grows by exactly the tokens that arrive in the vault, and nothing
    else that this program records changes. For every other dex nothing changes, if its own vault is locked. -/
def TheMoneyIsThere : Prop := ∀ d : Call, d.ok → d.funded → Live d.c d.metas →
  Balanced d.pid d.dex.key d.vault.key [d.goal.key] d.c d.after ∧
  ∀ dex vault, dex ≠ d.dex.key → vault ≠ d.vault.key → Locked d.c d.pid d.sg vault →
    Balanced d.pid dex vault [] d.c d.after

/-- `signed` succeeds, and `unsigned`, the same call without the signature, is refused. -/
def Shown (kind : Goal) (signed unsigned : Call) : Prop :=
  signed.kind = kind ∧ Ready signed ∧ signed.funded ∧ signed.sg = [signed.payer.key] ∧ signed.ok ∧
  unsigned.kind = kind ∧ unsigned.c = signed.c ∧ unsigned.pid = signed.pid ∧ unsigned.metas = signed.metas ∧
  unsigned.ix = signed.ix ∧ unsigned.sg = [] ∧ ¬ unsigned.ok

end Percolator.Core.Audit.Deposit

namespace Percolator.Core.Audit

/-- All eight sentences. -/
def DepositPromises : Prop :=
  Deposit.TokensArrive ∧ Deposit.GoalGetsIt ∧ Deposit.TheDexCounts ∧ Deposit.OnlyWithPermission ∧
  Deposit.NothingElseChanges ∧ Deposit.RefusalChangesNothing ∧ Deposit.DepositWorks ∧
  Deposit.TheMoneyIsThere

/-- For each kind one call that succeeds, and the same call without the signature, which is refused. -/
def DepositPromisesNV : Prop := ∃ pfl pfl' ins ins' buf buf',
  Deposit.Shown .portfolio pfl pfl' ∧ Deposit.Shown .insurance ins ins' ∧ Deposit.Shown .buffer buf buf'

end Percolator.Core.Audit
