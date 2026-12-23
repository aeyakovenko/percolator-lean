import Percolator.Core.Audit.Money
import Percolator.Core.Audit.Positions
import Percolator.Core.Audit.Pots

/-!
# Core Op 9 `WithdrawInsurance` and Op 25 `WithdrawBuffer`, without totals in the dex (#386)

Each market has two pots, the insurance and the buffer. Both instructions do the same, each with its own pot.
Accounts: dex, market, key holder (signs), receiving token account, mint, vault, token program.
Data: the op, then the amount (8 bytes). The dex is only read, so it need not be writable.

THE KEY HOLDER CAN TAKE THE WHOLE POT AT ANY TIME, also while positions are open and in every state of the market. A
trader must not count on a pot that has a key.

Token-2022 is refused (`TokenProgramAllowed`).
-/
namespace Percolator.Core.Audit.PotPayout
open LeanSVM LeanSVM.Verify LeanSVM.Verify.ConstructiveChainAuto Percolator Percolator.Core
open Percolator.Core.Audit.Pots (Pot)

/-- The one condition that refuses Token-2022: the token program is SPL Token. -/
abbrev TokenProgramAllowed (program : Pubkey) : Prop := program = splTokenProgId

/-- One attempted withdrawal from a pot: any chain, program id, signers and data. Accounts may repeat. The token
    program is SPL Token. -/
structure Call where
  (pot : Pot) (c : Chain) (pid : Pubkey) (sg : List Pubkey) (ix : ByteArray)
  (dex mkt auth destTok mint vault tokProg : TxAccMeta) (rest : List TxAccMeta)
  fits : AgaveTxBounds c (dex :: mkt :: auth :: destTok :: mint :: vault :: tokProg :: rest) sg ix
  isWithdraw : 0 < ix.size ∧ byteArrayRead ix 0 = pot.op

namespace Call
variable (d : Call)
def metas : List TxAccMeta :=
  d.dex :: d.mkt :: d.auth :: d.destTok :: d.mint :: d.vault :: d.tokProg :: d.rest
def ok : Prop := coreOk d.c d.pid d.metas d.sg d.ix = true
def after : Chain := runCore d.c d.pid d.metas d.sg d.ix
def amount : UInt64 := byteArrayReadU64 d.ix 1
def market := marketRec d.c d.mkt.key
def dexNow := dexRec d.c d.dex.key
/-- The three accounts that change hold lamports, also after wrapped SOL is paid. Wrapped SOL goes only to wrapped
    SOL. -/
def funded : Prop :=
  (∀ k ∈ [d.mkt.key, d.destTok.key, d.vault.key], (d.c.acctOrEmpty k).lamports ≠ 0) ∧
  ((d.c.acctOrEmpty d.vault.key).splIsNative ≠ 0 →
    tokens d.c d.vault.key < (d.c.acctOrEmpty d.vault.key).lamports.toNat) ∧
  ((d.c.acctOrEmpty d.destTok.key).splIsNative ≠ 0 → (d.c.acctOrEmpty d.vault.key).splIsNative ≠ 0)
end Call

/-- 1. Only the key that the market names for this pot can take from it, and it must sign. If the market names
    nobody (the zero key), nobody can. -/
def OnlyTheNamedKey : Prop := ∀ d : Call, d.ok →
  d.pot.key d.market = d.auth.key ∧ d.auth.key ∈ d.sg ∧ d.pot.key d.market ≠ Pubkey.zero

/-- 2. Exactly the amount asked for leaves the vault of the dex and arrives, in the token of the dex. The program that
    moves it is the real SPL Token. The receiving account need not be yours, so check it before you sign. -/
def TokensArrive : Prop := ∀ d : Call, d.ok → 0 < d.amount ∧
  d.vault.key = d.dexNow.vaultPda ∧ d.mint.key = d.dexNow.quoteMint ∧
  TokenProgramAllowed d.tokProg.key ∧ (d.c.acctOrEmpty d.mint.key).owner = splTokenProgId ∧
  (∀ k ∈ [d.vault.key, d.destTok.key], IsTokenAccount d.c d.dexNow.quoteMint k) ∧
  (d.funded → tokens d.after d.destTok.key = tokens d.c d.destTok.key + d.amount.toNat ∧
    tokens d.after d.vault.key + d.amount.toNat = tokens d.c d.vault.key)

/-- 3. This one pot of this one market pays all of it, and it cannot pay more than it holds. In the market nothing else
    changes: no other money, no price, no position count, not the status. Market and dex are real and belong
    together. -/
def OnlyThisPotPays : Prop := ∀ d : Call, d.ok →
  IsDex d.c d.pid d.dex.key ∧ IsMarket d.c d.pid d.dex.key d.mkt.key ∧ d.amount ≤ d.pot.held d.market ∧
  (d.funded → marketRec d.after d.mkt.key = d.pot.takeMarket d.market d.amount)

/-- 4. No other account changes, except that a writable account without lamports is removed. So no portfolio and not
    the dex. The three that change must be writable. Of the market only the data changes, not its size. Of the receiving
    token account and the vault only the balance changes. If somebody has an allowance over the vault, that may change
    too (bytes 72 to 128). -/
def NothingElseChanges : Prop := ∀ d : Call, d.ok →
  (∀ k, k ∉ [d.mkt.key, d.destTok.key, d.vault.key] → d.after.accts k = d.c.accts k ∨
    (metaIsWritable d.metas k = true ∧ (d.c.acctOrEmpty k).lamports = 0 ∧ d.after.accts k = none)) ∧
  (∀ k ∈ [d.mkt.key, d.destTok.key, d.vault.key], metaIsWritable d.metas k = true) ∧
  (d.funded →
    (d.after.acctOrEmpty d.mkt.key).owner = d.pid ∧
    (d.after.acctOrEmpty d.mkt.key).lamports = (d.c.acctOrEmpty d.mkt.key).lamports ∧
    (d.after.acctOrEmpty d.mkt.key).data.size = (d.c.acctOrEmpty d.mkt.key).data.size ∧
    OnlyBalance (d.c.acctOrEmpty d.destTok.key) (d.after.acctOrEmpty d.destTok.key) ∧
    OnlyBytes 64 129 (d.c.acctOrEmpty d.vault.key) (d.after.acctOrEmpty d.vault.key) ∧
    ((d.c.acctOrEmpty d.vault.key).splDelegateOpt = 0 →
      OnlyBalance (d.c.acctOrEmpty d.vault.key) (d.after.acctOrEmpty d.vault.key)))

/-- 5. The money stays complete. What the market records goes down by exactly the tokens that leave the vault, and
    nothing else that this program records changes. For every other dex nothing changes, if its own vault is locked and
    is not the receiving account (then it only gets more tokens). -/
def TheMoneyIsThere : Prop := ∀ d : Call, d.ok → d.funded → Live d.c d.metas →
  Balanced d.pid d.dex.key d.vault.key [d.mkt.key] d.c d.after ∧
  ∀ dex vault, dex ≠ d.dex.key → vault ≠ d.vault.key → Locked d.c d.pid d.sg vault → vault ≠ d.destTok.key →
    Balanced d.pid dex vault [] d.c d.after

/-- 6. What is always true in a dex (`Sane`) stays true. -/
def StaysSane : Prop := ∀ (d : Call) (dex : Pubkey), d.ok → d.funded → Positions.Sane d.c d.pid dex →
  Positions.Sane d.after d.pid dex

/-- 7. A refused withdrawal changes nothing. With fewer than the seven accounts it is always refused. -/
def RefusalChangesNothing : Prop := (∀ d : Call, ¬ d.ok → d.after.accts = d.c.accts) ∧
  ∀ (pot : Pot) c pid ms sg ix, AgaveTxBounds c ms sg ix → 0 < ix.size → byteArrayRead ix 0 = pot.op →
    ms.length < 7 → coreOk c pid ms sg ix = false

/-- What the key holder needs. Nothing here speaks of open positions, of the price or of the state of the market. -/
structure Ready (d : Call) : Prop where
  genuine : IsDex d.c d.pid d.dex.key ∧ IsMarket d.c d.pid d.dex.key d.mkt.key
  dexTokens : d.vault.key = d.dexNow.vaultPda ∧ d.mint.key = d.dexNow.quoteMint ∧ TokenProgramAllowed d.tokProg.key
  yours : d.pot.key d.market = d.auth.key ∧ d.auth.key ∈ d.sg ∧ d.auth.key ≠ Pubkey.zero
  data : 9 ≤ d.ix.size ∧ 0 < d.amount
  distinct : ((d.metas.take 7).map TxAccMeta.key).Nodup
  /-- An account with data holds lamports, as always on Solana. -/
  alive : ∀ m ∈ d.metas, (d.c.acctOrEmpty m.key).data.size ≠ 0 → (d.c.acctOrEmpty m.key).lamports ≠ 0
  writable : ∀ k ∈ [d.mkt.key, d.destTok.key, d.vault.key], metaIsWritable d.metas k = true
  there : d.amount ≤ d.pot.held d.market
  /-- The usual conditions of SPL Token for this payment (accounts of this mint, not frozen, enough tokens). That the
      vault holds enough is `TheMoneyIsThere`, kept by every instruction. -/
  transfer : SplTransferFacts (d.c.acctOrEmpty d.vault.key) (d.c.acctOrEmpty d.mint.key)
    (d.c.acctOrEmpty d.destTok.key) d.mint.key d.vault.key d.amount d.dexNow.decimals
  vaultAddress : ConcreteIsOffCurvePda d.vault.key ∧
    pdaDerive (pda3SeedsBytes TAG_DEX_VAULT d.dex.key d.dexNow.vaultBump) (pubkeyToBytes d.pid) =
      pubkeyToBytes d.vault.key

/-- 8. The key holder is paid whenever the amount is in the pot. -/
def PayoutWorks : Prop := ∀ d : Call, Ready d → d.ok

/-- `signed` succeeds, and `unsigned`, the same call without the signature, is refused. -/
def Shown (pot : Pot) (signed unsigned : Call) : Prop :=
  signed.pot = pot ∧ Ready signed ∧ signed.funded ∧ Live signed.c signed.metas ∧ signed.sg = [signed.auth.key] ∧
  signed.ok ∧ unsigned.pot = pot ∧ unsigned.c = signed.c ∧ unsigned.pid = signed.pid ∧
  unsigned.metas = signed.metas ∧ unsigned.ix = signed.ix ∧ unsigned.sg = [] ∧ ¬ unsigned.ok

def Promises : Prop :=
  OnlyTheNamedKey ∧ TokensArrive ∧ OnlyThisPotPays ∧ NothingElseChanges ∧ TheMoneyIsThere ∧ StaysSane ∧
  RefusalChangesNothing ∧ PayoutWorks

/-- For each pot one call that succeeds, and the same call without the signature, which is refused. -/
def PromisesNV : Prop := ∃ ins ins' buf buf', Shown .insurance ins ins' ∧ Shown .buffer buf buf'

end Percolator.Core.Audit.PotPayout
