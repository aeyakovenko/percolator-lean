import Percolator.Core.Audit.BufferAndIns

/-!
# Core Op 9 `WithdrawInsurance` and Op 25 `WithdrawBuffer`

Each market has two pots, the insurance and the buffer. Both instructions do the same, each with its own pot.
Accounts: dex, market, key holder (signs), receiving token account, mint, vault, token program.
Data: the op, then the amount (8 bytes).
-/
namespace Percolator.Core.Audit.Pots
open LeanSVM LeanSVM.Svm.DeclExt LeanSVM.Verify LeanSVM.Verify.ConstructiveChainAuto LeanSVM.Verify.HandlerContract
open LeanSVM.Verify.VerifiedCpiHandler LeanSVM.Verify.DslSplForward LeanSVM.Verify.DslCpiEffect
open Percolator Percolator.Core Percolator.Core.Impl

inductive Pot where
  | insurance | buffer

namespace Pot
def op : Pot → UInt8
  | insurance => IxOp.withdrawInsurance
  | buffer => IxOp.withdrawBuffer
/-- The key that was chosen when the market was created. -/
def key : Pot → Market → Pubkey
  | insurance, m => m.insuranceAuth
  | buffer, m => m.bufferAuth
def held : Pot → Market → UInt64
  | insurance, m => m.insurance
  | buffer, m => m.buffer
/-- The sum of this pot over all markets, as the dex records it. -/
def total : Pot → Dex → UInt64
  | insurance, x => x.totalInsurance
  | buffer, x => x.totalBuffer
def takeMarket : Pot → Market → UInt64 → Market
  | insurance, m, a => { m with insurance := m.insurance - a }
  | buffer, m, a => { m with buffer := m.buffer - a }
def takeDex : Pot → Dex → UInt64 → Dex
  | insurance, x, a => { x with totalInsurance := x.totalInsurance - a, vaultBalance := x.vaultBalance - a }
  | buffer, x, a => { x with totalBuffer := x.totalBuffer - a, vaultBalance := x.vaultBalance - a }
end Pot

/-- One attempted withdrawal from a pot: any chain, program id, signers and data. Accounts may repeat. The token
    program is SPL Token. For Token-2022 see `PotsExact.lean`. -/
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
def market : Market := marketRec d.c d.mkt.key
def dexNow : Dex := dexRec d.c d.dex.key
/-- The four accounts that change hold lamports. A vault for wrapped SOL holds more lamports than tokens (its rent). -/
def funded : Prop :=
  (∀ k ∈ [d.dex.key, d.mkt.key, d.destTok.key, d.vault.key], (d.c.acctOrEmpty k).lamports ≠ 0) ∧
  ((d.c.acctOrEmpty d.vault.key).splIsNative ≠ 0 →
    tokens d.c d.vault.key < (d.c.acctOrEmpty d.vault.key).lamports.toNat)
end Call

/-- 1. Only the key that the market names for this pot can take from it, and it must sign. If the market names
    nobody (the zero key), nobody can. -/
def OnlyTheNamedKey : Prop := ∀ d : Call, d.ok →
  d.pot.key d.market = d.auth.key ∧ d.auth.key ∈ d.sg ∧ d.pot.key d.market ≠ Pubkey.zero

/-- 2. Exactly the amount asked for leaves the vault of the dex and arrives, in the token of the dex. The program that
    moves it is the real SPL Token. -/
def TokensArrive : Prop := ∀ d : Call, d.ok →
  d.vault.key = d.dexNow.vaultPda ∧ d.mint.key = d.dexNow.quoteMint ∧
  d.tokProg.key = splTokenProgId ∧ (d.c.acctOrEmpty d.mint.key).owner = splTokenProgId ∧
  (∀ k ∈ [d.vault.key, d.destTok.key], IsTokenAccount d.c d.dexNow.quoteMint k) ∧
  (d.funded → tokens d.after d.destTok.key = tokens d.c d.destTok.key + d.amount.toNat ∧
    tokens d.after d.vault.key + d.amount.toNat = tokens d.c d.vault.key)

/-- 3. This one pot pays all of it, and it cannot pay more than it holds. In the market nothing else changes, and in
    the dex only its sum of these pots and its vault balance. Market and dex are real and belong together. -/
def OnlyThisPotPays : Prop := ∀ d : Call, d.ok →
  IsDex d.c d.pid d.dex.key ∧ IsMarket d.c d.pid d.dex.key d.mkt.key ∧
  0 < d.amount ∧ d.amount ≤ d.pot.held d.market ∧ d.amount ≤ d.pot.total d.dexNow ∧
  d.amount ≤ d.dexNow.vaultBalance ∧
  (d.funded → marketRec d.after d.mkt.key = d.pot.takeMarket d.market d.amount ∧
    dexRec d.after d.dex.key = d.pot.takeDex d.dexNow d.amount)

/-- 4. No trader pays: no portfolio changes, so nobody's free capital, locked margin or position does, and the dex
    records the same capital for all of them together. -/
def NoTraderPays : Prop := ∀ d : Call, d.ok →
  (∀ dex k, IsPortfolio d.c d.pid dex k → (d.c.acctOrEmpty k).lamports ≠ 0 → d.after.accts k = d.c.accts k) ∧
  (d.funded → (dexRec d.after d.dex.key).totalCapital = d.dexNow.totalCapital)

/-- 5. No other account changes, except that a writable account without lamports is removed. The four that change must
    be writable. Of the market and the dex only the data changes. Of the receiving token account and the vault only
    the balance changes. If somebody has an allowance over the vault, that may change too (bytes 72 to 128). -/
def NothingElseChanges : Prop := ∀ d : Call, d.ok →
  (∀ k, k ∉ [d.mkt.key, d.dex.key, d.destTok.key, d.vault.key] → d.after.accts k = d.c.accts k ∨
    (metaIsWritable d.metas k = true ∧ (d.c.acctOrEmpty k).lamports = 0 ∧ d.after.accts k = none)) ∧
  (∀ k ∈ [d.mkt.key, d.dex.key, d.destTok.key, d.vault.key], metaIsWritable d.metas k = true) ∧
  (d.funded →
    (∀ k ∈ [d.mkt.key, d.dex.key], (d.after.acctOrEmpty k).owner = d.pid ∧
      (d.after.acctOrEmpty k).lamports = (d.c.acctOrEmpty k).lamports) ∧
    OnlyBalance (d.c.acctOrEmpty d.destTok.key) (d.after.acctOrEmpty d.destTok.key) ∧
    OnlyBytes 64 129 (d.c.acctOrEmpty d.vault.key) (d.after.acctOrEmpty d.vault.key) ∧
    ((d.c.acctOrEmpty d.vault.key).splDelegateOpt = 0 →
      OnlyBalance (d.c.acctOrEmpty d.vault.key) (d.after.acctOrEmpty d.vault.key)))

/-- 6. A refused withdrawal changes nothing. With fewer than the seven accounts it is always refused. -/
def RefusalChangesNothing : Prop := (∀ d : Call, ¬ d.ok → d.after.accts = d.c.accts) ∧
  ∀ (pot : Pot) c pid ms sg ix, AgaveTxBounds c ms sg ix → 0 < ix.size → byteArrayRead ix 0 = pot.op →
    ms.length < 7 → coreOk c pid ms sg ix = false

/-- What the key holder needs. Nothing here speaks of open positions, of the price or of the state of the market. -/
structure Ready (d : Call) : Prop where
  genuine : IsDex d.c d.pid d.dex.key ∧ IsMarket d.c d.pid d.dex.key d.mkt.key
  dexTokens : d.vault.key = d.dexNow.vaultPda ∧ d.mint.key = d.dexNow.quoteMint ∧ d.tokProg.key = splTokenProgId
  yours : d.pot.key d.market = d.auth.key ∧ d.auth.key ∈ d.sg ∧ d.auth.key ≠ Pubkey.zero
  data : 9 ≤ d.ix.size ∧ 0 < d.amount
  distinct : ((d.metas.take 7).map TxAccMeta.key).Nodup
  writable : ∀ k ∈ [d.dex.key, d.mkt.key, d.destTok.key, d.vault.key], metaIsWritable d.metas k = true
  there : d.amount ≤ d.pot.held d.market
  booked : d.amount ≤ d.pot.total d.dexNow ∧ d.amount ≤ d.dexNow.vaultBalance
  /-- The usual conditions of SPL Token for this payment (accounts of this mint, not frozen, enough tokens). -/
  transfer : SplTransferFacts (d.c.acctOrEmpty d.vault.key) (d.c.acctOrEmpty d.mint.key)
    (d.c.acctOrEmpty d.destTok.key) d.mint.key d.vault.key d.amount d.dexNow.decimals
  vaultAddress : ConcreteIsOffCurvePda d.vault.key ∧
    pdaDerive (pda3SeedsBytes TAG_DEX_VAULT d.dex.key d.dexNow.vaultBump) (pubkeyToBytes d.pid) =
      pubkeyToBytes d.vault.key

/-- 7. The key holder is paid whenever the amount is in the pot, also while positions are open. So a trader must not
    count on a pot that has a key. Without a buffer, the next bankrupt position that is closed puts the market into
    wind-down. -/
def PayoutWorks : Prop := ∀ d : Call, Ready d → d.ok

-- The exact statements about the payment, also in Token-2022, are in `PotsExact.lean`.

/-- `signed` succeeds, and `unsigned`, the same call without the signature, is refused. -/
def Shown (pot : Pot) (signed unsigned : Call) : Prop :=
  signed.pot = pot ∧ Ready signed ∧ signed.funded ∧ signed.sg = [signed.auth.key] ∧ signed.ok ∧
  unsigned.pot = pot ∧ unsigned.c = signed.c ∧ unsigned.pid = signed.pid ∧ unsigned.metas = signed.metas ∧
  unsigned.ix = signed.ix ∧ unsigned.sg = [] ∧ ¬ unsigned.ok

end Percolator.Core.Audit.Pots

namespace Percolator.Core.Audit

/-- All seven sentences. -/
def PotsPromises : Prop :=
  Pots.OnlyTheNamedKey ∧ Pots.TokensArrive ∧ Pots.OnlyThisPotPays ∧ Pots.NoTraderPays ∧
  Pots.NothingElseChanges ∧ Pots.RefusalChangesNothing ∧ Pots.PayoutWorks

/-- For each pot one call that succeeds, and the same call without the signature, which is refused. -/
def PotsPromisesNV : Prop := ∃ ins ins' buf buf',
  Pots.Shown .insurance ins ins' ∧ Pots.Shown .buffer buf buf'

end Percolator.Core.Audit
