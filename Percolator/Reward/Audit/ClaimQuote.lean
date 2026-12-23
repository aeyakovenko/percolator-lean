import Percolator.Reward.Impl.Module
import Percolator.Reward.Audit.Records
import LeanSVM.Verify.TransactionStepCpi
import LeanSVM.Verify.TransactionHandlerTransfer
import LeanSVM.Verify.TokenWords

/-!
# Percolator.Reward.Audit.ClaimQuote

Op 4 `ClaimQuote`: after an epoch is settled, a bidder takes the quote their bid `b` bought: `floor(Q * b / (B + V))`,
where `Q` is the pot, `B` all the tokens bid and `V` the reserve bid. The receipt is closed, so it is paid once. The
bidder gets its lamports back.

Rounding: a small bid can buy nothing. The dust that rounding leaves stays in `pendingClaims` and in the quote vault, at
most one quote atom per receipt.

Two things that a claim relies on are sentences over all instructions of this program, not about `ClaimQuote`: per
epoch, the open receipts' bids add up to at most `B`; and the quote vault holds at least the rollover, the open pot and
`pendingClaims`. With both, a claim that meets sentence 1 can be paid (to be proved).
-/
namespace Percolator.Reward.Audit.ClaimQuote
open LeanSVM LeanSVM.Verify LeanSVM.Verify.ConstructiveChainAuto
open Percolator.RewardModule Percolator.Reward.Handlers Percolator.Reward.Records

/-- One `ClaimQuote`: an instruction of this program with its opcode, and what the chain holds. -/
structure Call where
  c : Chain
  pid : Pubkey
  sg : List Pubkey
  ix : ByteArray
  cpi : VerifyCpiHandler
  config : TxAccMeta
  epoch : TxAccMeta
  receipt : TxAccMeta
  bidder : TxAccMeta
  authority : TxAccMeta
  vault : TxAccMeta
  bidderTok : TxAccMeta
  quoteMint : TxAccMeta
  token : TxAccMeta
  rest : List TxAccMeta
  fits : AgaveTxBounds c (config :: epoch :: receipt :: bidder :: authority :: vault :: bidderTok :: quoteMint ::
    token :: rest) sg ix
  isClaim : 0 < ix.size ∧ byteArrayRead ix 0 = 4
  rules : CpiPolicyNested pid cpi

namespace Call
variable (d : Call)
def metas : List TxAccMeta :=
  d.config :: d.epoch :: d.receipt :: d.bidder :: d.authority :: d.vault :: d.bidderTok :: d.quoteMint :: d.token ::
    d.rest
def run : SvmStep Unit := Handlers.dispatch ACC_MEM_LO (serializeTxWithCpi d.c d.metas d.sg d.ix d.pid d.cpi)
def ok : Prop := LeanSVM.Verify.HandlerContract.Contract.succeeded d.run = true
def after : Chain := executeChainIxWithCpi d.c d.pid Handlers.dispatch d.metas d.sg d.ix d.cpi
/-- The calls that a successful run made. -/
def calls : List CpiCall := match d.run with
  | .ok _ s => s.cpiCalls
  | .err _ _ => []
def cfgData (c : Chain) : ByteArray := (c.acctOrEmpty d.config.key).data
def epochData : ByteArray := (d.c.acctOrEmpty d.epoch.key).data
def receiptData (c : Chain) : ByteArray := (c.acctOrEmpty d.receipt.key).data
/-- The receipt's share. -/
def share : Nat :=
  (epQuotePot d.epochData).toNat * (bidAmount (d.receiptData d.c)).toNat /
    ((epTotalBids d.epochData).toNat + (epVirtBids d.epochData).toNat)
/-- What is paid: the share, or nothing in an epoch that records no bids. -/
def pay : Nat := if epTotalBids d.epochData = 0 then 0 else d.share
end Call

/-- 1. Only the bidder, and only their own receipt: they sign; the receipt is this program's, names this reward, this
    epoch, its number and this bidder; the epoch is this reward's and is settled. The quote comes from the reward's own
    vault, and goes to a different account. -/
def OnlyTheBidder : Prop := ∀ d : Call, d.ok →
  let cfg := d.cfgData d.c
  let e := d.epochData
  let r := d.receiptData d.c
  d.bidder.key ∈ d.sg ∧
  (d.c.acctOrEmpty d.config.key).owner = d.pid ∧ rewMagic cfg = MAGIC_REWARD ∧
  (d.c.acctOrEmpty d.epoch.key).owner = d.pid ∧ epMagic e = MAGIC_EPOCH ∧ epCfg e = d.config.key ∧
  epSettled e = 1 ∧
  (d.c.acctOrEmpty d.receipt.key).owner = d.pid ∧ bidMagic r = MAGIC_BID ∧ bidCfg r = d.config.key ∧
  bidEpochAcc r = d.epoch.key ∧ bidBidder r = d.bidder.key ∧ bidEpochId r = epEpochId e ∧
  d.vault.key = rewQuoteVault cfg ∧ d.quoteMint.key = rewQuoteMint cfg ∧ d.bidderTok.key ≠ d.vault.key

/-- 2. If the share is not zero, the instruction makes exactly one call: SPL Token's `TransferChecked` of the share from
    the vault to the bidder's token account, signed by the reward authority. Otherwise it makes no call. -/
def PaysTheShare : Prop := ∀ d : Call, d.ok →
  if d.pay = 0 then d.calls = []
  else (∃ made, d.calls = [made] ∧ made.Is d.token.key
      [(d.vault.key, true, false), (d.quoteMint.key, false, false), (d.bidderTok.key, true, false),
        (d.authority.key, false, true)]
      (CallRecord.transferCheckedData (UInt64.ofNat d.pay)
        (byteArrayRead (d.cfgData d.c) RewOff.quoteDecimals.toNat))) ∧
    d.token.key = splTokenProgId ∧
    Transferred d.c d.after d.quoteMint.key d.vault.key d.bidderTok.key d.authority.key (UInt64.ofNat d.pay)

/-- 3. What the reward still owes falls by exactly what is paid, and nothing else in the config changes: it keeps its
    lamports, owner and size. -/
def OwesLess : Prop := ∀ d : Call, d.ok →
  (rewPending (d.cfgData d.after)).toNat + d.pay = (rewPending (d.cfgData d.c)).toNat ∧
  d.after.acctOrEmpty d.config.key = { d.c.acctOrEmpty d.config.key with data := d.cfgData d.after } ∧
  (d.cfgData d.after).size = (d.cfgData d.c).size ∧
  ∀ i, i < RewOff.pendingClaims.toNat ∨ RewOff.pendingClaims.toNat + 8 ≤ i →
    byteArrayRead (d.cfgData d.after) i = byteArrayRead (d.cfgData d.c) i

/-- 4. The receipt is closed: right after the instruction its address holds nothing (no lamports, no data, owned by the
    System program), and the bidder has got exactly the lamports it held. Apart from lamports the bidder's account is
    unchanged. -/
def ClosesTheReceipt : Prop := ∀ d : Call, d.ok →
  let gone := d.after.acctOrEmpty d.receipt.key
  let before := d.c.acctOrEmpty d.bidder.key
  let now := d.after.acctOrEmpty d.bidder.key
  gone.lamports = 0 ∧ gone.data.size = 0 ∧ gone.owner = systemProgId ∧
  now.lamports.toNat = before.lamports.toNat + (d.c.acctOrEmpty d.receipt.key).lamports.toNat ∧
  now = { before with lamports := now.lamports }

/-- 5. No account changes other than the config, the receipt, the bidder's (lamports, sentence 4) and, when something is
    paid, the vault and the bidder's token account. The epoch record stays as it is. -/
def NothingElseChanges : Prop := ∀ d : Call, d.ok →
  ∀ k, k ≠ d.config.key → k ≠ d.receipt.key → k ≠ d.bidder.key → (d.pay ≠ 0 → k ≠ d.vault.key ∧ k ≠ d.bidderTok.key) →
    d.after.acctOrEmpty k = d.c.acctOrEmpty k

/-- 6. A refused `ClaimQuote` changes nothing. -/
def RefusalChangesNothing : Prop := ∀ d : Call, ¬ d.ok → d.after.accts = d.c.accts

def Promises : Prop :=
  OnlyTheBidder ∧ PaysTheShare ∧ OwesLess ∧ ClosesTheReceipt ∧ NothingElseChanges ∧ RefusalChangesNothing

end Percolator.Reward.Audit.ClaimQuote
