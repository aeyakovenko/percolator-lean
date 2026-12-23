import Percolator.Reward.Audit.Records
import Percolator.Reward.Impl.Module
import LeanSVM.Verify.TokenWords
import LeanSVM.Verify.ConstructiveChainAuto
import LeanSVM.Verify.CpiPolicyNested

/-!
# Reward Op 2 `SubmitBid`

A bidder puts target tokens into the escrow of a reward, for its current epoch. The bidder's receipt later pays out
quote tokens. Accounts, exactly eight: config, epoch (writable), receipt (writable), bidder (signs), the bidder's
token account, escrow, target mint, token program (SPL Token). Data: `[2]`, then the amount (8 bytes).

THE RISK OF A BIDDER: a bid is final, there is no way to take it back. There is no minimum price, and every later
bid lowers what each token bid gets, up to the last slot. A bid can buy nothing: `b` tokens get
`floor(Q * b / (B + V))` of the pot `Q` (`B` all tokens bid, `V` the reserve bid), so 0 if `Q * b < B + V`, and they are
burned all the same.

NOT COVERED: a bid paid by a delegate of the source may work (promise 4), but no sentence says that it will.
-/
namespace Percolator.Reward.Audit.SubmitBid
open LeanSVM LeanSVM.Verify LeanSVM.Verify.ConstructiveChainAuto
open Percolator Percolator.RewardModule Percolator.Reward.Records

/-- One attempted SubmitBid: any chain, program id, signers, data and called program. Accounts may repeat.
    ASSUMED (`rules`): the rules that Solana enforces on every program, not trust in the called one.
    `after` is the chain right after this instruction. Not covered: a bid that another program makes for you, and what
    the rest of the transaction does. -/
structure Call where
  (c : Chain) (pid : Pubkey) (sg : List Pubkey) (ix : ByteArray) (cpi : VerifyCpiHandler)
  (config epoch receipt bidder source escrow mint token : TxAccMeta) (rest : List TxAccMeta)
  fits : AgaveTxBounds c (config :: epoch :: receipt :: bidder :: source :: escrow :: mint :: token :: rest) sg ix
  isBid : 0 < ix.size ∧ byteArrayRead ix 0 = 2
  rules : CpiPolicyNested pid cpi

namespace Call
variable (d : Call)
def metas : List TxAccMeta :=
  d.config :: d.epoch :: d.receipt :: d.bidder :: d.source :: d.escrow :: d.mint :: d.token :: d.rest
def ok : Prop := LeanSVM.Verify.HandlerContract.Contract.succeeded
  (Handlers.dispatch ACC_MEM_LO (serializeTxWithCpi d.c d.metas d.sg d.ix d.pid d.cpi)) = true
def after : Chain := executeChainIxWithCpi d.c d.pid Handlers.dispatch d.metas d.sg d.ix d.cpi
def sent : UInt64 := byteArrayReadU64 d.ix 1
def amount : Nat := d.sent.toNat
def cfgData : ByteArray := (d.c.acctOrEmpty d.config.key).data
def epochData (c : Chain) : ByteArray := (c.acctOrEmpty d.epoch.key).data
def receiptData (c : Chain) : ByteArray := (c.acctOrEmpty d.receipt.key).data
/-- The receipt has never been used. -/
def unused : Prop := bidMagic (d.receiptData d.c) = 0
/-- What the receipt has bid so far. -/
def bidSoFar : Nat := if bidMagic (d.receiptData d.c) = 0 then 0 else (bidAmount (d.receiptData d.c)).toNat
end Call

/-- Of the account `k`, which exists, only data bytes `lo` to `hi - 1` may change: not its length, owner or
    lamports. -/
def OnlyData (c c' : Chain) (k : Pubkey) (lo hi : Nat) : Prop := ∃ a data, c.accts k = some a ∧
  c'.accts k = some { a with data } ∧ data.size = a.data.size ∧
  ∀ i, i < lo ∨ hi ≤ i → byteArrayRead data i = byteArrayRead a.data i

/-- 1. A bid is in the name of the signer. The receipt belongs to this program and is that bidder's, for this reward
    and this epoch: it was already so, or it was unused and signed too. So nobody can add to, or take over, another
    bidder's receipt. -/
def InTheSignersName : Prop := ∀ d : Call, d.ok →
  d.bidder.key ∈ d.sg ∧ (d.c.acctOrEmpty d.receipt.key).owner = d.pid ∧
  let r := d.receiptData d.after
  bidMagic r = MAGIC_BID ∧ bidCfg r = d.config.key ∧ bidEpochAcc r = d.epoch.key ∧ bidBidder r = d.bidder.key ∧
  bidEpochId r = epEpochId (d.epochData d.c) ∧
  (d.unused → d.receipt.key ∈ d.sg) ∧
  (¬ d.unused → let old := d.receiptData d.c
    bidMagic old = MAGIC_BID ∧ bidCfg old = d.config.key ∧ bidEpochAcc old = d.epoch.key ∧
    bidBidder old = d.bidder.key ∧ bidEpochId old = epEpochId (d.epochData d.c))

/-- 2. A bid is taken only while it can still count: the config is a reward of this program, the epoch is that
    reward's and the one it names as current, it is not settled and its last slot has not come. -/
def OnlyWhileOpen : Prop := ∀ d : Call, d.ok →
  (d.c.acctOrEmpty d.config.key).owner = d.pid ∧ rewMagic d.cfgData = MAGIC_REWARD ∧
  (d.c.acctOrEmpty d.epoch.key).owner = d.pid ∧ epMagic (d.epochData d.c) = MAGIC_EPOCH ∧
  epCfg (d.epochData d.c) = d.config.key ∧ rewActiveEpochAcc d.cfgData = d.epoch.key ∧
  epSettled (d.epochData d.c) = 0 ∧ d.c.slot < epEndSlot (d.epochData d.c)

/-- 3. SPL Token moves exactly the amount, of this reward's target token, from the account that was passed into the
    reward's escrow. Of these two accounts only the balances change (and the allowance, if the source had a delegate,
    and as many lamports, for wrapped SOL): see `Transferred`. -/
def PaysTheEscrow : Prop := ∀ d : Call, d.ok →
  0 < d.amount ∧ d.escrow.key = rewTargetEscrow d.cfgData ∧ d.mint.key = rewTargetMint d.cfgData ∧
  d.token.key = rewTargetTokProg d.cfgData ∧ d.token.key = splTokenProgId ∧ d.source.key ≠ d.escrow.key ∧
  Transferred d.c d.after d.mint.key d.source.key d.escrow.key d.bidder.key d.sent

/-- 4. The bid is paid with the bidder's own tokens: the bidder owns the source, or is its delegate for at least the
    amount. -/
def PaysWithTheBiddersTokens : Prop := ∀ d : Call, d.ok →
  let a := d.c.acctOrEmpty d.source.key
  a.splOwner = d.bidder.key ∨
    (a.splDelegateOpt = 1 ∧ a.splDelegateKey = d.bidder.key ∧ d.amount ≤ a.splAllowance.toNat)

/-- 5. The receipt and the epoch both count exactly the amount more, without overflow, and nothing else in them
    changes. A first bid also fills in the receipt. -/
def CountedOnce : Prop := ∀ d : Call, d.ok →
  (bidAmount (d.receiptData d.after)).toNat = d.bidSoFar + d.amount ∧
  (epTotalBids (d.epochData d.after)).toNat = (epTotalBids (d.epochData d.c)).toNat + d.amount ∧
  (epTotalBids (d.epochData d.after)).toNat + (epVirtBids (d.epochData d.c)).toNat < 2 ^ 64 ∧
  OnlyData d.c d.after d.epoch.key EpochOff.totalBids.toNat (EpochOff.totalBids.toNat + 8) ∧
  OnlyData d.c d.after d.receipt.key (if bidMagic (d.receiptData d.c) = 0 then 0 else BidOff.amount.toNat)
    BidOff.size.toNat

/-- 6. No account changes other than the epoch, the receipt, the source and the escrow. -/
def NothingElseChanges : Prop := ∀ d : Call, d.ok →
  ∀ k, k ∉ [d.epoch.key, d.receipt.key, d.source.key, d.escrow.key] →
    (∀ a, d.c.accts k = some a → d.after.accts k = some a) ∧ d.after.acctOrEmpty k = d.c.acctOrEmpty k

/-- 7. A refused bid changes nothing. -/
def RefusalChangesNothing : Prop := ∀ d : Call, ¬ d.ok → d.after.accts = d.c.accts

/-- 8. A bid has exactly eight accounts and at least nine bytes of data, so `Call` covers every bid. -/
def NothingLeftOut : Prop := ∀ d : Call, d.ok → d.rest = [] ∧ 9 ≤ d.ix.size

/-- What a bidder needs. NARROWER than what the program accepts: here the bidder owns the source (is not only a
    delegate), and neither the source nor the escrow is wrapped SOL. The source may have a delegate. -/
structure Ready (d : Call) : Prop where
  noMore : d.rest = []
  data : 9 ≤ d.ix.size ∧ 0 < d.amount
  signed : d.bidder.key ∈ d.sg
  writable : ∀ k ∈ [d.epoch.key, d.receipt.key, d.source.key, d.escrow.key], metaIsWritable d.metas k = true
  distinct : (d.metas.map TxAccMeta.key).Nodup
  funded : ∀ k ∈ [d.config.key, d.epoch.key, d.receipt.key, d.escrow.key], (d.c.acctOrEmpty k).lamports ≠ 0
  config : (d.c.acctOrEmpty d.config.key).owner = d.pid ∧ d.cfgData.size = RewOff.size.toNat ∧
    rewMagic d.cfgData = MAGIC_REWARD
  epoch : (d.c.acctOrEmpty d.epoch.key).owner = d.pid ∧ (d.epochData d.c).size = EpochOff.size.toNat ∧
    epMagic (d.epochData d.c) = MAGIC_EPOCH ∧ epCfg (d.epochData d.c) = d.config.key
  openNow : rewActiveEpochAcc d.cfgData = d.epoch.key ∧ epSettled (d.epochData d.c) = 0 ∧
    d.c.slot < epEndSlot (d.epochData d.c)
  accounts : d.escrow.key = rewTargetEscrow d.cfgData ∧ d.mint.key = rewTargetMint d.cfgData ∧
    d.token.key = rewTargetTokProg d.cfgData ∧ d.token.key = splTokenProgId
  bidderSize : (d.c.acctOrEmpty d.bidder.key).data.size ≤ MAX_ACCOUNT_DATA_LEN.toNat
  room : (epTotalBids (d.epochData d.c)).toNat + d.amount + (epVirtBids (d.epochData d.c)).toNat < 2 ^ 64 ∧
    d.bidSoFar + d.amount < 2 ^ 64
  receipt : (d.c.acctOrEmpty d.receipt.key).owner = d.pid ∧ (d.receiptData d.c).size = BidOff.size.toNat ∧
    (d.unused → d.receipt.key ∈ d.sg) ∧
    (¬ d.unused → let r := d.receiptData d.c
      bidMagic r = MAGIC_BID ∧ bidCfg r = d.config.key ∧ bidEpochAcc r = d.epoch.key ∧ bidBidder r = d.bidder.key ∧
      bidEpochId r = epEpochId (d.epochData d.c))
  /-- SPL Token's conditions for this payment: both token accounts are of this mint, not frozen, enough tokens. -/
  transfer : SplTransferFacts (d.c.acctOrEmpty d.source.key) (d.c.acctOrEmpty d.mint.key)
    (d.c.acctOrEmpty d.escrow.key) d.mint.key d.bidder.key (byteArrayReadU64 d.ix 1)
    (byteArrayRead d.cfgData RewOff.targetDecimals.toNat)

/-- 9. A bidder who is ready is never refused: no other person has to agree. -/
def BidWorks : Prop := ∀ d : Call, Ready d → d.ok

/-- For each of a first bid and a second bid on the same receipt there is a call that works, and the same call without
    the bidder's signature is refused. -/
def Shown (signed unsigned : Call) : Prop :=
  Ready signed ∧ signed.ok ∧ unsigned.c = signed.c ∧ unsigned.pid = signed.pid ∧ unsigned.metas = signed.metas ∧
  unsigned.ix = signed.ix ∧ signed.bidder.key ∉ unsigned.sg ∧ ¬ unsigned.ok

def Promises : Prop :=
  InTheSignersName ∧ OnlyWhileOpen ∧ PaysTheEscrow ∧ PaysWithTheBiddersTokens ∧ CountedOnce ∧ NothingElseChanges ∧
  RefusalChangesNothing ∧ NothingLeftOut ∧ BidWorks

def PromisesNV : Prop :=
  (∃ s u : Call, Shown s u ∧ s.unused) ∧ ∃ s u : Call, Shown s u ∧ ¬ s.unused

end Percolator.Reward.Audit.SubmitBid
