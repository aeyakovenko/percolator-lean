import Percolator.Reward.Impl.Module
import Percolator.Reward.Records
import LeanSVM.Verify.TransactionHandlerTransfer
import LeanSVM.Verify.TokenWords
import LeanSVM.Verify.PromiseSyntax

/-!
# Percolator.Reward.Audit.SubmitBid

Op 2 `SubmitBid`: a bidder puts target tokens into the escrow of a reward, for its current epoch. The bidder's receipt
later pays out quote tokens.

Accounts, exactly these: config, epoch, receipt, bidder (signs), bidder's token account, escrow, target mint, token
program. Data: `[2]`, then the amount (8 bytes). Further bytes are ignored.

A BID CANNOT BE TAKEN BACK. There is no minimum price, and every later bid lowers what each token bid gets, up to the
last slot. A bid can buy nothing: `b` tokens get `floor(Q * b / (B + V))` of the pot `Q` (`B` all tokens bid, `V` the
reserve bid), so 0 if `Q * b < B + V`, and they are burned all the same.

There is one predicate `Allowed`: every successful call meets it (1), and a call that meets it succeeds if the
instruction grants what the payment needs and the token accounts are ready (2). Then what the call does. A refused call
changes nothing: the runtime ensures it.

NOT COVERED: a bid paid by a delegate of the source may work, but no sentence says that it will; a bid that another
program makes for you; what the rest of the transaction does.
-/
set_option autoImplicit false

namespace Percolator.Reward.Audit.SubmitBid
open LeanSVM LeanSVM.Verify LeanSVM.Verify.ConstructiveChainAuto
open Percolator.RewardModule Percolator.Reward.Handlers

svm_call Call accounts Bid entry dispatch opcode 2 records config : Rec.Reward, epoch : Rec.Epoch, receipt : Rec.Bid

def Call.sent (d : Call) : UInt64 := byteArrayReadU64 d.ix 1
def Call.amount (d : Call) : Nat := d.sent.toNat
/-- The receipt has never been used. -/
def Call.blank (d : Call) : Prop := byteArrayReadU32 d.receipt.old.data 0 = 0
instance (d : Call) : Decidable d.blank := by
  unfold Call.blank
  infer_instance
/-- What the receipt has bid so far. -/
def Call.bidSoFar (d : Call) : Nat := if d.blank then 0 else d.receipt.before.amount.toNat

/-! ### When it works -/

/-- The receipt is a record of this program: a blank one that signs, or this bidder's for this reward and epoch. So
    nobody can add to, or take over, another bidder's receipt. -/
def Call.OwnReceipt (d : Call) : Prop :=
  (IsRecord d.receipt.old d.pid Rec.Bid.size 0 ∧ d.receipt.signed) ∨
  (IsRecord d.receipt.old d.pid Rec.Bid.size Rec.Bid.marker ∧ d.receipt.before.cfg = d.config.key ∧
    d.receipt.before.epochAcc = d.epoch.key ∧ d.receipt.before.bidder = d.bidder.key ∧
    d.receipt.before.epochId = d.epoch.before.epochId)

/-- No account is passed twice; the bidder signs; the reward has an open epoch, this one, whose last slot has not come;
    the escrow and the mint are the reward's; the token program is SPL Token. -/
structure Call.Allowed (d : Call) : Prop where
  count : d.metas.length = Bid.count
  distinct : d.Distinct
  signed : d.bidder.signed
  writable : d.epoch.writable ∧ d.receipt.writable ∧ d.escrow.writable
  data : 9 ≤ d.ix.size ∧ 0 < d.amount
  config : IsRecord d.config.old d.pid Rec.Reward.size Rec.Reward.marker ∧ 0 < d.config.before.activeQuote.toNat ∧
    d.config.before.activeEpochAcc = d.epoch.key
  epoch : IsRecord d.epoch.old d.pid Rec.Epoch.size Rec.Epoch.marker ∧ d.epoch.before.cfg = d.config.key ∧
    d.epoch.before.settled = 0 ∧ d.c.slot.toNat < d.epoch.before.endSlot.toNat
  accounts : d.escrow.key = d.config.before.targetEscrow ∧ d.mint.key = d.config.before.targetMint ∧
    d.token.key = d.config.before.targetTokProg ∧ d.token.key = splTokenProgId
  escrow : d.escrow.old.lamports ≠ 0 ∧ d.escrow.old.owner = splTokenProgId ∧ 165 ≤ d.escrow.old.data.size
  receipt : d.OwnReceipt
  /-- All the bids and the reserve bid stay within 64 bits together, and so does the receipt's amount. -/
  room : d.epoch.before.totalBids.toNat + d.amount + d.epoch.before.virtBids.toNat < 2 ^ 64 ∧
    d.bidSoFar + d.amount < 2 ^ 64

/-- What the payment needs of the instruction: the bidder's token account is writable, and the bidder's account has a
    possible size. -/
def Call.Grants (d : Call) : Prop := d.source.writable ∧ d.bidder.old.data.size ≤ MAX_ACCOUNT_DATA_LEN.toNat

/-- What the token program asks of the source, the mint and the escrow for this `TransferChecked`. -/
def Call.TokensReady (d : Call) : Prop :=
  SplTransferFacts d.source.old d.mint.old d.escrow.old d.mint.key d.bidder.key d.sent d.config.before.targetDecimals

/-- 1. Nothing else succeeds, also not with fewer or more than eight accounts. -/
def OnlyIf : Prop := (∀ d : Call, d.ok → d.Allowed) ∧ Call.ExactlyThisManyAccounts

/-- 2. A bidder who is allowed is never refused: no other person has to agree. -/
def Works : Prop := ∀ d : Call, d.Allowed → d.Grants → d.TokensReady → d.ok

/-! ### What it does -/

/-- 3. The program makes exactly one call: SPL Token's `TransferChecked` of the amount from the source to the escrow,
    signed by the bidder. -/
def PaysTheEscrow : Prop := ∀ d : Call, d.ok →
  ∃ made, d.calls = [made] ∧ made.Is d.token.key
    [(d.source.key, true, false), (d.mint.key, false, false), (d.escrow.key, true, false), (d.bidder.key, false, true)]
    (CallRecord.transferCheckedData d.sent d.config.before.targetDecimals)

/-- 4. Exactly the amount leaves the source and arrives in the escrow, in the reward's target token, right after the
    instruction (`committed`: right after the instruction, before Solana removes accounts without lamports).
    `Transferred` also says that the bidder owns the source or is its delegate for at least the amount,
    and what stays the same in both token accounts. -/
def TokensArrive : Prop := ∀ d : Call, d.ok →
  Transferred d.c d.committed d.mint.key d.source.key d.escrow.key d.bidder.key d.sent

/-- 5. The receipt and the epoch both count exactly the amount more, and nothing else in them changes. A first bid also
    fills in the receipt. -/
def CountsTheBid : Prop := ∀ d : Call, d.ok →
  d.receipt.after = {
    cfg := d.config.key, epochAcc := d.epoch.key, bidder := d.bidder.key, epochId := d.epoch.before.epochId,
    amount := UInt64.ofNat (d.bidSoFar + d.amount) } ∧
  d.receipt.OnlyDataChanges ∧ IsRecord d.receipt.new d.pid Rec.Bid.size Rec.Bid.marker ∧
  d.epoch.after =
    { d.epoch.before with totalBids := UInt64.ofNat (d.epoch.before.totalBids.toNat + d.amount) } ∧
  d.epoch.OnlyDataChanges ∧ IsRecord d.epoch.new d.pid Rec.Epoch.size Rec.Epoch.marker

/-- 6. No account changes other than the epoch, the receipt, the source and the escrow, so not the config. -/
def NothingElseChanges : Prop := ∀ d : Call, d.ok →
  d.OnlyChanges [d.epoch.key, d.receipt.key, d.source.key, d.escrow.key]

def Promises : Prop := OnlyIf ∧ Works ∧ PaysTheEscrow ∧ TokensArrive ∧ CountsTheBid ∧ NothingElseChanges

end Percolator.Reward.Audit.SubmitBid
