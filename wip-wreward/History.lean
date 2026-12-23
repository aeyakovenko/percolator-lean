import Percolator.Reward.Audit.StartEpoch
import Percolator.Reward.Audit.SettleEpoch
import LeanSVM.Verify.PromiseHistory

/-!
# Percolator.Reward.Audit.History

What holds of a reward after any history of the deployed program: any number of transactions, of this and of other
programs, and the passing of time, starting on a chain on which the program owns nothing.

Two things are premises. `ProgramAddresses`: nobody holds a private key to a program-derived address of this program.
`CoreDelivers`: the program that was recorded as the Core at `InitReward` pays what it is asked for, and does nothing
else to the quote vault. It is asked only of the calls of this one reward. It is assumed here, not proved: the reward
authority signs those calls, and the vault is passed with them.
-/
set_option autoImplicit false

namespace Percolator.Reward.Audit.History
open LeanSVM LeanSVM.Verify LeanSVM.Verify.ConstructiveChainAuto
open Percolator.RewardModule Percolator.Reward.Handlers
open Percolator.Reward.Audit

local notation "entry" => Percolator.Reward.Handlers.dispatch

def rewardAt (c : Chain) (k : Pubkey) : Rec.Reward := Rec.Reward.readBytes (c.acctOrEmpty k).data
def epochAt (c : Chain) (k : Pubkey) : Rec.Epoch := Rec.Epoch.readBytes (c.acctOrEmpty k).data
def bidAt (c : Chain) (k : Pubkey) : Rec.Bid := Rec.Bid.readBytes (c.acctOrEmpty k).data

def IsReward (c : Chain) (pid k : Pubkey) : Prop := IsRecord (c.acctOrEmpty k) pid Rec.Reward.size Rec.Reward.marker
def IsEpochOf (c : Chain) (pid cfg e : Pubkey) : Prop :=
  IsRecord (c.acctOrEmpty e) pid Rec.Epoch.size Rec.Epoch.marker ∧ (epochAt c e).cfg = cfg
/-- An open receipt of the reward `cfg` for the epoch `e`. A claim closes it. -/
def IsReceiptOf (c : Chain) (pid cfg e r : Pubkey) : Prop :=
  IsRecord (c.acctOrEmpty r) pid Rec.Bid.size Rec.Bid.marker ∧ (bidAt c r).cfg = cfg ∧ (bidAt c r).epochAcc = e

/-- The token balance of the reward's escrow and of its quote vault. -/
def escrowHolds (c : Chain) (cfg : Pubkey) : Nat := (c.acctOrEmpty (rewardAt c cfg).targetEscrow).splAmount.toNat
def vaultHolds (c : Chain) (cfg : Pubkey) : Nat := (c.acctOrEmpty (rewardAt c cfg).quoteVault).splAmount.toNat

/-- The share of the receipt `r` in its epoch's pot. -/
def share (c : Chain) (r : Pubkey) : Nat :=
  let e := epochAt c (bidAt c r).epochAcc
  if e.totalBids = 0 then 0 else e.pot.toNat * (bidAt c r).amount.toNat / (e.totalBids.toNat + e.virtBids.toNat)

def ProgramAddresses (dep : Deployment) : Prop := ∀ (seeds : List ByteArray) (k : Pubkey),
  LeanSVM.Verify.DslPdaQuery.pdaMatchesBytes seeds dep.progId k = true → dep.isProgPda k ∧ dep.isOffCurve k

/-! ### The assumption about the Core -/

/-- The account `old` got `amount` more tokens, and nothing else about it changed, but a gift of lamports. -/
def Received (old new : ChainAcct) (amount : UInt64) : Prop :=
  new.owner = old.owner ∧ old.lamports ≤ new.lamports ∧ new.data.size = old.data.size ∧
  (∀ i, i < 64 ∨ 72 ≤ i → byteArrayRead new.data i = byteArrayRead old.data i) ∧
  new.splAmount.toNat = old.splAmount.toNat + amount.toNat

/-- If the instruction `e` called the Core of the reward `cfg` to claim `claim`, the quote vault got `claim`. -/
def CoreDelivers (cfg : Pubkey) (c : Chain) (e : TxEntry) (c' : Chain) : Prop :=
  ∀ ms sg data calls, e = .ours ms sg data calls → ms.head?.map (·.key) = some cfg →
  ∀ call ∈ calls, ∀ claim : UInt64, call.programIs (rewardAt c cfg).percProg →
    call.data = IxOp.claimReward :: u64ToLeBytes claim →
    Received (c.acctOrEmpty (rewardAt c cfg).quoteVault) (c'.acctOrEmpty (rewardAt c cfg).quoteVault) claim

/-- Like `Reached`, by a history in which the Core of the reward `cfg` delivered. -/
def Delivered (dep : Deployment) (cfg : Pubkey) (c : Chain) : Prop :=
  dep.entrypoint = entry ∧ dep.progId ≠ systemProgId ∧
  ∃ c₀ history, (∀ k, (c₀.acctOrEmpty k).owner ≠ dep.progId) ∧
    HistoryPath (fun c e c' => EntryStep dep c e c' ∧ CoreDelivers cfg c e c') c₀ history c

/-! ### The sentences -/

/-- 1. A reward stays, and of its record only the current epoch, the rate and the running sums ever change. -/
def RewardFixed : Prop := ∀ (dep : Deployment) (c c' : Chain) (history : List TxEntry) (cfg : Pubkey),
  Reached entry dep c → HistoryPath (EntryStep dep) c history c' → IsReward c dep.progId cfg →
  IsReward c' dep.progId cfg ∧
  rewardAt c' cfg = { rewardAt c cfg with
    activeEpochAcc := (rewardAt c' cfg).activeEpochAcc, rate := (rewardAt c' cfg).rate,
    activeEpochId := (rewardAt c' cfg).activeEpochId, activeQuote := (rewardAt c' cfg).activeQuote,
    rollover := (rewardAt c' cfg).rollover, pendingClaims := (rewardAt c' cfg).pendingClaims,
    totalQuoteSpent := (rewardAt c' cfg).totalQuoteSpent, totalTargetBurned := (rewardAt c' cfg).totalTargetBurned }

/-- 2. No Core is trusted here. The open receipts of an epoch never say more than the epoch counted. An epoch that is
    not settled is the current one, its receipts add up exactly, the escrow holds all of its bids, and they fit in 64
    bits with the reserve bid. -/
def BidsCounted : Prop := ∀ (dep : Deployment) (c : Chain) (cfg e : Pubkey), Reached entry dep c →
  ProgramAddresses dep → IsReward c dep.progId cfg → IsEpochOf c dep.progId cfg e →
  (∀ rs : List Pubkey, rs.Nodup → (∀ r ∈ rs, IsReceiptOf c dep.progId cfg e r) →
    (rs.map fun r => (bidAt c r).amount.toNat).sum ≤ (epochAt c e).totalBids.toNat) ∧
  ((epochAt c e).settled = 0 → (rewardAt c cfg).activeEpochAcc = e ∧
    (∃ rs : List Pubkey, rs.Nodup ∧ (∀ r, r ∈ rs ↔ IsReceiptOf c dep.progId cfg e r) ∧
      (rs.map fun r => (bidAt c r).amount.toNat).sum = (epochAt c e).totalBids.toNat) ∧
    (epochAt c e).totalBids.toNat ≤ escrowHolds c cfg ∧
    (epochAt c e).totalBids.toNat + (epochAt c e).virtBids.toNat < 2 ^ 64)

/-- 3. The vault holds all that the reward owes and all it has still to hand out. -/
def VaultCovers : Prop := ∀ (dep : Deployment) (c : Chain) (cfg : Pubkey), Delivered dep cfg c →
  ProgramAddresses dep → IsReward c dep.progId cfg →
  (rewardAt c cfg).pendingClaims.toNat + (rewardAt c cfg).rollover.toNat + (rewardAt c cfg).activeQuote.toNat ≤
    vaultHolds c cfg ∧
  ((rewardAt c cfg).activeQuote ≠ 0 → IsEpochOf c dep.progId cfg (rewardAt c cfg).activeEpochAcc ∧
    (epochAt c (rewardAt c cfg).activeEpochAcc).settled = 0 ∧
    (epochAt c (rewardAt c cfg).activeEpochAcc).pot = (rewardAt c cfg).activeQuote)

/-- 4. All the open receipts of settled epochs together are owed no more than the reward records, and by 3 that is in
    the vault. -/
def SharesCovered : Prop := ∀ (dep : Deployment) (c : Chain) (cfg : Pubkey), Delivered dep cfg c →
  ProgramAddresses dep → IsReward c dep.progId cfg → ∀ rs : List Pubkey, rs.Nodup →
  (∀ r ∈ rs, IsReceiptOf c dep.progId cfg (bidAt c r).epochAcc r ∧
    IsEpochOf c dep.progId cfg (bidAt c r).epochAcc ∧ (epochAt c (bidAt c r).epochAcc).settled = 1) →
  (rs.map (share c)).sum ≤ (rewardAt c cfg).pendingClaims.toNat

/-- 5. An epoch that is over can be settled, by anybody: a `SettleEpoch` of the current epoch with the right accounts,
    granted what the burn needs, succeeds. A frozen escrow or mint is outside of it (`TokensReady` asks for neither to
    be frozen; `InitReward` refuses a target mint that could freeze). -/
def NeverStuck : Prop := ∀ (dep : Deployment) (d : SettleEpoch.Call), Delivered dep d.config.key d.c →
  ProgramAddresses dep → d.pid = dep.progId → IsReward d.c dep.progId d.config.key →
  d.config.before.activeQuote ≠ 0 → d.config.before.activeEpochAcc = d.epoch.key →
  d.epoch.before.endSlot.toNat ≤ d.c.slot.toNat →
  d.metas.length = Settle.count → d.Distinct → d.config.writable ∧ d.epoch.writable ∧ d.escrow.writable →
  d.escrow.key = d.config.before.targetEscrow → d.mint.key = d.config.before.targetMint →
  d.token.key = splTokenProgId →
  LeanSVM.Verify.DslPdaQuery.pdaMatchesBytes [⟨⟨u32ToLeBytes TAG_REW_AUTH⟩⟩, ⟨⟨pubkeyToBytes d.config.key⟩⟩,
    ⟨⟨[d.config.before.pdaBump]⟩⟩] d.pid d.authority.key = true →
  (d.epoch.before.totalBids ≠ 0 → d.mint.old.lamports ≠ 0) → d.Grants → d.TokensReady → d.ok

/-- 6. The Core never gets the escrow: in no position of a claiming `StartEpoch` is one of the accounts the reward's
    escrow. So the reward authority's signature, which goes with the call, cannot move the bids. -/
def EscrowNeverHanded : Prop := ∀ (dep : Deployment) (d : StartEpoch.Call), Reached entry dep d.c →
  d.pid = dep.progId → IsReward d.c dep.progId d.config.key → d.ok →
  ∀ call ∈ d.calls, ∀ writable signer : Bool,
    ¬ call.hasAccount (rewardAt d.c d.config.key).targetEscrow writable signer

def Promises : Prop := RewardFixed ∧ BidsCounted ∧ VaultCovers ∧ SharesCovered ∧ NeverStuck ∧ EscrowNeverHanded

end Percolator.Reward.Audit.History
