import Percolator.Reward.Audit.History

/-! # Once an epoch is over, everybody who bid is paid

You bid tokens for a share of a trading reward. Once the epoch is over, nobody can keep your share from you: anybody can
settle the epoch, and then you collect exactly the share that your bid bought. If everybody collects at the same moment,
in any order, the last one is still paid in full.

`ClaimNeverStuck` of `History.lean` says that one bidder can collect; here all of them do, one after the other. The
settlement needs nobody's signature. Each claim needs its bidder's. A share is what `ClaimQuote` pays: rounding can make
it 0 for a small bid, and the dust stays in the vault.

ASSUMED: the chain was made by instructions in which every program that was called obeys the token program's signature
rule and the reward's Core is Percolator Core, and of the authority address and the wrapped SOL rent what `History.lean`
says (`Backed`); nobody outside the program signs for its addresses
(`ProgramAddresses`); no two rewards have the same authority (`OwnAuthority`); the accounts are as on Solana
(`QuoteInOrder`, `BidsInOrder`, `InOrder`).

WARNING: if the quote token has a freeze authority, its issuer can freeze the vault, and while it is frozen nobody is
paid; the claims stay. A claim is always refused for a bidder whose key is the reward's quote mint or quote vault.

`Proofs/EveryBidderPaid.lean` proves both sentences, and `Proofs/EveryBidderPaidExample.lean` shows that their premises
are met on a chain that the program reached, with one bidder who has two receipts. -/
set_option autoImplicit false

namespace Percolator.Reward.Audit.EveryBidderPaid
open LeanSVM LeanSVM.Verify
open Percolator.Reward Percolator.Reward.Audit Percolator.Reward.Audit.History

/-! ### Words -/

/-- Receipts, each with the token account in which its bidder wants the quote. -/
abbrev Bidders := List (Pubkey × Pubkey)
def tokens (c : Chain) (k : Pubkey) : Nat := (c.acctOrEmpty k).splAmount.toNat
def lamports (c : Chain) (k : Pubkey) : Nat := (c.acctOrEmpty k).lamports.toNat
def bidder (c : Chain) (r : Pubkey) : Pubkey := (bidAt c r).bidder

/-- What all the receipts of the list are owed that name the token account `k`. -/
def paidTo (c : Chain) (all : Bidders) (k : Pubkey) : Nat :=
  ((all.filter fun b => decide (b.2 = k)).map fun b => share c b.1).sum
/-- The lamports in all the receipts of the list that belong to the bidder `k`. -/
def rentOf (c : Chain) (all : Bidders) (k : Pubkey) : Nat :=
  ((all.filter fun b => decide (bidder c b.1 = k)).map fun b => lamports c b.1).sum

/-- One successful claim after the other, in one slot, each the only instruction of its transaction: for each receipt
of the list its bidder, and nobody else, signs, and the quote goes to the account next to it. -/
inductive Claims (pid cfg : Pubkey) : Chain → Bidders → Chain → Prop where
  | done (c : Chain) : Claims pid cfg c [] c
  | step {r to : Pubkey} {rest : Bidders} {c' : Chain} (d : ClaimQuote.Call) (mine : d.pid = pid)
      (here : d.config.key = cfg) (which : d.receipt.key = r) (into : d.bidderTok.key = to)
      (signs : d.sg = [bidder d.c r]) (ok : d.ok) (more : Claims pid cfg d.after rest c') :
      Claims pid cfg d.c ((r, to) :: rest) c'

/-- An open receipt of the reward `cfg`, for an epoch whose record is there. -/
def OpenBid (c : Chain) (pid cfg r : Pubkey) : Prop :=
  IsReceiptOf c pid cfg (bidAt c r).epochAcc r ∧ IsEpochOf c pid cfg (bidAt c r).epochAcc

/-- ASSUMED of the quote token, as it is on Solana: its mint is a mint with the decimals that the reward noted when it
was set up, and the vault is no program. -/
structure QuoteInOrder (c : Chain) (cfg : Pubkey) : Prop where
  mint : let m := c.acctOrEmpty (rewardAt c cfg).quoteMint
    m.owner = splTokenProgId ∧ m.data.size = 82 ∧ byteArrayRead m.data 45 = 1 ∧
    byteArrayRead m.data 44 = (rewardAt c cfg).quoteDecimals
  vault : (c.acctOrEmpty (rewardAt c cfg).quoteVault).executable = false
  /-- WARNING: the quote vault is not frozen now. A quote token with a freeze authority can freeze it, and while it is
  frozen nobody is paid. The claims stay (`SharesCovered`, `VaultCoversDebts`). -/
  unfrozen : (c.acctOrEmpty (rewardAt c cfg).quoteVault).splState = 1

/-- ASSUMED of the bids of the running epoch, as it is on Solana: the accounts of the settlement differ, and if anything
was bid, the escrow is no program, and the mint of the token bid is a live mint whose supply covers what the escrow
holds, and no program, and the escrow is not frozen (`InitReward` took a target mint that nobody can freeze with); for
wrapped SOL, instead of the mint, the incinerator is in order, and nobody holds its key, so it is no bidder and no
receipt. -/
structure BidsInOrder (c : Chain) (cfg authority : Pubkey) : Prop where
  differ : [cfg, (rewardAt c cfg).activeEpochAcc, authority, (rewardAt c cfg).targetEscrow,
    SettleEpoch.burnAccount (rewardAt c cfg).targetMint, splTokenProgId].Nodup
  escrow : (epochAt c (rewardAt c cfg).activeEpochAcc).totalBids ≠ 0 →
    (c.acctOrEmpty (rewardAt c cfg).targetEscrow).executable = false
  mint : (rewardAt c cfg).targetMint ≠ InitReward.wrappedSol →
    (epochAt c (rewardAt c cfg).activeEpochAcc).totalBids ≠ 0 →
    let m := c.acctOrEmpty (rewardAt c cfg).targetMint
    m.owner = splTokenProgId ∧ m.data.size = 82 ∧ byteArrayRead m.data 45 = 1 ∧ m.lamports ≠ 0 ∧
    m.executable = false ∧ escrowHolds c cfg ≤ m.splSupply.toNat ∧
    (c.acctOrEmpty (rewardAt c cfg).targetEscrow).splState = 1
  incinerator : (rewardAt c cfg).targetMint = InitReward.wrappedSol →
    SettleEpoch.IncineratorInOrder c (epochAt c (rewardAt c cfg).activeEpochAcc).totalBids ∧
    ∀ r, IsRecord (c.acctOrEmpty r) (c.acctOrEmpty cfg).owner Rec.Bid.size Rec.Bid.marker →
      r ≠ SettleEpoch.incinerator ∧ bidder c r ≠ SettleEpoch.incinerator

/-- The account `to` can receive quote: a token account of the reward's quote mint that is not frozen, no wrapped SOL
account, and not the reward's own escrow (its two tokens can be the same). It need not belong to the bidder, and
several receipts can name the same one. -/
structure CanReceive (c : Chain) (cfg to : Pubkey) : Prop where
  token : (c.acctOrEmpty to).isInitSplTokenV1 ∧ (c.acctOrEmpty to).splMint = (rewardAt c cfg).quoteMint ∧
    (c.acctOrEmpty to).splIsNative = 0
  lives : (c.acctOrEmpty to).lamports ≠ 0 ∧ (c.acctOrEmpty to).executable = false
  notEscrow : to ≠ (rewardAt c cfg).targetEscrow

/-- What is asked of the claims `all` together. The nine accounts of each claim differ. A bidder can hold the lamports
of all their receipts. Where something is owed, the account can receive it and has room for all that it gets. (On Solana
it always has both kinds of room.)
No bidder is itself one of the receipts. A receipt's key signs its first bid, so whoever holds that key can also bid
with it. Such a bidder gets the quote all the same, but who gets the lamports then depends on the order.
WARNING: a claim is always refused for a bidder whose key is the reward's quote mint or quote vault. -/
structure InOrder (c : Chain) (cfg authority : Pubkey) (all : Bidders) : Prop where
  once : (all.map (·.1)).Nodup
  differ : ∀ b ∈ all, [cfg, (bidAt c b.1).epochAcc, b.1, bidder c b.1, authority, (rewardAt c cfg).quoteVault, b.2,
    (rewardAt c cfg).quoteMint, splTokenProgId].Nodup
  people : ∀ b ∈ all, bidder c b.1 ∉ all.map (·.1)
  rent : ∀ b ∈ all, lamports c (bidder c b.1) + rentOf c all (bidder c b.1) < 2 ^ 64
  /-- None of the accounts whose size nothing else says is larger than Solana allows. -/
  sizes : ∀ k, k ∈ [authority, splTokenProgId, (rewardAt c cfg).targetMint] ∨
    (∃ b ∈ all, k = bidder c b.1 ∨ k = b.2) → (c.acctOrEmpty k).data.size ≤ MAX_PERMITTED_DATA_LENGTH
  receive : ∀ b ∈ all, share c b.1 ≠ 0 → CanReceive c cfg b.2 ∧ tokens c b.2 + paidTo c all b.2 < 2 ^ 64

/-- What the claims `all`, all paid, leave of `c`. -/
structure AllPaid (c c' : Chain) (cfg : Pubkey) (all : Bidders) : Prop where
  /-- Each account gets exactly what the receipts that name it are owed. -/
  arrives : ∀ b ∈ all, share c b.1 ≠ 0 → tokens c' b.2 = tokens c b.2 + paidTo c all b.2
  /-- The vault pays exactly that, and the reward owes exactly that much less. -/
  vault : vaultHolds c' cfg + (all.map fun b => share c b.1).sum = vaultHolds c cfg
  owes : (rewardAt c' cfg).pendingClaims.toNat + (all.map fun b => share c b.1).sum =
    (rewardAt c cfg).pendingClaims.toNat
  /-- Every receipt is gone, so nobody is paid twice, and its lamports are back with the bidder. -/
  gone : ∀ b ∈ all, (c'.acctOrEmpty b.1).lamports = 0
  rent : ∀ b ∈ all, lamports c' (bidder c b.1) = lamports c (bidder c b.1) + rentOf c all (bidder c b.1)
  /-- No other account changes. So the receipts that are not in the list are still there. -/
  others : ∀ k, k ≠ cfg → k ≠ (rewardAt c cfg).quoteVault → (∀ b ∈ all, k ≠ b.1 ∧ k ≠ bidder c b.1) →
    (∀ b ∈ all, share c b.1 ≠ 0 → k ≠ b.2) → c'.acctOrEmpty k = c.acctOrEmpty k

/-! ### The sentences -/

/-- **Everybody whose epoch is settled can be paid at the same time.** Whatever anybody did before: take any open
receipts of settled epochs of one reward, of one or of many epochs, in any order. If each bidder signs their claim,
every one of them succeeds, also the last, and `AllPaid` says who gets what: each receipt its share, no more, no less.
A share can be 0 (a small bid): then the claim still closes the receipt, and all that is asked of the account named for
the quote is that it is none of the claim's other eight.
WARNING: while the quote vault is frozen nobody is paid; the claims stay (`QuoteInOrder.unfrozen`). -/
def EveryShareIsPaid : Prop := ∀ (dep : Deployment) (c : Chain) (cfg authority : Pubkey) (all : Bidders),
  Backed dep cfg c → ProgramAddresses dep → IsReward c dep.progId cfg → OwnAuthority c dep.progId cfg →
  IsAuthority c dep.progId cfg authority → QuoteInOrder c cfg → InOrder c cfg authority all →
  (∀ b ∈ all, OpenBid c dep.progId cfg b.1 ∧ (epochAt c (bidAt c b.1).epochAcc).settled = 1) →
  ∃ c', Claims dep.progId cfg c all c' ∧ c'.slot = c.slot ∧ AllPaid c c' cfg all

/-- **Once an epoch is over, everybody who bid is paid, and nobody can hold it up.** The running epoch of a reward is
over, and nobody has settled it. Then one call that nobody signs settles it, whoever sends it. After it any open
receipts of this reward, those of the running epoch and those of earlier ones, can all be claimed, in any order, in the
same slot. What each is owed is known before the settlement: it does not change a share.
All premises speak of the chain before the settlement. The warning at `EveryShareIsPaid` holds here too. -/
def EveryBidderIsPaid : Prop := ∀ (dep : Deployment) (c : Chain) (cfg authority : Pubkey) (all : Bidders),
  Backed dep cfg c → ProgramAddresses dep → IsReward c dep.progId cfg → OwnAuthority c dep.progId cfg →
  IsAuthority c dep.progId cfg authority → QuoteInOrder c cfg → BidsInOrder c cfg authority →
  InOrder c cfg authority all → (∀ b ∈ all, OpenBid c dep.progId cfg b.1) →
  (rewardAt c cfg).activeQuote ≠ 0 →
  (epochAt c (rewardAt c cfg).activeEpochAcc).endSlot.toNat ≤ c.slot.toNat →
  ∃ (s : SettleEpoch.Call) (c' : Chain), s.c = c ∧ s.pid = dep.progId ∧ s.config.key = cfg ∧ s.sg = [] ∧ s.ok ∧
    (∀ b ∈ all, (epochAt s.after (bidAt c b.1).epochAcc).settled = 1 ∧ share s.after b.1 = share c b.1) ∧
    Claims dep.progId cfg s.after all c' ∧ c'.slot = c.slot ∧ AllPaid s.after c' cfg all ∧
    (∀ b ∈ all, share c b.1 ≠ 0 → tokens c' b.2 = tokens c b.2 + paidTo c all b.2) ∧
    vaultHolds c' cfg + (all.map fun b => share c b.1).sum = vaultHolds c cfg

end Percolator.Reward.Audit.EveryBidderPaid
