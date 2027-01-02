import Percolator.Reward.Audit.StartEpoch
import Percolator.Reward.Audit.Collect
import Percolator.Reward.Audit.SettleEpoch
import Percolator.Reward.Audit.ClaimQuote
import LeanSVM.Verify.PromiseHistory
import LeanSVM.Verify.CallTokens
import LeanSVM.Verify.TransactionStepWhere

/-!
# Percolator.Reward.Audit.History

**What you've won at auction can't be taken by anyone, even if the Core program is fake.** The one exception: if the
quote token has a freeze authority, its issuer can freeze the vault, and while it is frozen nobody is paid; the claims
stay. No sentence below assumes anything about the core program that a reward records beyond Solana's own rules.

What a made-up core can still do: pay nothing, and say that its market is over, so that money that is in the vault and
not yet sold goes to the first bid without a reserve price. It cannot make the reward sell money that is not there.

What holds of a reward after any history of the deployed program: any number of transactions, of this and of other
programs, and the passing of time, starting on a chain on which the program owns nothing.

One premise is about which program this one is: not SPL Token.
-/
set_option autoImplicit false

namespace Percolator.Reward.Audit.History
open LeanSVM LeanSVM.Verify LeanSVM.Verify.ConstructiveChainAuto
open Percolator.Reward Percolator.Reward.Handlers
open Percolator.Reward.Audit

local notation "entry" => Percolator.Reward.Handlers.dispatch

def rewardAt (c : Chain) (k : Pubkey) : Rec.Reward := Rec.Reward.readBytes (c.acctOrEmpty k).data

def IsReward (c : Chain) (pid k : Pubkey) : Prop := IsRecord (c.acctOrEmpty k) pid Rec.Reward.size Rec.Reward.marker

def epochAt (c : Chain) (k : Pubkey) : Rec.Epoch := Rec.Epoch.readBytes (c.acctOrEmpty k).data
def bidAt (c : Chain) (k : Pubkey) : Rec.Bid := Rec.Bid.readBytes (c.acctOrEmpty k).data

def IsEpochOf (c : Chain) (pid cfg e : Pubkey) : Prop :=
  IsRecord (c.acctOrEmpty e) pid Rec.Epoch.size Rec.Epoch.marker ∧ (epochAt c e).cfg = cfg
/-- An open receipt of the reward `cfg` for the epoch `e`. A claim closes it. -/
def IsReceiptOf (c : Chain) (pid cfg e r : Pubkey) : Prop :=
  IsRecord (c.acctOrEmpty r) pid Rec.Bid.size Rec.Bid.marker ∧ (bidAt c r).cfg = cfg ∧ (bidAt c r).epochAcc = e
/-- The bids that the receipts `rs` say. -/
def said (c : Chain) (rs : List Pubkey) : Nat := (rs.map fun r => (bidAt c r).amount.toNat).sum

/-- What the receipt `r` is owed in its epoch: its part of the pot, by its bid against all bids and the reserve bid. -/
def share (c : Chain) (r : Pubkey) : Nat :=
  let bid := bidAt c r
  let epoch := epochAt c bid.epochAcc
  epoch.pot.toNat * bid.amount.toNat / (epoch.totalBids.toNat + epoch.virtBids.toNat)

/-- `c` is a chain that the deployed program can be in, from a chain on which it owned nothing. -/
def Began (dep : Deployment) (c : Chain) : Prop :=
  dep.entrypoint = entry ∧ dep.progId ≠ systemProgId ∧ dep.progId ≠ splTokenProgId ∧
  ∃ c₀ history, (∀ k, (c₀.acctOrEmpty k).owner ≠ dep.progId) ∧ HistoryPath (EntryStep dep) c₀ history c

/-- 1. A reward stays, and of its record only the current epoch, the rate, the open epoch's quote and the claims not
    yet paid ever change. So the lowest rate never changes. -/
def RewardFixed : Prop := ∀ (dep : Deployment) (c c' : Chain) (history : List TxEntry) (cfg : Pubkey),
  Began dep c → HistoryPath (EntryStep dep) c history c' → IsReward c dep.progId cfg →
  IsReward c' dep.progId cfg ∧
  rewardAt c' cfg = { rewardAt c cfg with
    activeEpochAcc := (rewardAt c' cfg).activeEpochAcc, rate := (rewardAt c' cfg).rate,
    activeEpochId := (rewardAt c' cfg).activeEpochId, activeQuote := (rewardAt c' cfg).activeQuote,
    pendingClaims := (rewardAt c' cfg).pendingClaims }

/-- 2. The Core never gets the escrow: in no position of the call of a `Collect` is one of the accounts the reward's
    escrow. -/
def EscrowNeverHanded : Prop := ∀ (dep : Deployment) (d : Collect.Call), Began dep d.c → d.pid = dep.progId →
  IsReward d.c dep.progId d.config.key → d.ok →
  ∀ call ∈ d.calls, ∀ writable signer : Bool,
    ¬ call.hasAccount (rewardAt d.c d.config.key).targetEscrow writable signer

/-- 3. The open receipts of an epoch never say more than the epoch counted. An epoch that is not settled is the current
    one, its receipts add up exactly, and they fit in 64 bits with the reserve bid. -/
def BidsCounted : Prop := ∀ (dep : Deployment) (c : Chain) (cfg e : Pubkey), Began dep c →
  IsReward c dep.progId cfg → IsEpochOf c dep.progId cfg e →
  (∀ rs : List Pubkey, rs.Nodup → (∀ r ∈ rs, IsReceiptOf c dep.progId cfg e r) →
    said c rs ≤ (epochAt c e).totalBids.toNat) ∧
  ((epochAt c e).settled = 0 → (rewardAt c cfg).activeEpochAcc = e ∧
    (∃ rs : List Pubkey, rs.Nodup ∧ (∀ r, r ∈ rs ↔ IsReceiptOf c dep.progId cfg e r) ∧
      said c rs = (epochAt c e).totalBids.toNat) ∧
    (epochAt c e).totalBids.toNat + (epochAt c e).virtBids.toNat < 2 ^ 64)

/-- 4. All the open receipts of settled epochs of a reward together are owed no more than the reward records. -/
def SharesCovered : Prop := ∀ (dep : Deployment) (c : Chain) (cfg : Pubkey), Began dep c →
  IsReward c dep.progId cfg → ∀ rs : List Pubkey, rs.Nodup →
  (∀ r ∈ rs, ∃ e, IsReceiptOf c dep.progId cfg e r ∧ IsEpochOf c dep.progId cfg e ∧ (epochAt c e).settled = 1) →
  (rs.map (share c)).sum ≤ (rewardAt c cfg).pendingClaims.toNat

/-! ### The money

For these, assumed of each instruction: what other programs do when this one calls them, what stands at the address of
the reward authority, and for wrapped SOL the rent.

The token rule lets a freeze authority freeze a token account. A quote mint like USDC has one: a frozen vault cannot
pay. The sentences below that do not speak of a payment hold for a frozen vault too: freezing takes nothing away. -/

/-- What the address of the reward authority of the reward at `g` is made of: "rewm", `g` and a bump. -/
def authoritySeeds (g : Pubkey) (bump : UInt8) : List ByteArray :=
  [⟨⟨u32ToLeBytes TAG_REW_AUTH⟩⟩, ⟨⟨pubkeyToBytes g⟩⟩, ⟨⟨[bump]⟩⟩]

/-- `k` is the reward authority of the reward `g`, from the bump that the reward records. -/
def IsAuthority (c : Chain) (pid g k : Pubkey) : Prop :=
  LeanSVM.Verify.DslPdaQuery.pdaMatchesBytes (authoritySeeds g (rewardAt c g).pdaBump) pid k = true

/-- ASSUMED: the reward authority is neither the System program nor the incinerator, whose tokens anybody can burn, and
no multisig stands at its address, whose members could sign for it. Only its own signature
could put one there, and it signs only calls to the token program: no call to a core program carries it. -/
def AuthorityAlone (c : Chain) (pid cfg : Pubkey) : Prop := IsReward c pid cfg → ∀ k, IsAuthority c pid cfg k →
  k ≠ systemProgId ∧ k ≠ incineratorId ∧ ¬ MultisigShaped (c.acctOrEmpty k)

/-- ASSUMED, only for wrapped SOL: when the reward was set up its escrow held at least `m` lamports, and no later
instruction ran with a rent minimum of a token account above `m`. If one did, the token program counts part of the bids
as rent, and the escrow may then hold less than was bid. -/
def SolRent (m : Nat) (pid cfg : Pubkey) (c c' : Chain) : Prop := IsReward c' pid cfg →
  (rewardAt c' cfg).targetMint = InitReward.wrappedSol →
  (IsReward c pid cfg → rentExemptMinBalance c.rent 165 ≤ m) ∧
  (¬ IsReward c pid cfg → m ≤ (c'.acctOrEmpty (rewardAt c' cfg).targetEscrow).lamports.toNat)

/-- An instruction in which every program that is called obeys the token program's signature rule. -/
def MoneyStep (dep : Deployment) (cfg : Pubkey) (m : Nat) (c : Chain) (e : TxEntry) (c' : Chain) : Prop :=
  EntryStepWhere dep (fun cpi _ => CalleeKeepsTokenRule dep c.rent cpi) c e c' ∧
  AuthorityAlone c dep.progId cfg ∧ SolRent m dep.progId cfg c c'

/-- Like `Began`, by a history of such instructions, from a chain where every account has lamports. -/
def Backed (dep : Deployment) (cfg : Pubkey) (c : Chain) : Prop :=
  dep.entrypoint = entry ∧ dep.progId ≠ systemProgId ∧ dep.progId ≠ splTokenProgId ∧
  ∃ c₀ history m, StartsNew dep.progId c₀ ∧ HistoryPath (MoneyStep dep cfg m) c₀ history c

/-- ASSUMED: nobody but this program signs for an address that it derives from the authority seeds of the reward at
`cfg` (`authoritySeeds`). Solana derives such an address with SHA-256 and keeps it off the curve. So it has no private
key, and another program could get the same address only through a hash collision. That it is not the incinerator's
address is in `AuthorityAlone`. -/
def AuthorityIsOurs (dep : Deployment) (cfg : Pubkey) : Prop := ∀ (bump : UInt8) (k : Pubkey),
  LeanSVM.Verify.DslPdaQuery.pdaMatchesBytes (authoritySeeds cfg bump) dep.progId k = true →
    dep.isProgPda k ∧ dep.isOffCurve k ∧ ¬ dep.pdaSigns k

/-- ASSUMED: no two rewards on the chain have the same authority address, and the authority address of `cfg` is not the
claim address of any reward on the chain, which `Collect` signs for (either would be a SHA-256 collision). -/
def OwnAuthority (c : Chain) (pid cfg : Pubkey) : Prop :=
  (∀ g k, IsReward c pid g → IsAuthority c pid g k → IsAuthority c pid cfg k → g = cfg) ∧
  ∀ g k, IsReward c pid g → IsAuthority c pid cfg k →
    ¬ AtCanonical (u32ToLeBytes TAG_REW_CLAIM ++ pubkeyToBytes g) pid k

def escrowHolds (c : Chain) (cfg : Pubkey) : Nat := (c.acctOrEmpty (rewardAt c cfg).targetEscrow).splAmount.toNat
def vaultHolds (c : Chain) (cfg : Pubkey) : Nat := (c.acctOrEmpty (rewardAt c cfg).quoteVault).splAmount.toNat

/-- 5. The pot that is shown and all that is owed are really in the quote vault. -/
def VaultCoversDebts : Prop := ∀ (dep : Deployment) (c : Chain) (cfg : Pubkey), Backed dep cfg c →
  AuthorityIsOurs dep cfg → IsReward c dep.progId cfg → OwnAuthority c dep.progId cfg →
  (rewardAt c cfg).pendingClaims.toNat + (rewardAt c cfg).activeQuote.toNat ≤
    vaultHolds c cfg

/-- 6. While an epoch is not settled, the escrow holds all the tokens bid in it. For wrapped SOL the escrow also holds,
    in SOL, more than was bid. And the escrow is an SPL Token account of the target mint. -/
def EscrowHoldsBids : Prop := ∀ (dep : Deployment) (c : Chain) (cfg e : Pubkey), Backed dep cfg c →
  AuthorityIsOurs dep cfg → IsReward c dep.progId cfg → OwnAuthority c dep.progId cfg → IsEpochOf c dep.progId cfg e →
  (epochAt c e).settled = 0 → (epochAt c e).totalBids.toNat ≤ escrowHolds c cfg ∧
    ((rewardAt c cfg).targetMint = InitReward.wrappedSol →
      (epochAt c e).totalBids.toNat < (c.acctOrEmpty (rewardAt c cfg).targetEscrow).lamports.toNat) ∧
    (c.acctOrEmpty (rewardAt c cfg).targetEscrow).owner = splTokenProgId ∧
    (c.acctOrEmpty (rewardAt c cfg).targetEscrow).data.size = 165 ∧
    (c.acctOrEmpty (rewardAt c cfg).targetEscrow).splMint = (rewardAt c cfg).targetMint

/-- 7. An epoch that is over can be settled, by anybody: `SettleEpoch` of the running epoch with the reward's escrow and
    authority, and as burn account `burnAccount`, succeeds, granted what the token program needs. That the escrow is not
    frozen is proved, not assumed: only the rest of `TokensReady` is asked, that the amount fits the balances. -/
def NeverStuck : Prop := ∀ (dep : Deployment) (d : SettleEpoch.Call), Backed dep d.config.key d.c →
  AuthorityIsOurs dep d.config.key → d.pid = dep.progId → IsReward d.c dep.progId d.config.key →
  OwnAuthority d.c dep.progId d.config.key → d.config.before.activeQuote ≠ 0 →
  d.config.before.activeEpochAcc = d.epoch.key → d.epoch.before.endSlot.toNat ≤ d.c.slot.toNat →
  d.metas.length = Settle.count → d.Distinct → d.config.writable ∧ d.epoch.writable ∧ d.escrow.writable →
  d.escrow.key = d.config.before.targetEscrow →
  d.burnTo.key = SettleEpoch.burnAccount d.config.before.targetMint → d.token.key = splTokenProgId →
  LeanSVM.Verify.DslPdaQuery.pdaMatchesBytes [⟨⟨u32ToLeBytes TAG_REW_AUTH⟩⟩, ⟨⟨pubkeyToBytes d.config.key⟩⟩,
    ⟨⟨[d.config.before.pdaBump]⟩⟩] d.pid d.authority.key = true →
  d.Grants → ((¬ d.sol → d.escrow.old.splState = 1) → d.TokensReady) → d.ok

/-- 8. A bidder can always collect: `ClaimQuote` of an open receipt of a settled epoch, signed by its bidder, with the
    reward's quote vault and mint, succeeds. `TokensReady` asks what the token program does of the three accounts.
    That the vault holds the payment is proved, not assumed: only the rest of `TokensReady` is asked, once it does. -/
def ClaimNeverStuck : Prop := ∀ (dep : Deployment) (d : ClaimQuote.Call), Backed dep d.config.key d.c →
  AuthorityIsOurs dep d.config.key → d.pid = dep.progId → IsReward d.c dep.progId d.config.key →
  OwnAuthority d.c dep.progId d.config.key → IsEpochOf d.c dep.progId d.config.key d.epoch.key →
  d.epoch.before.settled = 1 → IsReceiptOf d.c dep.progId d.config.key d.epoch.key d.receipt.key →
  d.receipt.before.bidder = d.bidder.key → d.metas.length = Claim.count → d.Distinct → d.bidder.signed →
  d.config.writable ∧ d.receipt.writable ∧ d.bidder.writable ∧ d.vault.writable →
  d.vault.key = d.config.before.quoteVault → d.quoteMint.key = d.config.before.quoteMint →
  d.token.key = splTokenProgId → d.bidder.old.lamports.toNat + d.receipt.old.lamports.toNat < 2 ^ 64 →
  d.Grants → (d.pay ≤ d.vault.old.splAmount.toNat → d.TokensReady) → d.ok

/-! ### Claims -/

/-- 9. A settled epoch never changes again, whatever runs: its record stays as it is, the pot included. -/
def SettledEpochStays : Prop := ∀ (dep : Deployment) (c c' : Chain) (history : List TxEntry) (cfg e : Pubkey),
  Began dep c → HistoryPath (EntryStep dep) c history c' → IsEpochOf c dep.progId cfg e → (epochAt c e).settled = 1 →
  IsEpochOf c' dep.progId cfg e ∧ epochAt c' e = epochAt c e

/-- 10. All claims of one epoch together are paid at most that epoch's pot, over any history from a chain on which the
    program owns nothing. `ds` are claims that succeeded on the epoch `e`, in the order in which they ran. -/
def ClaimsWithinPot : Prop := ∀ (dep : Deployment) (c₀ c' : Chain) (ds : List ClaimQuote.Call) (e : Pubkey),
  dep.entrypoint = entry → dep.progId ≠ systemProgId → dep.progId ≠ splTokenProgId →
  (∀ k, (c₀.acctOrEmpty k).owner ≠ dep.progId) → InRow dep c₀ ds c' → (∀ d ∈ ds, d.ok ∧ d.epoch.key = e) →
  (ds.map ClaimQuote.Call.pay).sum ≤ (epochAt c' e).pot.toNat

/-- 11. The reserve rate of every reward is always within the reward's own lowest rate and 10^12. -/
def RateStaysInBounds : Prop := ∀ (dep : Deployment) (c : Chain) (cfg : Pubkey), Began dep c →
  IsReward c dep.progId cfg →
  (rewardAt c cfg).minRate.toNat ≤ (rewardAt c cfg).rate.toNat ∧ (rewardAt c cfg).rate.toNat ≤ MAX_RATE_E6.toNat

/-- 12. Bids in wrapped SOL are gone as SOL too: after the settlement the escrow is still there, with exactly the bids
    less, and they went by a call to the incinerator. Of the incinerator's own balance nothing is said: the sentence
    stops at the call. -/
def SolBidsLeave : Prop := ∀ (dep : Deployment) (d : SettleEpoch.Call), Backed dep d.config.key d.c →
  AuthorityIsOurs dep d.config.key → d.pid = dep.progId → IsReward d.c dep.progId d.config.key →
  OwnAuthority d.c dep.progId d.config.key → d.ok → d.sol → d.epoch.before.totalBids ≠ 0 →
  (d.after.acctOrEmpty d.escrow.key).lamports ≠ 0 ∧
  (d.after.acctOrEmpty d.escrow.key).lamports.toNat + d.epoch.before.totalBids.toNat =
    (d.c.acctOrEmpty d.escrow.key).lamports.toNat ∧
  ∃ made, d.calls = [made] ∧ made.Is d.token.key
    (SplUnwrap.accounts d.escrow.key SettleEpoch.incinerator d.authority.key)
    (SplUnwrap.data d.epoch.before.totalBids)

def Promises : Prop :=
  RewardFixed ∧ EscrowNeverHanded ∧ BidsCounted ∧ SharesCovered ∧ VaultCoversDebts ∧ EscrowHoldsBids ∧ NeverStuck ∧
    ClaimNeverStuck ∧ SettledEpochStays ∧ ClaimsWithinPot ∧ RateStaysInBounds ∧
    SolBidsLeave

end Percolator.Reward.Audit.History
