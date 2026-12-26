import Percolator.Incentives.Audit.Vocabulary

/-!
# Percolator.Incentives.Audit.Claim

The promises of op 3 (`ClaimEpoch`). Success means `Claim.Allowed`; `Claim.Allowed` and a token program that accepts
the mint and the destination mean success.
-/
set_option autoImplicit false

namespace Percolator.Incentives

open LeanSVM LeanSVM.Verify

svm_call Claim accounts ClaimAcc entry entry opcode 3 records cfg : IncentiveConfig, pool : EpochPool,
  chk : ReceiptCheckpoint

/-! ### Op 3: claim an epoch -/

def Claim.payout (d : Claim) : Nat :=
  d.chk.before.epochScore.toNat * d.pool.before.epochMintCap.toNat / d.pool.before.totalScore.toNat

/-- What the token program asks of the mint and the destination for this `MintTo`. -/
def Claim.TokensReady (d : Claim) : Prop :=
  let m := d.mint.old
  let t := d.dest.old
  m.owner = splTokenProgId ∧ m.data.size = 82 ∧ byteArrayRead m.data 45 = 1 ∧ byteArrayReadU32 m.data 0 = 1 ∧
  byteArrayReadPubkey m.data 4 = d.auth.key ∧
  t.owner = splTokenProgId ∧ t.data.size = 165 ∧ byteArrayRead t.data 108 = 1 ∧
  byteArrayReadPubkey t.data 0 = d.mint.key ∧
  m.splSupply.toNat + d.payout < 2 ^ 64 ∧ t.splAmount.toNat + d.payout < 2 ^ 64

/-- What the owner of points can check: the accounts and the records of the request, that the epoch's claims are open,
and that there are points. Of the amounts in the pool nothing is asked. -/
def Claim.Requested (d : Claim) : Prop :=
  let c := d.cfg.before
  let p := d.pool.before
  let k := d.chk.before
  d.Distinct ∧ d.metas.length = 8 ∧ d.ix.size = 1 ∧ d.owner.signed ∧ d.pool.writable ∧ d.chk.writable ∧
  d.mint.writable ∧ d.dest.writable ∧ d.token.key = splTokenProgId ∧ d.mint.key = c.mint ∧
  AtCanonical (u32ToLeBytes seedMint ++ pubkeyToBytes d.cfg.key) d.pid d.auth.key ∧
  IsRecord d.cfg.old d.pid IncentiveConfig.size CONFIG ∧ IsRecord d.pool.old d.pid EpochPool.size POOL ∧
  IsRecord d.chk.old d.pid ReceiptCheckpoint.size CHECKPOINT ∧
  p.cfg = d.cfg.key ∧ k.cfg = d.cfg.key ∧ p.target = k.target ∧ k.owner = d.owner.key ∧ k.lastEpoch = p.epoch ∧
  k.hasClaimed = 0 ∧ 0 < k.epochScore.toNat ∧ claimOpen c p.epoch.toNat ≤ d.c.slot.toNat

/-- The request, and what the pool has to be able to do: it can pay. -/
def Claim.Allowed (d : Claim) : Prop :=
  let c := d.cfg.before
  let p := d.pool.before
  d.Requested ∧ claimOpen c p.epoch.toNat < 2 ^ 64 ∧ 0 < p.totalScore.toNat ∧ 0 < p.epochMintCap.toNat ∧
  p.epochMintCap ≤ c.terminalEpochMint ∧ p.totalMinted.toNat + d.payout ≤ p.epochMintCap.toNat

def Claim.OnlyIf : Prop := ∀ d : Claim, d.ok → d.Allowed

/-- A claim with fewer or more than the eight accounts is refused. -/
def Claim.AccountCounts : Prop := Claim.ExactlyThisManyAccounts

/-- Needs the token program to accept the mint and the destination. The two accounts are
not executable: true of every real mint and token account, which the model does not know. -/
def Claim.Works : Prop := ∀ d : Claim,
  d.mint.old.executable = false → d.dest.old.executable = false → d.Allowed → d.TokensReady → d.ok

/-- If the token program refuses, nothing changes: the claim stays open, so the owner can claim again after the
token account is created or unfrozen. -/
def Claim.TokenRefusal : Prop := ∀ d : Claim, ¬ d.TokensReady → d.after = d.c

/-- What the program itself does, whatever the called program does: the two records, and exactly one call, a
`MintTo` of the payout into `dest`, signed by the mint authority. -/
def Claim.Effect : Prop := ∀ d : Claim, d.ok →
  d.chk.after = { d.chk.before with hasClaimed := 1, reservedHead := 0, reservedHead2 := 0 } ∧ d.chk.OnlyDataChanges ∧
  d.pool.after.totalMinted.toNat = d.pool.before.totalMinted.toNat + d.payout ∧
  d.pool.after = { d.pool.before with totalMinted := d.pool.after.totalMinted } ∧ d.pool.OnlyDataChanges ∧
  (∃ made, d.calls = [made] ∧
    made.Is d.token.key [(d.mint.key, true, false), (d.dest.key, true, false), (d.auth.key, false, true)]
      (7 :: u64ToLeBytes (UInt64.ofNat d.payout))) ∧
  d.OnlyChanges [d.pool.key, d.chk.key, d.mint.key, d.dest.key]

/-- The tokens arrive. Mint and destination hold lamports: true of
every real mint and token account, which the model does not know. -/
def Claim.Tokens : Prop := ∀ d : Claim, d.mint.old.lamports ≠ 0 → d.dest.old.lamports ≠ 0 → d.ok →
  Minted d.c d.after d.mint.key d.dest.key d.auth.key (UInt64.ofNat d.payout)

end Percolator.Incentives
