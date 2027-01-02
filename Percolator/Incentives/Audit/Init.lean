import Percolator.Incentives.Audit.Vocabulary

/-!
# Percolator.Incentives.Audit.Init

The promises of op 0: anybody can start a distributor, in a config account of their own, over a mint that only the
program can mint. A change of the rewards waits at least two voting periods of the realm that may change them. Op 0
creates the config with the tag `BUILDING`, which no other instruction but op 5 accepts.
-/
set_option autoImplicit false

namespace Percolator.Incentives

open LeanSVM LeanSVM.Verify

svm_call Init accounts InitAcc entry entry opcode 0
  records cfg : IncentiveConfig, realm : Percolator.GovernanceModule.GovRealm

/-! ### Op 0: make a config

Data: `[0, initMint, ramp, terminal, epochLen, delay, maxTargets : u64, govProgram, govRealm : 32]`. The client has
made `cfg` with the System program (owned by this program, of the record's size), and it signs. `Init.Effect` states
every field, so nothing that was in it stays.

`maxTargets` limits how many targets can ever be added, apart from vetoed ones. A target voted down to 0 keeps its
place, and a later vote can raise it again. -/

/-- The mint is a classic SPL mint that only the program's address `auth` can mint, and nobody can freeze. -/
def Init.MintReady (d : Init) : Prop :=
  let m := d.mint.old
  m.owner = splTokenProgId ∧ m.data.size = 82 ∧ byteArrayRead m.data 45 = 1 ∧ byteArrayReadU32 m.data 46 = 0 ∧
  byteArrayReadU32 m.data 0 = 1 ∧ byteArrayReadPubkey m.data 4 = d.auth.key

def Init.Allowed (d : Init) : Prop :=
  let initMint := byteArrayReadU64 d.ix 1
  let maxTargets := byteArrayReadU64 d.ix 41
  let len := byteArrayReadU64 d.ix 25
  let delay := byteArrayReadU64 d.ix 33
  let gov := byteArrayReadPubkey d.ix 49
  d.Distinct ∧ d.metas.length = 4 ∧ d.ix.size = 113 ∧ d.cfg.signed ∧ d.cfg.writable ∧
  IsRecord d.cfg.old d.pid IncentiveConfig.size 0 ∧ d.MintReady ∧
  AtCanonical (u32ToLeBytes seedMint ++ pubkeyToBytes d.cfg.key) d.pid d.auth.key ∧
  0 < initMint.toNat ∧ initMint ≤ byteArrayReadU64 d.ix 17 ∧ 2 ≤ (byteArrayReadU64 d.ix 25).toNat ∧
  1 ≤ (byteArrayReadU64 d.ix 33).toNat ∧ 1 ≤ maxTargets.toNat ∧ maxTargets.toNat ≤ 1024 ∧
  -- the realm that the config names, of the governance program that it names
  d.realm.key = byteArrayReadPubkey d.ix 81 ∧
  d.realm.old.owner = gov ∧ d.realm.old.data.size = Percolator.GovernanceModule.GovRealm.size.toNat ∧
  byteArrayReadU32 d.realm.old.data 0 = Percolator.GovernanceModule.GOV_REALM_MAGIC ∧
  -- a change waits at least two of its voting periods
  2 * d.realm.before.votingPeriodSlots.toNat ≤ delay.toNat * len.toNat ∧ delay.toNat * len.toNat < 2 ^ 64

def Init.WhoCan : Prop := ∀ d : Init, d.ok ↔ d.Allowed

def Init.Effect : Prop := ∀ d : Init, d.ok →
  let c := d.cfg.after
  d.cfg.OnlyDataChanges ∧ byteArrayReadU32 d.cfg.new.data 0 = BUILDING ∧ c.version = 1 ∧ c.pad = 0 ∧
  c.reservedHead = 0 ∧ c.mint = d.mint.key ∧
  c.govProgram = byteArrayReadPubkey d.ix 49 ∧ c.govRealm = byteArrayReadPubkey d.ix 81 ∧
  c.initEpochMint = byteArrayReadU64 d.ix 1 ∧ c.rampStep = byteArrayReadU64 d.ix 9 ∧
  c.terminalEpochMint = byteArrayReadU64 d.ix 17 ∧ c.epochLenSlots = byteArrayReadU64 d.ix 25 ∧
  c.activationDelayEpochs = byteArrayReadU64 d.ix 33 ∧ c.maxTargets = byteArrayReadU64 d.ix 41 ∧
  c.genesisSlot = 0 ∧ c.activeMintBps = 10000 ∧ c.pendingMintBps = 0 ∧ c.pendingMintActivateEpoch = 0 ∧
  c.targetCount = 0 ∧ c.pendingMintPropId = 0 ∧ c.weightReserve = 0 ∧ d.OnlyChanges [d.cfg.key]

end Percolator.Incentives
