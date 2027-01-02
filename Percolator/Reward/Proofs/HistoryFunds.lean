import Percolator.Core.Audit.Plain
import Percolator.Reward.Proofs.History

/-!
# Percolator.Reward.Proofs.HistoryFunds

The money of one reward. Its quote vault and its escrow are token accounts that only the reward's address can take
from; the vault covers what the reward records, the escrow the bids of the epoch that is not settled.
-/
set_option autoImplicit false

namespace Percolator.Reward.Proofs.History

open LeanSVM LeanSVM.Verify LeanSVM.Verify.ConstructiveChainAuto
open Percolator Percolator.Reward Percolator.Reward Percolator.Reward.Handlers Percolator.Reward.Audit.History

/-- A classic token account of `mint` that only `auth` can take from. -/
structure Held (a : ChainAcct) (mint auth : Pubkey) : Prop where
  token : IsLiveSplAccount a
  live : a.lamports ≠ 0
  mint_ : a.splMint = mint
  owner : a.splOwner = auth
  noDelegate : a.splDelegateOpt = 0
  noClose : a.splCloseAuthOpt = 0

/-- The balance does not fall, except that of wrapped SOL, which can be set to the lamports less a rent minimum of at
most `m`. -/
def AmountKept (m : Nat) (a b : ChainAcct) : Prop := a.splAmount.toNat ≤ b.splAmount.toNat ∨
  a.splIsNative ≠ 0 ∧ min a.splAmount.toNat (a.lamports.toNat - m) ≤ b.splAmount.toNat

theorem AmountKept.of_le {m : Nat} {a b : ChainAcct} (le : a.splAmount.toNat ≤ b.splAmount.toNat) : AmountKept m a b :=
  .inl le

theorem AmountKept.plain {m : Nat} {a b : ChainAcct} (kept : AmountKept m a b) (plain : a.splIsNative = 0) :
    a.splAmount.toNat ≤ b.splAmount.toNat := kept.elim id fun h => absurd plain h.1

/-- Bids that the balance covered, with `m` lamports to spare, stay covered. -/
theorem AmountKept.covers {m n : Nat} {a b : ChainAcct} (kept : AmountKept m a b) (holds : n ≤ a.splAmount.toNat)
    (spare : a.splIsNative ≠ 0 → n + m ≤ a.lamports.toNat) : n ≤ b.splAmount.toNat := by
  rcases kept with le | ⟨native, le⟩
  · omega
  · have := spare native
    omega

/-- A token account stays one of the same kind and owner, wrapped SOL or not, with no fewer lamports and, as
`AmountKept` says, tokens. -/
def Grows (m : Nat) (a b : ChainAcct) : Prop := ∀ mint auth, Held a mint auth →
  Held b mint auth ∧ AmountKept m a b ∧ a.lamports.toNat ≤ b.lamports.toNat ∧ b.splIsNative = a.splIsNative

theorem Grows.same {m : Nat} {a b : ChainAcct} (same : b = a) : Grows m a b := by
  subst same
  exact fun _ _ held => ⟨held, .of_le (Nat.le_refl _), Nat.le_refl _, rfl⟩

/-- Where only the balance changed. -/
theorem Held.balance {a b : ChainAcct} {mint auth : Pubkey} (held : Held a mint auth)
    (only : Percolator.Core.Audit.OnlyBalance a b) (lives : b.lamports ≠ 0) :
    Held b mint auth ∧ b.splIsNative = a.splIsNative := by
  obtain ⟨owner, size, lamports, bytes⟩ := only
  have byte (i : Nat) (out : i < 64 ∨ 72 ≤ i) : byteArrayRead b.data i = byteArrayRead a.data i := bytes i out
  have word (o : Nat) (out : o + 4 ≤ 64 ∨ 72 ≤ o) : byteArrayReadU32 b.data o = byteArrayReadU32 a.data o := by
    unfold byteArrayReadU32
    rw [byte o (by omega), byte (o + 1) (by omega), byte (o + 2) (by omega), byte (o + 3) (by omega)]
  have key (o : Nat) (out : o + 32 ≤ 64 ∨ 72 ≤ o) : byteArrayReadPubkey b.data o = byteArrayReadPubkey a.data o := by
    have long (q : Nat) (inside : o ≤ q ∧ q + 8 ≤ o + 32) :
        byteArrayReadU64 b.data q = byteArrayReadU64 a.data q := by
      unfold byteArrayReadU64
      rw [word q (by omega), word (q + 4) (by omega)]
    unfold byteArrayReadPubkey
    rw [long o (by omega), long (o + 8) (by omega), long (o + 16) (by omega), long (o + 24) (by omega)]
  obtain ⟨⟨program, sized, state⟩, -, mint_, owned, delegate, close⟩ := held
  have stateNow : b.splState = a.splState := byte 108 (by omega)
  exact ⟨⟨⟨owner.trans program, size.trans sized, stateNow ▸ state⟩, lives,
    (key 0 (by omega)).trans mint_, (key 32 (by omega)).trans owned, (word 72 (by omega)).trans delegate,
    (word 129 (by omega)).trans close⟩, word 109 (by omega)⟩

theorem lamports_live {a b : UInt64} (live : a ≠ 0) (more : a.toNat ≤ b.toNat) : b ≠ 0 := fun zero => by
  apply live
  apply UInt64.toNat_inj.mp
  rw [zero] at more
  exact Nat.le_zero.mp more

theorem Grows.balance {m : Nat} {a b : ChainAcct} (only : Percolator.Core.Audit.OnlyBalance a b)
    (more : a.splAmount.toNat ≤ b.splAmount.toNat) (paid : a.lamports.toNat ≤ b.lamports.toNat) : Grows m a b :=
  fun _ _ held =>
    have kept := held.balance only (lamports_live held.live paid)
    ⟨kept.1, .of_le more, paid, kept.2⟩

/-- Where only the lamports changed, and did not fall. -/
theorem Grows.lamports {m : Nat} {a b : ChainAcct} {l : UInt64} (same : b = { a with lamports := l })
    (more : a.lamports.toNat ≤ l.toNat) : Grows m a b := by
  subst same
  intro mint auth held
  obtain ⟨token, live, mint_, owned, delegate, close⟩ := held
  exact ⟨⟨token, lamports_live live more, mint_, owned, delegate, close⟩, .of_le (Nat.le_refl _), more, rfl⟩

/-- The token program's rule, where the account's owner is nobody who signed. -/
theorem Grows.rule {m rentMin : Nat} {look : Pubkey → ChainAcct} {signers : List Pubkey} {a b : ChainAcct}
    (rule : TokenAccountRule look rentMin signers a (some b)) (unsigned : ¬ Authorizes look signers a.splOwner)
    (ours : a.splOwner ≠ systemProgId ∧ a.splOwner ≠ incineratorId) (low : a.splIsNative ≠ 0 → rentMin ≤ m)
    (mint auth : Pubkey) (held : Held a mint auth) :
    Held b mint auth ∧ AmountKept m a b ∧ a.lamports.toNat ≤ b.lamports.toNat ∧ b.splIsNative = a.splIsNative := by
  rcases rule with ⟨b', is, kept⟩ | h | ⟨nz, -⟩ | ⟨nz, -⟩ | h | h
  · cases is
    obtain ⟨_, live, mint', owned', delegate', close'⟩ := held
    refine ⟨⟨kept.still, lamports_live live kept.lamports, kept.mint.trans mint', kept.owner.trans owned',
      kept.delegateOpt.trans delegate', kept.closeOpt.trans close'⟩, ?_, kept.lamports, kept.native⟩
    rcases kept.amount with le | ⟨native, le⟩
    · exact .inl le
    · refine .inr ⟨native, ?_⟩
      have := low native
      omega
  · exact absurd h unsigned
  · exact absurd held.noDelegate nz
  · exact absurd held.noClose nz
  · exact absurd h ours.1
  · exact absurd h ours.2

/-- What the money of the reward `cfg` is when it is in order. -/
structure Funds (pid cfg : Pubkey) (m : Nat) (c : Chain) : Prop where
  accounts : ∃ auth, IsAuthority c pid cfg auth ∧
    Held (c.acctOrEmpty (rewardAt c cfg).quoteVault) (rewardAt c cfg).quoteMint auth ∧
    Held (c.acctOrEmpty (rewardAt c cfg).targetEscrow) (rewardAt c cfg).targetMint auth
  vaultPlain : (c.acctOrEmpty (rewardAt c cfg).quoteVault).splIsNative = 0
  escrowKind : (c.acctOrEmpty (rewardAt c cfg).targetEscrow).splIsNative ≠ 0 ↔
    (rewardAt c cfg).targetMint = Audit.InitReward.wrappedSol
  owed : (rewardAt c cfg).pendingClaims.toNat + (rewardAt c cfg).activeQuote.toNat ≤ vaultHolds c cfg
  bids : ∀ e, IsEpoch c pid e → (epochAt c e).cfg = cfg → (epochAt c e).settled = 0 →
    (epochAt c e).totalBids.toNat ≤ escrowHolds c cfg ∧ (epochAt c e).pot.toNat ≤ (rewardAt c cfg).activeQuote.toNat
  /-- A wrapped SOL escrow holds the rent minimum `m` of `SolRent`. -/
  backing : (rewardAt c cfg).targetMint = Audit.InitReward.wrappedSol →
    m ≤ (c.acctOrEmpty (rewardAt c cfg).targetEscrow).lamports.toNat
  /-- A wrapped SOL escrow keeps lamports above the bids, so that the transfer leaves it alive, and `m` above them,
  so that `SyncNative` leaves them in the balance. -/
  sol : ∀ e, IsEpoch c pid e → (epochAt c e).cfg = cfg → (epochAt c e).settled = 0 →
    (rewardAt c cfg).targetMint = Audit.InitReward.wrappedSol →
    (epochAt c e).totalBids.toNat < (c.acctOrEmpty (rewardAt c cfg).targetEscrow).lamports.toNat ∧
    (epochAt c e).totalBids.toNat + m ≤ (c.acctOrEmpty (rewardAt c cfg).targetEscrow).lamports.toNat

variable {pid cfg : Pubkey} {m : Nat} {c c' : Chain}

/-- Where the reward's record and its open epochs stay and its token accounts only grow. -/
theorem Funds.mono (funds : Funds pid cfg m c) (same : rewardAt c' cfg = rewardAt c cfg)
    (epochs : ∀ e, IsEpoch c' pid e → (epochAt c' e).cfg = cfg → (epochAt c' e).settled = 0 →
      IsEpoch c pid e ∧ epochAt c' e = epochAt c e)
    (vault : Grows m (c.acctOrEmpty (rewardAt c cfg).quoteVault) (c'.acctOrEmpty (rewardAt c cfg).quoteVault))
    (escrow : Grows m (c.acctOrEmpty (rewardAt c cfg).targetEscrow)
      (c'.acctOrEmpty (rewardAt c cfg).targetEscrow)) :
    Funds pid cfg m c' := by
  obtain ⟨auth, is, heldV, heldE⟩ := funds.accounts
  obtain ⟨newV, moreV, -, markV⟩ := vault _ _ heldV
  obtain ⟨newE, moreE, paidE, markE⟩ := escrow _ _ heldE
  refine ⟨⟨auth, ?_, ?_, ?_⟩, ?_, ?_, ?_, fun e isE ofCfg open_ => ?_, fun sol => ?_,
    fun e isE ofCfg open_ sol => ?_⟩
  · unfold IsAuthority authoritySeeds at is ⊢
    rwa [same]
  · rw [same]
    exact newV
  · rw [same]
    exact newE
  · rw [same, markV]
    exact funds.vaultPlain
  · rw [same, markE]
    exact funds.escrowKind
  · unfold vaultHolds
    rw [same]
    exact Nat.le_trans funds.owed (moreV.plain funds.vaultPlain)
  · obtain ⟨was, at_⟩ := epochs e isE ofCfg open_
    rw [at_] at ofCfg open_ ⊢
    unfold escrowHolds
    rw [same]
    have old := funds.bids e was ofCfg open_
    refine ⟨moreE.covers old.1 fun native => ?_, old.2⟩
    exact (funds.sol e was ofCfg open_ (funds.escrowKind.mp native)).2
  · rw [same] at sol ⊢
    exact Nat.le_trans (funds.backing sol) paidE
  · obtain ⟨was, at_⟩ := epochs e isE ofCfg open_
    rw [at_] at ofCfg open_ ⊢
    rw [same] at sol ⊢
    have old := funds.sol e was ofCfg open_ sol
    exact ⟨Nat.lt_of_lt_of_le old.1 paidE, Nat.le_trans old.2 paidE⟩

/-- Nobody but the program signs for a reward's address. -/
theorem authority_alone {dep : Deployment} (addresses : AuthorityIsOurs dep cfg) {auth : Pubkey}
    (is : IsAuthority c dep.progId cfg auth) :
    dep.isProgPda auth ∧ dep.isOffCurve auth ∧ ¬ dep.pdaSigns auth :=
  addresses _ _ is

theorem not_signed {dep : Deployment} (addresses : AuthorityIsOurs dep cfg) {auth : Pubkey} {sg : List Pubkey}
    (is : IsAuthority c dep.progId cfg auth)
    (signed : ExtendedSignerOk dep.isOffCurve dep.userSigns dep.pdaSigns sg) : auth ∉ sg := by
  intro member
  obtain ⟨-, off, never⟩ := authority_alone addresses is
  rcases signed auth member with h | h
  · exact h.2 off
  · exact never h.1

theorem not_external {dep : Deployment} (addresses : AuthorityIsOurs dep cfg) {auth : Pubkey}
    (is : IsAuthority c dep.progId cfg auth) :
    ExternalCannotSign dep.isOffCurve dep.isProgPda dep.userSigns auth :=
  have facts := authority_alone addresses is
  .inl ⟨facts.2.1, facts.1⟩

/-- An account that the reward's address can take from is none of the program's. -/
theorem Held.foreign {a : ChainAcct} {mint auth : Pubkey} (held : Held a mint auth) (program : pid ≠ splTokenProgId) :
    a.owner ≠ pid := fun own => program (own.symm.trans held.token.1)

end Percolator.Reward.Proofs.History
