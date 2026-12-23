import Percolator.Governance.Proofs.LockPromises

/-!
# A staked voter gets their coins back (`S13`)

The promises are `UnlockCoins.Works` and `UnlockCoins.Effect` in `Governance/Audit/Lock.lean`. Both theorems here use
the older words of `Governance/Proofs/OldWords.lean`. They speak of the whole stake: the owner alone signs, and nobody
else has to act or agree.
-/
set_option autoImplicit false

namespace Percolator.Verify.PromiseGovIncRewardFwd
open LeanSVM LeanSVM.Verify LeanSVM.Verify.ConstructiveChainAuto Percolator.GovernanceModule
open Percolator.Governance.Audit Percolator.Governance.Proofs

/-- A voter whose escrow holds coins, and an UnlockVoteCoins for all of them that only this voter signs. The last
    field is what SPL Token asks for: among other things that the vault holds the coins, and that neither the vault
    nor `coins` is frozen. -/
structure UnlockReady (pid : Pubkey) (metas : List TxAccMeta) (data : ByteArray) (c : Chain)
    (realm escrow owner coins mint vault authority : Pubkey) : Prop where
  usual : Usual c 2 [realm, escrow, owner, coins, mint, vault, authority, splTokenProgId] [escrow, coins, vault] [owner]
    metas data
  authoritySize : (c.acctOrEmpty authority).data.size ≤ MAX_ACCOUNT_DATA_LEN.toNat
  isRealm : IsRealm pid c realm
  sameMint : mint = (realmAt c realm).mint
  sameVault : vault = (realmAt c realm).escrowVault
  isEscrow : IsEscrow pid c escrow
  sameRealm : (escrowAt c escrow).realm = realm
  sameOwner : (escrowAt c escrow).owner = owner
  all : byteArrayReadU64 data 1 = (escrowAt c escrow).amount
  derived : pdaDerive (pda3SeedsBytes TAG_GOV_ESCROW realm (realmAt c realm).escAuthBump) (pubkeyToBytes pid) =
    pubkeyToBytes authority
  offCurve : ConcreteIsOffCurvePda authority
  transfer : SplTransferFacts (c.acctOrEmpty vault) (c.acctOrEmpty mint) (c.acctOrEmpty coins) mint authority
    (byteArrayReadU64 data 1) (byteArrayRead (c.acctOrEmpty mint).data 44)

variable {pid : Pubkey} {metas : List TxAccMeta} {data : ByteArray} {c : Chain}
  {realm escrow owner coins mint vault authority : Pubkey}

/-- When the lock is over, the unlock succeeds. The escrow is empty afterwards, the token account that the owner chose
    received the whole stake from the vault, and no other account changed. -/
theorem gov_unlock_step (ready : UnlockReady pid metas data c realm escrow owner coins mint vault authority)
    (over : (escrowAt c escrow).unlockSlot ≤ c.slot) :
    ∃ c', Did pid 2 [realm, escrow, owner, coins, mint, vault, authority, splTokenProgId] [owner] data c c' ∧
      (escrowAt c' escrow).amount = 0 ∧
      Transferred c c' mint vault coins authority (escrowAt c escrow).amount ∧
      OnlyChanges c c' [escrow, coins, vault] := by
  obtain ⟨c', did⟩ := Lock.did_of_accepted ready.usual.bounds ready.usual.names
    ⟨Nat.lt_of_lt_of_le (by decide) ready.usual.amount.1, ready.usual.opcode⟩
    (Lock.unlockWorks pid [owner] metas data c realm escrow owner coins mint vault authority ready.usual
      List.mem_cons_self ready.authoritySize ready.isRealm ready.sameMint ready.sameVault ready.isEscrow
      ready.sameRealm ready.sameOwner
      over (ready.all ▸ UInt64.le_refl _) ready.derived ready.offCurve ready.transfer)
  obtain ⟨_, _, _, _, _, _, _, moved, _, _, _, _, _, left, _, others⟩ :=
    Lock.unlockPaysTheOwner _ _ _ _ _ _ _ _ _ _ _ _ _ did
  refine ⟨c', did, ?_, ready.all ▸ moved, others⟩
  rw [left, ready.all]
  exact UInt64.sub_self _

/-- The size limits of an instruction do not depend on the time. -/
private theorem bounds_later {signers : List Pubkey} (now : UInt64) (bounds : AgaveTxBounds c metas signers data) :
    AgaveTxBounds { c with slot := now } metas signers data := by
  have same : ∀ (rest : List TxAccMeta) (seen : List Pubkey),
      txAccSpecsAux { c with slot := now } metas signers seen rest = txAccSpecsAux c metas signers seen rest := by
    intro rest
    induction rest with
    | nil => exact fun _ => rfl
    | cons m rest ih => exact fun seen => congrArg _ (ih (m.key :: seen))
  refine ⟨bounds.1, bounds.2.1, ?_⟩
  rw [txAccSpecs, same]
  exact bounds.2.2

/-- The owner of a stake waits, for any time that is long enough, and then sends one transaction that only they sign.
    It pays the whole stake, and no account of anybody else changes. `c'` is the chain right after the instruction;
    at the end of the transaction Solana removes accounts without lamports. -/
theorem gov_staked_voter_exits_after_lock
    (ready : UnlockReady pid metas data c realm escrow owner coins mint vault authority)
    {now : UInt64} (later : c.slot.toNat ≤ now.toNat) (over : (escrowAt c escrow).unlockSlot ≤ now) :
    ∃ isOffCurve isProgPda ms calls c',
      Transactions (governance pid isOffCurve isProgPda) c (reapZeroLamportAccounts c')
        [[], [.ours ms [owner] data calls]] ∧
      c'.slot = now ∧ (escrowAt c' escrow).amount = 0 ∧
      Transferred c c' mint vault coins authority (escrowAt c escrow).amount ∧
      OnlyChanges c c' [escrow, coins, vault] := by
  let late : Chain := { c with slot := now }
  have readyLate : UnlockReady pid metas data late realm escrow owner coins mint vault authority :=
    ⟨⟨⟨bounds_later now ready.usual.bounds, ready.usual.names, ready.usual.distinct,
      ready.usual.writable, ready.usual.opcode⟩, ready.usual.amount⟩, ready.authoritySize, ready.isRealm,
      ready.sameMint, ready.sameVault,
      ready.isEscrow, ready.sameRealm, ready.sameOwner, ready.all, ready.derived, ready.offCurve, ready.transfer⟩
  obtain ⟨c', ⟨⟨isOffCurve, isProgPda, ms, calls, step, _⟩, _⟩, empty, moved, others⟩ := gov_unlock_step readyLate over
  have slot : c'.slot = now := by
    cases step
    rfl
  refine ⟨isOffCurve, isProgPda, ms, calls, c', ?_, slot, empty, ⟨moved.source, moved.destination, moved.allowed,
    moved.left, moved.arrived, moved.sourceBytes, moved.sourceByOwner, moved.destinationBytes, moved.wrapped,
    moved.unwrapped⟩, others⟩
  exact .cons (s1 := late) (.timePasses later rfl) (.cons (.transaction (.cons step (.nil c'))) (.nil _))

end Percolator.Verify.PromiseGovIncRewardFwd

#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.PromiseGovIncRewardFwd."
