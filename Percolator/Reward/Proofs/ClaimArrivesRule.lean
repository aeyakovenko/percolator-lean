import LeanSVM.Verify.CallTokens
import Percolator.Reward.Proofs.ClaimArrivesWitness

/-!
# Percolator.Reward.Proofs.ClaimArrivesRule

The `cpi` of the witness of `ClaimArrives`, which answers with what Percolator Core leaves, obeys the token program's
signature rule: the premise of `VaultCoversDebts` and `EscrowHoldsBids` can be met with the real Core.
-/
set_option autoImplicit false

namespace Percolator.Reward.Proofs.ClaimArrivesWitness

open LeanSVM LeanSVM.Verify LeanSVM.Verify.ConstructiveChainAuto
open Percolator Percolator.Core.Abi

/-- Where only the balance rose, the rule holds whoever signed. -/
theorem rule_of_balance {look : Pubkey → ChainAcct} {rentMin : Nat} {signers : List Pubkey} {a b : ChainAcct}
    (init : a.isInitSplTokenV1)
    (only : Percolator.Core.Audit.OnlyBalance a b) (plain : a.splIsNative = 0)
    (more : a.splAmount.toNat ≤ b.splAmount.toNat) : TokenAccountRule look rentMin signers a (some b) := by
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
  exact .inl ⟨b, rfl,
    ⟨⟨owner.trans init.1, size.trans init.2.1, .inl ((byte 108 (by omega)).trans init.2.2)⟩, key 0 (by omega),
      key 32 (by omega), word 72 (by omega), key 76 (by omega), word 129 (by omega), key 133 (by omega),
      word 109 (by omega), Nat.le_of_eq (congrArg UInt64.toNat (lamports plain).symm), .inl (byte 108 (by omega)),
      .inl more, fun native => absurd plain native⟩⟩

theorem ofFn_memory (mem : UInt64 → UInt8) (n : Nat) (p : UInt64) :
    List.ofFn (fun i : Fin n => mem (p + UInt64.ofNat i.val)) = memReadBytes mem p n := by
  induction n generalizing p with
  | zero => rfl
  | succ n ih =>
    rw [List.ofFn_succ]
    have head : p + UInt64.ofNat 0 = p := UInt64.add_zero p
    have tail : (fun i : Fin n => mem (p + UInt64.ofNat i.succ.val)) =
        fun i : Fin n => mem (p + 1 + UInt64.ofNat i.val) := funext fun i => congrArg mem (by
      change p + UInt64.ofNat (i.val + 1) = p + 1 + UInt64.ofNat i.val
      rw [UInt64.add_assoc, show (1 : UInt64) = UInt64.ofNat 1 from rfl, ← UInt64.ofNat_add, Nat.add_comm])
    rw [tail, ih (p + 1), Fin.val_zero, head]
    rfl

/-- What a claim on this chain leaves of the quote vault. -/
theorem destPaid (d : Percolator.Core.Audit.PotPayout.Call .reward) (ok : d.ok)
    (metas : d.metas = metasOf claimAccounts)
    (start : d.c = chain) :
    Percolator.Core.Audit.OnlyBalance (chain.acctOrEmpty abiWDestKey) (d.committed.acctOrEmpty abiWDestKey) ∧
    (chain.acctOrEmpty abiWDestKey).splAmount.toNat ≤ (d.committed.acctOrEmpty abiWDestKey).splAmount.toNat := by
  have paid := Percolator.Core.Audit.PotPayout.tokensArrive .reward d ok
  have seven : 7 ≤ d.metas.length := d.enough
  have destKey : d.dest.key = abiWDestKey := by
    have at_ : (d.metas[3]'(by omega)).key = ((metasOf claimAccounts)[3]'(by decide)).key := by simp only [metas]
    exact at_
  have destOld : d.dest.old = chain.acctOrEmpty abiWDestKey := by
    rw [← destKey, ← start]
    rfl
  have bytes := paid.destinationBytes
  change Percolator.Core.Audit.OnlyBalance d.dest.old (d.committed.acctOrEmpty d.dest.key) at bytes
  have arrived := paid.arrived
  change (d.committed.acctOrEmpty d.dest.key).splAmount.toNat = d.dest.old.splAmount.toNat + d.amount.toNat at arrived
  rw [destOld, destKey] at bytes arrived
  exact ⟨bytes, Nat.le_trans (Nat.le_add_right ..) (Nat.le_of_eq arrived.symm)⟩

theorem keeps_token_rule (d : Deployment) (rent : RentSysvar)
    (vaultSigns : ¬ ExternalCannotSign d.isOffCurve d.isProgPda d.userSigns abiVaultKey) :
    CalleeKeepsTokenRule d rent cpi := by
  intro mem mem' inv known run
  unfold cpi at run
  by_cases here : memReadPubkey mem inv.progKeyPtr = abiVaultPid
  rotate_left
  · rw [ite_eq_right here] at run
    have fails := defaultCpiHandler_other_fails known
    rw [run] at fails
    exact absurd (show (0 : UInt64) = 1 from fails) (by decide)
  rw [ite_eq_left here] at run
  by_cases shown : Presents mem inv abiVaultPid claimData claimAccounts chain
  rotate_left
  · rw [ite_eq_right shown] at run
    exact absurd (congrArg Prod.fst run) (show (1 : UInt64) ≠ 0 by decide)
  rw [ite_eq_left shown] at run
  obtain rfl : written mem inv = mem' := congrArg Prod.snd run
  refine ⟨[abiVaultKey], fun s listed => .inr (.inl (List.mem_singleton.mp listed ▸ vaultSigns)),
    fun info member allows => ?_⟩
  obtain ⟨i, a, declared, at_i⟩ := indexed shown member
  have snapshot := at_ shown declared at_i
  have length := shown.lengths info member
  have slot := shown.slots info member
  have bound := slot.high
  have low := slot.low
  have under : ACC_MEM_LO.toNat = 17179869184 := by decide
  have h8 : (8 : UInt64).toNat = 8 := rfl
  have lengthNow : memReadU64 (written mem inv) (info.lamportsPtr + 8) = memReadU64 mem (info.lamportsPtr + 8) := by
    have at8 : (info.lamportsPtr + 8).toNat = info.lamportsPtr.toNat + 8 := by
      rw [u64_add_toNat_noWrap (by omega), h8]
    exact word shown member (by omega) (by omega)
  have lamportsNow : memReadU64 (written mem inv) info.lamportsPtr = memReadU64 mem info.lamportsPtr :=
    word shown member (by omega) (by omega)
  have ownerNow : memReadPubkey (written mem inv) info.ownerPtr = memReadPubkey mem info.ownerPtr := by
    have h32 : (32 : UInt64).toNat = 32 := rfl
    have at32 : info.ownerPtr.toNat = info.lamportsPtr.toNat - 32 := by
      rw [slot.owner, UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by omega)), h32]
    have each (o : UInt64) (inside : o.toNat ≤ 24) :
        memReadU64 (written mem inv) (info.ownerPtr + o) = memReadU64 mem (info.ownerPtr + o) := by
      have sum : (info.ownerPtr + o).toNat = info.lamportsPtr.toNat - 32 + o.toNat := by
        rw [u64_add_toNat_noWrap (by omega), at32]
      exact word shown member (by omega) (by omega)
    unfold memReadPubkey
    rw [each 8 (by decide), each 16 (by decide), each 24 (by decide)]
    have first := each 0 (by decide)
    rw [UInt64.add_zero] at first
    rw [first]
  have dataWas : (cpiChainAcct mem info).data = (chain.acctOrEmpty a.1).data := by
    have bytes := congrArg (·.data) snapshot
    simp only [cpiSnapshot, CpiAccountSnapshot.of] at bytes
    refine ByteArray.ext (Array.toList_inj.mp ?_)
    rw [← bytes, show (cpiChainAcct mem info).data.data.toList = _ from Array.toList_ofFn, ofFn_memory, ← length]
  -- the call may write no mint: the one mint it passes is read-only
  have notMint : ∀ a ∈ claimAccounts, ∀ w ∈ claimAccounts, w.2.1 = true → w.1 = (chain.acctOrEmpty a.1).key →
      (chain.acctOrEmpty a.1).data.size ≠ 82 := by decide +kernel
  have mayWrite : ∃ w ∈ claimAccounts, w.2.1 = true ∧ w.1 = (chain.acctOrEmpty a.1).key := by
    unfold cpiMetaAllowsWrite at allows
    split at allows
    · exact nomatch allows
    obtain ⟨m, listed, both⟩ := List.any_eq_true.mp allows
    rw [Bool.and_eq_true] at both
    have inMetas := List.mem_map_of_mem
      (f := fun m : CpiAccountMeta => (memReadBytes mem m.pubkeyPtr 32, m.isWritable, m.isSigner)) listed
    rw [shown.metas] at inMetas
    obtain ⟨w, inList, same⟩ := List.mem_map.mp inMetas
    refine ⟨w, inList, (congrArg (·.2.1) same).trans both.1, pubkeyToBytes_injective ?_⟩
    have key := congrArg (·.key) snapshot
    simp only [cpiSnapshot, CpiAccountSnapshot.of] at key
    rw [show pubkeyToBytes w.1 = _ from congrArg Prod.fst same, ← key, memReadBytes_32_eq_pubkeyToBytes_mem,
      memReadBytes_32_eq_pubkeyToBytes_mem, (memEq32_iff_memReadPubkey ..).mp both.2]
  obtain ⟨w, inList, writes, isKey⟩ := mayWrite
  have noMint := notMint a (List.mem_of_getElem? declared) w inList writes isKey
  have sizeNow : (cpiChainAcct (written mem inv) info).data.size = (chain.acctOrEmpty a.1).data.size := by
    rw [← dataWas]
    simp [cpiChainAcct, ByteArray.size, lengthNow]
  refine ⟨fun live => ?_, fun mint => absurd (dataWas ▸ mint.2.1) noMint, fun _ b after mint => ?_⟩
  rotate_left
  · cases after
    exact absurd (sizeNow.symm.trans mint.2.1) noMint
  have sized : (chain.acctOrEmpty a.1).data.size = 165 := dataWas ▸ live.2.1
  have which : ∀ a ∈ claimAccounts, (chain.acctOrEmpty a.1).data.size = 165 →
      ((chain.acctOrEmpty a.1).splOwner = abiVaultKey) ∨ (a.1 = abiWDestKey ∧ a.2.1 = true) := by decide +kernel
  rcases which a (List.mem_of_getElem? declared) sized with isVault | ⟨isDest, writable⟩
  · refine .inr (.inl (.inl ?_))
    change byteArrayReadPubkey (cpiChainAcct mem info).data 32 ∈ _
    rw [dataWas]
    exact List.mem_singleton.mpr isVault
  have dataNow : (cpiChainAcct (written mem inv) info).data = (left.acctOrEmpty a.1).data := by
    have bytes := data_at shown declared at_i writable
    refine ByteArray.ext (Array.toList_inj.mp ?_)
    rw [show (cpiChainAcct (written mem inv) info).data.data.toList = _ from Array.toList_ofFn, ofFn_memory,
      lengthNow, ← length, bytes]
  obtain ⟨bytes, more⟩ :
      Percolator.Core.Audit.OnlyBalance (chain.acctOrEmpty abiWDestKey) (left.acctOrEmpty abiWDestKey) ∧
      (chain.acctOrEmpty abiWDestKey).splAmount.toNat ≤ (left.acctOrEmpty abiWDestKey).splAmount.toNat :=
    destPaid coreCall coreOk rfl rfl
  rw [← isDest] at bytes more
  have facts : (chain.acctOrEmpty abiWDestKey).isInitSplTokenV1 ∧ (chain.acctOrEmpty abiWDestKey).splIsNative = 0 := by
    unfold ChainAcct.isInitSplTokenV1
    decide +kernel
  have ownerWas : (cpiChainAcct mem info).owner = (chain.acctOrEmpty a.1).owner := by
    have owner := congrArg (·.owner) snapshot
    simp only [cpiSnapshot, CpiAccountSnapshot.of] at owner
    exact pubkeyToBytes_injective ((memReadBytes_32_eq_pubkeyToBytes_mem _ _).symm.trans owner)
  have lamportsWas : (cpiChainAcct mem info).lamports = (chain.acctOrEmpty a.1).lamports :=
    congrArg (·.lamports) snapshot
  have init : (cpiChainAcct mem info).isInitSplTokenV1 := ⟨live.1, live.2.1, by
    change byteArrayRead (cpiChainAcct mem info).data 108 = 1
    rw [dataWas, isDest]
    exact facts.1.2.2⟩
  refine rule_of_balance init ?_ ?_ ?_
  · obtain ⟨owner, size, lamports, same⟩ := bytes
    refine ⟨?_, ?_, fun plain => ?_, fun j out => ?_⟩
    · change memReadPubkey (written mem inv) info.ownerPtr = (cpiChainAcct mem info).owner
      rw [ownerNow]
      rfl
    · rw [dataNow, dataWas]
      exact size
    · change memReadU64 (written mem inv) info.lamportsPtr = memReadU64 mem info.lamportsPtr
      exact lamportsNow
    · rw [dataNow, dataWas]
      exact same j out
  · change byteArrayReadU32 (cpiChainAcct mem info).data 109 = 0
    rw [dataWas, isDest]
    exact facts.2
  · unfold ChainAcct.splAmount
    rw [dataNow, dataWas]
    exact more

#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Reward.Proofs.ClaimArrivesWitness."

end Percolator.Reward.Proofs.ClaimArrivesWitness
