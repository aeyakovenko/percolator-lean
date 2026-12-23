import LeanSVM.Verify.DslAuto
import LeanSVM.Verify.HandlerMeetsPda
import Percolator.Governance.Audit.OpenRealm
import Percolator.Governance.Proofs.Propose

/-!
# Proofs of `Governance/Audit/OpenRealm.lean`
-/
set_option autoImplicit false

namespace Percolator.Governance.Proofs.OpenRealm
open LeanSVM LeanSVM.Verify LeanSVM.Verify.Query LeanSVM.Verify.VerifiedHandler LeanSVM.Verify.DslMultiWrite
open LeanSVM.Verify.DslPdaExt LeanSVM.Verify.CheckedDispatch LeanSVM.Verify.HandlerContract
open Percolator.GovernanceModule Percolator.Governance.Audit
open Percolator.Governance.Proofs.Lock (u32_low dispatch_eq)
open Percolator.Governance.Proofs.Propose (byte4 byte5)
open GovernanceModule.OpenRealm (handler vaultAuthority)

/-! ### The address of the vault authority -/

theorem canonical_eq (d : Audit.OpenRealm) :
    vaultAuthority.canonical d.inputs = tryFindPda (vaultSeeds d.realm.key) (pubkeyToBytes d.pid) := by
  unfold PdaSeeds.canonical
  exact congrArg (tryFindPda · _) ((List.append_nil _).trans (List.append_nil _))

theorem address_bump (d : Audit.OpenRealm) (ok : vaultAuthority.matchesPda d.inputs = true) :
    CanonicalBump (vaultSeeds d.realm.key) d.pid d.authority.key (vaultAuthority.bump d.inputs) := by
  rw [PdaCheck.matchesPda_iff, canonical_eq] at ok
  exact ok

theorem address_iff (d : Audit.OpenRealm) : vaultAuthority.matchesPda d.inputs = true ↔
    AtCanonical (vaultSeeds d.realm.key) d.pid d.authority.key := by
  refine ⟨fun ok => ⟨_, address_bump d ok⟩, fun ⟨bump, found⟩ => ?_⟩
  unfold CanonicalBump at found
  have same : vaultAuthority.bump d.inputs = bump := by
    unfold PdaCheck.bump
    rw [canonical_eq, found]
    rfl
  rw [PdaCheck.matchesPda_iff, canonical_eq, same]
  exact found

/-! ### The handler -/

theorem row_eq : handleInitGovRealm =
    exactly 4 (Handler.entryPda vaultAuthority handler GErr.aliased) Err.invalidArgument :=
  funext fun _ => DslEvent.verifiedBody_eq _ _

theorem member : ((0 : UInt8), exactly 4 (Handler.entryPda vaultAuthority handler GErr.aliased)
    Err.invalidArgument) ∈ rows := by
  rw [← row_eq]
  exact List.Mem.head _

theorem safe (signer : PdaSigner (Fin 4)) (now : UInt64) : (handler signer now).toUpdateN.Safe := by
  dsl_safe handler signer now
theorem bounded (signer : PdaSigner (Fin 4)) (now : UInt64) : (handler signer now).toUpdateN.Bounded := by
  dsl_bounded handler signer now

theorem mint_iff (d : Audit.OpenRealm) : GovernanceModule.OpenRealm.mintOk.eval d.inputs = .ok () ↔
    d.mint.old.owner = splTokenProgId ∧ byteArrayRead d.mint.old.data 45 = 1 ∧
      byteArrayReadU32 d.mint.old.data 46 = 0 := by
  dsl_unpack GovernanceModule.OpenRealm.mintOk
  rw [DslPubkeyQuery.requireKeyEqConst_eval_ok_iff]
  rfl

theorem vault_iff (d : Audit.OpenRealm) : GovernanceModule.OpenRealm.vaultOk.eval d.inputs = .ok () ↔
    d.vault.old.splMint = d.mint.key ∧ d.vault.old.splOwner = d.authority.key ∧ d.vault.old.splDelegateOpt = 0 ∧
      d.vault.old.splState = 1 ∧ d.vault.old.splIsNative = 0 ∧ d.vault.old.splCloseAuthOpt = 0 := by
  dsl_unpack GovernanceModule.OpenRealm.vaultOk
  rfl

/-- What the handler reads. -/
theorem read_iff (d : Audit.OpenRealm) (signer : PdaSigner (Fin 4)) (v : GovernanceModule.OpenRealm.Terms) :
    (handler signer d.c.slot).read.eval d.inputs = .ok v ↔
      GovernanceModule.OpenRealm.mintOk.eval d.inputs = .ok () ∧
      GovernanceModule.OpenRealm.vaultOk.eval d.inputs = .ok () ∧
      0 < d.period ∧ ⟨d.mint.key, d.vault.key, d.period⟩ = v := by
  dsl_unpack handler
  rfl

/-- The sizes of the accounts, as the handler reads them. -/
theorem size_iff (d : Audit.OpenRealm) (i : Fin 4) (size : UInt64) :
    UInt64.ofNat (d.inputs.acct i).data.size = size ↔ (d.c.acctOrEmpty (d.key i)).data.size = size.toNat := by
  have small : (d.c.acctOrEmpty (d.key i)).data.size < 2 ^ 64 := by
    have := d.fits.2.1 (d.metas[i.val]'(Nat.lt_of_lt_of_le i.isLt d.enough)) (List.getElem_mem _)
    exact Nat.lt_of_le_of_lt (Nat.le_add_right _ _) this
  constructor
  · intro same
    rw [← same, UInt64.toNat_ofNat']
    exact (Nat.mod_eq_of_lt small).symm
  · intro same
    change UInt64.ofNat (d.c.acctOrEmpty (d.key i)).data.size = size
    rw [same, UInt64.ofNat_toNat]

theorem specs_iff (d : Audit.OpenRealm) (signer : PdaSigner (Fin 4)) :
    (∀ p ∈ (handler signer d.c.slot).specs, p.2.Sat d.inputs p.1) ↔
      (d.realm.writable ∧ d.realm.signed ∧ IsRecord d.realm.old d.pid GovRealm.size 0) ∧
      d.mint.old.data.size = 82 ∧
      d.vault.old.owner = d.mint.old.owner ∧ d.vault.old.lamports ≠ 0 ∧ d.vault.old.data.size = 165 := by
  constructor
  · intro all
    have realm := all _ (List.Mem.head _)
    have mint := all _ (List.Mem.tail _ (List.Mem.head _))
    have vault := all _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))
    have record := (d.sat_record _ _ rfl rfl rfl rfl (by decide)).mp realm
    exact ⟨⟨record.1 rfl, record.2.1 rfl, record.2.2⟩, (size_iff d _ 82).mp (mint.exactSize _ rfl), vault.owner,
      vault.lamports rfl, (size_iff d _ 165).mp (vault.exactSize _ rfl)⟩
  · rintro ⟨⟨writable, signed, record⟩, mintSize, owner, live, vaultSize⟩
    refine List.forall_mem_cons.mpr ⟨?_, List.forall_mem_cons.mpr ⟨?_, List.forall_mem_cons.mpr ⟨?_, nofun⟩⟩⟩
    · exact (d.sat_record _ _ rfl rfl rfl rfl (by decide)).mpr ⟨fun _ => writable, fun _ => signed, record⟩
    · have size := (size_iff d 1 82).mpr mintSize
      exact {
        writable := nofun
        signer := nofun
        owner := trivial
        minSize := fun _ => UInt64.le_of_eq size.symm
        magic := nofun
        tag := nofun
        lamports := nofun
        exactSize := fun _ same => (Option.some.inj same) ▸ size }
    · have size := (size_iff d 2 165).mpr vaultSize
      exact {
        writable := nofun
        signer := nofun
        owner := owner
        minSize := fun _ => UInt64.le_of_eq size.symm
        magic := nofun
        tag := nofun
        lamports := fun _ => live
        exactSize := fun _ same => (Option.some.inj same) ▸ size }

/-- The conditions, for a call that has the data. -/
theorem meets_iff (d : Audit.OpenRealm) (signer : PdaSigner (Fin 4)) :
    d.Meets (handler signer d.c.slot) ↔
      (d.metas.length = 4 ∧ d.Distinct) ∧ 0 < d.period ∧
      (d.realm.signed ∧ d.realm.writable ∧ IsRecord d.realm.old d.pid GovRealm.size 0) ∧
      Audit.NobodyCanFreeze d.mint.old ∧ OnlyFor d.vault.old d.mint.key d.authority.key := by
  constructor
  · rintro ⟨count, distinct, sat, v, new, read, -⟩
    obtain ⟨mintOk, vaultOk, positive, -⟩ := (read_iff d signer v).mp read
    obtain ⟨⟨writable, signed, record⟩, mintSize, owner, live, vaultSize⟩ := (specs_iff d signer).mp sat
    obtain ⟨spl, initialized, free⟩ := (mint_iff d).mp mintOk
    obtain ⟨ofMint, ofAuthority, noDelegate, state, plain, noClose⟩ := (vault_iff d).mp vaultOk
    exact ⟨⟨count, distinct⟩, positive, ⟨signed, writable, record⟩, ⟨spl, mintSize, initialized, free⟩,
      ⟨owner.trans spl, vaultSize, state⟩, live, ofMint, ofAuthority, noDelegate, noClose, plain⟩
  · rintro ⟨⟨count, distinct⟩, positive, ⟨signed, writable, record⟩, ⟨spl, mintSize, initialized, free⟩,
      ⟨owner, vaultSize, state⟩, live, ofMint, ofAuthority, noDelegate, noClose, plain⟩
    exact ⟨count, distinct, (specs_iff d signer).mpr ⟨⟨writable, signed, record⟩, mintSize, owner.trans spl.symm, live,
      vaultSize⟩, _, (), (read_iff d signer _).mpr ⟨(mint_iff d).mpr ⟨spl, initialized, free⟩,
        (vault_iff d).mpr ⟨ofMint, ofAuthority, noDelegate, state, plain, noClose⟩, positive, rfl⟩, rfl⟩

theorem long (d : Audit.OpenRealm) (ok : d.ok) : 9 ≤ d.ix.size := by
  obtain ⟨_, ran⟩ := RanCalling.exactly d.fits (d.ran_routed (Attempt.Routes.of_rows dispatch_eq member) ok)
  obtain ⟨_, _, same, stack, now, _, none, _, _, _, _, _, _, run, _, _⟩ := ran
  obtain ⟨_, _, _, _, _, _, long, -⟩ := Handler.ran_pda_from handler (fun _ => safe _ _) (fun _ => bounded _ _)
    d.fits same stack now none run
  exact long

theorem whoCan : OpenRealm.WhoCan := by
  intro d
  constructor
  · intro ok
    obtain ⟨met, pda⟩ := d.met_pda handler dispatch_eq member (fun _ => safe _ _) (fun _ => bounded _ _) ok
    obtain ⟨accounts, positive, realm, mint, vault⟩ := (meets_iff d _).mp met
    exact ⟨accounts, ⟨long d ok, positive⟩, realm, mint, vault, (address_iff d).mp pda⟩
  · rintro ⟨accounts, ⟨long, positive⟩, realm, mint, vault, address⟩
    exact d.meets_pda handler dispatch_eq member (fun _ => safe _ _) (fun _ => bounded _ _) (fun _ _ _ _ => rfl)
      (fun _ _ no => nomatch no) long ((meets_iff d _).mpr ⟨accounts, positive, realm, mint, vault⟩)
      ⟨trivial, trivial, trivial, trivial⟩ ((address_iff d).mpr address)

/-! ### What it writes -/

theorem head_magic (bump : UInt8) : (GovernanceModule.OpenRealm.headWord bump).toUInt32 = GOV_REALM_MAGIC := by
  apply UInt32.toBitVec_inj.mp
  unfold GovernanceModule.OpenRealm.headWord
  ext i hi
  simp

theorem head_version (bump : UInt8) : (GovernanceModule.OpenRealm.headWord bump >>> 32).toUInt8 = 1 := by
  revert bump
  decide +kernel

theorem head_bump (bump : UInt8) : (GovernanceModule.OpenRealm.headWord bump >>> 40).toUInt8 = bump := by
  revert bump
  decide +kernel

/-- The words of a new realm. -/
abbrev realmWords (bump : UInt8) (mint vault : Pubkey) (period : UInt64) : Contract.Words :=
  (Writes.put GovRealm.magicOff (GovernanceModule.OpenRealm.headWord bump) <|
    DslPubkeyQuery.putPubkey GovRealm.mintOff mint <| Writes.put GovRealm.votingPeriodSlotsOff period <|
    Writes.put GovRealm.nextProposalIdOff 0 <| DslPubkeyQuery.putPubkey GovRealm.escrowVaultOff vault
    Writes.nil).words

/-- They are all the fields of a realm. -/
theorem realm_all (a : ChainAcct) (size : a.data.size = 88) (bump : UInt8) (mint vault : Pubkey) (period : UInt64) :
    GovRealm.readBytes (afterWrites a (realmWords bump mint vault period)) =
      { magic := GOV_REALM_MAGIC, version := 1, escAuthBump := bump, mint, votingPeriodSlots := period
        nextProposalId := 0, escrowVault := vault } := by
  change GovRealm.readBytes (patch (patch (patch (patch (patch (patch (patch (patch (patch (patch (patch a.data
    0 _) 8 _) 16 _) 24 _) 32 _) 40 _) 48 _) 56 _) 64 _) 72 _) 80 _) = _
  simp only [GovRealm.readBytes, u32_low, byte4 _ 0, byte5 _ 0, GovRealm.magicOff, GovRealm.versionOff,
    GovRealm.escAuthBumpOff, GovRealm.mintOff, GovRealm.votingPeriodSlotsOff, GovRealm.nextProposalIdOff,
    GovRealm.escrowVaultOff, UInt64.reduceToNat]
  dsl_read_back
  simp only [head_magic, head_version, head_bump]

theorem wrote (d : Audit.OpenRealm) (ok : d.ok) :
    WroteBut d.c d.committed d.pid
      [(d.realm.key, realmWords (vaultAuthority.bump d.inputs) d.mint.key d.vault.key d.period)] [] ∧ d.calls = [] := by
  obtain ⟨_, ran⟩ := RanCalling.exactly d.fits (d.ran_routed (Attempt.Routes.of_rows dispatch_eq member) ok)
  obtain ⟨_, v, _, _, _, _, read, _, _, silent, wrote⟩ := Handler.ran_pda_no_call handler
    (fun _ => safe _ _) (fun _ => bounded _ _) (fun _ _ _ _ => rfl) d.fits ran
  obtain ⟨-, -, -, rfl⟩ := (read_iff d _ v).mp read
  exact ⟨.of_agree wrote (fun _ _ => rfl) wrote.slot, silent⟩

theorem effect : OpenRealm.Effect := by
  intro d ok
  have allowed := (whoCan d).mp ok
  obtain ⟨writes, silent⟩ := wrote d ok
  have live := allowed.realm.2.2.1
  have size := allowed.realm.2.2.2.2.1
  have pda := (address_iff d).mpr allowed.authority
  have data := d.newData ok writes (List.Mem.head _) nofun live GovRealm.readBytes
  refine ⟨⟨_, address_bump d pda, ?_⟩, d.onlyData ok writes (List.Mem.head _) nofun live _,
    d.onlyChanges writes (fun p member => ?_) nofun, silent⟩
  · exact (congrArg (fun a : ChainAcct => GovRealm.readBytes a.data) data).trans
      (realm_all d.realm.old size (vaultAuthority.bump d.inputs) d.mint.key d.vault.key d.period)
  · cases List.mem_singleton.mp member
    exact List.Mem.head _

#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Governance.Proofs.OpenRealm."

end Percolator.Governance.Proofs.OpenRealm
