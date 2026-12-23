import Percolator.Governance.Proofs.OldSteps
import Percolator.Governance.Proofs.OpenRealm

/-!
# What Op 0 did, for the promises about all opcodes

`InitRealmStepFacts` follows from the promises in `Governance/Audit/OpenRealm.lean`.
-/
set_option autoImplicit false

namespace Percolator.Governance.Proofs
open LeanSVM LeanSVM.Verify LeanSVM.Verify.CheckedDispatch Percolator.GovernanceModule Percolator.Governance.Audit

/-- A successful Op 0 of the older model, as an attempt. -/
theorem openRealm_of_old {c : Chain} {pid : Pubkey} {ms : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray}
    (bounds : AgaveTxBounds c ms sg ix) (long : 0 < ix.size) (tag : byteArrayRead ix 0 = 0)
    (ok : govOk c pid ms sg ix = true) :
    ∃ d : Audit.OpenRealm, d.c = c ∧ d.pid = pid ∧ d.metas = ms ∧ d.sg = sg ∧ d.ix = ix ∧ d.ok ∧
      Ends c d.committed (runGov c pid ms sg ix) := by
  obtain ⟨_, _, step, ends⟩ := step_of_old bounds ok
  cases step with
  | @ours _ _ _ _ cpi linked returns post policy _ bounds unlinked run _ =>
    let a : Attempt dispatch 0 0 :=
      { c, pid, sg, ix, metas := ms, cpi, linked, returns, enough := Nat.zero_le _, fits := bounds
        opcode := ⟨long, tag⟩, policy, unlinked }
    have ran : dispatch ACC_MEM_LO a.start = .ok () post := run
    obtain ⟨count, _⟩ :=
      RanCalling.exactly a.fits (a.ran_routed (.of_rows Lock.dispatch_eq OpenRealm.member) ⟨post, ran⟩)
    have committed : a.committed = commitIx c ms sg post := by
      unfold Attempt.committed
      rw [ran]
    rw [← committed] at ends
    exact ⟨{ a with enough := Nat.le_of_eq count.symm }, rfl, rfl, rfl, rfl, rfl, ⟨post, ran⟩, ends⟩

theorem openRealm_min {c : Chain} {pid : Pubkey} {ms : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray}
    (bounds : AgaveTxBounds c ms sg ix) (long : 0 < ix.size) (ok : govOk c pid ms sg ix = true)
    (tag : byteArrayRead ix 0 = 0) : 4 ≤ ms.length := by
  obtain ⟨d, _, _, rfl, _⟩ := openRealm_of_old bounds long tag ok
  exact d.enough

structure InitRealmStepFacts (c : Chain) (pid : Pubkey) (realm mint vault authority : TxAccMeta)
    (rest : List TxAccMeta) (sg : List Pubkey) (ix : ByteArray) : Prop where
  realmOwn : (c.acctOrEmpty realm.key).owner = pid
  realmSz : (c.acctOrEmpty realm.key).data.size = GovRealm.size.toNat
  realmMagicPre : (GovRealm.readBytes (c.acctOrEmpty realm.key).data).magic = 0
  vaultOwn : (c.acctOrEmpty vault.key).owner = splTokenProgId
  vaultSz : (c.acctOrEmpty vault.key).data.size = 165
  vaultState : (c.acctOrEmpty vault.key).splState = 1
  vaultDel0 : (c.acctOrEmpty vault.key).splDelegateOpt = 0
  vaultClose0 : (c.acctOrEmpty vault.key).splCloseAuthOpt = 0
  realmPostLive :
    ∃ r', (runGov c pid (realm :: mint :: vault :: authority :: rest) sg ix).accts realm.key = some r' ∧
      r'.owner = pid ∧ r'.data.size = GovRealm.size.toNat ∧ r'.lamports ≠ 0 ∧
      (GovRealm.readBytes r'.data).magic = GOV_REALM_MAGIC ∧
      (GovRealm.readBytes r'.data).escrowVault = vault.key
  frame : ∀ k, k ≠ realm.key →
    let ms := realm :: mint :: vault :: authority :: rest
    (runGov c pid ms sg ix).accts k = c.accts k ∨
      ((runGov c pid ms sg ix).accts k = none ∧ (c.acctOrEmpty k).lamports = 0)

theorem initRealm_step_facts {c : Chain} {pid : Pubkey} {realm mint vault authority : TxAccMeta}
    {rest : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray}
    (hB : GovTxBounds c (realm :: mint :: vault :: authority :: rest) sg ix) (hPos : 0 < ix.size)
    (hOp : byteArrayRead ix 0 = 0)
    (hOk : govOk c pid (realm :: mint :: vault :: authority :: rest) sg ix = true) :
    InitRealmStepFacts c pid realm mint vault authority rest sg ix := by
  obtain ⟨d, rfl, rfl, metas, rfl, rfl, ok, ends⟩ := openRealm_of_old hB.1 hPos hOp hOk
  have key (i : Fin 4) : d.key i = ((realm :: mint :: vault :: authority :: rest)[i.val]'(by
      simp only [List.length_cons]
      omega)).key := by
    change (d.metas[i.val]'_).key = _
    simp only [metas]
  have realmKey : d.realm.key = realm.key := key 0
  have vaultKey : d.vault.key = vault.key := key 2
  have allowed := (OpenRealm.whoCan d).mp ok
  obtain ⟨⟨_, _, record⟩, data, only, _⟩ := OpenRealm.effect d ok
  obtain ⟨live, owner, size, unused⟩ := allowed.realm.2.2
  obtain ⟨⟨spl, vaultSize, state⟩, _, _, _, noDelegate, noClose, _⟩ := allowed.vault
  have oldRealm : d.realm.old = d.c.acctOrEmpty realm.key := congrArg d.c.acctOrEmpty realmKey
  have oldVault : d.vault.old = d.c.acctOrEmpty vault.key := congrArg d.c.acctOrEmpty vaultKey
  rw [oldRealm] at live owner size unused
  rw [oldVault] at spl vaultSize state noDelegate noClose
  have new : d.realm.new = d.committed.acctOrEmpty realm.key := by
    refine Eq.trans (d.after_survivor ok ?_) (congrArg d.committed.acctOrEmpty realmKey)
    change d.realm.new.lamports ≠ 0
    rw [data.2.1]
    exact data.1
  have after : (d.committed.acctOrEmpty realm.key).owner = d.pid ∧
      (d.committed.acctOrEmpty realm.key).lamports ≠ 0 ∧
      (d.committed.acctOrEmpty realm.key).data.size = GovRealm.size.toNat := by
    rw [← new, data.2.1]
    exact ⟨oldRealm ▸ owner, oldRealm ▸ live, data.2.2.trans (oldRealm ▸ size)⟩
  have fields := (congrArg (fun a : ChainAcct => GovRealm.readBytes a.data) new).symm.trans record
  exact {
    realmOwn := owner
    realmSz := size
    realmMagicPre := unused
    vaultOwn := spl
    vaultSz := vaultSize
    vaultState := state
    vaultDel0 := noDelegate
    vaultClose0 := noClose
    realmPostLive := ⟨_, ends.live after.2.1, after.1, after.2.2, after.2.1, congrArg GovRealm.magic fields,
      (congrArg GovRealm.escrowVault fields).trans vaultKey⟩
    frame := fun k other => ends.frame (only k (by simpa [realmKey] using other)) }

#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Governance.Proofs."

end Percolator.Governance.Proofs
